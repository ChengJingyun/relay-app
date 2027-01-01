'use strict';

const http = require('node:http');
const net = require('node:net');
const crypto = require('node:crypto');
const dns = require('node:dns');

const PORT = Number(process.env.PORT || 3000);
const WSPATH = process.env.WSPATH || '/ws';
const ALLOW_PRIVATE = process.env.ALLOW_PRIVATE === '1';
const MAX_MESSAGE_BYTES = 8 * 1024 * 1024;
const MAX_QUEUED_BYTES = 4 * 1024 * 1024;
const CONNECT_TIMEOUT_MS = 10_000;
const IDLE_TIMEOUT_MS = 5 * 60_000;
const HEADER_TIMEOUT_MS = 15_000;
// Monthly traffic cap (both directions counted). In-memory only: the counter
// resets when the process restarts, so keep headroom under the platform quota.
const MAX_BYTES = Math.floor(Number(process.env.MAX_GB || 9.5) * 1e9);
let usageMonth = '';
let usageBytes = 0;
function addUsage(n) {
  const now = new Date();
  const month = `${now.getUTCFullYear()}-${now.getUTCMonth()}`;
  if (month !== usageMonth) { usageMonth = month; usageBytes = 0; }
  usageBytes += n;
  return usageBytes <= MAX_BYTES;
}
function overCap() {
  const now = new Date();
  const month = `${now.getUTCFullYear()}-${now.getUTCMonth()}`;
  return month === usageMonth && usageBytes > MAX_BYTES;
}

function failStartup(message) {
  console.error(`startup error: ${message}`);
  process.exit(1);
}

if (!Number.isInteger(PORT) || PORT < 1 || PORT > 65535) {
  failStartup('PORT must be an integer between 1 and 65535');
}
if (!WSPATH.startsWith('/') || /[\s?#]/.test(WSPATH)) {
  failStartup('WSPATH must start with / and contain no spaces, ? or #');
}

const UUID_RE = /^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$/;
const uuidText = process.env.UUID || '';
if (!UUID_RE.test(uuidText)) {
  failStartup('UUID environment variable is required and must be a valid UUID');
}
const EXPECTED_UUID = Buffer.from(uuidText.replace(/-/g, ''), 'hex');

// ---------- IP safety checks ----------

function isBlockedIPv4(o) {
  const [a, b, c] = o;
  if (a === 0 || a === 10 || a === 127) return true; // this-host / private / loopback
  if (a === 169 && b === 254) return true; // link-local incl. cloud metadata
  if (a === 172 && b >= 16 && b <= 31) return true; // private
  if (a === 192 && b === 168) return true; // private
  if (a === 100 && b >= 64 && b <= 127) return true; // CGNAT shared space
  if (a === 192 && b === 0 && (c === 0 || c === 2)) return true; // IETF special / TEST-NET-1
  if (a === 198 && (b === 18 || b === 19)) return true; // benchmarking
  if (a === 198 && b === 51 && c === 100) return true; // TEST-NET-2
  if (a === 203 && b === 0 && c === 113) return true; // TEST-NET-3
  if (a >= 224) return true; // multicast + reserved + broadcast
  return false;
}

function isBlockedIPv6(bytes) {
  // bytes: 16-byte Buffer
  const allZeroHead = bytes.subarray(0, 15).every((x) => x === 0);
  if (allZeroHead && (bytes[15] === 0 || bytes[15] === 1)) return true; // :: and ::1
  // IPv4-mapped ::ffff:a.b.c.d -> judge by the embedded IPv4
  if (
    bytes.subarray(0, 10).every((x) => x === 0) &&
    bytes[10] === 0xff && bytes[11] === 0xff
  ) {
    return isBlockedIPv4([bytes[12], bytes[13], bytes[14], bytes[15]]);
  }
  if ((bytes[0] & 0xfe) === 0xfc) return true; // fc00::/7 unique local
  if (bytes[0] === 0xfe && (bytes[1] & 0xc0) === 0x80) return true; // fe80::/10 link-local
  if (bytes[0] === 0xff) return true; // multicast
  // Only global unicast 2000::/3 is allowed beyond this point.
  if ((bytes[0] & 0xe0) !== 0x20) return true;
  if (bytes[0] === 0x20 && bytes[1] === 0x01 && bytes[2] === 0x0d && bytes[3] === 0xb8) return true; // documentation
  if (bytes[0] === 0x20 && bytes[1] === 0x01 && bytes[2] === 0x00 && bytes[3] === 0x00) return true; // Teredo
  if (bytes[0] === 0x20 && bytes[1] === 0x01 && bytes[2] === 0x00 && bytes[3] === 0x02) return true; // benchmarking
  return false;
}

function ipStringToBytes(ip) {
  if (net.isIPv4(ip)) return { family: 4, bytes: Buffer.from(ip.split('.').map(Number)) };
  if (net.isIPv6(ip)) {
    // Expand via URL-free manual parse, handling :: and embedded IPv4.
    let s = ip.toLowerCase();
    const v4match = s.match(/(\d+\.\d+\.\d+\.\d+)$/);
    let v4tail = null;
    if (v4match) {
      const o = v4match[1].split('.').map(Number);
      v4tail = [(o[0] << 8) | o[1], (o[2] << 8) | o[3]];
      s = s.slice(0, s.length - v4match[1].length).replace(/:$/, '');
      if (s === '') s = '::';
    }
    const [left, right] = s.split('::');
    const leftParts = left ? left.split(':').filter(Boolean).map((h) => parseInt(h, 16)) : [];
    const rightParts = right ? right.split(':').filter(Boolean).map((h) => parseInt(h, 16)) : [];
    const tail = v4tail || [];
    const missing = 8 - leftParts.length - rightParts.length - tail.length;
    if (missing < 0) return null;
    const groups = [...leftParts, ...Array(s.includes('::') ? missing : 0).fill(0), ...rightParts, ...tail];
    if (groups.length !== 8) return null;
    const bytes = Buffer.alloc(16);
    groups.forEach((g, i) => bytes.writeUInt16BE(g & 0xffff, i * 2));
    return { family: 6, bytes };
  }
  return null;
}

function isBlockedIpString(ip) {
  const parsed = ipStringToBytes(ip);
  if (!parsed) return true;
  return parsed.family === 4 ? isBlockedIPv4([...parsed.bytes]) : isBlockedIPv6(parsed.bytes);
}

function ipv6BytesToString(bytes) {
  const groups = [];
  for (let i = 0; i < 16; i += 2) groups.push(bytes.readUInt16BE(i).toString(16));
  return groups.join(':');
}

// ---------- WebSocket framing ----------

function encodeFrame(opcode, payload) {
  const len = payload.length;
  let header;
  if (len < 126) {
    header = Buffer.alloc(2);
    header[1] = len;
  } else if (len <= 0xffff) {
    header = Buffer.alloc(4);
    header[1] = 126;
    header.writeUInt16BE(len, 2);
  } else {
    header = Buffer.alloc(10);
    header[1] = 127;
    header.writeBigUInt64BE(BigInt(len), 2);
  }
  header[0] = 0x80 | opcode; // FIN + opcode, server frames are never masked
  return Buffer.concat([header, payload]);
}

class FrameParser {
  constructor(onMessage, onControl, onProtocolError) {
    this.buf = Buffer.alloc(0);
    this.onMessage = onMessage;
    this.onControl = onControl;
    this.onProtocolError = onProtocolError;
    this.fragOpcode = -1;
    this.fragChunks = [];
    this.fragBytes = 0;
    this.dead = false;
  }

  push(chunk) {
    if (this.dead) return;
    this.buf = this.buf.length ? Buffer.concat([this.buf, chunk]) : chunk;
    for (;;) {
      const frame = this.tryParseFrame();
      if (!frame) return;
      if (this.dead) return;
      this.handleFrame(frame);
      if (this.dead) return;
    }
  }

  tryParseFrame() {
    const buf = this.buf;
    if (buf.length < 2) return null;
    const fin = (buf[0] & 0x80) !== 0;
    const rsv = buf[0] & 0x70;
    const opcode = buf[0] & 0x0f;
    const masked = (buf[1] & 0x80) !== 0;
    let len = buf[1] & 0x7f;
    let offset = 2;
    if (rsv !== 0) return this.fail(1002);
    if (!masked) return this.fail(1002); // client frames must be masked
    if (len === 126) {
      if (buf.length < offset + 2) return null;
      len = buf.readUInt16BE(offset);
      offset += 2;
    } else if (len === 127) {
      if (buf.length < offset + 8) return null;
      const big = buf.readBigUInt64BE(offset);
      offset += 8;
      if (big > BigInt(MAX_MESSAGE_BYTES)) return this.fail(1009);
      len = Number(big);
    }
    if (len > MAX_MESSAGE_BYTES) return this.fail(1009);
    if (opcode >= 8 && (!fin || len > 125)) return this.fail(1002); // control frame rules
    if (buf.length < offset + 4 + len) return null;
    const maskKey = buf.subarray(offset, offset + 4);
    offset += 4;
    const payload = Buffer.alloc(len);
    for (let i = 0; i < len; i++) payload[i] = buf[offset + i] ^ maskKey[i & 3];
    this.buf = buf.subarray(offset + len);
    return { fin, opcode, payload };
  }

  fail(code) {
    this.dead = true;
    this.onProtocolError(code);
    return null;
  }

  handleFrame({ fin, opcode, payload }) {
    if (opcode >= 8) {
      if (opcode === 8 || opcode === 9 || opcode === 10) this.onControl(opcode, payload);
      else this.fail(1002);
      return;
    }
    if (opcode === 0) {
      if (this.fragOpcode === -1) return this.fail(1002);
      this.fragChunks.push(payload);
      this.fragBytes += payload.length;
      if (this.fragBytes > MAX_MESSAGE_BYTES) return this.fail(1009);
      if (fin) {
        const msg = Buffer.concat(this.fragChunks, this.fragBytes);
        this.fragOpcode = -1;
        this.fragChunks = [];
        this.fragBytes = 0;
        this.onMessage(msg);
      }
      return;
    }
    if (opcode === 1 || opcode === 2) {
      if (this.fragOpcode !== -1) return this.fail(1002);
      if (fin) {
        this.onMessage(payload);
      } else {
        this.fragOpcode = opcode;
        this.fragChunks = [payload];
        this.fragBytes = payload.length;
      }
      return;
    }
    this.fail(1002);
  }
}

// ---------- VLESS session ----------

class Session {
  constructor(socket) {
    this.socket = socket; // client (WebSocket) TCP socket
    this.target = null;
    this.state = 'header'; // header -> connecting -> open -> closed
    this.headerBuf = Buffer.alloc(0);
    this.queued = [];
    this.queuedBytes = 0;
    this.closed = false;

    this.idleTimer = setTimeout(() => this.destroy(), IDLE_TIMEOUT_MS);
    this.idleTimer.unref();
    this.headerTimer = setTimeout(() => this.destroy(), HEADER_TIMEOUT_MS);
    this.headerTimer.unref();

    this.parser = new FrameParser(
      (msg) => this.onWsMessage(msg),
      (opcode, payload) => this.onWsControl(opcode, payload),
      (code) => this.closeWs(code),
    );

    socket.on('data', (chunk) => {
      this.touch();
      this.parser.push(chunk);
    });
    socket.on('error', () => this.destroy());
    socket.on('close', () => this.destroy());
    socket.on('end', () => this.destroy());
  }

  touch() {
    clearTimeout(this.idleTimer);
    this.idleTimer = setTimeout(() => this.destroy(), IDLE_TIMEOUT_MS);
    this.idleTimer.unref();
  }

  sendWs(opcode, payload) {
    if (this.closed || this.socket.destroyed) return false;
    return this.socket.write(encodeFrame(opcode, payload));
  }

  closeWs(code) {
    if (this.closed) return;
    const payload = Buffer.alloc(2);
    payload.writeUInt16BE(code, 0);
    try {
      this.socket.write(encodeFrame(8, payload));
    } catch { /* ignore */ }
    this.destroy(true);
  }

  destroy(graceful = false) {
    if (this.closed) return;
    this.closed = true;
    this.state = 'closed';
    clearTimeout(this.idleTimer);
    clearTimeout(this.headerTimer);
    if (this.target) this.target.destroy();
    if (graceful) {
      this.socket.end();
      // Do not let a half-open socket linger.
      setTimeout(() => this.socket.destroy(), 1000).unref();
    } else {
      this.socket.destroy();
    }
  }

  onWsControl(opcode, payload) {
    this.touch();
    if (opcode === 9) {
      this.sendWs(10, payload); // ping -> pong, echo payload
    } else if (opcode === 8) {
      // Echo a close frame, then shut down.
      if (!this.closed) {
        try { this.socket.write(encodeFrame(8, payload.subarray(0, 125))); } catch { /* ignore */ }
      }
      this.destroy(true);
    }
    // pong: nothing to do
  }

  onWsMessage(msg) {
    if (this.closed) return;
    this.touch();
    if (this.state === 'open') {
      this.writeToTarget(msg);
      return;
    }
    if (this.state === 'connecting') {
      this.queue(msg);
      return;
    }
    // state === 'header': buffer until the full VLESS header is present.
    this.headerBuf = this.headerBuf.length ? Buffer.concat([this.headerBuf, msg]) : msg;
    if (this.headerBuf.length > MAX_MESSAGE_BYTES) return this.destroy();
    const parsed = this.tryParseVlessHeader(this.headerBuf);
    if (parsed === 'incomplete') return;
    if (parsed === 'invalid') return this.destroy();
    clearTimeout(this.headerTimer);
    const rest = this.headerBuf.subarray(parsed.headerLength);
    this.headerBuf = Buffer.alloc(0);
    this.state = 'connecting';
    if (rest.length) this.queue(Buffer.from(rest));
    this.connectTarget(parsed).catch(() => this.destroy());
  }

  queue(msg) {
    this.queuedBytes += msg.length;
    if (this.queuedBytes > MAX_QUEUED_BYTES) return this.destroy();
    this.queued.push(msg);
  }

  // Returns 'incomplete' | 'invalid' | { host, port, isDomain, headerLength }
  tryParseVlessHeader(buf) {
    if (buf.length < 1) return 'incomplete';
    if (buf[0] !== 0) return 'invalid'; // VLESS version
    if (buf.length < 18) return 'incomplete';
    const uuid = buf.subarray(1, 17);
    if (!crypto.timingSafeEqual(uuid, EXPECTED_UUID)) return 'invalid';
    const addonLen = buf[17];
    let off = 18 + addonLen;
    if (buf.length < off + 1) return 'incomplete';
    const command = buf[off];
    off += 1;
    if (command !== 1) return 'invalid'; // TCP only; UDP etc. are refused
    if (buf.length < off + 3) return 'incomplete';
    const port = buf.readUInt16BE(off);
    off += 2;
    if (port === 0) return 'invalid';
    const addrType = buf[off];
    off += 1;
    if (addrType === 1) {
      if (buf.length < off + 4) return 'incomplete';
      const octets = [buf[off], buf[off + 1], buf[off + 2], buf[off + 3]];
      if (!ALLOW_PRIVATE && isBlockedIPv4(octets)) return 'invalid';
      return { host: octets.join('.'), port, isDomain: false, headerLength: off + 4 };
    }
    if (addrType === 3) {
      if (buf.length < off + 16) return 'incomplete';
      const bytes = buf.subarray(off, off + 16);
      if (!ALLOW_PRIVATE && isBlockedIPv6(bytes)) return 'invalid';
      return { host: ipv6BytesToString(bytes), port, isDomain: false, headerLength: off + 16 };
    }
    if (addrType === 2) {
      if (buf.length < off + 1) return 'incomplete';
      const nameLen = buf[off];
      off += 1;
      if (nameLen === 0) return 'invalid';
      if (buf.length < off + nameLen) return 'incomplete';
      const name = buf.subarray(off, off + nameLen).toString('utf8');
      if (/[\s\x00-\x1f\x7f]/.test(name)) return 'invalid';
      return { host: name, port, isDomain: true, headerLength: off + nameLen };
    }
    return 'invalid';
  }

  async resolveTarget(parsed) {
    if (!parsed.isDomain) return parsed.host;
    // Resolve first, validate every candidate we might use, then connect to
    // the validated IP literal (never re-resolve by name) to avoid rebinding.
    const records = await dns.promises.lookup(parsed.host, { all: true, verbatim: true });
    for (const rec of records) {
      if (ALLOW_PRIVATE || !isBlockedIpString(rec.address)) return rec.address;
    }
    throw new Error('no allowed address');
  }

  async connectTarget(parsed) {
    const ip = await this.resolveTarget(parsed);
    if (this.closed) return;
    const target = net.connect({ host: ip, port: parsed.port });
    this.target = target;
    target.setNoDelay(true);

    const connectTimer = setTimeout(() => target.destroy(new Error('connect timeout')), CONNECT_TIMEOUT_MS);
    connectTimer.unref();

    target.once('connect', () => {
      clearTimeout(connectTimer);
      if (this.closed) return target.destroy();
      this.state = 'open';
      // VLESS response: version + addon length 0.
      this.sendWs(2, Buffer.from([0, 0]));
      for (const chunk of this.queued) this.writeToTarget(chunk);
      this.queued = [];
      this.queuedBytes = 0;
    });
    target.on('data', (chunk) => {
      this.touch();
      if (this.closed) return;
      if (!addUsage(chunk.length)) { target.destroy(); this.destroy(); return; }
      const ok = this.sendWs(2, chunk);
      if (!ok) {
        target.pause();
        this.socket.once('drain', () => { if (!this.closed) target.resume(); });
      }
    });
    target.on('end', () => this.closeWs(1000));
    target.on('error', () => {
      clearTimeout(connectTimer);
      this.destroy();
    });
    target.on('close', () => {
      clearTimeout(connectTimer);
      if (!this.closed && this.state === 'open') this.closeWs(1000);
      else if (!this.closed) this.destroy();
    });
  }

  writeToTarget(msg) {
    if (!this.target || this.target.destroyed) return;
    if (!addUsage(msg.length)) { this.target.destroy(); this.destroy(); return; }
    const ok = this.target.write(msg);
    if (!ok) {
      this.socket.pause();
      this.target.once('drain', () => { if (!this.closed) this.socket.resume(); });
    }
  }
}

// ---------- HTTP + upgrade ----------

const server = http.createServer((req, res) => {
  let pathname = '/';
  try {
    pathname = new URL(req.url, 'http://localhost').pathname;
  } catch { /* keep default */ }
  if (req.method === 'GET' && pathname === '/') {
    res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('OK\n');
    return;
  }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Not Found\n');
});

server.on('upgrade', (req, socket, head) => {
  socket.setNoDelay(true);
  let pathname = '';
  let searchParams = new URLSearchParams();
  try {
    const u = new URL(req.url, 'http://localhost');
    pathname = u.pathname;
    searchParams = u.searchParams;
  } catch { /* reject below */ }

  const key = req.headers['sec-websocket-key'];
  const upgradeOk = String(req.headers.upgrade || '').toLowerCase() === 'websocket';
  if (pathname !== WSPATH || !key || !upgradeOk) {
    socket.write('HTTP/1.1 404 Not Found\r\nConnection: close\r\nContent-Length: 0\r\n\r\n');
    socket.destroy();
    return;
  }
  if (overCap()) {
    socket.write('HTTP/1.1 503 Service Unavailable\r\nConnection: close\r\nContent-Length: 0\r\n\r\n');
    socket.destroy();
    return;
  }

  const accept = crypto
    .createHash('sha1')
    .update(`${key}258EAFA5-E914-47DA-95CA-C5AB0DC85B11`)
    .digest('base64');

  // Early data: some clients put the first packet, base64url-encoded, in
  // Sec-WebSocket-Protocol (with ?ed=<n> on the path). Only treat it as data
  // when it actually starts with a valid VLESS header for our UUID.
  let earlyData = null;
  let protocolToEcho = null;
  const protoHeader = req.headers['sec-websocket-protocol'];
  if (protoHeader) {
    const first = String(protoHeader).split(',')[0].trim();
    if (/^[A-Za-z0-9\-_]+$/.test(first)) {
      protocolToEcho = first;
      try {
        const decoded = Buffer.from(first, 'base64url');
        if (
          decoded.length >= 18 &&
          decoded[0] === 0 &&
          crypto.timingSafeEqual(decoded.subarray(1, 17), EXPECTED_UUID)
        ) {
          earlyData = decoded;
        }
      } catch { /* not early data */ }
    }
  }
  void searchParams; // query (e.g. ?ed=2048) is allowed; only pathname is matched

  const lines = [
    'HTTP/1.1 101 Switching Protocols',
    'Upgrade: websocket',
    'Connection: Upgrade',
    `Sec-WebSocket-Accept: ${accept}`,
  ];
  if (protocolToEcho) lines.push(`Sec-WebSocket-Protocol: ${protocolToEcho}`);
  socket.write(`${lines.join('\r\n')}\r\n\r\n`);

  const session = new Session(socket);
  if (earlyData) session.onWsMessage(earlyData);
  if (head && head.length) session.parser.push(head);
});

server.on('clientError', (err, socket) => {
  void err;
  socket.destroy();
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`listening on port ${PORT}`);
});
