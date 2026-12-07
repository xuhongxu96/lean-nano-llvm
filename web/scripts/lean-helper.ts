#!/usr/bin/env node
// Run Lean's language server natively for the playground, for proofs that need more stack or
// memory than the browser gives Lean. The page talks to it as an editor does, through a WebSocket.
//
// Usage (from web/): npm run lean-helper -- [--port 8737] [--origin https://example.org]...
//
// Each page that connects gets its own `lake serve`, the server VS Code starts. It runs in the
// repository root, so elan picks the Lean version in `lean-toolchain`, and the proofs can import
// the project's modules. At startup the helper runs `lake build` for the modules proofs import.
//
// Checked files can run any code (`#eval`), so the helper listens on 127.0.0.1 only and answers
// only pages from localhost and the origins given with --origin.
import { spawn, spawnSync } from 'node:child_process'
import { createServer, type IncomingMessage, type ServerResponse } from 'node:http'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { parseArgs } from 'node:util'
import { WebSocketServer, type WebSocket } from 'ws'

const { values: options } = parseArgs({
  options: {
    port: { type: 'string', default: '8737' },
    origin: { type: 'string', multiple: true, default: [] },
    lake: { type: 'string', default: process.env.LAKE || 'lake' },
  },
})
const repo = fileURLToPath(new URL('../..', import.meta.url))
const lake = options.lake
// The module that imports all that a playground file may import (see src/proof.ts).
const webModule = 'LeanNanoLlvm.Refinement.WebSyntax'
// The page's file. It is never written: an editor sends the server the text. Its place in the
// repository makes Lake set it up as a file of this project.
const documentUri = pathToFileURL(new URL('../../.lake/playground/Rewrite.lean', import.meta.url).pathname).href

function allowedOrigin(origin: string | undefined) {
  if (!origin) return false
  if (options.origin.includes(origin)) return true
  try {
    const url = new URL(origin)
    return url.protocol === 'http:' && ['localhost', '127.0.0.1', '[::1]'].includes(url.hostname)
  } catch {
    return false
  }
}

// Reject other host names, so a web page cannot reach the helper through DNS rebinding.
const knownHost = (req: IncomingMessage) => /^(localhost|127\.0\.0\.1|\[::1\]):\d+$/.test(req.headers.host ?? '')

function send(res: ServerResponse, status: number, body: unknown) {
  res.writeHead(status, { 'Content-Type': 'application/json' })
  res.end(JSON.stringify(body))
}

function handle(req: IncomingMessage, res: ServerResponse) {
  if (!knownHost(req)) return send(res, 403, { error: 'Unknown host.' })
  const origin = req.headers.origin
  const path = new URL(req.url ?? '/', 'http://localhost').pathname
  if (origin !== undefined) {
    // Also for a page that is refused below: without this the browser hides the refusal from
    // the page, which could then only say that the helper is not running.
    res.setHeader('Access-Control-Allow-Origin', origin)
    res.setHeader('Vary', 'Origin')
  }
  if (req.method === 'OPTIONS') {
    res.writeHead(204, {
      'Access-Control-Allow-Methods': 'GET',
      // Chromium asks before a public page reaches a local server.
      'Access-Control-Allow-Private-Network': 'true',
    })
    return res.end()
  }
  if (origin !== undefined && !allowedOrigin(origin)) {
    return send(res, 403, {
      error: `The native Lean helper does not accept requests from ${origin}.\n` +
        `Restart it with: npm run lean-helper -- --origin ${origin}`,
    })
  }
  // The page asks this first: it says whether the helper accepts the page, and which file to open.
  if (req.method === 'GET' && path === '/status') return send(res, 200, { ok: true, uri: documentUri })
  send(res, 404, { error: 'Not found.' })
}

// One language server for one page. The server reads and writes messages with a
// `Content-Length` header; the page sends and gets each message as one WebSocket message.
function serve(socket: WebSocket) {
  const lean = spawn(lake, ['serve'], { cwd: repo, stdio: ['pipe', 'pipe', 'inherit'] })
  let buffer = Buffer.alloc(0)
  lean.stdout.on('data', (chunk: Buffer) => {
    buffer = Buffer.concat([buffer, chunk])
    for (;;) {
      const header = buffer.indexOf('\r\n\r\n')
      if (header < 0) return
      const length = Number(/Content-Length: (\d+)/i.exec(buffer.subarray(0, header).toString('ascii'))?.[1])
      const end = header + 4 + length
      if (!Number.isInteger(length) || buffer.length < end) return
      socket.send(buffer.subarray(header + 4, end).toString('utf8'))
      buffer = buffer.subarray(end)
    }
  })
  socket.on('message', (data) => {
    const body = Buffer.isBuffer(data) ? data : Buffer.concat(data as Buffer[])
    if (lean.stdin.writable) lean.stdin.write(Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]))
  })
  lean.on('error', (error) => socket.close(1011, `Could not run ${lake}: ${error.message}`.slice(0, 120)))
  lean.on('close', () => socket.close(1011, 'Lean\'s server stopped.'))
  // `lake serve` starts Lean's server as a child, so stop the group.
  socket.on('close', () => { if (lean.exitCode === null) lean.kill() })
  lean.stdin.on('error', () => {})
}

console.log(`Building ${webModule} with lake…`)
const build = spawnSync(lake, ['build', webModule], { cwd: repo, stdio: 'inherit' })
if (build.status !== 0) {
  console.error(build.error ? `Could not run ${lake}: ${build.error.message}` : 'lake build failed.')
  process.exit(1)
}
const version = spawnSync(lake, ['env', 'lean', '--version'], { cwd: repo, encoding: 'utf8' })
console.log(version.stdout.trim())

const server = createServer(handle)
// 16 MB: the page sends the whole file with each edit.
const sockets = new WebSocketServer({ noServer: true, maxPayload: 16 << 20 })
server.on('upgrade', (req, socket, head) => {
  const path = new URL(req.url ?? '/', 'http://localhost').pathname
  // A WebSocket is not held back by the browser's cross-origin rules, so the origin is checked here.
  if (!knownHost(req) || !allowedOrigin(req.headers.origin) || path !== '/lsp') {
    socket.end('HTTP/1.1 403 Forbidden\r\nConnection: close\r\n\r\n')
    return
  }
  sockets.handleUpgrade(req, socket, head, serve)
})
server.listen(Number(options.port), '127.0.0.1', () => {
  const address = server.address()
  const port = typeof address === 'object' && address ? address.port : options.port
  console.log(`Native Lean helper listening on http://127.0.0.1:${port}`)
  console.log('In the playground, set Checker to "Native Lean". Press Ctrl+C to stop.')
})
