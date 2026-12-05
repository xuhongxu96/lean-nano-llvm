#!/usr/bin/env node
// Check playground proofs with native Lean, for proofs that need more stack or memory than the
// browser gives Lean. The page sends the same .lean file it would check in the browser.
//
// Usage (from web/): npm run lean-helper -- [--port 8737] [--origin https://example.org]...
//
// It finds Lean the same way the repository's own build does: it runs `lake` in the repository
// root, so elan picks the version in `lean-toolchain`, and `lake env` adds the project's built
// modules to LEAN_PATH. At startup it runs `lake build` for the modules proofs import.
//
// Checked files can run any code (`#eval`), so the helper listens on 127.0.0.1 only and answers
// only pages from localhost and the origins given with --origin.
import { spawn, spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { createServer, type IncomingMessage, type ServerResponse } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'

const { values: options } = parseArgs({
  options: {
    port: { type: 'string', default: '8737' },
    origin: { type: 'string', multiple: true, default: [] },
    lake: { type: 'string', default: process.env.LAKE || 'lake' },
  },
})
const repo = fileURLToPath(new URL('../..', import.meta.url))
const lake = options.lake
const timeoutMs = 300_000
const maxBody = 4 << 20
// The module every playground file imports (see src/proof.ts).
const webModule = 'LeanNanoLlvm.Refinement.Web'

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

function send(res: ServerResponse, status: number, body: unknown) {
  res.writeHead(status, { 'Content-Type': 'application/json' })
  res.end(JSON.stringify(body))
}

function readBody(req: IncomingMessage) {
  return new Promise<string>((resolve, reject) => {
    const chunks: Buffer[] = []
    let size = 0
    req.on('data', (chunk: Buffer) => {
      size += chunk.length
      if (size > maxBody) {
        reject(new Error('The file is too large.'))
        req.destroy()
      } else {
        chunks.push(chunk)
      }
    })
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')))
    req.on('error', reject)
  })
}

let busy = false

// Check one file with `lake env lean --json`, like the tests in test/proof.test.ts. Resolves to
// the same result the browser worker reports: Lean's output lines and its exit code.
function check(code: string, cancelled: (kill: () => void) => void) {
  const dir = mkdtempSync(join(tmpdir(), 'lean-helper-'))
  const file = join(dir, 'Rewrite.lean')
  writeFileSync(file, code)
  return new Promise<{ lines: string[]; exitCode: number }>((resolve, reject) => {
    const lean = spawn(lake, ['env', 'lean', '--json', '-j', '1', file], { cwd: repo })
    let output = ''
    lean.stdout.on('data', (data: Buffer) => { output += data })
    lean.stderr.on('data', (data: Buffer) => { output += data })
    const kill = () => lean.kill('SIGKILL')
    const timer = setTimeout(kill, timeoutMs)
    cancelled(kill)
    lean.on('error', (error) => {
      clearTimeout(timer)
      reject(new Error(`Could not run ${lake}: ${error.message}`))
    })
    lean.on('close', (exitCode, signal) => {
      clearTimeout(timer)
      rmSync(dir, { recursive: true, force: true })
      if (signal) reject(new Error(`Native Lean was stopped (${signal}).`))
      else resolve({ lines: output.split('\n'), exitCode: exitCode ?? 1 })
    })
  })
}

async function handle(req: IncomingMessage, res: ServerResponse) {
  // Reject other host names, so a web page cannot reach the helper through DNS rebinding.
  const host = req.headers.host ?? ''
  if (!/^(localhost|127\.0\.0\.1|\[::1\]):\d+$/.test(host)) return send(res, 403, { error: 'Unknown host.' })
  const origin = req.headers.origin
  const path = new URL(req.url ?? '/', 'http://localhost').pathname
  if (origin !== undefined) {
    if (!allowedOrigin(origin)) return send(res, 403, { error: `Origin ${origin} is not allowed. Start the helper with --origin ${origin}.` })
    res.setHeader('Access-Control-Allow-Origin', origin)
    res.setHeader('Vary', 'Origin')
  }
  if (req.method === 'OPTIONS') {
    res.writeHead(204, {
      'Access-Control-Allow-Methods': 'GET, POST',
      'Access-Control-Allow-Headers': 'Content-Type',
      // Chromium asks before a public page reaches a local server.
      'Access-Control-Allow-Private-Network': 'true',
    })
    return res.end()
  }
  if (req.method === 'GET' && path === '/status') return send(res, 200, { ok: true })
  if (req.method !== 'POST' || path !== '/check') return send(res, 404, { error: 'Not found.' })
  // Browsers always send an Origin with this cross-origin POST; other clients do not need the helper.
  if (origin === undefined) return send(res, 403, { error: 'Missing Origin.' })
  if (busy) return send(res, 409, { error: 'Native Lean is already checking a file.' })
  busy = true
  try {
    const code = await readBody(req)
    const result = await check(code, (kill) => res.on('close', () => { if (!res.writableEnded) kill() }))
    send(res, 200, result)
  } catch (error) {
    send(res, 500, { error: error instanceof Error ? error.message : String(error) })
  } finally {
    busy = false
  }
}

console.log(`Building ${webModule} with lake…`)
const build = spawnSync(lake, ['build', webModule], { cwd: repo, stdio: 'inherit' })
if (build.status !== 0) {
  console.error(build.error ? `Could not run ${lake}: ${build.error.message}` : 'lake build failed.')
  process.exit(1)
}
const version = spawnSync(lake, ['env', 'lean', '--version'], { cwd: repo, encoding: 'utf8' })
console.log(version.stdout.trim())

const server = createServer((req, res) => {
  handle(req, res).catch((error: unknown) => send(res, 500, { error: String(error) }))
})
server.listen(Number(options.port), '127.0.0.1', () => {
  const address = server.address()
  const port = typeof address === 'object' && address ? address.port : options.port
  console.log(`Native Lean helper listening on http://127.0.0.1:${port}`)
  console.log('In the playground, set Checker to "Native Lean". Press Ctrl+C to stop.')
})
