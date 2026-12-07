import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { request } from 'node:http'
import { fileURLToPath } from 'node:url'
import test from 'node:test'
import { WebSocket } from 'ws'
import { certificate, certifyLine, defaultProof, tacticProof, examples, proofFile, theoremHeader } from '../src/proof.ts'

const script = fileURLToPath(new URL('../scripts/lean-helper.ts', import.meta.url))

interface Message {
  id?: number
  method?: string
  params?: any
  result?: any
  error?: { message: string }
}

/** A page's connection to the helper: Lean's language server, one JSON message at a time. */
async function connect(url: string, origin: string) {
  const socket = new WebSocket(url.replace('http:', 'ws:') + '/lsp', { origin })
  const pending = new Map<number, (message: Message) => void>()
  const notifications: Message[] = []
  socket.on('message', (data) => {
    const message = JSON.parse(String(data)) as Message
    if (message.method === undefined) pending.get(message.id!)?.(message)
    else if (message.id !== undefined) socket.send(JSON.stringify({ jsonrpc: '2.0', id: message.id, result: null }))
    else notifications.push(message)
  })
  await new Promise<void>((resolve, reject) => {
    socket.on('open', () => resolve())
    socket.on('unexpected-response', (_request, response) => reject(new Error(`HTTP ${response.statusCode}`)))
    socket.on('error', reject)
  })
  let nextId = 1
  const notify = (method: string, params: unknown) => socket.send(JSON.stringify({ jsonrpc: '2.0', method, params }))
  const call = (method: string, params: unknown) => new Promise<any>((resolve, reject) => {
    const id = nextId++
    pending.set(id, ({ result, error }) => error ? reject(new Error(error.message)) : resolve(result))
    socket.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }))
  })
  return { socket, notifications, notify, call }
}

test('the native Lean helper runs Lean\'s language server only for allowed pages', async (t) => {
  const helper = spawn(process.execPath, [script, '--port', '0', '--origin', 'https://playground.example'], {
    stdio: ['ignore', 'pipe', 'inherit'],
  })
  t.after(() => helper.kill())
  let output = ''
  let url = ''
  while (!url) {
    const [chunk] = await once(helper.stdout, 'data') as [Buffer]
    output += chunk
    url = /listening on (http:\S+)/.exec(output)?.[1] ?? ''
  }
  const status = (origin: string) => fetch(url + '/status', { headers: { Origin: origin } })

  // A refused page may read the refusal, so it can tell the user what to do.
  const refused = await status('https://evil.example')
  assert.equal(refused.status, 403)
  assert.equal(refused.headers.get('access-control-allow-origin'), 'https://evil.example')
  assert.match((await refused.json() as { error: string }).error, /--origin https:\/\/evil\.example/)
  // The server itself is closed to it, and to programs that are not pages.
  await assert.rejects(connect(url, 'https://evil.example'), /HTTP 403/)
  await assert.rejects(connect(url, ''), /HTTP 403/)
  // fetch would replace the Host header, which DNS rebinding controls.
  const rebinding = request(url + '/status', { headers: { Host: 'evil.example' } }).end()
  const [reply] = await once(rebinding, 'response') as [{ statusCode: number; resume: () => void }]
  reply.resume()
  assert.equal(reply.statusCode, 403)

  const allowed = await status('https://playground.example')
  assert.equal(allowed.headers.get('access-control-allow-origin'), 'https://playground.example')
  const { uri } = await allowed.json() as { uri: string }
  assert.match(uri, /^file:\/\/.*Rewrite\.lean$/)

  // The page's own check: open the proof file, wait for Lean, and read the certificate.
  const lean = await connect(url, 'https://playground.example')
  t.after(() => lean.socket.close())
  const initialized = await lean.call('initialize', { processId: null, rootUri: null, capabilities: { lean: { silentDiagnosticSupport: true } } })
  assert.equal(initialized.capabilities.hoverProvider, true)
  lean.notify('initialized', {})
  const header = theoremHeader(examples.addZero.ir, { source: '@src', target: '@tgt' }, 'prove')
  const tactic = defaultProof('prove')
  lean.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text: proofFile(header, tactic) } })
  await lean.call('textDocument/waitForDiagnostics', { uri, version: 1 })
  const diagnostics = () => lean.notifications.filter((message) => message.method === 'textDocument/publishDiagnostics').at(-1)!
    .params.diagnostics as { message: string; severity: number; isSilent?: boolean; range: { start: { line: number } } }[]
  const certified = diagnostics().find(({ message }) => certificate(message))
  assert.ok(certified, JSON.stringify(diagnostics()))
  // The infoview leaves silent messages out.
  assert.equal(certified.isSilent, true)
  assert.equal(certified.range.start.line, certifyLine(header, tactic))
  assert.ok(!diagnostics().some(({ severity }) => severity === 1))

  // An edit is checked from where it starts, and a wrong proof is not certified.
  lean.notify('textDocument/didChange', { textDocument: { uri, version: 2 }, contentChanges: [{ text: proofFile(header, tacticProof('rfl')) }] })
  await lean.call('textDocument/waitForDiagnostics', { uri, version: 2 })
  assert.ok(diagnostics().some(({ severity }) => severity === 1))
  assert.ok(!diagnostics().some(({ message }) => message.startsWith('LLVM_WEB_CERTIFIED')))
})
