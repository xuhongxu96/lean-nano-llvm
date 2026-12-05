import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { request } from 'node:http'
import { fileURLToPath } from 'node:url'
import test from 'node:test'
import { leanMessages, warmup } from '../src/proof.ts'

const script = fileURLToPath(new URL('../scripts/lean-helper.ts', import.meta.url))

test('the native Lean helper checks files only for allowed pages', async (t) => {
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
  const post = (origin: string | null, body = warmup.proof) => fetch(url + '/check', {
    method: 'POST', body, headers: origin ? { Origin: origin } : {},
  })

  assert.equal((await post('https://evil.example')).status, 403)
  assert.equal((await post(null)).status, 403)
  // fetch would replace the Host header, which DNS rebinding controls.
  const rebinding = request(url + '/status', { headers: { Host: 'evil.example' } }).end()
  const [reply] = await once(rebinding, 'response') as [{ statusCode: number; resume: () => void }]
  reply.resume()
  assert.equal(reply.statusCode, 403)

  const response = await post('https://playground.example')
  assert.equal(response.headers.get('access-control-allow-origin'), 'https://playground.example')
  const result = await response.json() as { lines: string[]; exitCode: number }
  const texts = leanMessages(result.lines).map(({ text }) => text)
  assert.equal(result.exitCode, 0, texts.join('\n'))
  assert.ok(texts.includes('LLVM_WEB_CERTIFIED'), texts.join('\n'))

  const local = await post('http://localhost:5173', 'theorem bad : False := by rfl')
  const failed = await local.json() as { exitCode: number }
  assert.notEqual(failed.exitCode, 0)
})
