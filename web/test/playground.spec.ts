import { expect, test, type Page } from '@playwright/test'

test('renders the editors and reports missing runtime assets without inventing a result', async ({ page }) => {
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await expect(page.getByRole('heading', { name: 'Lean Nano LLVM' })).toBeVisible()
  await expect(page.getByRole('textbox', { name: 'LLVM IR' })).toBeAttached()
  // The example's functions are chosen by name, as in Alive2: @src and @tgt.
  await expect(page.getByLabel('Source function')).toHaveValue('@src')
  await expect(page.getByLabel('Target function')).toHaveValue('@tgt')
  await expect(page.getByRole('button', { name: 'Run', exact: true })).toBeDisabled()
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(page.getByText('Lean WASM assets are missing or unreadable.', { exact: false })).toBeVisible()
  await expect(page.getByRole('button', { name: 'Run', exact: true })).toBeEnabled()
})

test('cancels a waiting worker and recovers on a later run', async ({ page }) => {
  await page.route('**/lean-wasm/manifest.json', () => {})
  await page.goto('./')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await page.getByRole('button', { name: 'Cancel' }).click()
  await expect(page.getByText('Check cancelled.')).toBeVisible()
  await page.unrouteAll()
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(page.getByText('Lean WASM assets are missing or unreadable.', { exact: false })).toBeVisible()
})

test('certifies both default examples in the real browser runtime and invalidates edited work', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(650_000)
  await page.goto('./')
  // Live checks would start on their own; this test runs each check itself.
  await page.getByLabel('Live').uncheck()
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  const results = page.getByRole('region', { name: 'Lean Infoview' })
  const terminal = results.getByText(/^(Proved|Disproved|Unresolved|Input error|Select functions)$/)
  await expect(terminal).toBeVisible({ timeout: 310_000 })
  expect(await terminal.innerText(), await results.innerText()).toBe('Proved')
  await expect(page.getByRole('button', { name: 'Download .lean' })).toBeEnabled()
  await page.getByLabel('Example').selectOption('addNsw')
  await expect(results.getByText('Out of date', { exact: true })).toBeVisible()
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(terminal).toBeVisible({ timeout: 310_000 })
  expect(await terminal.innerText(), await results.innerText()).toBe('Disproved')
})

test('checks live and shows goals, messages, and hovers in the browser runtime', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(650_000)
  await page.goto('./')
  await page.getByLabel('Proof mode').selectOption('prove')
  // No Run: the live check starts by itself.
  const results = page.getByRole('region', { name: 'Lean Infoview' })
  await expect(results.getByText('Proved', { exact: true })).toBeVisible({ timeout: 310_000 })
  // Lean's infoview, as in VS Code, in its frame.
  const infoview = page.frameLocator('iframe.infoview').locator('body')
  const editor = page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor')
  // Before `llvm_refine` there is one goal; after it, none.
  await editor.click()
  await page.keyboard.press('Control+Home')
  await expect(infoview.getByText('⊢', { exact: false }).first()).toBeVisible()
  await page.keyboard.press('End')
  await expect(infoview.getByText('No goals', { exact: true })).toBeVisible()
  // A failing step: its error is shown in the editor and in the infoview. `llvm_refine` has
  // closed the goal, so Lean reports that before it looks up `foo`.
  await page.keyboard.type('\nexact foo')
  await expect(infoview.getByText('No goals to be solved', { exact: false }).first()).toBeVisible({ timeout: 310_000 })
  await expect(results.getByText('Unresolved', { exact: true })).toBeVisible()
  await expect(page.locator('.squiggly-error')).toHaveCount(1)
  // Hovering a tactic shows its documentation.
  await page.getByRole('region', { name: 'Lean Proof' }).getByText('llvm_refine').hover()
  await expect(page.getByText('proves a refinement goal', { exact: false })).toBeVisible()
  // Lean completes names.
  await page.keyboard.press('Control+A')
  // Typed as a person does: the editor asks Lean again as the name grows.
  await page.keyboard.type('exact Nat.add_com', { delay: 80 })
  await expect(page.locator('.suggest-widget').getByText('add_comm', { exact: false }).first()).toBeVisible({ timeout: 60_000 })
})

test('proves with bv_decide in the browser runtime', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(650_000)
  await page.goto('./')
  await page.getByLabel('Live').uncheck()
  await page.getByLabel('Proof mode').selectOption('prove')
  const editor = page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor')
  await editor.click()
  await page.keyboard.press('Control+A')
  // insertText: typing would let the editor close brackets itself.
  await page.keyboard.insertText('have _h : ∀ x y : BitVec 8, x * (y + 1) = x * y + x := by bv_decide\nllvm_refine')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  const results = page.getByRole('region', { name: 'Lean Infoview' })
  await expect(results.getByText(/^(Proved|Unresolved)$/)).toBeVisible({ timeout: 310_000 })
  expect(await results.innerText()).toContain('Proved')
  await expect(results.getByText('also trusts Lean\'s compiler', { exact: false })).toBeVisible()
})

// A stand-in for the native Lean helper (scripts/lean-helper.ts): it accepts the page, and its
// language server certifies every file it is given.
async function fakeHelper(page: Page) {
  const opened: string[] = []
  await page.route('http://127.0.0.1:8737/status', (route) => route.fulfill({
    json: { ok: true, uri: 'file:///repo/Rewrite.lean' }, headers: { 'Access-Control-Allow-Origin': '*' },
  }))
  await page.routeWebSocket('ws://127.0.0.1:8737/lsp', (socket) => {
    let text = ''
    const send = (message: object) => socket.send(JSON.stringify({ jsonrpc: '2.0', ...message }))
    socket.onMessage((data) => {
      const { id, method, params } = JSON.parse(String(data))
      if (method === 'initialize') {
        send({ id, result: { capabilities: {} } })
      } else if (method === 'textDocument/didOpen' || method === 'textDocument/didChange') {
        text = params.textDocument.text ?? params.contentChanges[0].text
        opened.push(text)
      } else if (method === 'textDocument/waitForDiagnostics') {
        const line = text.split('\n').findIndex((row) => row.startsWith('#llvm_web_certify'))
        const range = { start: { line, character: 0 }, end: { line, character: 17 } }
        send({ method: 'textDocument/publishDiagnostics', params: {
          uri: params.uri, diagnostics: [{ range, severity: 3, message: 'LLVM_WEB_CERTIFIED', isSilent: true }],
        } })
        send({ id, result: {} })
      } else if (id !== undefined) {
        send({ id, result: null })
      }
    })
  })
  return opened
}

test('checks with the native Lean helper when chosen', async ({ page }) => {
  const opened = await fakeHelper(page)
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await page.getByLabel('Live').uncheck()
  await page.getByLabel('Checker').selectOption('native')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  const results = page.getByRole('region', { name: 'Lean Infoview' })
  await expect(results.getByText('Proved', { exact: true })).toBeVisible()
  await expect(results.getByText('Checked with native Lean.')).toBeVisible()
  expect(opened.at(-1)).toContain('theorem rewrite')
})

test('explains how to start the native Lean helper when it is not running', async ({ page }) => {
  await page.route('http://127.0.0.1:8737/status', (route) => route.abort('connectionrefused'))
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await page.getByLabel('Live').uncheck()
  await page.getByLabel('Checker').selectOption('native')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(page.getByText('npm run lean-helper', { exact: false })).toBeVisible()
})

test('shows why the native Lean helper refuses the page', async ({ page }) => {
  await page.route('http://127.0.0.1:8737/status', (route) => route.fulfill({
    status: 403, headers: { 'Access-Control-Allow-Origin': '*' },
    json: { error: 'The native Lean helper does not accept requests from this page.\nRestart it with: npm run lean-helper -- --origin X' },
  }))
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await page.getByLabel('Live').uncheck()
  await page.getByLabel('Checker').selectOption('native')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(page.getByText('--origin X', { exact: false })).toBeVisible()
})

test('shows loading progress, caches the runtime, and drops the caches of other versions', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(300_000)
  const downloads: string[] = []
  page.context().on('request', (request) => {
    if (/\/lean-wasm\/[0-9a-f]+\//.test(request.url())) downloads.push(request.url())
  })
  await page.goto('./')
  // A cache left by an older build.
  await page.evaluate(async () => (await caches.open('lean-wasm-000000000000000000000000')).put('/old', new Response('old')))
  const bar = page.getByRole('progressbar', { name: 'Loading Lean' })
  await expect(bar).toBeVisible()
  await expect(bar).toHaveAttribute('aria-valuenow', /\d+/, { timeout: 120_000 })
  await expect(bar).toBeHidden({ timeout: 120_000 })
  expect(downloads.some((url) => url.endsWith('/lean.wasm'))).toBe(true)
  // Copies are written once Lean is ready.
  const version = (await (await page.request.get('lean-wasm/manifest.json')).json()).version as string
  await expect.poll(() => page.evaluate(() => caches.keys())).toEqual([`lean-wasm-${version}`])
  const packs = (await (await page.request.get('lean-wasm/manifest.json')).json()).packs.length as number
  await expect.poll(() => page.evaluate(async (name) => (await (await caches.open(name)).keys()).length,
    `lean-wasm-${version}`), { timeout: 120_000 }).toBe(packs + 2)

  downloads.length = 0
  await page.reload()
  await expect(bar).toBeHidden({ timeout: 120_000 })
  expect(downloads).toEqual([])
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(page.getByRole('region', { name: 'Lean Infoview' }).getByText('Proved', { exact: true })).toBeVisible({ timeout: 120_000 })
})

test('shares the IR, mode and proof in a link that opens them again', async ({ page, context }) => {
  // Sharing needs no Lean; keep the page from downloading it.
  await context.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await page.getByLabel('Live').uncheck()
  await page.getByLabel('Example').selectOption('addNsw')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor').click()
  await page.keyboard.press('Control+A')
  await page.keyboard.insertText('llvm_refine\nsimp_all -- shared')
  await page.getByRole('button', { name: 'Share' }).click()
  await expect(page.getByRole('button', { name: /^Link (copied|in the address bar)$/ })).toBeVisible()
  const link = page.url()
  expect(link).toMatch(/#1[A-Za-z0-9_-]+$/)

  const opened = await context.newPage()
  await opened.goto(link)
  await expect(opened.getByLabel('Proof mode')).toHaveValue('prove')
  await expect(opened.getByRole('region', { name: 'LLVM IR' }).locator('.view-lines')).toContainText('nsw')
  await expect(opened.getByRole('region', { name: 'Lean Proof' }).locator('.view-lines')).toContainText('shared')
  // A link pasted into an open tab opens too.
  await page.getByLabel('Example').selectOption('addZero')
  await page.goto('./')
  await page.goto(link)
  await expect(page.getByRole('region', { name: 'LLVM IR' }).locator('.view-lines')).toContainText('nsw')
})

test('links to the repository', async ({ page }) => {
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await expect(page.getByRole('link', { name: 'Lean Nano LLVM on GitHub' }))
    .toHaveAttribute('href', 'https://github.com/xuhongxu96/lean-nano-llvm')
})

test('replaces Lean\'s Unicode abbreviations as they are typed', async ({ page }) => {
  await page.addInitScript(() => localStorage.setItem('live', 'off'))
  await page.goto('./')
  const proof = page.getByRole('region', { name: 'Lean Proof' })
  await proof.locator('.view-lines').click()
  await page.keyboard.press('Control+A')
  // The abbreviation is underlined while it is typed; the character after it finishes it.
  await page.keyboard.type('\\to', { delay: 30 })
  await expect(proof.locator('.abbreviation')).toHaveText('\\to')
  await page.keyboard.type(' x', { delay: 30 })
  await expect(proof.locator('.view-lines')).toHaveText('→ x')
  // `\<>` puts the cursor between the brackets.
  await page.keyboard.type(' \\<>a', { delay: 30 })
  await expect(proof.locator('.view-lines')).toHaveText('→ x ⟨a⟩')
  // The IR editors are not Lean: nothing is replaced there.
  await page.getByRole('region', { name: 'LLVM IR' }).first().locator('.view-lines').click()
  await page.keyboard.press('Control+A')
  await page.keyboard.type('\\to x', { delay: 30 })
  await expect(page.getByRole('region', { name: 'LLVM IR' }).first().locator('.view-lines')).toHaveText('\\to x')
})
