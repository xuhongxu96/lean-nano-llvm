import { expect, test, type Page } from '@playwright/test'

/** Open one of the examples (the repository's tests) by its name. */
async function openExample(page: Page, name: string) {
  await page.getByRole('button', { name: 'Examples' }).click()
  const examples = page.getByRole('dialog', { name: 'Examples' })
  await examples.getByLabel('Search examples').fill(name)
  await examples.getByRole('button', { name }).first().click()
  await expect(examples).toBeHidden()
}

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

test('lists the examples by test file, with names, and jumps to a file', async ({ page }) => {
  await page.goto('./')
  // The theorem's bar is there before Lean states the theorem, so the proof does not move later.
  await expect(page.getByRole('region', { name: 'Lean Proof', exact: true }).locator('.statement')).toBeVisible()
  await page.getByRole('button', { name: 'Examples' }).click()
  const examples = page.getByRole('dialog', { name: 'Examples' })
  const contents = examples.getByRole('navigation', { name: 'Test files' })
  await expect(contents.getByRole('button').first()).toHaveAttribute('aria-current', 'true')
  await contents.getByRole('button', { name: /^Tactic\/Symexec\s*\d/ }).click()
  await expect(contents.locator('[aria-current]')).toHaveText(/^Tactic\/Symexec\s*\d/)
  await expect(examples.getByRole('heading', { name: 'Tactic/Symexec', exact: true })).toBeInViewport()
  // Every test has a name; none is listed by its line.
  await expect(examples.getByRole('button', { name: 'source_unreachable' })).toBeVisible()
  await expect(examples.locator('.example-title').filter({ hasText: /^line \d+$/ })).toHaveCount(0)
  // Pointing at an example shows its two sides and its proof.
  await examples.getByRole('button', { name: 'source_unreachable' }).hover()
  const tip = examples.getByRole('tooltip')
  await expect(tip).toContainText('source_unreachable')
  await expect(tip.locator('figure').filter({ hasText: 'Source' })).toContainText('unreachable')
  await expect(tip.locator('figure').filter({ hasText: 'Target' })).toContainText('def tgt')
  await expect(tip.locator('figure').filter({ hasText: 'Proof' })).toContainText('llvm_theorem')
  await examples.getByLabel('Search examples').hover()
  await expect(tip).toBeHidden()
})

test('puts the infoview below the proof or beside it, and remembers which', async ({ page }) => {
  await page.goto('./')
  const top = async (name: string) => (await page.getByRole('region', { name, exact: true }).boundingBox())!.y
  const left = async (name: string) => (await page.getByRole('region', { name, exact: true }).boundingBox())!.x
  expect(await top('Lean Infoview')).toBeGreaterThan(await top('Lean Proof'))
  await page.getByRole('button', { name: 'Infoview beside' }).click()
  await expect.poll(async () => await top('Lean Infoview') === await top('Lean Proof')).toBe(true)
  expect(await left('Lean Infoview')).toBeGreaterThan(await left('Lean Proof'))
  await page.reload()
  await expect(page.getByRole('button', { name: 'Infoview below' })).toBeVisible()
  expect(await top('Lean Infoview')).toBe(await top('Lean Proof'))
  await page.getByRole('button', { name: 'Infoview below' }).click()
  await expect.poll(async () => await top('Lean Infoview') > await top('Lean Proof')).toBe(true)
})

test('cancels a waiting worker and recovers on a later run', async ({ page }) => {
  await page.route('**/lean-wasm/manifest.json', () => {})
  await page.goto('./')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await page.getByRole('button', { name: 'Cancel' }).click()
  await expect(page.getByText('Check cancelled.')).toBeVisible()
  // A live check was due for the same inputs: it must not start the cancelled check again.
  await page.waitForTimeout(600)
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
  await openExample(page, 'disprove_add_intro_nsw_i32')
  await expect(results.getByText('Out of date', { exact: true })).toBeVisible()
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(terminal).toBeVisible({ timeout: 310_000 })
  expect(await terminal.innerText(), await results.innerText()).toBe('Disproved')
  // The counterexample Lean found, as a card: `%x` is the largest i32, so adding 1 overflows.
  await expect(results.getByLabel('Counterexample')).toHaveText(/%x\s*=\s*2147483647#32/)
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
  await page.keyboard.press('Control+End')
  await page.keyboard.press('Home')
  await expect(infoview.getByText('⊢', { exact: false }).first()).toBeVisible()
  await page.keyboard.press('End')
  await expect(infoview.getByText('No goals', { exact: true })).toBeVisible()
  // A failing step: its error is shown in the editor and in the infoview. `llvm_refine` has
  // closed the goal, so Lean reports that before it looks up `foo`.
  await page.keyboard.type('\nexact foo')
  await expect(infoview.getByText('No goals to be solved', { exact: false }).first()).toBeVisible({ timeout: 310_000 })
  await expect(results.getByText('Unresolved', { exact: true })).toBeVisible()
  await expect(page.locator('.squiggly-error')).toHaveCount(1)
  // Widgets that Lean sends load: they are modules that import the infoview's React.
  await expect(infoview.getByText('Failed to resolve module', { exact: false })).toHaveCount(0)
  // Hovering a tactic shows its documentation.
  await page.getByRole('region', { name: 'Lean Proof' }).getByText('llvm_refine').hover()
  await expect(page.getByText('proves a refinement goal', { exact: false })).toBeVisible()
  // Lean completes names.
  await page.keyboard.press('Control+A')
  // Typed as a person does: the editor asks Lean again as the name grows.
  await page.keyboard.type('example := Nat.add_com', { delay: 80 })
  await expect(page.locator('.suggest-widget').getByText('add_comm', { exact: false }).first()).toBeVisible({ timeout: 60_000 })
})

test('shows the programs in the goal in LLVM syntax, or as terms when switched off', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(650_000)
  await page.goto('./')
  await page.getByLabel('Proof mode').selectOption('prove')
  const results = page.getByRole('region', { name: 'Lean Infoview' })
  const proved = results.locator('.verdict').getByText('Proved')
  await expect(proved).toBeVisible({ timeout: 310_000 })
  const infoview = page.frameLocator('iframe.infoview').locator('body')
  // The goal before `llvm_refine`.
  const goal = async () => {
    await page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor').click()
    await page.keyboard.press('Control+End')
    await page.keyboard.press('Home')
  }
  const syntax = infoview.getByText('[llvm-definition|', { exact: false })
  const terms = infoview.getByText('AST.Instruction.intBinaryOp', { exact: false })
  await goal()
  await expect(syntax.first()).toBeVisible()
  await expect(terms).toHaveCount(0)
  // Switching restarts Lean, which then checks the file again.
  await results.getByLabel('LLVM syntax').uncheck()
  await expect(proved).toBeVisible({ timeout: 310_000 })
  await goal()
  await expect(terms.first()).toBeVisible({ timeout: 60_000 })
  await expect(syntax).toHaveCount(0)
  // The choice is kept, and can be taken back.
  await page.reload()
  await expect(results.getByLabel('LLVM syntax')).not.toBeChecked()
  await results.getByLabel('LLVM syntax').check()
  await page.getByLabel('Proof mode').selectOption('prove')
  await expect(proved).toBeVisible({ timeout: 310_000 })
  await goal()
  await expect(syntax.first()).toBeVisible({ timeout: 60_000 })
})

test('states the theorem when the mode is chosen after Lean has loaded', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(400_000)
  await page.goto('./')
  // The page loads Lean before a mode is chosen. Lean then has the file before the check asks.
  await expect(page.getByRole('progressbar', { name: 'Loading Lean' })).toBeHidden({ timeout: 300_000 })
  await page.waitForTimeout(3000)
  await page.getByLabel('Proof mode').selectOption('prove')
  await expect(page.getByRole('region', { name: 'Lean Infoview' }).locator('.verdict').getByText('Proved')).toBeVisible({ timeout: 60_000 })
  await expect(page.getByRole('region', { name: 'Lean Proof', exact: true }).locator('.statement')).toHaveText('theorem @src ⊒ @tgt')
})

test('restarts Lean from the infoview and checks again, as often as asked', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(400_000)
  await page.goto('./')
  await page.getByLabel('Proof mode').selectOption('prove')
  const proved = page.getByRole('region', { name: 'Lean Infoview' }).locator('.verdict').getByText('Proved')
  await expect(proved).toBeVisible({ timeout: 300_000 })
  const infoview = page.frameLocator('iframe.infoview')
  // Twice: after the first restart the infoview must show the file again, with its button.
  for (let time = 0; time < 2; time++) {
    await infoview.getByRole('button', { name: 'Restart File' }).click()
    await expect(proved).toBeHidden()
    await expect(proved).toBeVisible({ timeout: 120_000 })
    await expect(infoview.getByText('Lean is not running.')).toBeHidden()
  }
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
  await page.keyboard.press('Delete')
  // insertText: typing would let the editor close brackets itself. No line is indented:
  // browsers differ in whether the editor indents inserted lines itself.
  await page.keyboard.insertText('theorem lemma1 (x y : BitVec 8) : x * (y + 1) = x * y + x := by bv_decide')
  // Firefox doubles the first line of an insertText of two lines.
  await page.keyboard.press('Enter')
  await page.keyboard.insertText('llvm_theorem := by have _h := lemma1; llvm_refine')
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
          uri: params.uri, diagnostics: [{ range, severity: 3, message: 'LLVM_WEB_CERTIFIED {"pre":true}', isSilent: true }],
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
  expect(opened.at(-1)).toContain('llvm_theorem := by')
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
  test.setTimeout(600_000)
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
  // Loading takes about 20 seconds. On CI's machine it once stood still for two minutes while the
  // library was unpacked, so wait long, and say what the page was loading if that is not enough.
  await expect(bar).toBeHidden({ timeout: 300_000 }).catch(async (error: unknown) => {
    throw new Error(`Lean did not finish loading: ${await page.getByRole('region', { name: 'Lean Infoview' }).getByRole('status').innerText()}`, { cause: error })
  })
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
  await openExample(page, 'disprove_add_intro_nsw_i32')
  await page.getByLabel('Proof mode').selectOption('prove')
  await page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor').click()
  await page.keyboard.press('Control+A')
  await page.keyboard.press('Delete')
  await page.keyboard.insertText('llvm_theorem := by llvm_refine -- shared')
  await page.getByRole('button', { name: 'Share' }).click()
  await expect(page.getByRole('button', { name: /^Link (copied|in the address bar)$/ })).toBeVisible()
  const link = page.url()
  expect(link).toMatch(/#2[A-Za-z0-9_-]+$/)

  const opened = await context.newPage()
  await opened.goto(link)
  await expect(opened.getByLabel('Proof mode')).toHaveValue('prove')
  await expect(opened.getByRole('region', { name: 'LLVM IR' }).locator('.view-lines')).toContainText('nsw')
  await expect(opened.getByRole('region', { name: 'Lean Proof' }).locator('.view-lines')).toContainText('shared')
  // A link pasted into an open tab opens too.
  await openExample(page, 'sext_trunc_nsw_cancel')
  await page.goto('./')
  await page.goto(link)
  await expect(page.getByRole('region', { name: 'LLVM IR' }).locator('.view-lines')).toContainText('nsw')

  await openExample(page, 'sext_trunc_nsw_cancel')
  // Definitions are shared too, with a proof that has a lemma.
  await page.getByLabel('Input').selectOption('definitions')
  const definitions = page.getByRole('region', { name: 'Definitions' }).locator('.view-lines')
  await expect(definitions).toContainText('def src : AST.Definition := [llvm-definition|')
  await page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor').click()
  await page.keyboard.press('Control+Home')
  await page.keyboard.insertText('theorem two : 1 + 1 = 2 := rfl')
  await page.keyboard.press('Enter')
  await page.getByRole('button', { name: 'Share' }).click()
  await expect(page.getByRole('button', { name: /^Link (copied|in the address bar)$/ })).toBeVisible()
  const second = await context.newPage()
  await second.goto(page.url())
  await expect(second.getByLabel('Input')).toHaveValue('definitions')
  await expect(second.getByRole('region', { name: 'Definitions' }).locator('.view-lines')).toContainText('def tgt : AST.Definition')
  await expect(second.getByRole('region', { name: 'Lean Proof' }).locator('.view-lines')).toContainText('theorem two : 1 + 1 = 2 := rfl')
})

test('links to the repository', async ({ page }) => {
  await page.route('**/lean-wasm/manifest.json', (route) => route.fulfill({ status: 404 }))
  await page.goto('./')
  await expect(page.getByRole('link', { name: 'Lean Nano LLVM on GitHub' }))
    .toHaveAttribute('href', 'https://github.com/arco-compilers/lean-nano-llvm')
})

test('replaces Lean\'s Unicode abbreviations as they are typed', async ({ page }) => {
  await page.addInitScript(() => localStorage.setItem('live', 'off'))
  await page.goto('./')
  await openExample(page, 'sext_trunc_nsw_cancel')
  const proof = page.getByRole('region', { name: 'Lean Proof' })
  await proof.getByText('llvm_refine').click()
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

test('proves a rewrite for every bit width, from definitions with a precondition', async ({ page }) => {
  test.skip(!process.env.LEAN_WASM_E2E, 'Set LEAN_WASM_E2E=1 after building the browser runtime.')
  test.setTimeout(650_000)
  await page.addInitScript(() => localStorage.setItem('live', 'off'))
  await page.goto('./')
  await openExample(page, 'sext_trunc_nsw_cancel')
  // The definitions start as what the IR states.
  await page.getByLabel('Input').selectOption('definitions')
  const definitions = page.getByRole('region', { name: 'Definitions' })
  await expect(definitions.locator('.view-lines')).toContainText('define i32 @f(i32 %x) {')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  const results = page.getByRole('region', { name: 'Lean Infoview' })
  await expect(results.getByText('Proved', { exact: true })).toBeVisible({ timeout: 310_000 })
  const statement = page.getByRole('region', { name: 'Lean Proof' }).locator('.statement')
  await expect(statement).toHaveText('theorem src ⊒ tgt')

  // Any width: `i$(w)`, with what the rewrite assumes in `pre`.
  await definitions.locator('.monaco-editor').click()
  await page.keyboard.press('Control+A')
  await page.keyboard.press('Delete')
  const lines = [
    'open scoped LeanNanoLlvm.AST.Syntax in def src (w : Nat) : AST.Definition := [llvm-definition| define i$(w) @f(i$(w) %x) { entry: %r = add i$(w) %x, 0 ret i$(w) %r } ]',
    'open scoped LeanNanoLlvm.AST.Syntax in def tgt (w : Nat) : AST.Definition := [llvm-definition| define i$(w) @f(i$(w) %x) { entry: ret i$(w) %x } ]',
    'def pre (w : Nat) : Prop := 8 ≤ w',
  ]
  for (const line of lines) {
    await page.keyboard.insertText(line)
    await page.keyboard.press('Enter')
  }
  await expect(results.getByText('Out of date', { exact: true })).toBeVisible()
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(results.getByText('Proved', { exact: true })).toBeVisible({ timeout: 310_000 })
  await expect(statement).toHaveText('theorem ∀ (w : Nat), 8 ≤ w → src w ⊒ tgt w')
  // The infoview follows the cursor in the definitions, and Lean's hovers work there.
  await definitions.getByText('Prop').click()
  const infoview = page.frameLocator('iframe.infoview').locator('body')
  await expect(infoview.getByText(/Rewrite\.lean:\d+:\d+/).first()).toBeVisible()
  // The hover of `pre`, asked for at the cursor (the line is one piece of text to point at).
  await page.keyboard.press('Home')
  for (let i = 0; i < 5; i++) await page.keyboard.press('ArrowRight')
  await page.keyboard.press('Control+K')
  await page.keyboard.press('Control+I')
  await expect(page.locator('.monaco-hover').getByText('Prop', { exact: false }).first()).toBeVisible()

  // Go to definition: from `tgt` in the proof to its definition, in the other editor.
  const proofEditor = page.getByRole('region', { name: 'Lean Proof' }).locator('.monaco-editor')
  await proofEditor.click()
  await page.keyboard.press('Control+End')
  await page.keyboard.press('Enter')
  await page.keyboard.insertText('#check tgt')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(results.getByText('Proved', { exact: true })).toBeVisible({ timeout: 310_000 })
  await proofEditor.click()
  await page.keyboard.press('Control+End')
  await page.keyboard.press('F12')
  await expect(definitions.locator('.monaco-editor.focused')).toBeVisible()

  // A precondition nothing satisfies is said.
  await definitions.getByText('8 ≤ w').click()
  await page.keyboard.press('End')
  await page.keyboard.insertText(' ∧ w < 3')
  await page.getByRole('button', { name: 'Run', exact: true }).click()
  await expect(results.getByText('found no values of the parameters', { exact: false })).toBeVisible({ timeout: 310_000 })
})
