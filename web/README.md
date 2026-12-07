# Lean Nano LLVM playground

A web page that checks LLVM rewrites with Lean.
By default, everything runs in your browser.
No code is sent to a server.
For big proofs, you can also check with native Lean on your own computer.

## Using the playground

The playground works like Alive2:
one module holds both the original function and the rewritten one.

1. Paste the module in the **LLVM IR** pane.
   Name the original function `@src` and the rewritten one `@tgt`.
2. Choose a mode:
   - **Prove**: show that the target refines the source.
   - **Disprove**: find an input where the target is wrong.
3. Select **Run**, or just wait: Lean checks a moment after each edit.

For example, this rewrite removes an `add` of zero.
**Prove** succeeds:

```llvm
define i32 @src(i32 %x) {
  %r = add i32 %x, 0
  ret i32 %r
}

define i32 @tgt(i32 %x) {
  ret i32 %x
}
```

**Examples** opens the repository's own tests, about 400 of them.
Search by name, by instruction, or by `prove`, `disprove` or `definitions`.
The list on the left has the test files. Select one to jump to its examples.
Point at an example to preview it: its source, its target and its proof.
Lean certifies every one of them in the page.

### Choosing functions

Lean finds the functions in the module.
The **Source** and **Target** menus above the IR choose the two to compare.
By default, they are the first functions whose names start with `src` and `tgt`,
so `@src1` and `@tgt1` work too.
Pick other functions in the menus to compare those instead.

The two functions must have the same signature.
Everything else in the module is shared:
the data layout, other functions, declarations, and globals.

### Rewrites for every bit width

The **LLVM IR** pane compares two fixed functions.
To prove a rewrite for every width, switch the pane's title menu to **Definitions**.
There you write Lean definitions with the project's embedded LLVM syntax:

```lean
open scoped LeanNanoLlvm.AST.Syntax in
def src (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    %r = add i$(w) %x, 0
    ret i$(w) %r
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def tgt (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    ret i$(w) %x
  }
]

def pre (w : Nat) : Prop := 8 ≤ w
```

The page reads four names:

| Name | Needed | Meaning |
|---|---|---|
| `src` | yes | The original function. |
| `tgt` | yes | The rewritten function. |
| `pre` | no | What the rewrite assumes about the parameters. |
| `env` | no | A `RefinementEnv`: the rest of the module, such as globals and declarations. |

Rules:

- All four take the same parameters. Each parameter becomes a "for all" in the theorem.
- A parameter can have any type, but it cannot be a proof. Put assumptions in `pre`.
- You can add helper definitions before them.

For the example above, the theorem is `∀ (w : Nat), 8 ≤ w → src w ⊒ tgt w`.

The first time you switch, the page writes definitions that say what your IR says.
Each pane keeps its own text when you switch back.

If the page finds no parameter values that satisfy `pre`, it says so under the verdict.
A precondition that never holds makes the theorem say nothing.

### Editing the proof

You never write the theorem. The page states it, and shows it above the proof.
The **Lean Proof** pane is a Lean file of your own. It starts as:

```lean
llvm_theorem := by
  llvm_refine
```

- `llvm_theorem := …` proves the page's theorem. The proof can be a tactic script (`by …`) or a term.
- In a proof for every width, the parameters are in scope, and `h` is the precondition.
- Write lemmas and definitions above it, and use them in the proof:

```lean
theorem or_eq (a b : BitVec 8) : a ||| b = a + b - (a &&& b) := by
  bv_decide

llvm_theorem := by
  have h := or_eq
  llvm_refine
```

The page certifies the proof when:

1. Lean reports no errors.
2. The theorem that was proved is exactly the one the page stated.
3. The proof uses no `sorry` and no axioms of your own.

Edit the proof when the default tactic leaves goals unsolved, or cannot find a counterexample.

Some memory counterexamples need an explicit witness.
Give the arguments yourself, and the module that defines any globals they point to.
This call passes four `i4` zeros and a pointer 8 bytes into the global `@w`:

```lean
llvm_disprove [.bv 4 (.value 0#4), .bv 4 (.value 0#4), .bv 4 (.value 0#4),
  ll_global_ptr% "@w = global [16 x i8] zeroinitializer" "w" 8, .bv 4 (.value 0#4)]
  (module := ll_mod% "@w = global [16 x i8] zeroinitializer")
```

See [DisproveMemory.lean](../Tests/alive2_issues/DisproveMemory.lean) for complete examples.

When Lean disproves a rewrite, the page shows the **Counterexample**: the arguments it found.

**Download .lean** saves the whole checked file.

### Sharing

**Share** makes a link to the IR or the definitions, the mode, the chosen functions, and your proof.
It copies the link and shows it in the address bar.
Opening the link fills in all of them again.

For example, the link of the rewrite above ends in only `#2E6eB-lfo`.

How the links stay short:

1. The page learns from a corpus of typical inputs first: Alive2's tests and this project's proofs.
2. For each bit of the link's text, it guesses how likely a 1 is, from the text before it.
3. An arithmetic coder writes down the bits.
   A well-guessed bit costs much less than one bit.

On Alive2's tests, the median link has about 40 characters.
DEFLATE alone needs 218.

The code is in `web/src/share/`.
The corpus is part of the link format: changing it would break the links people already shared.
So `npm test` checks that fixed codes still decode.
To improve the links, add a new link version with a new corpus, and keep the old one.
The page was not released with version 1, so only version 2 links open.
`web/scripts/build-share-corpus.py` writes a corpus.

### Working on a proof

The proof pane works like Lean in VS Code.
The page talks to Lean's own language server, the one editors use.

- **Live checks.** Lean checks again a moment after you stop typing.
  Turn this off with the **Live** box, then use **Run**.
  Lean reuses the unchanged start of the last check, so small edits are quick.
  A new edit stops the check of the older text.
- **Errors in place.** Lean's errors and warnings are underlined in the script.
- **Infoview.** The **Lean Infoview** pane is the infoview of VS Code.
  - It shows the goals at the cursor.
    Put the cursor before a tactic to see the goals it starts with, and after it to see what it leaves.
    "No goals" means the proof is done there.
  - It shows Lean's messages: the ones at the cursor, and all of them under **All Messages**.
  - Point at a part of a goal to see its type and documentation. Click to keep that open.
  - Click a suggestion, such as the one of `simp?`, to put it into the script.
  - **Restart File** starts Lean again and checks the file again, as **Run** does.
- **LLVM syntax.** The switch in the infoview's header chooses how Lean shows the programs in a goal.
  - On: in LLVM syntax, such as `[llvm-definition| define i32 @f(i32 %x) { … }]`. This is the default.
  - Off: as the Lean terms they are, such as `AST.Instruction.intBinaryOp …`.
  The page remembers your choice.
- **Layout.** The small button left of **Restore default** moves the infoview beside the proof, as a third column.
  Select it again to move the infoview back below. The page remembers your choice.
- **Hover.** Hover over a tactic or a name in the script to see its type and documentation.
- **Completion.** Lean completes names as you type. For example, type `exact Nat.add_` .
- **Quick fixes.** A light bulb offers Lean's code actions, such as "Try this".
- **Colors.** Lean colors the names in the script by what they are.
- **Go to definition.** Press F12, Ctrl+click, or right-click and choose **Go to Definition**,
  on a name the file defines, such as a lemma or `src`.
  It also jumps between the two panes. The library's own sources are not in the page.
- **Editor commands.** The editors have Monaco's own menu and keys, as in VS Code.
  For example: right-click for the menu, F1 for all commands, Ctrl+F to find,
  and Ctrl+Left (Option+Left on a Mac) to move by a word.
- **Unicode.** Type an abbreviation as in VS Code. For example, `\to` gives `→`, and `\<>` gives `⟨⟩`.

The label beside the infoview's title is the page's verdict: **Proved**, **Disproved**, or **Unresolved**.
It says **Out of date** after you edit, until Lean has checked again.

The editors show the line numbers of the checked file, so they match the infoview.
The file starts with the imports, so the first line is not line 1.
**Download .lean** gives you that file.

All of this works with **Browser Lean** and with **Native Lean**.
In the browser, Lean cannot jump to the definition of a name: the page has no Lean source files.

### Using `bv_decide`

`bv_decide` proves `BitVec` facts with a SAT solver.
It works in the browser, too: the page has the solver CaDiCaL built in.
For example:

```lean
have h : ∀ x y : BitVec 8, x * (y + 1) = x * y + x := by bv_decide
llvm_refine
```

A `bv_decide` proof trusts more than other proofs.
Lean runs compiled code to check the solver's answer (the axiom `Lean.ofReduceBool`).
So the proof trusts Lean's compiler, not only Lean's kernel.
The page still says **Proved**, with a note that the proof trusts the compiler.
The same holds for `native_decide`.

### Checking with native Lean

Some proofs need more stack or memory than a browser gives Lean (see [Limits](#limits)).
For those, use native Lean through a small local helper.
The helper starts `lake serve`, the server VS Code starts, and connects the page to it.
So you get the same features as in the browser, and Lean runs faster.

Why not `lake serve` alone?
It talks through its standard input and output, and a web page can only open network connections.
The helper is that connection (a WebSocket). It also checks which pages may use it.

1. Get the repository.
   Install [elan](https://github.com/leanprover/elan) and Node.js 24 or newer.
2. Start the helper from `web/`:

   ```sh
   npm ci                # once
   npm run lean-helper
   ```

   It builds the Lean modules the proofs use, then prints:

   ```
   Native Lean helper listening on http://127.0.0.1:8737
   ```

3. In the page, set **Checker** to **Native Lean**.
4. Select **Run**. The result says "Checked with native Lean."

How the helper finds Lean:

- It runs `lake` in the repository root, like the repository's own build.
- elan reads `lean-toolchain`, so the helper uses the same Lean version as the page.
- Lake sets up the page's file as a file of this project, so `import LeanNanoLlvm…` works.
- Set `LAKE=/path/to/lake`, or pass `--lake /path/to/lake`, to use another `lake`.

Safety:

- A Lean file can run any code, for example with `#eval`.
  So the helper is as safe as running a downloaded `.lean` file yourself.
- It listens on `127.0.0.1` only.
- It answers only pages served from `localhost`.
  To use it from a hosted playground, allow that site:

  ```sh
  npm run lean-helper -- --origin https://your.site.example
  ```

  Without this, the helper answers `403 Forbidden`, and the page shows the command to run.
  For the playground on GitHub Pages:

  ```sh
  npm run lean-helper -- --origin https://xuhongxu.com
  ```

Other options:

- `--port 9000` listens on another port.
  Then open the page with `?helper=http://127.0.0.1:9000`.

## Running it locally

You need Node.js 24 or newer and Docker.
Run these from the repository root:

```sh
npm --prefix web ci             # install the page's dependencies
web/scripts/build-wasm.sh       # build Lean for the browser (slow the first time)
npm --prefix web run dev        # start the page at the printed address
```

### What the build does

`build-wasm.sh` runs in a Linux container. Step by step:

1. Read the Lean version from `lean-toolchain`, for example `v4.28.0`.
2. Download that release's source from `leanprover/lean4`.
3. Patch the source for the browser (`prepare-upstream.py`).
4. Build Lean with Emscripten 4.0.22.
5. Recompile Lean's runtime and libraries as plain WASM objects (`compile-runtime.py`).
6. Link them with the Lean server in `web/host/` and the SAT solver CaDiCaL (`build-server.sh`).
   The build downloads the CaDiCaL version that this Lean release uses.
7. Build this project's Lean code as 32-bit files the browser can import.
8. Pack everything into `web/public/lean-wasm/` (`pack-wasm.py`).

The first build compiles Lean from source, so it takes a long time.
Later builds reuse that work.
The build prints each step with the time since it started.

Rebuild whenever you change the project's Lean code.

### Fast rebuilds

Each step skips work that is already done:

- **Step 4** runs only when the Lean version, Emscripten, or the scripts that patch and configure Lean change.
- **Step 5** compiles only the objects whose source, headers, or compile command changed.
- **Step 6** links again only when something it links changed.
- **Step 7** keeps its Lake build in the build directory, so Lake rebuilds only what changed.
- **Step 8** compresses the packs in parallel.
  It also deletes older builds from `web/public/lean-wasm/`: only the current one is served.

So with nothing changed, a build takes about 10 seconds.
A change to the project's Lean code takes about 20 seconds plus the time Lean needs.
(Before, every build took about 9 minutes on a 112-core machine.)

The build is reproducible: the same inputs give the same files, and so the same folder name.
For example, CaDiCaL is compiled without the build time it would otherwise embed.

### Builds in CI

`.github/workflows/web.yml` runs these jobs:

1. **native**: the native tests, beside the browser build.
2. **wasm**: the browser build. It passes the build on to the next jobs as an artifact.
3. **page**: the page's tests with real Lean. Two jobs side by side: Chromium and Firefox.
4. **cases**: the examples, checked in Chromium. Four jobs side by side, each with a quarter of them.
   The **page** and **cases** jobs run in Playwright's container image, `mcr.microsoft.com/playwright`.
   It has the browsers and their system libraries, so the jobs install neither.
   The image's version is the one of `@playwright/test` in `package-lock.json`.
5. **deploy**: the Lean build and Pages, after all of these pass, on `main` only.

Each browser job runs on a machine of its own.
Two browsers that load Lean on one machine make each other slow.

The jobs cache:

- the builder image, by its Dockerfile (`build-wasm.sh --image` names it);
- Lean's WASM toolchain and runtime, by the Lean version and the build scripts;
- this project's 32-bit build, by its Lean code.

The steps that the browser jobs share are in `.github/actions/browser-tests/action.yml`.

A checkout gives every file a new time.
So the build compares the repository's files by content, never by time.

### Build options

- Pass an absolute directory as the first argument to choose the build directory.
  The default is `web/.wasm-build`.
- Set `NANO_WASM_JOBS` to limit parallel jobs.
- Set `NANO_EMSDK_VERSION` to use another Emscripten version.

For example:

```sh
NANO_WASM_JOBS=16 web/scripts/build-wasm.sh /tmp/lean-wasm-build
```

### Upgrading Lean

1. Update `lean-toolchain`.
2. Run the native tests.
3. Rebuild the WASM assets.
4. Run the browser tests.

## How it works

Lean needs threads, and browser threads need *cross-origin isolation*.
The Vite dev and preview servers send the required headers.

When the page opens:

1. A Web Worker starts the Lean runtime (about 25 MB compressed).
2. Meanwhile, helper workers download Lean's library (about 540 MB compressed).
   They unpack it straight into Lean's memory.
   A bar along the bottom of the toolbar shows how far this is.
3. Lean imports the library once.
   This takes about a second.
4. The page saves the downloaded files in the browser's cache.
   Later visits load them from there, without downloading.
5. In the background, Lean proves the default example once.
   This creates helper lemmas that every later proof reuses.

How the cache stays up to date:

- Each build goes in its own folder, named by a hash of its files.
  So a changed file always has a new address.
- On every visit, the page asks the server for `lean-wasm/manifest.json`.
  The manifest names the current build's folder.
- When the folder is new, the page downloads that build and deletes the old one from the cache.

The worker keeps Lean running for the whole visit.
Each **Run** reuses the imported library, so a check takes about a second.

The page and Lean talk in the Language Server Protocol, as an editor and Lean do:

- `src/lsp/client.ts` is the editor's side. It opens the proof file, sends each edit, and reads Lean's messages.
- `src/lsp/connection.ts` reaches a server: the worker in this page, or the native helper.
- `src/editor.tsx` asks the server for hovers, completions, quick fixes and colors.
- `src/infoview/` shows Lean's infoview (the package `@leanprover/infoview`) in a frame.

The server code for the browser lives in `web/host/`:

- `LeanWebServer.lean` runs Lean's file worker, the program that serves one open file.
  Natively, Lean's watchdog starts it as a process and talks to it through pipes.
  A browser has neither, so this file gives the worker the page's messages instead,
  and `connection.ts` does the little the watchdog does.
- `web-host.c` queues the page's messages for Lean.
  A browser cannot start programs, so it also runs CaDiCaL for `bv_decide` inside Lean.
- `cadical-entry.cpp` makes CaDiCaL callable from `web-host.c`.

The page writes your script straight into the theorem's proof.
So Lean's positions in the file are positions in your script.
At the end of the file, `#llvm_web_certify` checks that nothing comes between the proof and itself.
This way, a script cannot end the proof early and add commands of its own.

### Limits

Browsers give Lean much less stack space than native Lean has.
For example, Chrome gives each thread about 1 MB; native Lean uses 8 MB.

Most proofs fit.
A proof that recurses very deeply runs out. The page then does this by itself:

1. Lean crashes with "Maximum call stack size exceeded".
2. The page starts a fresh Lean with a **deeper stack**. This takes a few seconds.
3. The page checks the proof again.

With the deeper stack, Lean continues deep recursion on other threads.
Each thread has a stack of its own, so the recursion can go much deeper.
Proofs take about one and a half times as long this way.
So the page uses it only after an overflow, and then keeps it until you reload the page.

For example, `pr_230796` in `Tests/Alive2/PrArithmetic.lean` needs the deeper stack in Chrome.
It takes about 15 seconds the first time, and about 8 seconds after that.

A proof can still run out, even with the deeper stack.
The page then says "Lean crashed: … Maximum call stack size exceeded".
When that happens, try one of these:

- **Use Firefox.** It gives each thread about twice as much stack as Chrome.
- **Check with native Lean.** See [Checking with native Lean](#checking-with-native-lean).
- **Check the file yourself.** Select **Download .lean**, then run `lake env lean Rewrite.lean`.

Memory is the other limit: a page's Lean can use 4 GB.
The loaded library takes about 2.3 GB of that, and a check uses the rest.
A very large proof can run out; Lean then stops, and the next check starts a fresh one.

Browser Lean also has at most 4 GB of memory.
Native Lean has no such limit.

A live check cannot be stopped halfway.
Edits made during a check are checked when it ends.
**Cancel** stops a long check, but the next one then starts a fresh Lean.

`llvm_refine` already tries its closers in an order that saves stack.
On a goal with an `if`, it splits first.
A failing `grind` on an unsplit goal needs the most stack, so it comes later.

### Browser support

The page needs a recent browser:
Chrome 112, Firefox 121, or Safari 18.2, or newer.
These support WebAssembly tail calls, which Lean's build uses to save stack space.

## Tests

From the repository root:

```sh
lake build +LeanNanoLlvm.Refinement.WebSyntax   # build the Lean side
npm --prefix web test                     # run Lean natively on generated files
npm --prefix web run build                # build the page
```

Browser tests, from `web/`:

```sh
npx playwright install chromium firefox   # once
npm run test:browser                      # page tests, without real Lean
LEAN_WASM_E2E=1 npm run test:browser      # also prove and disprove with real Lean
```

The native tests check the same Lean files the page generates.
They also start the native Lean helper and check a file through its language server.
The browser tests use a production build served under a subpath.
`LEAN_WASM_E2E=1` needs the WASM assets from `build-wasm.sh`.

### The repository's own tests, in the page

The repository's refinement tests (`Tests/**/*.lean`) are the page's examples.
`scripts/repo-cases.ts` reads each test and makes it the page's inputs.
`npm run build` runs it first, so the examples are the tests of your checkout.

How a test becomes an example:

| The test states | The example uses |
|---|---|
| `ll_refines% "<module>"`, or two fixed `[llvm-definition| … ]` | The **LLVM IR** pane |
| Any other `A ⊒ B` or `A ⊒⟨env⟩ B`, with parameters and a hypothesis | The **Definitions** pane: `src`, `tgt`, `env`, `pre` |

Each test needs a name, because the list shows it by its name.
So write `theorem add_zero : …`, not `example : …`. The build fails on a test without a name.

What the test uses from the test files comes with it:
definitions go with the input, and lemmas go above the proof.

Checks:

- `npm test` checks every example with native Lean, in the file the page generates.
- `LEAN_WASM_CASES=1 npm run test:browser` checks every example in the browser.
  It opens each one as a share link and selects **Run**.
  With one page, this takes about 18 minutes for each browser.
- `LEAN_WASM_CASES=Rewrites/Disprove npm run test:browser` runs only the cases whose names contain that text.
- The cases run in 4 pages side by side, each with its own Lean (up to 4 GB of memory each).
  `LEAN_WASM_SHARDS=2` uses 2 pages. With 4 pages, Chromium takes about 5 minutes.

Tests that are left out:

- A refinement under a configuration, `A ⊒[cfg] B`.
- A refinement of values, not of two functions.
- A theorem with more than one hypothesis.

CI runs all of these with `LEAN_WASM_E2E=1`, and the examples in Chromium
(`.github/workflows/web.yml`).
It runs for changes under `web/`, `LeanNanoLlvm/` and `Tests/`, and to the files that pin Lean.
A change to the page alone does not run the Lean library's own workflow.
If a browser job fails, it uploads its Playwright report.
CI tries a failed browser test once more; a test that passes then is reported as flaky.

## Hosting

Deploy `web/dist/` as one unit, including `lean-wasm/`.

- Keep the relative paths.
- Serve `.wasm` files as `application/wasm`.
- Use HTTPS (or localhost).
- Send the cross-origin isolation headers for the page and its workers.

### GitHub Pages

GitHub Pages cannot send the isolation headers.
So the page adds them itself:

1. `index.html` checks whether the page is isolated.
2. If not, it installs the service worker `coi-sw.js`.
3. The page reloads once. The worker now adds the headers to every response from the site.

Servers that send the headers, like the Vite servers, never install the worker.

The workflow `.github/workflows/web.yml` deploys the page.
It runs on each push to `main`, or by hand from the **Actions** tab.
On pull requests, it only builds and tests (see [Tests](#tests)).

One Lean build is about 570 MB, too big for Pages.
So the build goes to the public Hugging Face bucket
[`xuhongxu96/webasm`](https://huggingface.co/buckets/xuhongxu96/webasm).
Pages serves only the page and `lean-wasm/manifest.json`.

Step by step:

1. Build Lean for the browser with `build-wasm.sh`.
2. Run all the tests.
3. Upload the build folder to the bucket.
4. Check that a browser on `github.io` may download it (CORS).
5. Build the page again, now with `VITE_LEAN_WASM_BUILDS` set.
6. Remove the build folder from `web/dist/`, and deploy the rest to Pages.
7. Delete the older build folders from the bucket.

The bucket is shared with other sites.
So this project keeps to its own folder:

```
lean-nano-llvm/
  lean-wasm/
    e77607a1521cc08b2c49781f/   one folder per build, named by a hash of its files
      lean.js
      lean.wasm
      library-000.bin
      ...
```

A build folder never changes after upload.
CI deletes the older folders only after Pages serves the new page.
So the live page always finds its build.

- It deletes only folders under `lean-nano-llvm/lean-wasm/` that are named like a build hash.
- It deletes nothing if the new build is missing from the bucket.
- A page that was opened before the deploy, and has not loaded Lean yet, needs a reload.

The setting `VITE_LEAN_WASM_BUILDS` tells the page where the build folders are.
Without it, the page loads them from `./lean-wasm/`, next to `manifest.json`.
That is how `npm run dev` works.

To set it up:

1. In the repository's **Settings → Pages**, set **Source** to **GitHub Actions**.
2. Add the repository secret `HF_TOKEN`: a Hugging Face token that can write to the bucket.
3. Keep the bucket public.

Notes:

- The first run compiles Lean from source, so it takes hours.
  The workflow caches the build directory, so later runs are much faster.
  A change to `lean-toolchain`, `web/scripts/` or `web/host/` starts a new cache.
- Hugging Face does not send `.wasm` files as `application/wasm`.
  The page sets that type itself, so it can compile `lean.wasm` while it downloads.

## Credits

The runtime is Lean's official release source compiled with Emscripten.
[Lean 4 in your browser](https://github.com/cauli/lean4-wasm-in-browser) showed how to run Lean in a Web Worker.
Share links use a model trained on [Alive2](https://github.com/AliveToolkit/alive2)'s tests, under the MIT License (see `NOTICE`).
The SAT solver for `bv_decide` is [CaDiCaL](https://github.com/arminbiere/cadical), by Armin Biere and others, under the MIT License.
