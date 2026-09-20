---
name: tison-session-handoff
description: LIVE cold-start state for the wasm-backend work — where things stand, what is deliberately unfixed, what the user has not decided. Read this before the 2233-line plan.
metadata:
  node_type: memory
  type: project
  modified: 2026-09-20
---

**Read this first, and usually instead of [[tison-towasm-self-hosting-plan]]** (2233 lines — open it only
for the accumulated history of a specific row). This file is live state and nothing else: **rewrite it
wholesale, do not append.** It drifted to 223 lines by appending; that is the failure mode.

## Latest: 2026-09-20 -- HEAD `0a3d4a7` (seven commits: the core.ts chain, then Buffer)

**Survey 269/403, snapshot `tison@374a86e`, nothing regressed across any of the seven.** The row was SERIAL
throughout: each fix moved the same ~52 declarations to the next cause while `compiled` stayed flat. Read
`MOVED` as the result; `compiled` only moves when a file's LAST blocker goes.

`44d02c2` a call clears the contextual hint for everything it compiles · `437fd9e` a constructor that needs
the object builds it up front · `e37929d` a type parameter infers through an index signature ·
`f97f3a1` a nested type in an annotation keeps its declaring scope · `eee16d2` an index read the program
tests for absence reads `T | undefined` · `1431987` declaration merging never loses a declaration to an
`any` placeholder · `fc0acda` a subclass inherits its base's asm methods, index signature and `$T` ·
`0a3d4a7` node's `Buffer` + the `fs` overloads (`statSync`/`mkdirSync` recursive landed in `7b71331`).

**The rules these produced, worth knowing before working nearby:**
- **`ctorNeedsEarlyThis`'s trigger is deliberately narrow.** What needs the OBJECT is a nested function
  mentioning `this`, a method/accessor called on it, or `this` as a value. A DATA field read is NOT one --
  it is served from that field's own local, and reading one not yet collected must stay the error it is
  (tsc rejects it, TS2565). A blunter rule flipped lib's `RegExp` and made tison silently compile
  `this.n += x` (invalid TS) to `1` where JS gives `NaN`.
- **An index read is possibly-absent only where the program TESTS it** (`markAbsenceTests`, checker). It is a
  TYPE fact, not a codegen mark: the read is emitted at its declaration, long before the test. Matched by
  NAME and every same-named read is marked -- over-marking costs a bounds check, missing one answers wrongly.
- **Inferring an index signature from a source's named properties is WRONG** -- it makes `Object.values`'
  generic overload match a class instance. Only the argument's OWN index signature.
- **An `any` is a placeholder, not a declaration.** `hoist`'s `case 'import'` writes one for every imported
  name not yet a value, and the lib is ONE concatenated block in FILE order (`LIB_FILES` sorts), so
  `buffer.ts`'s `import { TypedArray }` preceded `typedarray.ts`'s class and `X & any` annihilated it.

**Debugging lessons that cost real time here:**
- **A row's ~52 declarations are ONE blocker in a shared dependency.** Every one of these was in `core.ts`,
  `tableCache.ts` or `lalr.ts`, attributed by the survey to backend.ts (which imports them). Probe the
  CHEAPEST file on the row: `peg.ts` reproduced the whole chain in seconds, backend.ts takes ~8 minutes.
  `probe-decl.ts` prints the throw's POSITION, which is what names the real file.
- **Falsify before fixing.** The `Buffer`/`TypedArray` bug took four dead hypotheses (instantiation path,
  scope stamps, `resolveCache`/`lookupMemberCache`, `lookupMember`'s depth limit) each killed by an explicit
  A/B. What located it was the control I nearly skipped: a PLAIN class before `typedarray.ts` is fine, one
  WITH AN IMPORT breaks -- which ruled out `extends` entirely. Renaming the lib file to sort later "fixed"
  it and would have been a pure workaround.
- **Check a `checkThrows` against real tsc before trusting it.** test-towasm had two pinning this area; one
  pinned LEGAL TS (tsc accepts it) and is now a positive test that runs and checks the value.
- **`git status` before reading a survey delta.** One run overlapped the user's own `lib/array.ts` edit (a
  lib file the compiler under test loads), and its `Array.from` improvement was theirs, not the fix's.

**Closed 2026-09-20 (`3583588`, `be1456b`): `this` in an object-literal method.** The closure captures a
HOLDER (`declareHolder`, passed to `emitClosureLiteral` as `thisHolder`) that the finished struct is stored into
after `struct.new`; and `collectFreeVars` no longer reports a literal method's `this` as the ENCLOSING closure's
free variable (that leak was the survey's real `unresolved identifier 'this'`: an isolated probe of `makeParser`
passed while the survey's failed, because the literal sat inside an arrow). Survey still 269/403 -- serial row.

**Next row (found by probing, survey not re-run since): `lalr.ts:968`** -- `options.merge ?? ((left, right) => ...)`:
"function type parameter 'left': '<no annotation>' has no representation, in '(left,right) => any'". An
unannotated arrow's parameters get no contextual type when it is the right operand of `??` (the declared
type is `MergeValues`, via an optional property). Probe: `FULL=1 npx ts-node -T tison/assistant/probe-one-decl.ts
tison/src/examples/TS/backend.ts rawElemKind` from the workspace root (8s).

**Rows after it:** ts-parser's `Array<any>` -> `{...}` (23, the representation decision below), js-parser
`Terminal<any>` -> `Terminal<string>` (13), `extends` a non-plain superclass (5), peg's
`Generator<any>` -> `Generator<NonTerminal>` (3). checker.ts 58/58 and whole-file (3042 funcs), type-core
124/124, type-utils 21/21, printer 18/18.

**The ts-parser 23-decl row is NOT a bug -- it is a representation decision.** `$` is
`WithTextPos<A> = A & {pos}` and `typeOf`'s intersection case deliberately ERASES an array's extra
properties, so it meets `stampPos($: {pos: Location})` as a bare array. Open shapes would make it compile
and then hold no `pos` at runtime, and `Object.assign(new Array(n), {pos})` (lalr.ts:792) and
`Object.defineProperty` (stampPos) are both unsupported anyway. Doing it properly means giving
array-with-extra-properties a real layout (a struct over the `Array` class struct, the way
`ensureIntersectionShape` already lays an intersection over a named base) -- and then every producer of such
a value (`String.match` -> `RegExpMatchArray`) must build that subtype.

**Open, unfixed, found here:** tison has no definite-assignment diagnostic (TS2564/TS2565), so an unassigned
field read is caught only incidentally by codegen, and only on the collect-then-`struct.new` path. A closure
capturing a HOST IMPORT does not resolve ("unresolved identifier 'path_create_directory'") -- use a
module-level function instead. `Buffer.toString` supports 'latin1'/'binary' only and THROWS otherwise,
node's 'utf8' default included; utf8 needs a real decoder. The whole `lib/node/fs.ts` shim is COMPILE-tested
only: the test harness shims `fd_write` alone, so nothing there has ever been run.

## Architecture — SETTLED, do not re-propose

**Two components, one file each: `TS/backend.ts` is the TS half, `wasm-codegen.ts` the neutral half.**
A file is earned by CROSS-LANGUAGE REUSE and nothing else — not by being wasm-free (that is what
`towasm-analysis.ts` was drawn on, and why it was folded back), and not by size.

- **`TSEmitter` is rejected** — the subclass would be ~90% of the file, so the split buys nothing: the big
  file stays unnavigable and the small one is no more reusable than a module. Plan Step 5 estimated
  1,500–2,500 neutral vs 10,000+ TS and called the lopsidedness "the point"; it is not. And the ~1,083
  neutral lines exist today WITHOUT the class conversion, so it cannot be revived as "what unlocks the
  neutral half". Every "blocked until Step 5" note elsewhere means **not happening**.
- Do not split `TS/backend.ts` for navigability. `emitExpr` (1,630 lines) and `emitStmt` (654) stay.
- **Neutral extraction is exhausted, measured.** The four biggest in-closure clusters are saturated with TS
  types: class layout 620 lines (48 `Type`, 27 `Scope`), any-dispatch 502, async/generator 420,
  union/virtual dispatch 235. Don't re-survey them hoping for a neutral core.
- This rejects the SPLIT, not methods. Moving a genuinely neutral function onto `FunctionContext`/`Types`/
  `ClassInfo` is right and is what recent commits did.

**wasm-knowledge is NOT language-neutral**, and grepping for TS types will mislead you. The test is "would
a second front end want exactly this?" `numericOpInline` is the trap: 30 lines of pure opcode selection
with no TS type in it, but it encodes JAVASCRIPT semantics (always-float division, `shr_u` → u32). Also not
neutral: `toValType`/`heapTypeIndexOf` (resolving a class NAME is language knowledge — `toValType` stays an
explicit parameter, the `toFuncBody(numParams, toValType)` idiom), and `isSubclassOf`/`storageKindOf`/
`builtinTypeOwner`/`namespaceOwner` (they read the `classes`/`builtinTypes` registries).

**`CPP/backend.ts` is the neutrality gate.** Scalars, functions, locals, if/while/break/continue/return,
arithmetic conversions, direct calls, `?:`; anything else throws `W.Error`. It was written against
`wasm-codegen.ts` **without adding or changing a line of it** — that is the evidence the split is real.
`test-cpp-backend.ts` compiles, instantiates and RUNS the output. Keep it green: it is the only thing that
fails when a "neutral" helper quietly assumes TypeScript. Do not read 379-vs-9,697 as a measure of
anything — it buys a fraction of the features; the gap measures how little of the TS backend is wasm.

## Contracts worth knowing before editing codegen

**`emitIf`/`emitBlock`/`emitLoop` own the wasm levels they open** (`460b781`). `emitIf`/`emitBlock` enter
one; `emitLoop` enters two AND registers them, since a loop's levels ARE its targets (`break` → the block,
`continue` → the loop). `emitContinueBlock` shadows the continue target for a `for`, whose update must
still run. Callers do no depth bookkeeping. `enterBreakTarget`/`enterContinueTarget` still open-and-mark,
for `switch` and the resumable dispatch, which build their blocks by hand. This changed because the old
caller-accounts contract failed invisibly: a `break` inside an `if` targeted the loop restart and hung.

**Locals are named and freed by `FunctionContext`.** `tempCounter` names every generated local, unique per
context. What keeps the count down is LIFETIME: `closeScope` alone returns a slot to `freeSlots`, so
assignment sites wrap the whole expression in `ctx.inScope`. Without it, one local per same-typed write
site survives until the block closes (measured: a 40-write probe 7 → 45 locals; with the scope, 7).
`assistant/local-count.ts` measures this; `local-probe.ts` is its stress input.

**`Types` owns the shapes** (`array`, `box`, `envBase`, `closureBase`, `closure`, `holder`, `heapType`);
rendering a `Type` to a `wasm.ValType` stays the language's. `register` dedupes structurally, so
`Types.closure` needs no cache; `closureTypes` in the backend is a signature REGISTRY, not a cache.

**Structural, not stylistic:** `declScope?: Scope` can never be neutral (`Scope` is type-utils', which
imports wasm-codegen); a subtype must RE-NARROW a base's recursive member (`declare superClass?: ClassInfo`)
or every chain walk degrades to the base — `declare`, never `!`, because a field initializer emits after
`super()` and clobbers what the constructor assigned (verified; TS2612); `typeIndex: -1` on `ClassInfo` is
a real state (a scalar-returning constructor never gets a struct type index).

**Placement rule for a new candidate:** needs the `TStoWasm` registries (`classes`, `types`, `ensureClass`)
→ free function taking `ctx`; no registries but needs TS state or a JS/TS concept → subclass method; no
registries and no language type → base method. A single dependency is a LEAD, not a verdict —
signature-local types count (`mergeOverloadSigs` needs only `types` but returns `FullSig`, so it stays free).

## Open

- **The `OneOf` precedence defect** — see [[tison-precedence-resolution]]. Half is fixed (`87a809b`); an
  operator spelled `OneOf([...])` still takes a default shift, losing precedence AND associativity
  (`a * b + c` → `a * (b + c)`). **`termOneOf` is NOT the fix** — the user rejected it.
- **`emitResumableDispatch` should own its own loop**, retiring the last two hand-written loops in
  `compileGeneratorFunc`/`compileAsyncFunc` (32- and 70-line bodies, so wrapping them at the call site
  makes things worse). It needs a `loadState` callback, the read counterpart of `setFrame`.
- **The BigInt row** (6 declarations) is a real overload-*resolution* gap in `candidateFits`; unchosen.
- **The `WT` prefix rename** (~459 refs) was handed to the user — an editor find/replace.
- `test-towasm.ts` is now the odd name beside `test-cpp-backend.ts`; not renamed, to avoid churn.
- **Inlining is a PREPASS, not a backend pass** (user's call, `3793591`): `inlineSmallCalls` was deleted.
  Do it over the VSDG, where sizes and call sites are visible. `assistant/bench-inline.ts` measures the win.
- **Step 3's three generic cores** (independent): `src/examples/layout.ts`, `guard<R>` into `walker.ts`,
  `buildStateMachine` into `src/examples/statemachine.ts`.

## The self-hosting survey — run it OCCASIONALLY, never as a gate (user's call)

**It is slow and causes friction, so run it deliberately, not routinely.** The gates are difftest, the
corpus gates and the test suites; the survey is a probe to be read. Its per-declaration results are
order/state-dependent, so a single-run `REGRESSED` line is noise — never read a delta as progress.
`--whole` is the ~15s mode, but it OVERWRITES the stored per-file JSON with whole-only data, discarding
the last full run's per-declaration results. Its TARGETS list was repointed at `ed2d662` (it had been
naming three files that no longer exist).

Current numbers live in the Latest section above. `probe-one-decl.ts` takes `FULL=1` for positions.

**A row's 52 declarations are usually ONE blocker in a shared dependency, not 52 problems.** All three
2026-09-20 fixes were in `core.ts`, attributed by the survey to backend.ts (which imports it) -- so probe the
cheapest file on the row, not the biggest. `peg.ts` reproduced the whole chain in seconds; backend.ts took ~8
minutes per probe. `probe-decl.ts` prints a POSITION for the throw, which is what identifies the real file.

**Open, found earlier:** a spread of a generic `N` types as `{[key: string]: any}` where TS keeps `N`;
`xs.nope` on a `readonly T[]` is not reported; the checker writes no contextual annotation for a callback in an
annotated const inside an IMPORTED module's function (codegen now copes); backend's `resolveOverload` still picks
an overload with the un-narrowed scope.

`assistant/towasm-hoist-survey.ts` still answers "does this need the scope?" by the binding rather than the
name (`--module`, `--single`, `--dump`/`--apply`), but most of what it unlocked was gated on `TSEmitter`
and is therefore moot.

While relocating code, run only the fast set: `npx tsc -b src/examples`, `test-towasm`, `test-checker`,
`difftest.sh` (~2 min).

## Tree state

**Never trust this line — the user edits and commits concurrently; re-check `git status`.** At the time of
writing: HEAD `be1456b`; the user's own uncommitted `lib/array.ts` (`Array.from` overloads) and
`test/test-vsdg.ts` (the broken `nested 1/-0` case removed), both passing every gate.

## Keeping this current

Rewrite the dated sections when work lands — state, not history; history is in the commits. Target ~100
lines. An out-of-date handoff is worse than none, because a cold session will trust it.

Related: [[feedback-session-boundaries]], [[feedback-two-tier-gates]], [[tison-towasm]],
[[tison-precedence-resolution]], [[tison-towasm-cross-language-plan]].
