---
name: tison-session-handoff
description: LIVE cold-start state for the wasm-backend work — where things stand, what is deliberately unfixed, what the user has not decided. Read this before the 2233-line plan.
metadata:
  node_type: memory
  type: project
  modified: 2026-09-21
---

**Read this first, and usually instead of [[tison-towasm-self-hosting-plan]]** (2233 lines — open it only
for the accumulated history of a specific row). This file is live state and nothing else: **rewrite it
wholesale, do not append.** It drifted to 223 lines by appending; that is the failure mode.

## Latest: 2026-09-21 -- HEAD `3c33374` (three commits: the array-intersection row, opened)

**Survey 271/403, snapshot `tison@374a86e`, nothing regressed. The flat total did not move; the CAUSE
TABLE did -- 87 declarations came off the three top rows.** Read the delta, never the total.

GONE: `Array<any>` -> `{...}` (50), `Array<any>` -> `Attribute<any>` (24), `Terminal<any>` ->
`Terminal<string>` (13). The last was a free rider -- the same blocker, a different pair of structs.

`b48798c` `Object.assign` attaches its sources' keys to the target · `903815e` a function value's own
parameter shape opens for the layouts its callers send · `3c33374` an argument's flow slot is stamped on a
muted walk too.

**What this row actually was** (the previous handoff's "lay it out as a struct SUBTYPE of `Array<T>`" plan
was NOT needed and was not built -- do not revive it):
- `typeOf`'s `arrayPartOf` erasure of an array-backed intersection is FINE, so long as the extras exist as
  EXPANDO slots on `Array`. `Object.assign(new Array(n), {pos})` (lalr.ts:792) is what puts them there:
  it had no emitter at all, and now compiles to the writes it performs -- the target through a local, an
  ordinary `t.k = v` per source key, then the local -- so accessors/`#ext`/coercions stay the assignment
  path's. A source whose keys are only known at run time still throws (no key walk exists).
- The CONSUMER side is `openShapes`, not a conversion. Two unrelated structs never convert; the slot
  ERASES TO `any` and reads the field dynamically. Three separate gaps kept that from happening:
  `collectOpenShapes` excluded every argument of a named function ("compiled per argument layout" -- true
  only of STRUCT params, `structuralParams` never retypes a closure one); `noteTypes` compared two
  function types by RETURN type only (a parameter is contravariant, so the two swap sides); and `overSlot`
  treated any intersection containing the slot's shape as laid out over it, which an ARRAY-backed one
  never is. It was also asking `arrayPartOf` about the unresolved alias ref, which never answers -- ask
  `v` (the resolved shape).

**The rules these produced:**
- **A checker stamp the codegen reads must never be gated on `err`.** `stampFlow` for a call's arguments
  sat inside `if (err && ...)`, so no cross-module argument ever carried its slot -- and an imported module
  is only ever checked MUTED. This is the SECOND time (`5d60b7e` was the first). When a fix works in a
  single-file repro and the real code fails identically, suspect this before anything else.
- **`{...}` in a cause row is `T.typeKey`'s rendering, not the dynamic-object type.** The per-file JSON
  carries the real message (`ref:{pos:Location}`); the aggregated table truncates. Read the JSON.
- **The `assistant/` instruments are NOT under source control** (`.gitignore:3`). A difftest case is a
  local probe; a regression test that must survive goes in `test/`. `compileMulti` in test-towasm.ts is
  the cross-module harness.

**Debugging trap that cost the most time here:** inside `walkerB`'s callbacks the parameter is named
`process`, so **`process.env.DBG...` throws `TypeError` and the walk dies silently** -- which reads
exactly like "this code path is never reached". Capture `const DBG = !!process.env.X` OUTSIDE the
callback. Two separate wrong conclusions came from this before it was spotted.

**The work queue now (survey at `3c33374`):**
1. **51, backend.ts -- `an object literal needs a known target type`.** Not yet probed.
2. **23, ts-parser.ts -- `a spread operand needs a known object type, got 'any'`.** ANALYSED, not built:
   ts-parser.ts:833 `{type: 'class_decl', name: $[2], ...$[3], ...}`, where `$[3]` is `any` because `$` is
   `WithTextPos<any[]>`. The mechanism is half there -- `readSpread`'s `dynamic` branch already reads keys
   by name through `ensureAnyField`. An `any` operand needs its key set taken from the TARGET owner's own
   fields (skip `#`-prefixed slots), `nullable: true` (`{...undefined}` supplies nothing in JS), and
   `certain` false for all of them -- note `[].every(...)` is vacuously TRUE, so the empty-shape-list case
   must be excluded explicitly or every key is wrongly called certain.
3. **13, js-parser.ts -- `object literal for 'LALRParser<any,any>' can only have plain 'key: value'
   properties, methods or a spread (no accessors or computed keys)`.** Not yet probed.

**Rows after those:** `extends` a non-plain superclass (5), rest-parameter tuple typing (3), `interface_decl`
as a statement (3), wasm-codegen's `wasm.Instr` return type (3), peg's `Generator<any>` -> `Generator<NonTerminal>`
(3), wasm.ts `EnumValue<EnumType>` (3).

**Open, unfixed, found here:** a member access through an array-backed intersection (`v.pos = 7` where
`v: number[] & {pos}`) is still `unknown field 'pos'` -- `noteType` maps a bare `array`/`tuple` to `Array`
but not an intersection over one, so it picks a structural shape key no struct is ever built for. The
repro is `assistant/repro/expando2.ts`. Fix: resolve the member, and where `arrayPartOf` answers, make the
carrier `Array` (same line that already handles `array`/`tuple`).

**Still open from before:** tison has no definite-assignment diagnostic (TS2564/TS2565). A closure capturing
a HOST IMPORT does not resolve. `Buffer.toString` supports only 'latin1'/'binary'. `lib/node/fs.ts` is
COMPILE-tested only. GAP +1 on `classWithProtectedProperty` since `5d60b7e`.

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
writing: HEAD `3c33374`, clean tree, every gate green (difftest 2197/2204 · 0 disagree, corpus 838 =
baseline, lib-decls 5 = baseline, vsdg 3 dialects, cpp-backend).

## Keeping this current

Rewrite the dated sections when work lands — state, not history; history is in the commits. Target ~100
lines. An out-of-date handoff is worse than none, because a cold session will trust it.

Related: [[feedback-session-boundaries]], [[feedback-two-tier-gates]], [[tison-towasm]],
[[tison-precedence-resolution]], [[tison-towasm-cross-language-plan]].
