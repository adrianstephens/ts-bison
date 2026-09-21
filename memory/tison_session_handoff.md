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

## Latest: 2026-09-21 (later) -- HEAD `a19b015`, thirteen commits since `9b3274f`

**Survey at `91e6be5` (before the last six): checker.ts 58/58, type-core 124/124, type-utils 21/21, lalr.ts
14/16.** Since then `ts-parser make` compiles whole (1878 funcs) and js-parser.ts gets to line 101.

`65b668b` imported modules are checked as an entry file is (a discarding `err`, `checkImported`) · `cdb0bd6`
a `for` update is typed after the body · `d4e263a` a struct param that ESCAPES its callee is a slot (opens the
shape) instead of being specialized per layout; any-dispatch reaches a field-held closure · `ee8abd9` a number
index signature (`ArrayLike`) is `any`, `ensureAnyIndex` · `10f4dda` instantiations keyed by sorted members ·
`91e6be5` a void call through any drops its result · `a3670a4`+`4d5686b` a CLASS is known by its declaration
(core.ts `Predicate` class vs ts-parser `Predicate` interface) · `527d8ba` conditional spread · `ceebc28` a
literal's accessor (`get tables()`) · `a19b015` a local adopts the ERASED twin layout.

**Later, 2026-09-21 (cont.): `2bb6894` an intersection drops a part that EVALUATES to unknown** (clears the
survey's then-top row, 5 backend.ts declarations: `bin.ReadType<typeof X>` is `<mapped> & <conditional>` and the
conditional really does answer `unknown`; the part must name no unbound type param, or a DEFERRED conditional --
resolved as the union of its branches, which also collapses to `unknown` -- would be dropped: TS's own
`excessPropertyCheckingIntersectionWithConditional`, one corpus GAP, caught by the checker suite).
**`c1662ba` a literal whose context is an index-signature type builds that dynamic object** -- UNTESTED in the
suite (see below), evidence is the probe.

## Decided this session (user)

- **Erasure (R<A>/R<B>): the user PREFERS B** -- per-instantiation structs, with a widening flow (`R<Expr[]>`
  into `R<any>`) OPENING the slot (openShapes applied to instantiations), instead of erasing reference type
  arguments. `a19b015` is the expedient A: only UNANNOTATED locals adopt the erased twin; a declared slot
  receiving one still cannot convert. Revisit B deliberately. Also possible: `readonly` fields as wasm-immutable
  (covariant subtyping allowed) keep precise types with no erasure.
- **Escape-aware specializing chosen** over flow-directed literal layout (deferred, noted under Open).
- **Do NOT erase in the checker** to match codegen: loses precision downstream, weakens diagnostics, couples
  type and representation.

## Rules and traps this session produced

- **`err` is also "this is a walk, not a query".** A narrowing/stamp gated on `err` must stay gated for codegen's
  own `checkerTypeOf` queries (they would leak a later assignment's narrowing into the whole statement). So the
  CALLER picks the walk: `checkImported` passes a discarding `err`; generic-instance re-checks stay muted, which
  is what keeps a template's methods unstamped (`noStamp`).
- **A/B patches: never `git diff src/` wholesale** -- it captured the user's uncommitted `PY/py-parser.ts` and
  reverse-applied it. Name the files. And `git checkout -p` must never be run (it is interactive).
- **Probe the real failure, and bisect by reverse-applying commits in place** (`git show C -- <file> | git apply
  -R`): found the `d4e263a` regression (70 decls) in 5 probes of 7s.
- **`W.scalarKind` answers for a BOX too**; "is a raw scalar" is `typeof w === 'string'`.

## The survey (instrument, `assistant/`, gitignored)

Parallel slices since 2026-09-21: sized to ~5 min each and scheduled longest-first from each file's recorded
`slices` (time, peak RSS), within 40% of RAM (`SURVEY_MEM_GB`/`SURVEY_JOBS`); the user works on the same
machine and 4 unbudgeted workers ran it out of memory once. Probes in a slice share the parsed+checked imports
(`DBG_FRESHIMPORTS=1` restores per-probe). ~120 CPU-min of probes; last full run 33 min before sharing.
A probe is mostly codegen, and codegen mostly checker `typeOf`/`resolve`; `collectOpenShapes` ~3s per call.
Bigger wins need compiler changes: several roots per `TStoWasm` call (changes what a probe means -- a design
decision), caching `collectOpenShapes` per module, and finding the 0.5-1 GB RSS growth per probe.

## The work queue

0. backend.ts's next causes (probe them; `readsPastEnd` is the cheapest): `unknown method 'some' on String`,
   `'param 's' needs an explicit type`. Then the survey's remaining 1-3 declaration rows.
1. **DONE (`804d244`) js-parser.ts:101 -- `object literal for 'Member<any>' has unknown property 'optional'`** (common.ts's
   `Member` vs js-parser's own; `f0d019c` fixed the shape keying once -- find what bypasses it now). Probe:
   `probe-decl.ts <snapshot>/src/examples/TS/js-parser.ts Member`.
2. backend.ts: `only a plain named superclass (FunctionContext extends Base)` (6) -- the backend.ts row the agent
   saw on every probe; `ERR: [...any[]] not assignable to rest [number, number]` (3); `wasm.Instr` return (3);
   peg `Generator<any>` (3); wasm.ts `EnumValue<EnumType>` (3); lalr `unknown field 'length'` (2).
3. Run the survey once the queue's top items move -- it is 25-35 min now.

## Open, NOT fixed

- **`c1662ba` has NO regression test.** Every small reproduction compiled without it: the failure needs the
  `Record` shape actually OPEN (a fixed-shape value in the same slot, and the parameter must ESCAPE its callee or
  the argument is no slot at all), and once open, reading the dynamic object through `any` hits the gap below. If
  you find a small case that fails without the fix, add it.
- **Reading a dynamic object through `any` traps** (`Object.keys` of one lands in `any_keys`'s `unreachable`): it
  shares `Map`'s struct, so the cascade excludes `Map` -- for a real `Map`, `Object.keys(m)` is `[]`, not its
  entries. Same root as the field-read gap below; the clean fix is a distinct struct for dynamic objects.
- **Through `any`, still missing (2026-09-21):** a WRITE `anyVal[i] = v`; `anyTypedArray.length` traps in the field
  cascade; `any + any` assumes numbers (two strings trap); `m.get(k)` through `any` into a `number` finds no
  candidate (`get` returns `V | undefined`). The checker still accepts `Array.from([1, 2], x => x.nope)`.

- **An array boxed into `any` with no element context cannot be narrowed back.**
  `const b: number[] = (():any => [7,8])()` traps ("illegal cast"): the literal takes `arr:ref` storage and the
  slot wants `arr:f64`. Traps at HEAD, nothing to do with spreads. Ref-element arrays are one class and work,
  which is why the parsers are unaffected. This is [[tison-type-vs-representation]]'s many-to-one problem.
- **A dynamic object in an `any` slot traps on every field read.** `{[k:string]: V}` IS
  `ensureClass('Map', ...)` -- physically the same struct as a user's `Map` -- so `ensureAnyField` cannot tell
  them apart and has no arm for it. Fixing it by adding a `Map` arm would make `(realMap as any).foo` answer
  `map.get('foo')`, a silent divergence; the clean fix is a distinct struct for dynamic objects, a
  representation change. Repro: a `{[k:string]:any}` returned as `any`, then `x.a`.
- **The checker types `new Set([...a, ...b])` as `Set<any>`** where tsc says `Set<Terminal>`. `3465685` makes
  the contextual union supply the answer instead, so this is MASKED, not repaired.
- **A member access through an array-backed intersection is still `unknown field`.** `v.pos = 7` where
  `v: number[] & {pos: number}`: `noteType` maps a bare `array`/`tuple` to `Array` but not an intersection over
  one, so it picks a structural shape key no struct is ever built for. Fix: where `arrayPartOf` answers on the
  RESOLVED member, make the carrier `Array`, on the line that already handles `array`/`tuple`. Whole repro:
  `type WithPos<T> = T & {pos: number}; const v = [1,2] as unknown as WithPos<number[]>; v.pos = 7;`

**Still open from before:** no definite-assignment diagnostic (TS2564/TS2565). A closure capturing a HOST
IMPORT does not resolve. `Buffer.toString` supports only 'latin1'/'binary'. `lib/node/fs.ts` is COMPILE-tested
only. GAP +1 on `classWithProtectedProperty` since `5d60b7e`.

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

- **Flow-directed literal layout (the FASTER fix for escaping struct params, deferred by the user 2026-09-21).**
  lalr.ts's `makeLexer` returns an unannotated literal that flows into `runParser(stream: Lexer)`; `stream` then
  escapes into `recover(stream, ...)`, a closure call no per-layout instance covers. Chosen fix: escape-aware
  specializing, which OPENS `Lexer` (stored as `any`, dynamic field reads). Faster alternative: build an untargeted
  literal AS the declared shape its value flows into (via the call result's flow stamp), so no slot opens. Needs
  interprocedural tracking of a literal from an unannotated function's return to its callers' flow slots.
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
writing: HEAD `3465685`, clean tree, every gate green (difftest 2198/2205 · 0 disagree, corpus 838 =
baseline, lib-decls 5 = baseline, vsdg 3 dialects, cpp-backend). The full set was run before each of the
ten commits, and each fix was A/B-verified in place and value-checked against real node.

## Keeping this current

Rewrite the dated sections when work lands — state, not history; history is in the commits. Target ~100
lines. An out-of-date handoff is worse than none, because a cold session will trust it.

Related: [[feedback-session-boundaries]], [[feedback-two-tier-gates]], [[tison-towasm]],
[[tison-precedence-resolution]], [[tison-towasm-cross-language-plan]].
