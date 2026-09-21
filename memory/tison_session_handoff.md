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

## Latest: 2026-09-21 -- HEAD `3465685` (ten commits: the array-intersection row and everything behind it)

**Survey 272/403, snapshot `tison@374a86e`, nothing regressed across any of the ten.** The flat total barely
moves; the CAUSE TABLE is the measurement. Six successive top rows were cleared: `Array<any>` -> `{...}` (50),
`Array<any>` -> `Attribute<any>` (24), `Terminal<any>` -> `Terminal<string>` (13), "an object literal needs a
known target type" (74), `readDoubleBE` (51), `interface_decl` (55), `Set` type arguments (52).

`b48798c` Object.assign · `903815e` a function value's parameter shape opens · `3c33374` an argument's flow
slot is stamped on a MUTED walk · `d05bb9d` a spread operand of type `any` · `36bf55a` an absent spread key
over a slot with no zero · `4007841` a literal spreading a value stored as `any` · `6e75276` Buffer.readDoubleBE
· `bd980b3` a generic class called without `new` · `2024628` a function-local interface/type alias ·
`3465685` a `new`'s contextual union picks the instantiation that names something.

**What the array-intersection row actually was -- the previous plan was WRONG, do not revive it.** "Lay it out
as a struct SUBTYPE of `Array<T>`" was never needed and was not built. Two halves instead:
- PRODUCER: `typeOf`'s `arrayPartOf` erasure is fine so long as the extras are EXPANDO slots on `Array`.
  `Object.assign(new Array(n), {pos})` (lalr.ts:792) puts them there -- it had no emitter at all, and now
  compiles to the writes it performs, so accessors/`#ext`/coercions stay the assignment path's.
- CONSUMER: not a conversion. Two unrelated structs never convert; the slot ERASES TO `any` (`openShapes`)
  and reads the field dynamically. Three gaps blocked that: `collectOpenShapes` excluded every argument of a
  named function ("compiled per argument layout" -- true only of STRUCT params); `noteTypes` compared two
  function types by RETURN type only (a parameter is contravariant, so the sides swap); `overSlot` treated any
  intersection containing the slot's shape as laid out over it, which an ARRAY-backed one never is.

**Opening a shape has a COST, and it made the next row.** Once `ClassDecl<any>` opened, `{...decl.default,
decorators: $[0]}` had no shape to build and became the 74-declaration row. That is the trade, not a
regression -- but expect a new row after any change that opens shapes.

## Rules and traps this session produced

- **A checker stamp the codegen reads must NEVER be gated on `err`.** `stampFlow` for a call's arguments sat
  inside `if (err && ...)`, so no cross-module argument carried its slot -- an imported module is only ever
  checked MUTED. SECOND time (`5d60b7e` was first). **When a single-file repro passes but the real code fails
  identically, suspect this before anything else.** It cost most of a day's worth of wrong turns here.
- **`process` is SHADOWED inside `walkerB`'s callbacks** (the parameter is named `process`), so
  `process.env.DBG...` throws `TypeError`, the walk dies, and it reads exactly like "this code path never
  runs". Capture `const DBG = !!process.env.X` OUTSIDE the callback. Two wrong conclusions came from this.
- **Instrument the REAL failing probe; do not chase a repro.** Four successive repros of the `Set` row compiled
  fine. Printing `want`/`checkerT`/`ctx.contextualReturn` at the actual failure named the bug in one run.
- **Probe the cheapest file that fails, and read the survey for ASYMMETRY.** `ts-parser make` reproduces
  lalr.ts's blockers in seconds where backend.ts takes ~8 minutes. lalr.ts as ENTRY did not fail while things
  importing it did -- that asymmetry is what identified the muted-walk cause.
- **`assistant/` is gitignored** (`.gitignore:3`; `git ls-files assistant/` is empty). A difftest case is a
  local probe only. A regression test that must survive goes in `test/`; `compileMulti` in test-towasm.ts is
  the cross-module harness.
- **Value-check every fix against real node**, not just "it compiles". Doing that caught a semantic bug in a
  fix of my own before it landed: `{a: 1, ...src}` must take `a` FROM the spread, and the cloner was letting
  the written key win unconditionally.
- **`{...}` in a survey cause row is `T.typeKey`'s rendering, not the dynamic-object type.** The per-file JSON
  under `assistant/selfhost-survey/` carries the real message; the aggregated table truncates.

## The work queue (survey at `3465685`)

1. **52, backend.ts + ts-parser.ts -- `'$spread$from$N' is indexed but is not an array ... (its type: 'any')`.**
   lalr.ts:248, the same line the `Set` row was on: `[...firstOfRest, ...itemLA]` spreading a `Set` whose
   operand wtype is `any`. Reproduce with `probe-decl.ts <snapshot>/src/examples/TS/ts-parser.ts make`.
2. **22, ts-parser.ts -- `cannot convert ref:Literal<number>@../common to ref:Literal<any>@./js-parser`**
   (js-parser:642, `parseNumber`). Two instantiations of one generic interface across two modules.
3. **13, js-parser.ts -- `object literal for 'LALRParser<any,any>' can only have plain 'key: value'
   properties, methods or a spread (no accessors or computed keys)`.**
4. Then: `extends` a non-plain superclass (5), rest-parameter tuple typing (3), wasm-codegen's `wasm.Instr`
   return type (3), peg's `Generator<any>` (3), wasm.ts `EnumValue<EnumType>` (3).

## Open, found this session, NOT fixed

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
