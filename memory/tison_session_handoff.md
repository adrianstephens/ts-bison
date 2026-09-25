---
name: tison-session-handoff
description: LIVE cold-start state for the wasm-backend work — where things stand, what is in progress, what the user has not decided. Read this before anything else.
metadata:
  node_type: memory
  type: project
  modified: 2026-09-25
---

**Read this first, and usually instead of [[tison-towasm-self-hosting-plan]]** (2233 lines — open it only for the
history of a specific row). This file is live state: **rewrite it wholesale, do not append.** Target ~120 lines.

## Latest: HEAD `70edf4d` (2026-09-22), then the user's uncommitted work

The direction since 2026-09-21 (the user's): backend.ts had grown by giving each failing case its own path, because
it RE-DERIVED types the checker already knew. Now **the checker stamps each expression's type**
(`checkedTypeOf`, [[tison-checker-type-stamps]]) and **representation is the backend's own choice**
([[tison-representation-table]]). Landed, in order: consolidation steps 5/4/1 (W.Type guards; one closure-call
path; one runtime-helper mechanism) · checker stamps (94% coverage) · narrowing machinery deleted (`stmtScope`,
`inNarrowed`, `typeScope`) · canonical boxing (`coerceValue`) and a `const` keeping its scalar · range widening for
bigint lets · **bigints as `i32`/`i64` where the checker proves the range** · `Number(any)` picks the overload that
dispatches at run time · a string literal materialized once per program · generator/async functions registered
under their module-qualified name (were colliding into a malformed module).
backend.ts 11,003 → ~10,500 lines. Gates at `70edf4d`: difftest 2227/2234 · 0 disagree · 7 unsupported (the same 7
as baseline), towasm, checker, four tsconfigs, corpus A/B unchanged.

## DONE 2026-09-25: the interrupted resumable unification (`2c4b61a`)

`resumableFrame`/`emitResumableBody`/`emitFrameInit`/`compileResumableOuter` are shared by generators and async
functions; `emitResumableDispatch` owns its loop (`loadState`). Proven a pure refactor: the towasm suite's generated
WAT is byte-identical (213,104 lines). **A WAT A/B over the suite is the check for any refactor that claims no
behaviour change** -- stronger than difftest agreeing.

## Queued, user-approved order

1. **IN PROGRESS: `collectRangeWidenings` → the checker** (user moved the function into checker.ts, `76e1d9c`).
   Split it: the SOUND part (the union of every value assigned) is inference -- the check pass records it on each
   declarator as an inferred field (like `inferredReturn`), NOT as `typeAnnotation` (an annotation is enforced
   against later assignments, and a pseudo-type there forces representation) and NOT as the binding's checking type
   (TS types `let a = 1; a = 2` as `number`; a range would draw false "no overlap" errors). The backend reads it,
   replacing its 7 per-body-kind calls and `ctx.widenedTypes`. The loop-counter EXEMPTION (`i++` keeps the seed
   range -- "accidentally-correct") is unsound as a type: it is a representation bet and stays in the backend.
   Later: bound counters by their loop condition (`i < arr.length`) to make it sound and move it too.
2. Consolidation audit step 2: reads vs writes (`emitAssignTarget` vs `case 'member'`/`'index'`), the largest.

## Waiting on the user

**String cheap representation.** Done: each literal is materialized once (`4e654df`). The data segment is PASSIVE
(copy-only), so a bare `u32` offset cannot be a string -- nothing recovers its length or chars. Options put to the
user: (1) offset+length packed in an `i64` (`.length` a shift, materialize on char access); (2) bytes also in
linear memory (`charCodeAt`/compare/print read in place); (3) stop. Either changes how every discriminated union
(`type: 'call'`) is held -- their comparisons must work against both forms.

## Decided by the user -- do not re-open

- A stamp is a TYPE; the representation is the BACKEND's, free to be simpler, converting only where needed.
- Cheap forms are STACK representations; pseudo-types (`i32`…) are a separate mechanism that forces a slot's.
- A `const` may keep a narrower SCALAR its initializer built; a `let` takes a representation covering every
  assignment. Only immutable values -- `const a = [1,2]; a.push(3)` needs the `Array`.
- **No runtime checks** for cheap forms: only what the checker proves.
- VSDG is optional and runs BEFORE check+stamp; the backend compiles whatever AST it gets literally, in tree order.
- Erasure: prefers B (per-instantiation structs, a widening flow OPENS the slot); `a19b015` is the expedient A.
- Do NOT erase in the checker to match codegen. Inlining is a VSDG prepass, not a backend pass.

## The self-hosting survey -- OCCASIONALLY, never as a gate (user's call)

It is slow (~20-35 min) and causes friction: run it deliberately, not after every commit (2026-09-22 ran it per
commit -- don't). Gates are difftest, the corpus A/B (for checker/lib changes) and the suites. It does catch what
suites miss (it found the `x as T` operand gap), so run it after a change to how the backend READS types. Read
`REGRESSED` against a run with no **NOT A BASELINE** banner; the survey now hashes `tison/src` at start and end.
Run from the workspace root with the ABSOLUTE script path (a relative one failed when the shell cwd drifted).

## Open, NOT fixed

- **Found 2026-09-22:** `gen.next()` with `N = undefined` demands an argument (checker/lib); `BigInt64Array`'s
  element type is declared `number`, so 64-bit values round-trip through `f64` and lose precision above 2^53;
  class-NAME triggers remain (`Map` in `ensureAnyEntries`, `Array` in `expandArrayMembers`); `var_decl`'s three
  statement-stamp queries decide representation and must wait for the layer (measured 7 → 15 unsupported).
- **`c1662ba` has NO regression test** (needs the `Record` shape actually OPEN and the param escaping).
- **Through `any`:** reading a dynamic object traps (it shares `Map`'s struct -- fix is a distinct struct, not a
  `Map` arm); a WRITE `anyVal[i] = v`; `anyTypedArray.length`; `any + any` assumes numbers; `m.get(k)` into `number`.
- **An array boxed into `any` with no element context cannot be narrowed back** (`arr:ref` vs `arr:f64`).
- The checker types `new Set([...a, ...b])` as `Set<any>` (masked by `3465685`, not repaired).
- `v.pos = 7` on `number[] & {pos}` is `unknown field` -- make the carrier `Array` where `arrayPartOf` answers.
- Flow-directed literal layout (deferred by the user) -- lalr.ts `makeLexer`'s literal escaping into `recover`.
- The `OneOf` precedence defect ([[tison-precedence-resolution]]); `termOneOf` is NOT the fix (user rejected it).
- The BigInt survey row (6) is an overload-resolution gap in `candidateFits`; unchosen.
- No definite-assignment diagnostic (TS2564/5); a closure capturing a HOST IMPORT does not resolve;
  `Buffer.toString` only 'latin1'/'binary'; `lib/node/fs.ts` compile-tested only.

## Architecture -- SETTLED, do not re-propose

**`TS/backend.ts` is the TS half, `wasm-codegen.ts` the neutral half; a file is earned by cross-language reuse
only.** `TSEmitter` is rejected. **Do not split `TS/backend.ts` for navigability** (the consolidation audit's
"step 9" is therefore off the table). Neutral extraction is exhausted, measured. Moving a genuinely neutral
function onto `FunctionContext`/`Types`/`ClassInfo` is still right. wasm-knowledge is NOT language-neutral
(`numericOpInline` encodes JS semantics). **`CPP/backend.ts` is the neutrality gate**: keep `test-cpp-backend.ts`
green.

## Contracts worth knowing before editing codegen

- `emitIf`/`emitBlock`/`emitLoop` own the levels they open; callers do no depth bookkeeping.
- Locals are named and freed by `FunctionContext`; wrap assignment sites in `ctx.inScope` or slots leak.
- `Types` owns the shapes and dedupes structurally; `closureTypes` is a signature REGISTRY, not a cache.
- `typeIndex: -1` is a real `ClassInfo` state; `thisWtype` is the "processed" test (`99325ea`).
- Every conversion of an emitted value goes through `coerceValue` (logical-type rules); `coerceTop` is physical only.
- **Never `git diff src/` wholesale for an A/B patch** -- name the files (it once captured the user's work).

## Tree state

**Never trust this line -- re-check `git status`; the user edits and commits concurrently.** At 2026-09-25:
HEAD `2c4b61a`, clean (the user's move `76e1d9c` and SCAD parser `d09208f` are committed).

Related: [[feedback-session-boundaries]], [[feedback-two-tier-gates]], [[tison-towasm]],
[[tison-checker-type-stamps]], [[tison-representation-table]].
