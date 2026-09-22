---
name: tison-checker-type-stamps
description: "PLAN (2026-09-22): the checker stamps each expression's final type; the backend READS stamps and only maps them to wasm -- plus the two constraints the user set: codegen keeps its freedom to pick simpler representations, and the backend compiles whatever AST it is given literally (VSDG output included)"
metadata:
  type: project
---

**Why:** the checker computes every expression's type (narrowing included) but records none -- its exported
`typeOf(e, scope)` recomputes from scratch, and only STATEMENTS carry a stamped scope. So backend.ts re-runs the
checker (53 `checkerTypeOf`, 61 `narrowedTypeOf` calls) and must guess which scope to ask in (`ctx.scope` = the
slot's declared type, `stmtScope` = narrowed, `physicalScope`), and re-applies `narrow()` itself inside
ternaries/`&&` (`withNarrowed`). Each wrong guess became a local patch: the "every failing case got its own path"
sprawl the user objected to (backend.ts ~11k lines, 2026-09-21).

**Plan:** the check pass stamps its FINAL answer on every expression (narrowed type) and every binding (declared
type) -- untyped AST-node stamping, per [[feedback-no-checker-state]]. The backend reads stamps; no scope choice,
no re-check, no re-narrowing. Order: stamp, measure where stamps disagree with what the backend computes now
(each disagreement is a deletable backend patch or a real checker bug), then switch the backend over area by area.

**Constraint 1 -- representation freedom (the user's, 2026-09-22):** a stamp is the TS TYPE; the wasm
REPRESENTATION stays the backend's choice, and may be simpler than the type calls for (`i32` for an
integer-range `number` via `collectRangeWidenings`, a raw array rather than `Array<T>`), with conversions only
where really needed. Stamping must not collapse representation into type -- see [[tison-type-vs-representation]].

**Constraint 2 -- the backend compiles its input literally (the user's, 2026-09-22):** the VSDG is an OPTIONAL
optimisation pass that outputs a NEW AST; the backend compiles whatever AST it gets very literally, in the
evaluation order the trees define -- no reordering of its own. VSDG output is fresh nodes, so they carry no
stamps unless the checker runs over that AST too (or the VSDG carries stamps across): design for it.

**Known wrinkles:** a generic body is checked once but compiled per instantiation (stamps hold type params, to be
substituted as declared types already are); the checker evaluates some expressions speculatively (overload
resolution, contextual typing trials with different `expected`), so a stamp must be the check pass's final
answer, not the last trial's; synthesized nodes the backend builds (`Identifier('$key')` in runtime helpers)
never met the checker and need their type supplied at construction.
