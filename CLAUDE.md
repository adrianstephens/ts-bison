# tison

The parser generator only: `src/` is core, lalr, peg, rrule, tableCache and the `tison.ts` barrel, plus `ast.ts`/`walker.ts` (shared AST node constructors and walker types for parsers built on it). The
compiler infrastructure built on it (language front ends, VSDG, wasm back end) is `../compiler`.

The workspace rules still apply here -- in particular "Fix problems; never work around them", spelled out in
[../compiler/CLAUDE.md](../compiler/CLAUDE.md).

## Memory

Read [memory/MEMORY.md](memory/MEMORY.md) at the start of work on tison. Record new engine-specific facts
there; compiler facts go in `../compiler/memory/`. Never use the global auto-memory store for them.

## Scratch files

`tison/assistant/` (gitignored, disposable), never the workspace root.
