## Scope

`tison/` is the parser generator only (`src/`: core, lalr, peg, rrule, tableCache, tison) plus `ast.ts` and `walker.ts` -- the shared AST node constructors and generic walker types that parsers built on tison use (exported as `@isopodlabs/tison/ast` / `/walker`). The compiler
infrastructure built on it — TS/JS/C++/Python front ends, the VSDG middle end, the wasm back end, and the
self-hosting work — moved to `../compiler` (2026-09-30); its memories are in `../compiler/memory/MEMORY.md`.

## Engine and parsers

- [cloud-agent deps](tison_cloud_agent_deps.md) — no devDependencies on purpose; a standalone clone needs `npm install --no-save` first
- [tison project](tison_project.md) — **start here**: architecture facts (LALR(1) by default, silent shift-default), forceFork, the grammar-restructuring verification recipe
- [table cache](tison_table_cache.md) — `.tables-cache/*.tables`: binary, no JSON, keyed by grammar-source mtimes + a grammar digest; ts-parser/cpp-parser must list the second module
- [debugging technique](tison_debugging_technique.md) — root-cause wrong-parses via table/state dumps; turning a missing transition into a forkable conflict
- [PEG back end](tison_peg_backend.md) — src/peg.ts over the same GrammarSpec; design limits, and why reusing an LR grammar as a PEG is a real porting job
- [Manual() terminal primitive](tison_manual_terminal_primitive.md) — hand-parsed-island escape hatch + `Parser.parsePrefix()`
- [precedence resolution](tison_precedence_resolution.md) — rule-vs-rule prec, the object-vs-named bug fixed at `87a809b`, and the **OneOf default-shift defect still open** (don't fix it with termOneOf)
- [SCAD port](tison_scad_port.md) — OpenSCAD parser.y → `scad_parser.ts` (now removed from tison; see note): its entry point, the three tison traps it hit (inline-action numbering, `precedence:` levels or a silent GLR fork, a commented-out `/* empty */`), and the OpenSCAD lexer facts verified against lexer.l
