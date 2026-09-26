---
name: tison-unknown-name-diagnostic
description: TS2304 "Cannot find name" is NOT reported by the checker (an unbound read is silently `any`); what reporting it exposed in the corpus, by cause, and what is already fixed
metadata:
  type: project
  modified: 2026-09-26
---

The checker's `case 'identifier'` returns `scope.value(name) ?? T.ANY` and reports nothing, so every unbound name is a
silent `any`. That hid the `var` block-scoping bug (`c7f9f2e`). Reporting it is a few lines in that case:

    if (src) return recurse(src);
    const t = scope.value(e.name);
    if (!t && err) err(SEVERITY.ERROR, pos)`Cannot find name '${e.name}'`;   // then `any`: tsc's error type
    return t ?? T.ANY;

**Not landed**: at `ae33c59` it adds +574 tsc-clean false positives (corpus A/B), and a false positive outranks a
missed error ([[feedback-fix-prerequisites-not-workarounds]]). Land it only when that delta is ~0.

Already fixed on the way: `arguments` bound in every non-arrow body (`ae33c59`); nested parser-built identifiers
had no `pos` and crashed the reporter -- 76 files threw (`33d38c1`).

Remaining causes, 2026-09-26 (574 reports):
- **`import`** (219): `import(...)`/`import.meta` parse as a call/member on an Identifier named `import` (a reserved
  word). Needs real dynamic-import typing (`Promise<typeof module>`, `ImportMeta`); `Promise<any>` would be an any-fallback. **User to decide.**
- **Multi-file tests** (114 in 70 files): a name declared in a LATER `@filename` of a script test -- tsc has one
  global program scope across script files; the harness checks files one at a time.
- **`globalThis`** (13): tsc types it as a LIVE view of all globals (script `var`s included); a snapshot after the lib
  would still reject `globalThis.myVar`. **User to decide.**
- **Single-file gaps** (~230 in 110 files), sampled: a named function expression's own name inside its body
  (`function somefn() { return somefn; }`, recursive named lambdas); a class expression's name in its body/statics;
  ambient-module and dotted-namespace names (`Foo.Bar.foo`, `A.B.C`); a later parameter in an earlier default;
  `for (var of of of)`; a class used before its declaration statement.
- **Mislabelled tests**: some tests exist to produce TS2304 but the local corpus has no `.errors.txt` for them
  (`maximum10SpellingSuggestions.ts`), so they count as tsc-clean. Check a file's baseline before "fixing" it.

Instrument: `assistant/corpus-ab.sh`; `diff corpus-ab/{base,head}-false-positives.txt | grep "Cannot find name"`.
