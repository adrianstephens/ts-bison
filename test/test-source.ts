import { Source, TextPos, Rules, Rule, makeParser, makePegParser, type Parser } from '../src/tison';

type MakeParser = (spec: any) => Parser<{ start: TextPos; pos: TextPos }>;
let failed = 0;
function check(name: string, ok: boolean, detail = '') {
	console.log(`  ${ok ? 'ok  ' : 'FAIL'} ${name}${ok ? '' : ` ${detail}`}`);
	if (!ok)
		failed++;
}

// The incremental line/col tracking the lexer used to do, as the oracle for `Source`.
function reference(text: string, offset: number) {
	let line = 1, col = 1;
	for (let i = 0; i < offset; i++) {
		if (text[i] === '\n') {
			line++;
			col = 1;
		} else {
			col++;
			if (text[i] === '\t')
				col = Math.floor((col + 3) / 4) * 4;
		}
	}
	return { line, col };
}

const alphabet = ['a', 'b', ' ', '\t', '\n', '\n', '\r'];
let seed = 12345;
const rnd = (n: number) => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) % n;
let mismatches = 0;
for (let t = 0; t < 200; t++) {
	const text = Array.from({ length: rnd(60) }, () => alphabet[rnd(alphabet.length)]).join('');
	const src = new Source(text);
	for (let o = 0; o <= text.length; o++) {
		const p = new TextPos(src, o), r = reference(text, o);
		if (p.line !== r.line || p.col !== r.col)
			mismatches++;
	}
}
check('Source line/col match the incremental algorithm', mismatches === 0, `${mismatches} mismatches`);
check('tabWidth is configurable', new TextPos(new Source('\tx', 'f', 8), 1).col === 8);

const calc = {
	skip: [/\s+/],
	start: Rules(
		Rule([/[0-9]+/, '+', /[0-9]+/] as const, $ => ({ start: $.start, pos: $.pos })),
	),
};
const where = (p: TextPos) => `${p.line}:${p.col}`;
for (const [name, make] of [["lalr", makeParser as MakeParser], ["peg", makePegParser as MakeParser]] as const) {
	const parser = make(calc);
	const file = new Source('\n  12 + 3', 'a.txt');
	const r = parser.parse(file);
	check(`${name}: parse(Source) keeps the caller's Source on positions`, r.start.source === file && r.start.source.name === 'a.txt');
	check(`${name}: start position is lazy line:col`, where(r.start) === '2:3', where(r.start));
	check(`${name}: parse(string) wraps a Source`, parser.parse('7+8').start.source instanceof Source);
	let msg = '';
	try { parser.parse('1 +\n  x'); } catch (e) { msg = (e as Error).message; }
	check(`${name}: error reports line/col`, /at line 2, col 3/.test(msg), msg);
}

if (failed)
	throw new Error(`${failed} source tests failed`);
console.log('all source tests passed');
