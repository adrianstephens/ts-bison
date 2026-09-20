/// <reference path="./lib.d.ts" />
import { TypedArray } from './typedarray';

// Node's `Buffer` IS a `Uint8Array` subclass, and so is this one: indexing, `length` and the byte storage
// are `TypedArray<u8>`'s, inherited rather than restated. A GLOBAL (`lib/*.ts`, not `lib/node/*`), because
// node's `Buffer` is one -- code uses it without importing anything.
//
// Only what this runtime's own callers need is implemented. `Buffer` carries a large API in node, and a
// member that is absent fails loudly at the call site, which is far better than one that quietly answers
// something else.
export class Buffer extends TypedArray<u8> {
	constructor(length: i32) {
		super(length);
	}

	// Copies, as node's does. Allocates by LENGTH and fills, rather than delegating to `TypedArray`'s own
	// `number[]` constructor: that is one of its multiple implementations, which only tison can see, so
	// `super(elements)` would not type-check against the single signature TS resolves.
	static from(array: number[]): Buffer {
		const buf = new Buffer(array.length);
		for (let i = 0; i < array.length; i++)
			buf[i] = array[i];
		return buf;
	}

	// 'latin1'/'binary' ONLY, and every other encoding throws rather than answering something else. This
	// runtime's strings are one code unit per byte (see `console.ts`), which IS latin1, so the decode is
	// the identity; 'utf8' -- node's default, hence no default here -- would need a real decoder, and
	// returning latin1 for it would silently corrupt every byte above 0x7f.
	toString(encoding?: string, start?: number, end?: number): string {
		if (encoding !== 'latin1' && encoding !== 'binary')
			throw new Error(`Buffer.toString: only 'latin1'/'binary' are supported, not '${encoding}'`);
		const from	= start ?? 0;
		const to	= end ?? this.length;
		const codes: number[] = [];
		for (let i = from; i < to; i++)
			codes.push(this[i]);
		return String.fromCodePoint(...codes);
	}
}
