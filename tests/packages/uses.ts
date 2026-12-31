type Equal<T, U> = (<V>() => V extends T ? 1 : 2) extends (<V>() => V extends U ? 1 : 2) ? true : false;
type Exact<T extends true> = T;
type Shape = [
    Exact<Equal<typeof escapeStringRegexp, (text: string) => string>>,
    Exact<Equal<keyof typeof b, 'encode' | 'decode' | 'encodeUrl' | 'decodeUrl'>>,
    Exact<Equal<typeof b.encode, (input: Uint8Array) => string>>,
    Exact<Equal<typeof b.encodeUrl, (input: Uint8Array) => string>>,
    Exact<Equal<typeof b.decode, (text: string) => Uint8Array<ArrayBuffer> | null>>,
    Exact<Equal<typeof b.decodeUrl, (text: string) => Uint8Array<ArrayBuffer> | null>>
];
const shared = new Uint8Array(new SharedArrayBuffer(3));
const encoded: string = b.encode(shared);
const decoded: Uint8Array<ArrayBuffer> | null = b.decodeUrl(b.encodeUrl(shared));
if (decoded) escapeStringRegexp(b.encode(decoded));
// @ts-expect-error a String object is not a string
escapeStringRegexp(new String('x'));
// @ts-expect-error a refusal is null
const always: Uint8Array = b.decode(encoded);
// @ts-expect-error a view of another kind is not a Uint8Array
b.encode(new Uint16Array(1));
// @ts-expect-error a bare buffer is not a Uint8Array
b.encodeUrl(shared.buffer);
// @ts-expect-error a decoder takes a string
b.decodeUrl(shared);
// @ts-expect-error argument required
b.decode();
