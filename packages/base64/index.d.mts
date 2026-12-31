/**
 * The base64 text of `bytes` (RFC 4648, section 4), padded with `=` to a multiple of four characters.
 *
 * @throws {TypeError} when `bytes` is not a `Uint8Array`.
 */
export declare function encode(bytes: Uint8Array): string;

/**
 * The bytes of the base64 text `text` (RFC 4648, section 4), or `null` when `text` is not the base64
 * text of any bytes.
 *
 * @throws {TypeError} when `text` is not a string.
 */
export declare function decode(text: string): Uint8Array<ArrayBuffer> | null;

/** As `encode`, with the alphabet for web addresses and file names (RFC 4648, section 5). */
export declare function encodeUrl(bytes: Uint8Array): string;

/** As `decode`, with the alphabet for web addresses and file names (RFC 4648, section 5). */
export declare function decodeUrl(text: string): Uint8Array<ArrayBuffer> | null;
