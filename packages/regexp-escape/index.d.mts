/**
 * The text of a regular expression that matches exactly `string`: the result of `RegExp.escape` in
 * ECMA-262, 17th edition.
 *
 * @throws {TypeError} when `string` is not a string.
 */
declare function escapeStringRegexp(string: string): string;

export default escapeStringRegexp;
