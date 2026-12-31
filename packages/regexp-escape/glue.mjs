function escapeStringRegexp(string) {
  if (typeof string !== "string") throw new TypeError("Expected a string");
  return call("regexp.escape", string);
}

export default escapeStringRegexp;
