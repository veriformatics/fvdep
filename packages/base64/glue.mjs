function encode(bytes) {
  return call("base64.encode", bytes);
}

function decode(text) {
  return call("base64.decode", text);
}

function encodeUrl(bytes) {
  return call("base64.encode_url", bytes);
}

function decodeUrl(text) {
  return call("base64.decode_url", text);
}

export { encode, decode, encodeUrl, decodeUrl };
