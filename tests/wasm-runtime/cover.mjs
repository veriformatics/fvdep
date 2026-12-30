// The functions that an instance built with cover.c has not run yet, by name.
export const reached = (instance, into) => {
  if (!instance.cover_count) return;
  for (let i = 0; i < instance.cover_count(); i++) {
    if (!instance.cover_ran(i)) continue;
    const bytes = new Uint8Array(instance.memory.buffer), at = instance.cover_name(i);
    into.add(new TextDecoder().decode(bytes.subarray(at, bytes.indexOf(0, at))));
  }
};
