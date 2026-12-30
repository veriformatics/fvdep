/* The runtime of c/wasm on this machine, under the sanitizers, against Lean's own runtime.

     lane <reference.so> cases <seed> <n> [<operation>]    n cases of each operation; after each
                                                           operation: no block is lost
     lane <reference.so> hashes <seed> <n> <file>          the reference's numbers for other builds
     lane <reference.so> show <seed> <operation> <k>       both transcripts of one case
     lane <reference.so> files <file>…                     inputs of the fuzzer: operation, bytes
     lane <reference.so> seeds <seed> <directory>          first inputs for it, one of each operation  */
#include "both.c"
#include <sanitizer/lsan_interface.h>

/* Lean's runtime keeps the digits of its big numbers where the leak checker does not look. */
const char *__lsan_default_suppressions(void) { return "leak:libleanshared.so\n"; }
const char *__lsan_default_options(void) { return "print_suppressions=0"; }

static unsigned lane_cases(unsigned at, unsigned n) { return driver_heavy(at) ? (n + 99) / 100 : n; }
static unsigned lane_operation(const char *name) {
  for (unsigned i = 0; i < driver_count(); i++)
    if (!strcmp(driver_name(i), name)) return i;
  both_die("no such operation");
}

static uint8_t lane_bytes[1 << 16];

static int lane_all(uint32_t seed, unsigned n, const char *only) {
  unsigned from = only ? lane_operation(only) : 0, to = only ? from + 1 : driver_count();
  unsigned failed = 0, ran = 0;
  for (unsigned at = from; at < to; at++) {
    for (unsigned k = 0; k < lane_cases(at, n); k++, ran++)
      if (!both_equal(at, lane_bytes, case_bytes(seed, at, k, lane_bytes))) {
        printf("FAIL %s: case %u of seed %u differs\n", driver_name(at), k, seed);
        failed++;
        break;
      }
    if (__lsan_do_recoverable_leak_check()) {
      printf("FAIL %s: blocks are lost\n", driver_name(at));
      failed++;
    }
  }
  printf("lane: %u operations, %u cases, %u failed\n", to - from, ran, failed);
  return failed > 0;
}
static int lane_hashes(uint32_t seed, unsigned n, const char *path) {
  FILE *f = fopen(path, "wb");
  if (!f) both_die("the file cannot be written");
  for (unsigned at = 0; at < driver_count(); at++)
    for (unsigned k = 0; k < lane_cases(at, n); k++) {
      size_t size = case_bytes(seed, at, k, lane_bytes);
      uint32_t h = case_hash(text_theirs, theirs.run(at, lane_bytes, size, text_theirs, TEXT_ROOM));
      fwrite(&h, sizeof h, 1, f);
    }
  return fclose(f) ? 2 : 0;
}
static int lane_show(uint32_t seed, const char *operation, unsigned k) {
  unsigned at = lane_operation(operation);
  size_t n = case_bytes(seed, at, k, lane_bytes);
  text_theirs[theirs.run(at, lane_bytes, n, text_theirs, TEXT_ROOM)] = 0;
  printf("Lean's:  %s\n", text_theirs);
  text_ours[driver_run(at, lane_bytes, n, text_ours, TEXT_ROOM)] = 0;
  printf("fvdep's: %s\n", text_ours);
  return 0;
}
static int lane_files(int n, char **paths) {
  unsigned failed = 0;
  for (int i = 0; i < n; i++) {
    FILE *f = fopen(paths[i], "rb");
    if (!f) both_die("an input cannot be read");
    size_t size = fread(lane_bytes, 1, sizeof lane_bytes, f);
    fclose(f);
    if (size && !both_equal(lane_bytes[0] % driver_count(), lane_bytes + 1, size - 1)) {
      printf("FAIL input %s differs\n", paths[i]);
      failed++;
    }
  }
  if (__lsan_do_recoverable_leak_check()) {
    printf("FAIL: blocks are lost\n");
    failed++;
  }
  printf("lane: %d inputs, %u failed\n", n, failed);
  return failed > 0;
}

static int lane_seeds(uint32_t seed, const char *directory) {
  char path[4096];
  for (unsigned at = 0; at < driver_count(); at++) {
    if (driver_heavy(at)) continue;
    snprintf(path, sizeof path, "%s/%s", directory, driver_name(at));
    FILE *f = fopen(path, "wb");
    if (!f) both_die("a seed cannot be written");
    size_t n = case_bytes(seed, at, 0, lane_bytes);
    fputc((int)at, f);
    fwrite(lane_bytes, 1, n < 160 ? n : 160, f);
    if (fclose(f)) both_die("a seed cannot be written");
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 4) both_die("see the head of lane.c");
  setvbuf(stdout, 0, _IOLBF, 0);
  both_open(argv[1]);
  const char *what = argv[2];
  if (!strcmp(what, "files")) return lane_files(argc - 3, argv + 3);
  uint32_t seed = (uint32_t)strtoul(argv[3], 0, 10);
  if (!strcmp(what, "cases") && argc >= 5)
    return lane_all(seed, (unsigned)strtoul(argv[4], 0, 10), argc > 5 ? argv[5] : 0);
  if (!strcmp(what, "hashes") && argc == 6)
    return lane_hashes(seed, (unsigned)strtoul(argv[4], 0, 10), argv[5]);
  if (!strcmp(what, "seeds") && argc == 5) return lane_seeds(seed, argv[4]);
  if (!strcmp(what, "show") && argc == 6)
    return lane_show(seed, argv[4], (unsigned)strtoul(argv[5], 0, 10));
  both_die("see the head of lane.c");
}
