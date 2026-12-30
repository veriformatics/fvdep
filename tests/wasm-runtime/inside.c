/* The driver inside a WebAssembly module, behind the text of c/wasm (`lanes.mjs` calls it). With
   LANE_CHECKED the memory is check.c's. */
#define LANE(name) __attribute__((export_name(#name)))

static uint8_t lane_input[CASE_MOST];
static char lane_transcript[TEXT_ROOM];
static uint32_t lane_length, lane_found;

LANE(lane_start) void lane_start(void) { fv_memory_start(); }
LANE(lane_run) uint32_t lane_run(uint32_t seed, uint32_t at, uint32_t k) {
  size_t held = constants_n, n = case_bytes(seed, at, k, lane_input);
  fv_forget();
  lane_length = driver_run(at, lane_input, n, lane_transcript, TEXT_ROOM);
#ifdef LANE_CHECKED
  lane_found = fv_look(constants_n != held);
#else
  (void)held;
#endif
  return case_hash(lane_transcript, lane_length);
}
LANE(lane_look) uint32_t lane_look(void) { return lane_found; }
LANE(lane_text) char *lane_text(void) { return lane_transcript; }
LANE(lane_size) uint32_t lane_size(void) { return lane_length; }
LANE(lane_count) uint32_t lane_count(void) { return driver_count(); }
LANE(lane_name) const char *lane_name(uint32_t at) { return driver_name(at); }
LANE(lane_heavy) uint32_t lane_heavy(uint32_t at) { return driver_heavy(at); }
