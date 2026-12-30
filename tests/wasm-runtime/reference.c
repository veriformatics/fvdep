/* The driver over Lean's own runtime (libleanshared), as a shared object. */
#include "driver.c"

void lean_initialize_runtime_module(void);
void lean_set_panic_messages(bool);

__attribute__((visibility("default"))) void driver_start(void) {
  lean_initialize_runtime_module();
  lean_set_panic_messages(false); /* tasks run at once: nobody starts a task manager */
}
