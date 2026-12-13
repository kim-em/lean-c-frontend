/* expect: unsupported.attribute */
/* GCC 15 accepts this on x86-64; it changes which registers the callee
   preserves, so ignoring it would make calls unsafe. */
void __attribute__((no_callee_saved_registers)) f(void) {}
