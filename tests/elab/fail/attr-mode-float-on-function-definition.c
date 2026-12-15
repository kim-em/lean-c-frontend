/* expect: attr.mode-type */
/* `mode` on a function definition applies to the function, not its return
   type, as on a declaration: GCC rejects a floating mode there. */
__attribute__((mode(SF))) double f(void) { return 0.1; }
