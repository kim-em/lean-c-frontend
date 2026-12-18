/* expect: stmt.undefined-label at 3:25 */
#pragma GCC diagnostic ignored "-Wpedantic"
int f(void) { void *p = &&missing; goto *p; L: return 0; }
