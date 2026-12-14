/* C99 inline semantics (gnu17): an inline definition in a header that every
   unit includes; exactly one unit (impl.c) makes it external with an extern
   declaration. Calls may use the inline definition or the external one, and
   the address of the function is the external definition's in every unit. */
inline int clamp(int x, int lo, int hi) { return x < lo ? lo : x > hi ? hi : x; }
inline const char *sign_name(int x) { return x < 0 ? "neg" : x > 0 ? "pos" : "zero"; }
int (*clamp_address(void))(int, int, int);
