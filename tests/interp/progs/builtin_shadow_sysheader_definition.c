/* GCC calls the header's definition, which copies nothing, and returns 0;
   so does lean-c-frontend (#477; it used to lower the call to the memcpy
   builtin, and return 1).
   The definition is in a system header and the call is not: the marker
   after the definition has neither flag 3 nor flag 2 (which GCC ignores
   unless it names this file's path as given to the compiler, #538). */
# 1 "vendor.h" 1 3
static void *__builtin_memcpy(void *d, const void *s, unsigned long n) { return d; }
# 1 "demo.c"
int main(void) { char a = 1, b = 0; __builtin_memcpy(&b, &a, 1); return b; }
