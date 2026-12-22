/* GCC: calls the header's definition, which copies nothing; returns 0.
   lean-c-frontend: lowers the call to the memcpy builtin; returns 1. */
# 1 "vendor.h" 1 3
static void *__builtin_memcpy(void *d, const void *s, unsigned long n) { return d; }
# 1 "demo.c" 2
int main(void) { char a = 1, b = 0; __builtin_memcpy(&b, &a, 1); return b; }
