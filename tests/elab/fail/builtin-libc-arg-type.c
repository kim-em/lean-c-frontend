/* expect: conv.int-to-pointer */
/* The arguments are converted as for the prototype: an integer is not a
   pointer (GCC: "passing argument 1 of '__builtin_strlen' makes pointer
   from integer without a cast"). */
unsigned long f(void) { return __builtin_strlen(42); }
