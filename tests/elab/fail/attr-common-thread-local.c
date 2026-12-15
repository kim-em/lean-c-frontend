/* expect: unsupported.attribute */
/* GCC makes a thread-local common symbol; the frontend does not support
   one. */
__thread int counter __attribute__((common));
