/* expect: unsupported.attribute */
/* strlen first declared with another type than GCC's built-in's, for which
   whether GCC keeps the built-in's pure attribute is not modelled: noreturn
   is not supported then (GCC keeps it for char *, drops it for void *;
   #379). */
unsigned long strlen(void *);
__attribute__((noreturn)) unsigned long strlen(void *);
