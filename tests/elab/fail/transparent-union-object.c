/* expect: unsupported.attribute gcc=-Werror */
/* On an object GCC ignores the attribute, with a warning. */
union u { int *p; } x __attribute__((transparent_union));
