/* expect: unsupported.attribute gcc=-Werror */
/* On a structure GCC ignores the attribute, with a warning. */
struct s { int *p; } __attribute__((transparent_union));
