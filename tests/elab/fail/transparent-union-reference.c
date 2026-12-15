/* expect: unsupported.attribute */
/* On a union that is not defined here: GCC ignores it, without a warning,
   even when the definition follows. */
union u;
union __attribute__((transparent_union)) u *p;
