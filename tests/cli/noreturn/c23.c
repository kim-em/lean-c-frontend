/* lean-cfront: -std=c23 */
/* As gnu17.c (#379), with the C23 attribute syntax. */
/* noreturn: */
/* returning: strdup */
[[gnu::pure, gnu::noreturn]] int rt_c23(void);
[[gnu::noreturn, gnu::pure]] int nr_c23(void);
/* GCC applies the C23 attributes at the start of a declaration last. */
[[gnu::pure]] __attribute__((noreturn)) int nr_c23_last(void);
int nr_name [[gnu::noreturn]] (void);
int rt_name [[gnu::pure]] (void) __attribute__((noreturn));
/* After the parameters, the specifiers or a pointer, they appertain to a
   type. */
int rt_function_type(void) [[gnu::noreturn]];
int [[gnu::noreturn]] rt_specifier_type(void);
int *[[gnu::noreturn]] rt_pointer_type(void);
int rt_std_type(void) [[noreturn]];
/* The standard noreturn applies whatever comes first. */
[[noreturn]] int nr_std(void) __attribute__((pure));
int nr_std_later(void) __attribute__((pure));
[[_Noreturn]] int nr_std_later(void);
[[__noreturn__]] void nr_std_spelled(void);
/* strdup is a built-in function in C23 (and the GNU dialects). */
__attribute__((noreturn)) char *strdup(const char *);
