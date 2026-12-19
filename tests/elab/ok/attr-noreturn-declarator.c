/* GNU noreturn at the last pointer, or at the start of the parentheses,
   before the declared name appertains to the declared function, as GCC
   14 applies it (#379): each of these is noreturn. */
int *__attribute__((noreturn)) nr_pointer(void);
int **__attribute__((noreturn)) nr_pointer2(void);
int *const __attribute__((noreturn)) nr_pointer_const(void);
int (*__attribute__((noreturn)) nr_paren_pointer(void));
int (*__attribute__((noreturn)) nr_array_pointer(void))[2];
int (__attribute__((noreturn)) nr_paren)(void);
int *(__attribute__((noreturn)) (nr_nested(void)));
__attribute__((noreturn)) int nr_specifier(void), nr_specifier2(void);
