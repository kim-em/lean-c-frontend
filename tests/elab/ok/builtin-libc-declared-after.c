/* The library function a builtin calls, declared by the program after the
   call (#389): the declaration declares the function the call calls, as in
   GCC, at file scope, in a block, without a prototype, or with an
   assembler name, which the call then calls. */
void f(char *p, const char *q) {
  (void)__builtin_strlen(p);
  (void)__builtin_memset(p, 0, 1);
  (void)__builtin_memcmp(p, q, 1);
  (void)__builtin_strcmp(p, q);
  (void)__builtin_strcpy(p, q);
  (void)__builtin___memcpy_chk(p, q, 1, 2);
}
unsigned long strlen(const char *);
void *memset();
void g(const char *p, const char *q) {
  int strcmp(const char *, const char *);
  (void)strcmp(p, q);
}
char *strcpy(char *, const char *) __asm__("my_strcpy");
void *__memcpy_chk(void *, const void *, unsigned long, unsigned long);
int memcmp(const void *a, const void *b, unsigned long n) { return a == b && n == 0; }
