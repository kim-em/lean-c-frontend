/* A compound literal in the argument of a GNU attribute before the tag of
   a specifier without a body, which GCC 14 ignores after typing it, makes
   no object at file scope, as in GCC (#550): the summary lists none
   (`__compound_literal`), nor a string literal's. What the argument
   declares is in scope after it (`K`). */
struct __attribute__((aligned(sizeof((int){1})))) T *p;
struct __attribute__((hot(sizeof((int){1})))) U;
union __attribute__((unused((long){2}))) V *q;
enum E { E0 };
enum __attribute__((unused((long){2}, "abc", (char *){"x"}))) E *r;
struct __attribute__((aligned(sizeof(enum { K = sizeof((int){3}) })))) W *s;
int k = K;
void f(void) { struct __attribute__((unused((int){1}))) T *lp; (void)lp; }
