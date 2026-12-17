/* Bytes that are not UTF-8 in tokens that never reach the preprocessed
   text, and are not evaluated, are accepted, with both preprocessors
   (lean-c-frontend#264): a discarded macro argument, an unused macro and
   an #elif after a taken group. */
#define KEEP(x) 42
#define UNUSED "éÿ"
#define PICK(x) 1
int n = KEEP("é");
#if 1
int a;
#elif PICK("é")
int b;
#endif
_Thread_local int tl;
