/* Two declarations relabelled to the same assembler name share its symbol
   (GNU, as GCC); the program has one entry for it, and keeps the other
   names apart (`sharedFunctions`, `sharedGlobals`). glibc's <stdlib.h>
   in C23 declares strtoq and strtoll, then relabels both as
   __isoc23_strtoll; the same label may also be repeated, and a later
   declaration may be named by the label. */
long long strtoq_(const char *, char **, int);
long long strtoll_(const char *, char **, int);
long long strtoq_(const char *, char **, int) __asm__("isoc23_strtoll_");
long long strtoll_(const char *, char **, int) __asm__("isoc23_strtoll_");
long long strtoll_(const char *, char **, int) __asm__("isoc23_strtoll_");
extern int oa, ob;
extern int oa __asm__("oc");
extern int ob __asm__("oc");
extern int ob;
long long isoc23_strtoll_(const char *, char **, int);
long long use(const char *s) { return strtoll_(s, 0, 10) + strtoq_(s, 0, 10) + isoc23_strtoll_(s, 0, 0) + oa + ob; }
