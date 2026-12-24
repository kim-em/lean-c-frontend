/* Issue #580 (Codex review): the units of tag_compat_untagged_rivals_ab,
   in the other order (b.c, with two untagged structures, after a.c). */
typedef struct { int (*p)[]; } B;
int g(B *x) { return (*x->p)[2]; }
int h(B *x) { return x->p == 0; }
