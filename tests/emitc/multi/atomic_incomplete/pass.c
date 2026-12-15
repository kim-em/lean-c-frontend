/* An atomic type of a structure this unit never completes (its size and
   alignment are 0 here), which the linker gives the layout of main.c's
   definition. */
struct S;
static _Atomic struct S *last;
_Atomic struct S *pass(_Atomic struct S *p) { last = p; return p; }
_Atomic struct S *previous(void) { return last; }
