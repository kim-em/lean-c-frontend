/* A static initialiser 4 conditionals deep, each condition the one before
   converted from an integer to a pointer, with a call in each unselected arm
   whose callee's type is the last of a chain of 30 __typeof__ function
   pointers, each type twice the one before as a tree: the memo of the
   integers converted to pointers compares such keys in full, and compared
   their types as trees, time exponential in the chain (#611). */
int g;
int (*f0)(int);
__typeof__(f0) (*f1)(__typeof__(f0));
__typeof__(f1) (*f2)(__typeof__(f1));
__typeof__(f2) (*f3)(__typeof__(f2));
__typeof__(f3) (*f4)(__typeof__(f3));
__typeof__(f4) (*f5)(__typeof__(f4));
__typeof__(f5) (*f6)(__typeof__(f5));
__typeof__(f6) (*f7)(__typeof__(f6));
__typeof__(f7) (*f8)(__typeof__(f7));
__typeof__(f8) (*f9)(__typeof__(f8));
__typeof__(f9) (*f10)(__typeof__(f9));
__typeof__(f10) (*f11)(__typeof__(f10));
__typeof__(f11) (*f12)(__typeof__(f11));
__typeof__(f12) (*f13)(__typeof__(f12));
__typeof__(f13) (*f14)(__typeof__(f13));
__typeof__(f14) (*f15)(__typeof__(f14));
__typeof__(f15) (*f16)(__typeof__(f15));
__typeof__(f16) (*f17)(__typeof__(f16));
__typeof__(f17) (*f18)(__typeof__(f17));
__typeof__(f18) (*f19)(__typeof__(f18));
__typeof__(f19) (*f20)(__typeof__(f19));
__typeof__(f20) (*f21)(__typeof__(f20));
__typeof__(f21) (*f22)(__typeof__(f21));
__typeof__(f22) (*f23)(__typeof__(f22));
__typeof__(f23) (*f24)(__typeof__(f23));
__typeof__(f24) (*f25)(__typeof__(f24));
__typeof__(f25) (*f26)(__typeof__(f25));
__typeof__(f26) (*f27)(__typeof__(f26));
__typeof__(f27) (*f28)(__typeof__(f27));
__typeof__(f28) (*f29)(__typeof__(f28));
__typeof__(f29) (*f30)(__typeof__(f29));
long y = ((int *)((int *)((int *)((int *)(long)&g ? (long)&g : (long)f30(f29)) ? (long)&g : (long)f30(f29)) ? (long)&g : (long)f30(f29)) ? (long)&g : (long)f30(f29));
