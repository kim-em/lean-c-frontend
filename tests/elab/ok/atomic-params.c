/* Atomic parameters and the default argument promotions (#159): an atomic
   type is unchanged by them exactly when its base is, as GCC reads it, so
   these are compatible with the unprototyped declarations. */
int f();
int f(_Atomic int);
int f2();
int f2(_Atomic double);
int f3(_Atomic long);
int f3();
