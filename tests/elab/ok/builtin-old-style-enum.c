/* A complete enumerated type is compared with GCC's built-in's types as
   its compatible integer type: GCC 14 forgets the parameters of this
   old-style definition of abs, whose result is int's (#389 review). */
enum E { M = -1 };
enum E abs(x) int x; { return x; }
enum E abs(long);
