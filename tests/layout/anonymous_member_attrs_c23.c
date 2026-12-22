/* dialects: gnu23 */
/* C23 attributes before an anonymous member are ignored by GCC like GNU
   ones (lean-c-frontend#117); those after `struct` are the type's. */
struct n1 { char a; [[gnu::aligned(16)]] struct { int q; }; };
struct n2 { char a; struct [[gnu::aligned(16)]] { int q; }; };
struct n1 w1; struct n2 w2;
