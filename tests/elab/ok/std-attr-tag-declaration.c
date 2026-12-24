/* lean-cfront: -std=c23 */
/* Standard attributes after `struct`, `union` or `enum` without a member
   list, in a declaration of the tag alone, and with one (#565);
   `__attribute__((...))` there is not so restricted. */
struct [[]] S;
union [[]] U;
enum [[]] E : int;
struct S { int x; };
struct __attribute__((unused)) S *p;
enum [[]] E : int { E0 } e = E0;
struct [[]] T { int y; } t;
