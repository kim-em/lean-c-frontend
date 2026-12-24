/* expect: parse.expected -std=gnu23 at 6:29 count 1 */
/* Standard attributes after `struct` in a specifier without a member list
   are allowed only in a declaration of the tag alone (C23 6.7.2.1,
   6.7.2.3), as GCC 14 and 15 reject them in every dialect (#565). */
struct S { int x; };
struct [[gnu::may_alias]] S *p;
