/* expect: init.flexible-member -std=c23 */
/* Empty braces after a string do not remove the string's elements (as in
   GCC, #214), so this still initialises the flexible array member, which
   needs a GNU dialect. */
struct s { int n; char d[]; };
struct s v = { .d = "abc", .d = {} };
