/* expect: decl.incomplete-member at 4:19 */
/* An enum declared but not defined has no width or signedness yet. */
enum E;
struct s { enum E e : 3; };
