/* expect: decl.empty-struct -std=c11 count 1 */
/* The only member declares nothing; __extension__ admits it to the parser. */
struct s { __extension__ int; };
