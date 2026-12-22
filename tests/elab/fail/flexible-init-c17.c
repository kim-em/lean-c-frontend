/* expect: init.flexible-member -std=c17 */
/* Initialising a flexible array member is a GNU extension (#214): in an ISO
   dialect it is an error, as with GCC's -pedantic-errors. */
struct s { int n; char d[]; };
struct s v = { 1, "ab" };
