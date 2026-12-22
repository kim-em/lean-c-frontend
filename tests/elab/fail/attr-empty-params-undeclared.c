/* expect: expr.undeclared at 4:39 count 1 */
/* GNU attributes alone in a parameter list are `()`, ignored, their
   arguments typed (#548). */
int f(__attribute__((aligned(32), hot(missing))));
