/* lean-cfront: -std=c23 */
/* Where C23 attributes may follow a declarator's parts (#389): after its
   identifier, inside parentheses, and after an array or function suffix,
   also of a parenthesised declarator; then GNU attributes. */
int a [[gnu::unused]];
int (b [[gnu::unused]]);
int (c)[2] [[gnu::unused]];
int (*d)[3] [[gnu::unused]];
void (e)(void) [[gnu::unused]];
int * [[gnu::unused]] f;
int g [[gnu::unused]] __attribute__((unused));
struct s { int m [[gnu::unused]] : 3; };
