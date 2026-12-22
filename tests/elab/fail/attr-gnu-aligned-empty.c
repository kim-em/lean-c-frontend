/* expect: attr.bad-argument -std=c23 */
/* In C23 syntax empty parentheses are omitted (GCC 14: "parentheses must
   be omitted if attribute argument list is empty"; #376). */
[[gnu::aligned()]] int x;
