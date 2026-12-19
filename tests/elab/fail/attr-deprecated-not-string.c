/* expect: attr.bad-argument -std=c23 */
/* [[deprecated]] takes a string literal (#376). */
[[deprecated(1)]] int x;
