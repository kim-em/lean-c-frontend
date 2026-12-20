/* expect: attr.bad-argument -std=c23 */
/* [[deprecated()]]: GCC 14 rejects the empty parentheses (#376). */
[[deprecated()]] int x;
