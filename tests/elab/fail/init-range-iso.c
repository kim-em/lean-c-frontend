/* expect: init.range -std=c17 */
int a[4] = { [0 ... 3] = 1 };
