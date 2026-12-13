/* expect: parse.gnu-extension -std=c17 */
int a[4] = { [0 ... 3] = 1 };
