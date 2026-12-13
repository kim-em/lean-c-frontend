/* expect: parse.gnu-extension -std=c11 */
void f(int x) { switch (x) { case 1 ... 3: break; } }
