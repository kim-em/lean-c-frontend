/* expect: stmt.jump-into-vm-scope -std=gnu23 */
void f(int n) { typedef int A[n]; goto L; constexpr A *p = 0; L:; }
