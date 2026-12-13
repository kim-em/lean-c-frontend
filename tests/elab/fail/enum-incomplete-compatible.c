/* expect: decl.conflicting-types -std=gnu17 */
/* An incomplete enum is compatible with no integer type yet. */
enum E;
void f(enum E *);
void f(unsigned int *);
enum E { A = 1 };
