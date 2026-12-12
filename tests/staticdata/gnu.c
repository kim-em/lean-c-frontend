/* GNU extensions in static initialisers. */
struct S { int a; char b[3]; };
struct S s1 = (struct S){ 1, "ab" };
struct S arr[2] = { (struct S){ 2 }, { 3 } };
int x = (int){ 7 };
int f(void);
void *pf = (void *)f;
void *pf2 = f;
