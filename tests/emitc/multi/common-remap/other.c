/* See main.c. */
struct pad { char p; };
struct pad pad_object;
struct big { int a[4]; };
struct big shared __attribute__((common));
void fill(void) { for (int i = 0; i < 4; i++) shared.a[i] = 10 + i; }
int last(void) { return shared.a[3]; }
