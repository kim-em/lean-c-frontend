/* expect-ub: computed-goto-target */
/* goto * to the address of an object. */
int x;
int main(void) { void *p = &x; goto *p; }
