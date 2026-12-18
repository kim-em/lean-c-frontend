/* expect-ub: computed-goto-target */
int main(void) { void *p = 0; goto *p; }
