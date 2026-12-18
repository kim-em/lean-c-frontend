/* expect-ub: computed-goto-target */
/* goto * to an address next to a label's. */
int main(void) { void *p = (char *)&&L + 1; goto *p; L: return 0; }
