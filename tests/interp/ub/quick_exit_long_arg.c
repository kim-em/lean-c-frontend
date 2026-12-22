/* expect-ub: incompatible-call */
/* quick_exit is void (int): without a prototype, a long argument is
   undefined (C11 6.5.2.2p6). */
void quick_exit();
int main(void) { quick_exit(7L); return 1; }
