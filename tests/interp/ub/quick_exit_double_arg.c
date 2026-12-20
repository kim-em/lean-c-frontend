/* expect-ub: incompatible-call */
/* quick_exit is void (int): without a prototype, a double argument is
   undefined (C11 6.5.2.2p6), checked before its value is read as an
   integer (Codex review of the restore of #392 and #412). */
void quick_exit();
int main(void) { quick_exit(1.0); return 1; }
