/* expect-ub: incompatible-call */
/* _Exit is void (int): without a prototype, a double argument is
   undefined (C11 6.5.2.2p6), checked before its value is read as an
   integer (Codex review of the restore of #392 and #412). */
void _Exit();
int main(void) { _Exit(2.5); return 1; }
