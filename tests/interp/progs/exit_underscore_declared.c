/* _Exit(9), declared by the program itself (C11 7.1.4p2): exit status 9. */
void _Exit(int);
int main(void) { _Exit(9); return 1; }
