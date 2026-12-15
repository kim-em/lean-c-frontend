/* A common symbol declared in a third file, and an extern declaration of
   one, which is not a definition. */
int counter __attribute__((common));
char aligned_buf[2] __attribute__((common));
extern int table[];
