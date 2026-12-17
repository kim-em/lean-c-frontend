/* A goto out of a statement expression in an asm operand frees the VLAs it
   leaves, as from any other statement (vlaExit, #197). */
void f(int n) {
  {
    int a[n];
    asm volatile("" : : "r" (__extension__ ({ goto out; 0; })));
    a[0] = 1;
  }
out:;
}
void g(int n) {
  int x = 0;
  {
    int a[n];
    {
      int b[n];
      asm volatile("" : "=r" (x) : "r" (__extension__ ({ if (n) goto mid; 0; })), "r" (__extension__ ({ goto out; 1; })));
      b[0] = a[0];
    }
  mid:;
  }
out:
  x++;
}
