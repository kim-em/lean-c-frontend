/* Jumps around a typedef of variably modified type that sets no bound of
   its own (#150): out of its scope, and within it, are allowed; only a jump
   into it is not (tests/elab/fail/vm-goto-into-typedef-alias.c). */
int f(int n) {
  typedef int Row[n];
  int k = 0;
back:
  if (k > 1)
    goto out;
  {
    typedef Row Alias;
    k++;
    if (k == 1)
      goto inner;
    goto back;
  inner:
    k += (int)sizeof(Alias) - (int)sizeof(Row);
    goto back;
  }
out:
  return k;
}
int g(int n, int k) {
  typedef int Row[n];
  switch (k) {
  case 0: {
    typedef Row *P;
    return (int)sizeof(*(P)0);
  }
  case 1:
    return 1;
  }
  return 0;
}
