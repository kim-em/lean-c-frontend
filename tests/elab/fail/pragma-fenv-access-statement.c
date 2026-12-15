/* expect: pragma.fenv-access-placement ub at 7:1 count 1 */
/* #pragma STDC FENV_ACCESS inside a statement that is not a compound
   statement (C11 7.6.1p2) is diagnosed by the parser, which places the
   pragma; the pragma is dropped. */
int h(int c) {
  if (c)
#pragma STDC FENV_ACCESS ON
    return 1;
  return 0;
}
