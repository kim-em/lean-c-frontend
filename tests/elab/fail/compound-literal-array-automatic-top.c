/* expect: init.array */
/* An automatic array from a compound literal of its own type (#444). */
void f(void) {
  __extension__ int a[2] = (int[]){7, 8};
  (void)a;
}
