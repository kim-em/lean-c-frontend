/* expect-ub: computed-goto-function */
/* goto * to a label of another function (GCC: "totally unpredictable
   things happen"). */
static void *label_of_g(void) { L: return &&L; }
int main(void) { void *p = label_of_g(); goto *p; }
