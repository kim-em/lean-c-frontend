/* quick_exit with no at_quick_exit handlers is _Exit: status 260 is 4. */
#include <stdlib.h>
int main(void) { quick_exit(260); return 1; }
