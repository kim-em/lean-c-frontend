/* _Exit(-2) from <stdlib.h>: the host sees the status modulo 256, 254. */
#include <stdlib.h>
static void stop(int s) { _Exit(s); }
int main(void) { stop(-2); return 1; }
