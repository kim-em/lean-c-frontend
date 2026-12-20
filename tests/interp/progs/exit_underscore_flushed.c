/* Output flushed by fflush(stdout) before _Exit appears. */
#include <stdio.h>
#include <stdlib.h>
int main(void) { printf("kept\n"); fflush(stdout); _Exit(6); }
