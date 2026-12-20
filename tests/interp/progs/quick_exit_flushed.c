/* Output flushed by fflush(NULL) before quick_exit appears. */
#include <stdio.h>
#include <stdlib.h>
int main(void) { puts("kept"); fflush(stdout); printf("also kept\n"); fflush(NULL); quick_exit(5); }
