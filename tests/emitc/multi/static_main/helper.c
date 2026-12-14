/* A static function named main in a helper unit: the program starts at the
   external main of start.c. */
static int main(void) { return 3; }
int helper(void) { return main(); }
