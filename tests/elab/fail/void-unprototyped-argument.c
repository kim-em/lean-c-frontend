/* expect: expr.void-argument */
/* An argument to an unprototyped function passes a value (C11 6.5.2.2p4). */
void h();
void g(void) { h((void)0); }
