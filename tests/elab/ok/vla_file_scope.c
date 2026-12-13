/* lean-cfront: -std=c17 */
/* At file scope, a variably modified type name whose bounds are not
   evaluated (C11 6.7.6.2p2 constrains the identifiers declared). */
int n;
_Static_assert(sizeof(int (*)[n]) == sizeof(void *), "pointer size");
_Static_assert(_Alignof(int [n]) == _Alignof(int), "element alignment");
