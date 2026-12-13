/* expect: const.escape-out-of-range */
/* C11 6.4.4.4p9: an escape must fit the unsigned type of char16_t. */
int x = u'\x10000';
