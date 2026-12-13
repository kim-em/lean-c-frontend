/* expect: enum.overflow */
/* The value after the largest unsigned __int128 fits no type. */
__extension__ enum e { A = ~(unsigned __int128)0, B };
