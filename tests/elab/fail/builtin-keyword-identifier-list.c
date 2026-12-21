/* expect: parse.expected -fpermissive */
/* Nor can an old-style parameter be named like a GCC keyword (#477,
   Codex review). */
int f(__builtin_complex) { return __builtin_complex; }
