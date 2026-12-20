/* lean-cfront: -std=c23 */
/* GCC ignores the GNU attributes among the specifiers of a declaration
   that declares only a tag, without counting their arguments (#376
   review). */
__attribute__((noreturn(1))) struct T;
__attribute__((section)) struct U { int a; };
