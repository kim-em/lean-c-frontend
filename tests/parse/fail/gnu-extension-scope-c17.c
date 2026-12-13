/* expect: parse.gnu-extension -std=c17 */
/* __extension__ covers one member declaration only, as in GCC. */
struct S { __extension__ int a;; };
