/* expect: decl.alignas-too-small at 4:18 */
/* `aligned` on an object may lower its alignment (#350), but `_Alignas`
   still may not (C17 6.7.5p4), even beside a lower `aligned`. */
_Alignas(4) long x __attribute__((aligned(2)));
