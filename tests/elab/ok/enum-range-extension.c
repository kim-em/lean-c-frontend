/* lean-cfront: -std=c17 */
/* After __extension__, enumeration constants outside int are accepted
   without a diagnostic in every dialect, as GCC's -pedantic accepts them
   (and as in a system header: glibc's EPOLLET is 1u << 31). (Only
   constants outside int: GCC before 13 gives those inside int the type
   int, GCC 13 and later, and the frontend, the enumerated type.) */
__extension__ enum E { A = 0x100000000, B = 0x200000000 };
__extension__ enum { C = -0x100000000, D = 0x80000000L };
enum E e = B;
