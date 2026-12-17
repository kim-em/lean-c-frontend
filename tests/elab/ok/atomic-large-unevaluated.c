/* Operations on atomic objects that are not lock-free (a 32-byte structure,
   x87 long double, __int128 and a pointer member of a packed structure) in
   unevaluated operands at file scope, as GCC accepts them: only their types
   count (#62). Evaluated, they are not constant
   (tests/elab/fail/atomic-large-file-scope-evaluated.c). */
struct big { char c[32]; };
_Atomic struct big a;
struct big b;
_Atomic long double ld;
__extension__ _Atomic __int128 i;
struct __attribute__((packed)) pk { char c; int *p; } pk;
__typeof__(a = b) t1;
__typeof__(ld = 2) t2;
__typeof__(i ^= 3) t3;
unsigned long s1 = sizeof(a = b);
unsigned long s2 = sizeof(ld *= 2);
unsigned long s3 = sizeof(i++);
unsigned long s4 = __alignof__(a = b);
unsigned long s5 = sizeof(__atomic_load_n(&i, 5));
unsigned long s6 = sizeof(__atomic_exchange_n(&i, 1, 5));
unsigned long s7 = sizeof(__atomic_fetch_add(&i, 1, 5));
unsigned long s8 = sizeof(__sync_val_compare_and_swap(&i, 1, 2));
unsigned long s9 = sizeof(__sync_bool_compare_and_swap(&pk.p, 0, 0));
unsigned long s10 = sizeof(__sync_val_compare_and_swap(&pk.p, 0, 0));
unsigned long s11 = sizeof(__atomic_compare_exchange_n(&i, &t3, 1, 0, 5, 5));
unsigned long s12 = sizeof((__atomic_store_n(&i, 1, 5), 0));
unsigned long s13 = sizeof(__sync_lock_test_and_set(&i, 1));
int g1 = _Generic(a = b, struct big: 1, default: 2);
int g2 = _Generic(__sync_bool_compare_and_swap(&i, 1, 2), _Bool: 1, default: 2);
int g3 = _Generic(__sync_val_compare_and_swap(&pk.p, 0, 0), int *: 1, default: 2);
_Static_assert(sizeof(a = b) == 32, "");
_Static_assert(sizeof(__sync_val_compare_and_swap(&i, 1, 2)) == 16, "");
