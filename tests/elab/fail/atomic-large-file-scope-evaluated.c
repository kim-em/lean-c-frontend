/* expect: init.not-constant count 11 */
/* Operations on objects that are not lock-free, evaluated in initializers
   at file scope: not constant, as on a lock-free object (#62); the
   unevaluated ones are accepted (tests/elab/ok/atomic-large-unevaluated.c). */
struct big { char c[32]; };
_Atomic struct big a;
struct big b;
_Atomic long double ld;
__extension__ _Atomic __int128 i;
__extension__ __int128 e;
struct big v0 = (a = b);
long double v1 = (ld = 3);
long double v2 = ld;
__extension__ __int128 v3 = __atomic_exchange_n(&i, 1, 5);
__extension__ __int128 v4 = __atomic_load_n(&i, 5);
int v5 = (__atomic_store_n(&i, 1, 5), 0);
int v6 = __atomic_compare_exchange_n(&i, &e, 1, 0, 5, 5);
int v9 = __sync_bool_compare_and_swap(&i, 1, 2);
__extension__ __int128 v10 = __sync_val_compare_and_swap(&i, 1, 2);
long double v7 = ld += 1;
int v8 = (__atomic_load(&a, &b, 5), 1);
