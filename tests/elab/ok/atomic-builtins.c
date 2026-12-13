/* GCC's __atomic and __sync builtins (GCC manual, "__atomic Builtins" and
   "__sync Builtins"), on plain and atomic objects. Objects of lock-free
   size and alignment become atomic operation nodes; others calls of the
   generic libatomic functions. */
int i;
unsigned u;
long l;
signed char sc;
_Bool b;
char flag;
int *ip;
_Atomic int ai;
struct S3 { char c[3]; } s3a, s3b, s3c;
struct P { int a, b; } pa, pb, pc;

int loads(void) {
  int r = __atomic_load_n(&i, __ATOMIC_ACQUIRE);
  r += __atomic_load_n(&ai, __ATOMIC_RELAXED);
  r += __atomic_load_n(&b, __ATOMIC_CONSUME);
  __atomic_load(&i, &r, __ATOMIC_SEQ_CST);
  __atomic_load(&pa, &pb, __ATOMIC_SEQ_CST);
  __atomic_load(&s3a, &s3b, __ATOMIC_SEQ_CST);
  /* A buffer of another type of the same size: libatomic copies the bytes. */
  float f;
  __atomic_load(&i, &f, __ATOMIC_SEQ_CST);
  return r + (int)f;
}

void stores(void) {
  __atomic_store_n(&i, 1, __ATOMIC_RELEASE);
  __atomic_store_n(&ai, 2, __ATOMIC_RELAXED);
  __atomic_store_n(&ip, 0, __ATOMIC_SEQ_CST);
  __atomic_store_n(&l, 2.5, __ATOMIC_SEQ_CST);
  __atomic_store(&pa, &pb, __ATOMIC_SEQ_CST);
  __atomic_store(&s3a, &s3b, __ATOMIC_SEQ_CST);
  __atomic_clear(&flag, __ATOMIC_RELEASE);
}

int exchanges(void) {
  int r = __atomic_exchange_n(&i, 3, __ATOMIC_ACQ_REL);
  __atomic_exchange(&pa, &pb, &pc, __ATOMIC_SEQ_CST);
  __atomic_exchange(&s3a, &s3b, &s3c, __ATOMIC_SEQ_CST);
  int e = 0;
  r += __atomic_compare_exchange_n(&i, &e, 4, 0, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE);
  r += __atomic_compare_exchange_n(&ai, &e, 4, 1, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
  r += __atomic_compare_exchange(&pa, &pb, &pc, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  r += __atomic_compare_exchange(&s3a, &s3b, &s3c, 1, __ATOMIC_ACQ_REL, __ATOMIC_CONSUME);
  r += __atomic_test_and_set(&flag, __ATOMIC_ACQUIRE);
  return r;
}

long rmw(void) {
  long r = __atomic_fetch_add(&i, 1, __ATOMIC_SEQ_CST);
  r += __atomic_fetch_sub(&u, 1, __ATOMIC_RELAXED);
  r += __atomic_fetch_and(&l, 6, __ATOMIC_ACQUIRE);
  r += __atomic_fetch_or(&sc, 1, __ATOMIC_RELEASE);
  r += __atomic_fetch_xor(&ai, 3, __ATOMIC_ACQ_REL);
  r += __atomic_fetch_nand(&i, 5, __ATOMIC_SEQ_CST);
  r += __atomic_add_fetch(&i, 1, __ATOMIC_SEQ_CST);
  r += __atomic_sub_fetch(&u, 1, __ATOMIC_SEQ_CST);
  r += __atomic_and_fetch(&l, 1, __ATOMIC_SEQ_CST);
  r += __atomic_or_fetch(&sc, 1, __ATOMIC_SEQ_CST);
  r += __atomic_xor_fetch(&i, 1, __ATOMIC_SEQ_CST);
  r += __atomic_nand_fetch(&i, 1, __ATOMIC_SEQ_CST);
  /* On a pointer, a byte offset. */
  r += *__atomic_fetch_add(&ip, 4, __ATOMIC_SEQ_CST);
  r += *__atomic_sub_fetch(&ip, 4, __ATOMIC_SEQ_CST);
  return r;
}

int fences(int order) {
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  __atomic_signal_fence(__ATOMIC_ACQUIRE);
  /* A memory order that is not a constant counts as seq_cst for a fence,
     and is passed to libatomic for a load. */
  __atomic_thread_fence(order);
  return __atomic_load_n(&i, order);
}

/* Lock-freedom is a constant, except for an object that may not be
   lock-free, which libatomic decides on. */
int lockfree(void) {
  return __atomic_always_lock_free(8, 0) + !__atomic_always_lock_free(16, 0) +
    !__atomic_always_lock_free(4, (struct S3 *)0 + 1) +
    __atomic_is_lock_free(sizeof i, &i) + __atomic_is_lock_free(sizeof s3a, &s3a);
}

int sync(void) {
  int r = __sync_fetch_and_add(&i, 1);
  r += __sync_fetch_and_sub(&i, 1);
  r += __sync_fetch_and_or(&i, 1);
  r += __sync_fetch_and_and(&i, 1);
  r += __sync_fetch_and_xor(&i, 1);
  r += __sync_fetch_and_nand(&i, 1);
  r += __sync_add_and_fetch(&i, 1);
  r += __sync_sub_and_fetch(&i, 1);
  r += __sync_or_and_fetch(&i, 1);
  r += __sync_and_and_fetch(&i, 1);
  r += __sync_xor_and_fetch(&i, 1);
  r += __sync_nand_and_fetch(&i, 1);
  r += __sync_bool_compare_and_swap(&i, 1, 2);
  r += __sync_val_compare_and_swap(&i, 2, 3);
  r += __sync_lock_test_and_set(&i, 1);
  __sync_lock_release(&i);
  __sync_synchronize();
  return r;
}
