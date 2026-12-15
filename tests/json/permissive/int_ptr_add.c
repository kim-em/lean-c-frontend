/* Integer += pointer under -fpermissive (#91): the intPtrAddAssign node,
   and atomicRMW with intPtrAdd on an atomic integer (tests/json/run.sh
   encodes this directory with -fpermissive). */
int arr[4];
_Atomic long at;
_Bool flag;
long f(long x) {
  x += arr;
  flag += arr;
  at += arr;
  return x;
}
