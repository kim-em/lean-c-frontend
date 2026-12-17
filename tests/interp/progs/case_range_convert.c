/* GNU case ranges: the endpoints are converted to the promoted type of the
   controlling expression before the range is tested for emptiness (#92). */
int f(unsigned x) {
  switch (x) {
  case 4294967296UL ... 1: return 1;
  case 4294967298UL ... 4294967299UL: return 3;
  }
  return 2;
}
int main(void) { return f(0) * 10 + f(3); }
