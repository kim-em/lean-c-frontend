int puts(const char *);
extern int counter;
extern _Thread_local int ticks;
extern _Atomic long hits;
extern const char *greeting;
extern int *third;
int add(int, int);
double half(double);
int main(void) {
  hits += 2;
  ticks = add(ticks, 1);
  puts(greeting);
  return add(counter, *third) == 43 && half(5.0) == 2.5 && hits == 2 && ticks == 8 ? 0 : 1;
}
