/* expect: attr.bad-argument */
/* format takes three arguments (#376). */
int p(const char *, ...) __attribute__((format(printf, 1)));
