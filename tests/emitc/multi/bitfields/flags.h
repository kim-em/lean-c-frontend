/* A structure with bit-fields (signed, unsigned, _Bool, a zero-width
   separator) whose object one unit defines and the others modify. */
struct flags {
  unsigned ready : 1;
  signed level : 3;
  _Bool on : 1;
  unsigned : 0;
  unsigned count : 12;
  unsigned long long wide : 40;
};
extern struct flags global_flags;
void set_level(struct flags *, int);
struct flags toggled(struct flags);
