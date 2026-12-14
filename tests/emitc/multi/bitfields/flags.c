#include "flags.h"
struct flags global_flags = { .ready = 1, .level = -2, .count = 4095, .wide = 0xffffffffffULL };
void set_level(struct flags *f, int v) { f->level = v; f->count -= 1; }
struct flags toggled(struct flags f) { f.on = !f.on; f.ready ^= 1; f.wide += 1; return f; }
