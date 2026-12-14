/* Three units: this one (first by name) defines a private struct H of its
   own; b_main.c only declares struct H, and uses it through functions of
   c_impl.c, whose struct H it means: the declarations of make and val
   connect the two. */
struct H { char pad[100]; int v; };
int other(void) { struct H h = { { 0 }, 9 }; return h.v + (int)sizeof h; }
