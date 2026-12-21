/* Only an integer constant expression with value 0, or one cast to
   `void *`, is a null pointer constant (C17 6.3.2.3p3, #494): a cast of
   one, even to its own type, is not, so `1 ? &x : e` is then a `void *`
   (6.5.15p6). (tests/interp/progs/npc_cast_cast.c also compares the
   GNU `sizeof *(1 ? &x : e)` with GCC's.) */
typedef void *V;
int x;
#define NPC(e) (_Generic(1 ? &x : (e), int *: 1, void *: 0))
#define NOT(e) (_Generic(1 ? &x : (e), int *: 1, void *: 0) == 0)
_Static_assert(NPC((void *)0), "");
_Static_assert(NPC((V)0), "");
_Static_assert(NPC((void *)(1 - 1)), "");
_Static_assert(NPC((void *const)0), "");
_Static_assert(NOT((void *)(void *)0), "");
_Static_assert(NOT((void *)((void *)0)), "");
_Static_assert(NOT((V)(V)0), "");
_Static_assert(NOT((void *)(void *)(1 - 1)), "");
_Static_assert(NOT((void *)(char *)0), "");
_Static_assert(_Generic(1 ? &x : (const void *)0, const void *: 1, default: 0), "");
