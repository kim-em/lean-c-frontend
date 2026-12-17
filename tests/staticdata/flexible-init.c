/* GNU static initialisers of flexible array members (#214): the object's
   extent is sizeof the structure plus the elements, as GCC lays it out (the
   symbol's size), with the elements at the member's offset, inside the
   structure's tail padding when they start there. In the shapes of Lean's
   EmitC string and byte-array objects (lean.h: lean_string_object,
   lean_sarray_object). */
#include <stddef.h>
#include <stdint.h>
typedef struct { int m_rc; unsigned m_cs_sz : 16; unsigned m_other : 8; unsigned m_tag : 8; } lean_object;
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; size_t m_length; char m_data[]; } lean_string_object;
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; uint8_t m_data[]; } lean_sarray_object;
static const lean_string_object l_hello = { .m_header = { .m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249 },
  .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hello" };
static const lean_sarray_object l_bytes = { .m_header = { 0, 0, 0, 248 }, .m_size = 3, .m_capacity = 3,
  .m_data = { 1, 2, 3 } };
const lean_string_object *use_hello = &l_hello;
const lean_sarray_object *use_bytes = &l_bytes;
/* Elements inside the tail padding, and past it. */
struct tail { int a; char c; char d[]; };
struct tail in_padding = { 1, 2, "ab" };
struct tail past = { 1, 2, "abcdefgh" };
/* Designated elements, zeros after the last one, and a wide element type. */
struct ints { long n; int v[]; };
struct ints sparse = { 6, { [5] = 6, [1] = 2 } };
struct ints trailing = { 3, { 7, 0, 0 } };
struct ints none = { 0 };
/* Addresses into the member, and of other objects in it. */
struct ptrs { int n; const char *p[]; };
struct ptrs names = { 2, { "x", l_hello.m_data + 1 } };
const char *into = past.d + 3;
/* Overrides: a later initialiser of the whole member replaces the earlier
   one, its elements and their count; empty braces override nothing; a
   designated element extends the count. */
struct chars { int n; char a[]; };
struct chars replaced = { .a = "abcde", .a = { [1] = 8 } };
struct chars kept = { .a = "abc", .a = {} };
struct chars kept_extended = { .a = "abc", .a = {}, .a[6] = 1 };
struct chars string_then_element = { .a = "abcdef", .a[1] = 9 };
struct chars braces_then_string = { .a = {}, .a = "ab" };
/* The member, with its declared incomplete type, in an expression of the
   initialiser. */
struct self { int *p; int a[]; };
struct self self = { self.a, { 1 } };
