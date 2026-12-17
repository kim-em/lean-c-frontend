/* GNU static initialisers of flexible array members (#214), under
   '__extension__' (GCC's -pedantic-errors accepts them there): a string
   literal and a byte array, in the shapes of Lean's EmitC objects, with the
   number of elements and the extent (sizeof the structure plus the
   elements) in the summary. tests/staticdata/flexible-init.c compares the
   data with GCC's, and tests/interp/progs/flexible_init.c runs them. */
typedef struct { int m_rc; unsigned m_tag; } header;
typedef struct { header m_header; unsigned long m_size, m_capacity, m_length; char m_data[]; } string_object;
typedef struct { header m_header; unsigned long m_size, m_capacity; unsigned char m_data[]; } sarray_object;
__extension__ static const string_object hello = { { 0, 249 }, 6, 6, 5, "hello" };
__extension__ static const sarray_object bytes = { .m_header = { 0, 248 }, .m_size = 3, .m_capacity = 3,
  .m_data = { 1, 2, 3 } };
__extension__ const string_object empty = { { 0, 249 }, 1, 1, 0, "" };
const void *use[] = { &hello, &bytes };
/* No element: the object is its type's size. */
const sarray_object none = { { 0, 248 }, 0, 0 };
void f(void) {
  /* A block-scope static object. */
  __extension__ static sarray_object local = { .m_data = { [3] = 7 } };
  (void)local;
}
