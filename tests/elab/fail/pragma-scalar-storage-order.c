/* expect: unsupported.pragma */
/* scalar_storage_order changes how GCC stores the members of the
   structures after it, which the frontend does not model. */
#pragma scalar_storage_order big-endian
struct S { unsigned a; } s = { 1 };
