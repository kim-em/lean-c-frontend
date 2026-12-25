/* A header that marks itself as a system header, with escapes of a
   character from 0x80: tests/elab/ok/system-header-escape-utf8.c. */
#pragma GCC system_header
static const char s[] = "\é";
static const char t[] = u8"a\é";
static int u = sizeof "\é";
