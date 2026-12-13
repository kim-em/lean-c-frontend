/* Static data whose bytes depend on the target: the signedness of plain
   char and of wchar_t, the va_list and long double layouts, and the
   alignment effect of unnamed bit-fields (checked for both targets). */
#include <stdarg.h>
#include <stddef.h>
int char_signed = (char)-1 < 0;
int char_200 = (char)200;
char chars[] = { -1, 200, 'a' };
int char_promoted = (char)0x80 >> 1;
int wchar_signed = (wchar_t)-1 < 0;
long wide_max = L'\xffffffff';
wchar_t wide[] = L"\xffffffff";
unsigned long va_list_size = sizeof(va_list);
unsigned long ld_layout[] = { sizeof(long double), _Alignof(long double) };
struct zw { char a; int : 0; char b; } zw = { 1, 2 };
struct un { char a; long long : 3; char b; } un = { 3, 4 };
struct zw zws[2] = { { 5, 6 }, { 7, 8 } };
unsigned long zw_layout[] = { sizeof(struct zw), _Alignof(struct zw), offsetof(struct zw, b),
                              sizeof(struct un), _Alignof(struct un) };
struct cb { char x : 3; signed char y : 3; unsigned char z : 3; } cb = { -1, -1, -1 };
int mchar = 'ab';
