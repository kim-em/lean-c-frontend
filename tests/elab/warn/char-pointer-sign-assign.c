/* expect: conv.char-pointer-sign */
/* gcc: pointer targets in assignment from 'char \*' to 'byte \*' .*differ in signedness */
/* WinQuake's host.c:449 (#418): a `char *` assigned to a `byte *`, where
   `byte` is `unsigned char`. C17 6.5.16.1p1 forbids it (the pointees are
   not compatible), but GCC accepts it with -Wpointer-sign, and so does the
   frontend, converting as the cast `(byte *)` would. */
typedef unsigned char byte;
byte *host_basepal;
char *COM_LoadHunkFile(char *path);
void Host_Init(void) {
  host_basepal = COM_LoadHunkFile("gfx/palette.lmp");
  signed char *s;
  s = host_basepal;
  char *c;
  c = s;
}
