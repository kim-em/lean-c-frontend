/* `_Exit`, declared by the program itself (C11 7.1.4p2) and used only in
   a static initialiser that constant folding removes it from: it is a name
   of the standard library, which the implementation provides, so the
   program links (Codex review of the restore of #392 and #412: the link
   check rejected it; `quick_exit` passed). */
void _Exit(int);
void quick_exit(int);
int main(void) {
  static int x = 0 && _Exit, y = 0 && quick_exit;
  return x + y + 4;
}
