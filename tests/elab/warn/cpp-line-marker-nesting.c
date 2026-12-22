/* expect: cpp.line */
/* gcc: linemarker ignored due to incorrect nesting */
/* Line markers with flags 1 and 2 (#538). Flag 2 returns to the presumed
   includer only when it names that includer's file; GCC ignores any other
   (with this warning, outside a system header), and goes on in the file it
   is in. tests/cpp/agree.sh checks that both preprocessors put every token
   of this file at the same presumed file and line. */
int before;
# 7 "nowhere.c" 2
int top;
# 1 "renamed.c"
int renamed;
# 1 "vendor.h" 1 3
int in_vendor;
# 40 "elsewhere.c" 2
int still_in_vendor;
# 1 "inner.h" 1
int in_inner;
# 9 "renamed.c" 2
int still_in_inner;
# 20 "vendor.h" 2 3
int back_in_vendor;
# 30 "renamed.c" 2
int back_in_user_code;
