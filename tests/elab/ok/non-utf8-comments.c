/* Bytes that are not UTF-8 are accepted in comments and skipped groups, as
   GCC accepts them, in the main file and in headers (lean-c-frontend#264):
   éÿ */
// é ÿ
#include "non-utf8-comments.h"
#if 0
const char s[] = "éÿ";
int aéb = 'é';
# not a directive é
#elif 0
ÿ
#else
int x;
#endif
/* é */ int y; // ÿ
const char t[] = "Ã©\u00e9"; /* valid UTF-8 and a UCN: é */
_Static_assert(sizeof t == 5, "UTF-8 is kept");
