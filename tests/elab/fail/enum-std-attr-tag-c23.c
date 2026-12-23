/* expect: parse.expected -std=c23 at 5:24 count 1 */
/* As for a structure (#565): `enum [[...]] E` without an enumerator list
   only declares the tag, `enum [[...]] E : int;`. */
enum E { E0 };
enum [[gnu::unused]] E e;
