/* expect: parse.expected -std=c17 */
/* Enumerations with a fixed underlying type are C23. */
enum E : unsigned char { A };
