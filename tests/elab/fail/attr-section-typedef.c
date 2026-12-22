/* expect: attr.section-not-allowed count 2 */
/* GCC: "section attribute not allowed for" a typedef (#140), also of a
   function type and with the attribute before `typedef`. */
typedef int T __attribute__((section(".x")));
__attribute__((section(".y"))) typedef void F(void);
T t;
