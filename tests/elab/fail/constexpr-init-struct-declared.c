/* expect: decl.constexpr-tag-definition -std=c23 */
/* Nor does it declare one (GCC: "declared in underspecified object
   initializer"). */
constexpr int x = (int)sizeof(struct V *);
