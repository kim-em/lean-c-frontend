/* lean-cfront: -std=c23 */
/* The standard attributes with a string argument, spelt with underscores
   (#376 review). */
[[__deprecated__("old")]] int a;
[[__nodiscard__("use it")]] int f(void);
