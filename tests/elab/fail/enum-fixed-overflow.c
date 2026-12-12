/* expect: enum.overflow -std=c23 */
enum E : unsigned char { A = 255, B };
