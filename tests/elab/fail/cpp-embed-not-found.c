/* expect: cpp.embed-not-found -std=c23 */
/* GCC before 15 rejects #embed itself. */
const unsigned char data[] = {
#embed "cpp-embed-not-found.nonexistent"
};
