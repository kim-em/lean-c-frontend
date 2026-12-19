/* expect: profile.array-self-init at 6:17 count 1 */
/* #347 (lvcc's v1): the length of a[] is found before a is declared, so the
   initialiser's a is the outer one (GCC: 2 elements). */
int a[4];
int f(void) {
    static char a[] = { [sizeof a[0]] = 1 };
    return sizeof a;
}
int main(void) { return f(); }
