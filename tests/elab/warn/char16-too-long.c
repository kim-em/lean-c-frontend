/* expect: const.char-too-long */
/* gcc: character constant too long for its type|multi-character literal cannot have an encoding prefix */
int c = u'ab';
