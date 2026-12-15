/* <sys/socket.h> with _GNU_SOURCE: glibc then declares the address
   parameters as transparent unions, which the frontend rejects; its own
   <sys/socket.h> selects glibc's plain declarations (struct sockaddr *),
   which have the same ABI, and keeps the declarations of __USE_GNU
   (accept4, struct mmsghdr). A socket pair, so that nothing touches the
   network. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/un.h>
#include <netinet/in.h>
#include <unistd.h>
#include <stddef.h>

int main(void) {
  int sv[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return 1;
  const char msg[] = "through a socket pair";
  if (send(sv[0], msg, sizeof msg, 0) != (ssize_t)sizeof msg) return 2;
  /* A stream may deliver the message in parts. */
  char buf[64];
  size_t got = 0;
  while (got < sizeof msg) {
    ssize_t k = recv(sv[1], buf + got, sizeof msg - got, 0);
    if (k <= 0) return 6;
    got += (size_t)k;
  }
  if (buf[sizeof msg - 1] != 0) return 7;
  printf("%zu %s\n", got, buf);
  ssize_t n;
  /* The address arguments: struct sockaddr *, as glibc's plain declarations
     take them, from a struct sockaddr_un. */
  struct sockaddr_un sun;
  socklen_t len = sizeof sun;
  memset(&sun, 0, sizeof sun);
  if (getsockname(sv[0], (struct sockaddr *)&sun, &len) != 0) return 3;
  printf("family %d, length %u\n", sun.sun_family, (unsigned)len);
  len = sizeof sun;
  if (getpeername(sv[1], (struct sockaddr *)&sun, &len) != 0) return 4;
  printf("peer family %d\n", sun.sun_family);
  /* sendto with a null address, and recvfrom with an address. */
  if (sendto(sv[1], "x", 1, 0, NULL, 0) != 1) return 5;
  len = sizeof sun;
  n = recvfrom(sv[0], buf, sizeof buf, 0, (struct sockaddr *)&sun, &len);
  if (n != 1) return 8;
  printf("recvfrom %zd %c\n", n, buf[0]);
  /* The __USE_GNU declarations are there. */
  /* accept4 on a socket that is not listening fails. */
  int r = accept4(sv[0], NULL, NULL, SOCK_CLOEXEC);
  struct mmsghdr mh;
  memset(&mh, 0, sizeof mh);
  printf("accept4 %d, mmsghdr %zu, sockaddr_in %zu\n", r, sizeof mh, sizeof(struct sockaddr_in));
  close(sv[0]);
  close(sv[1]);
  return 0;
}
