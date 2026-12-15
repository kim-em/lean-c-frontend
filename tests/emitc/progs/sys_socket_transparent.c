/* glibc's <sys/socket.h> with _GNU_SOURCE, whose address parameters are
   transparent unions (__SOCKADDR_ARG, __CONST_SOCKADDR_ARG): pointers to
   struct sockaddr_in and struct sockaddr_un pass without a cast, as with
   GCC. Only a UDP socket bound to 127.0.0.1 (port 0) and a Unix domain
   socket pair: nothing listens on another interface. */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <netinet/in.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/un.h>
#include <unistd.h>

int main(void) {
  /* A socket pair: struct sockaddr_un *, uncast. */
  int sv[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return 1;
  struct sockaddr_un sun;
  socklen_t len = sizeof sun;
  memset(&sun, 0, sizeof sun);
  if (getsockname(sv[0], &sun, &len) != 0) return 2;
  printf("unix family %d, length %u\n", sun.sun_family, (unsigned)len);
  len = sizeof sun;
  if (getpeername(sv[1], &sun, &len) != 0) return 3;
  printf("peer family %d\n", sun.sun_family);
  /* accept on a socket that is not listening fails; a null address is a
     null pointer constant for the union. */
  printf("accept %d\n", accept(sv[0], NULL, NULL) == -1);
  close(sv[0]);
  close(sv[1]);

  /* A UDP socket on the loopback address: struct sockaddr_in *, uncast,
     for bind (const), getsockname, sendto (const) and recvfrom. */
  int s = socket(AF_INET, SOCK_DGRAM, 0);
  if (s < 0) return 4;
  struct sockaddr_in sin;
  memset(&sin, 0, sizeof sin);
  sin.sin_family = AF_INET;
  sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  sin.sin_port = 0;
  if (bind(s, &sin, sizeof sin) != 0) return 5;
  len = sizeof sin;
  if (getsockname(s, &sin, &len) != 0) return 6;
  printf("inet family %d, address %s, length %u\n", sin.sin_family, inet_ntoa(sin.sin_addr), (unsigned)len);
  const struct sockaddr_in *to = &sin;
  if (sendto(s, "ping", 5, 0, to, sizeof sin) != 5) return 7;
  char buf[16];
  struct sockaddr_in from;
  len = sizeof from;
  ssize_t n = recvfrom(s, buf, sizeof buf, 0, &from, &len);
  if (n != 5 || buf[4] != 0) return 8;
  printf("received %s from %s\n", buf, inet_ntoa(from.sin_addr));
  close(s);
  return 0;
}
