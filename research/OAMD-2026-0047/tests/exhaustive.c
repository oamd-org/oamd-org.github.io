/* Reads connected graphs of one order (graph6, one per line, at most 9 vertices) and reports, for the
   vertex version and the edge version, which graphs have the least and the largest variance of the
   resolving time, and the least number of bad pairs among graphs with a vertex of degree >= 3.
   Build: cc -O2 -o exhaustive exhaustive.c     Use: ./exhaustive < graph7c.g6
   Lists of connected graphs: https://users.cecs.anu.edu.au/~bdm/data/graphs.html (B. D. McKay) */
#include <stdio.h>
#include <string.h>
static int n;
static double choose(int a, int b) { double r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; }
/* objects given by their distance vectors; returns the variance, *pairs = number of bad pairs */
static double variance(int m, int d[][9], int *pairs) {
  static unsigned char bad[512]; int cnt[10] = {0}, full = 1 << n;
  memset(bad, 0, full);
  for (int x = 0; x < m; x++) for (int y = x + 1; y < m; y++) {
    int e = 0; for (int s = 0; s < n; s++) if (d[x][s] == d[y][s]) e |= 1 << s;
    bad[e] = 1;                                  /* e: the set of vertices that do not separate x, y */
  }
  for (int i = 0; i < n; i++) for (int t = 0; t < full; t++) if (!(t >> i & 1) && bad[t | 1 << i]) bad[t] = 1;
  for (int t = 0; t < full; t++) if (bad[t]) cnt[__builtin_popcount(t)]++;
  *pairs = cnt[2];
  double e1 = 0, e2 = 0, before = 0;             /* M = sum of T_k over k < J, T_k geometric */
  for (int k = 0; k < n; k++) {
    double p = cnt[k] / choose(n, k), mean = (double)n / (n - k), var = (double)n * k / ((n - k) * (n - k));
    e1 += p * mean; e2 += p * (var + mean * mean + 2 * mean * before); before += mean;
  }
  return e2 - e1 * e1;
}
int main(void) {
  char s[200], name[2][2][40]; double lo[2] = {1e9, 1e9}, hi[2] = {-1, -1}, second[2] = {1e9, 1e9};
  int nlo[2] = {0}, nhi[2] = {0}, least[2] = {99, 99}; long total = 0;
  for (int v = 0; v < 2; v++) name[v][0][0] = name[v][1][0] = 0;
  while (fgets(s, 200, stdin)) {
    n = s[0] - 63; int d[9][9], de[36][9], a[36], b[36], m = 0, k = 0, deg[9] = {0}, mx = 0; total++;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) d[i][j] = i == j ? 0 : 99;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, k++) if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1) {
      d[i][j] = d[j][i] = 1; deg[i]++; deg[j]++; a[m] = i; b[m++] = j; }
    for (int l = 0; l < n; l++) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
      if (d[i][l] + d[l][j] < d[i][j]) d[i][j] = d[i][l] + d[l][j];
    for (int i = 0; i < n; i++) if (deg[i] > mx) mx = deg[i];
    for (int e = 0; e < m; e++) for (int x = 0; x < n; x++) de[e][x] = d[a[e]][x] < d[b[e]][x] ? d[a[e]][x] : d[b[e]][x];
    const char *g = mx <= 2 ? (m == n ? "cycle" : "path") : m == n * (n - 1) / 2 ? "complete" : m == n - 1 && mx == n - 1 ? "star" : "other";
    for (int v = 0; v < 2; v++) {
      int pairs; double x = v ? variance(m, de, &pairs) : variance(n, d, &pairs);
      if (mx > 2 && pairs < least[v]) least[v] = pairs;
      if (x < lo[v] - 1e-9) { second[v] = lo[v]; lo[v] = x; nlo[v] = 0; name[v][0][0] = 0; }
      else if (x > lo[v] + 1e-9 && x < second[v]) second[v] = x;
      if (x < lo[v] + 1e-9) { nlo[v]++; if (strlen(name[v][0]) < 20) { strcat(name[v][0], " "); strcat(name[v][0], g); } }
      if (x > hi[v] + 1e-9) { hi[v] = x; nhi[v] = 0; name[v][1][0] = 0; }
      if (x > hi[v] - 1e-9) { nhi[v]++; if (strlen(name[v][1]) < 20) { strcat(name[v][1], " "); strcat(name[v][1], g); } }
    }
  }
  for (int v = 0; v < 2; v++)
    printf("n=%d %-8s %6ld graphs | least %.6f by %d:%s (next %.6f) | largest %.6f by %d:%s | fewest bad pairs, degree>=3: %d\n",
      n, v ? "edges" : "vertices", total, lo[v], nlo[v], name[v][0], second[v], hi[v], nhi[v], name[v][1], least[v]);
}
