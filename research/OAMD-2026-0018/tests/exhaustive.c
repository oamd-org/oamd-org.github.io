/* Exhaustive search over bipartite graphs on n vertices.
   Usage: ./exhaustive n ISO G
   ISO = 1 allows isolated vertices, ISO = 0 forbids them.
   G = 0: all graphs are examined and the largest number of edges is printed for every
   domination number g >= 2, among graphs with exactly one minimum dominating set.
   G > 0: graphs with fewer than (n-G+1)^2/4 - 2 edges are skipped and only g = G is printed.
   One side has a <= n/2 vertices. Its neighbourhoods are listed in nondecreasing order, so
   every graph occurs up to renaming the vertices. */
#include <stdio.h>
#include <stdlib.h>

static int a, b, n, iso, least, best[33];
static unsigned row[16], nb[32], full;
static unsigned long long examined;

/* is there a dominating set with at most k more vertices? */
static int dominated(int k, unsigned reached) {
    if (reached == full) return 1;
    if (!k) return 0;
    for (unsigned c = nb[__builtin_ctz(full & ~reached)]; c; c &= c - 1)
        if (dominated(k - 1, reached | nb[__builtin_ctz(c)])) return 1;
    return 0;
}

/* number of dominating sets with exactly k further vertices, counted up to 2 */
static int count(int start, int k, unsigned reached) {
    if (!k) return reached == full;
    int c = 0;
    for (int v = start; v + k <= n && c < 2; v++) c += count(v + 1, k - 1, reached | nb[v]);
    return c;
}

static void examine(int edges) {
    examined++;
    int g = 2;
    while (g <= n && edges <= best[g]) g++;
    if (g > n) return;
    for (int i = 0; i < n; i++) nb[i] = 1u << i;
    for (int i = 0; i < a; i++)
        for (int j = 0; j < b; j++)
            if (row[i] >> j & 1) { nb[i] |= 1u << (a + j); nb[a + j] |= 1u << i; }
    if (!iso)
        for (int i = 0; i < n; i++) if (!(nb[i] & (nb[i] - 1))) return;
    if (dominated(g - 1, 0)) return;
    while (!dominated(g, 0)) g++;
    if (edges > best[g] && count(0, g, 0) == 1) best[g] = edges;
}

static void build(int i, unsigned from, int edges) {
    if (edges + (a - i) * b < least) return;
    if (i == a) { examine(edges); return; }
    for (unsigned m = from; m < 1u << b; m++) {
        row[i] = m;
        build(i + 1, m, edges + __builtin_popcount(m));
    }
}

int main(int argc, char **argv) {
    if (argc != 4) return 1;
    n = atoi(argv[1]); iso = atoi(argv[2]);
    int only = atoi(argv[3]);
    least = only ? (n - only + 1) * (n - only + 1) / 4 - 2 : 0;
    full = (1u << n) - 1;
    for (int g = 0; g < 33; g++) best[g] = -1;
    for (a = 1; a <= n / 2; a++) { b = n - a; build(0, 0, 0); }
    printf("n=%d %s:", n, iso ? "isolated vertices allowed" : "no isolated vertices");
    for (int g = 2; g <= n; g++)
        if ((!only || g == only) && best[g] >= 0)
            printf("  g=%d max=%d bound=%d", g, best[g], (n - g + 1) * (n - g + 1) / 4);
    printf("  (%llu graphs)\n", examined);
    return 0;
}
