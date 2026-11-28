/* O5: all coprime u + v = w + d with u, v, w perfect powers of exponent >= 3, |d| <= 1, w <= N.
   Prints each with maximal exponents (eu, ev, ew).  Build like o2_near.  Usage: o5_unit N */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
typedef struct { u64 v; int e; u64 b; } PE;
static int cmp(const void *a, const void *b) { const PE *x = a, *y = b; return x->v < y->v ? -1 : x->v > y->v; }
static u64 g64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
int main(int c, char **argv) {
    u64 N = strtoull(argv[1], NULL, 10);
    size_t cap = 1 << 20, n = 0; PE *P = malloc(cap * sizeof(PE));
    for (int e = 3; e <= 63; e++) for (u64 b = 2;; b++) {
        u128 p = 1; int over = 0;
        for (int i = 0; i < e; i++) { p *= b; if (p > 2 * (u128)N + 2) { over = 1; break; } }
        if (over) break;
        if (n == cap) { cap *= 2; P = realloc(P, cap * sizeof(PE)); }
        P[n++] = (PE){(u64)p, e, b};
    }
    qsort(P, n, sizeof(PE), cmp);
    size_t m = 0;   /* keep the largest exponent for each value (sorted by value; later e overwrite) */
    for (size_t i = 0; i < n; i++) { if (m && P[i].v == P[m-1].v) { if (P[i].e > P[m-1].e) P[m-1] = P[i]; } else P[m++] = P[i]; }
    n = m;
    #pragma omp parallel for schedule(dynamic, 16)
    for (size_t i = 0; i < n; i++) {
        u64 u = P[i].v; if (u > N / 2 + 1) continue;
        size_t k = i;
        for (size_t j = i; j < n; j++) {
            u64 v = P[j].v, s = u + v; if (s > N + 1) break;
            while (k < n && P[k].v < s - 1) k++;
            for (size_t q = k; q < n && P[q].v <= s + 1; q++) {
                if (P[q].v == s) continue;
                if (g64(u, v) != 1) continue; int pw = g64(u, P[q].v) == 1 && g64(v, P[q].v) == 1;
                long long d = (long long)s - (long long)P[q].v;
                #pragma omp critical
                printf(pw ? "PW " : "U %" PRIu64 "^%d + %" PRIu64 "^%d = %" PRIu64 "^%d %+lld\n", P[i].b, P[i].e, P[j].b, P[j].e, P[q].b, P[q].e, d);
            }
        }
    }
    return 0;
}
