/*
 * O4: Beal solutions with one small term.  A^x + B^y = C^z, gcd 1, x,y,z >= 3, with B^y <= D (default 1e12)
 * and A^x, C^z <= N (up to ~1e36).  Then C^z - A^x = B^y is a small gap between two perfect powers.
 *
 * Every pair (P, Q) of perfect powers with 0 < Q - P <= D, both <= N, where at least one has exponent >= 4,
 * is found by iterating P over all powers of exponent >= 4 and, for every exponent e >= 3, looking at the
 * nearest e-th powers above and below P.  Pairs of two cubes have gap >= 3a^2 + 3a + 1, so a <= ~5.8e5 when
 * D = 1e12; those are enumerated directly.  For each pair, the gap is tested for being a perfect power of
 * exponent >= 3, and the gcd is checked.
 *
 * Also reports a census: number of pairs of powers with gap <= D (any gap), to compare against a random model.
 *
 * Build: gcc -O3 -march=native -fopenmp -o o4_small o4_small.c -lm      Usage: o4_small log10N log10D
 */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u128 ipow(u64 b, int e, u128 lim, int *over) {
    u128 p = 1; *over = 0;
    for (int i = 0; i < e; i++) { if (b != 0 && p > lim / b) { *over = 1; return 0; } p *= b; }
    return p;
}
static u64 iroot(u128 n, int k) {
    if (n == 0) return 0;
    long double x = powl((long double)n, 1.0L / k);
    u64 r = (u64)x; int ov;
    while (r > 0) { u128 p = ipow(r, k, n, &ov); if (!ov && p <= n) break; r--; }
    for (;;) { u128 p = ipow(r + 1, k, n, &ov); if (ov || p > n) break; r++; }
    return r;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static void p128(u128 v, char *buf) {
    char t[64]; int i = 0; if (!v) { buf[0] = '0'; buf[1] = 0; return; }
    while (v) { t[i++] = '0' + (int)(v % 10); v /= 10; }
    for (int j = 0; j < i; j++) buf[j] = t[i - 1 - j]; buf[i] = 0;
}
/* if g is a perfect power with exponent >= 3, return the largest such exponent and set base; else 0 */
static int powexp(u128 g, u64 *base) {
    int best = 0;
    for (int e = 3; e <= 120; e++) {
        u64 r = iroot(g, e); if (r < 2) break;
        int ov; if (ipow(r, e, g, &ov) == g && !ov) { best = e; *base = r; }
    }
    return best;
}

static int isperf(u64 r) {     /* r = s^k for some k >= 2 */
    for (int k = 2; k <= 63; k++) {
        u64 s = iroot((u128)r, k); if (s < 2) break;
        int ov; if (ipow(s, k, r, &ov) == r && !ov) return 1;
    }
    return 0;
}
static u128 N, D;
static u64 hits = 0, sols = 0, coprime = 0;

static void check(u64 a, int ea, u64 c, int ec, u128 P, u128 Q) {   /* P = a^ea < Q = c^ec, gap Q - P */
    u128 g = Q - P;
    u64 b = 0; int eb = powexp(g, &b);
    #pragma omp atomic
    hits++;
    if (!eb) return;
    u64 gg = gcd64(gcd64(a, b), c);
    char s1[64], s2[64]; p128(P, s1); p128(Q, s2);
    #pragma omp critical
    {
        sols++; if (gg == 1) coprime++;
        printf("SOL %" PRIu64 "^%d + %" PRIu64 "^%d = %" PRIu64 "^%d  (%s + gap = %s) gcd=%" PRIu64 "\n",
               a, ea, b, eb, c, ec, s1, s2, gg);
    }
}

int main(int argc, char **argv) {
    double ln = atof(argv[1]), ld = atof(argv[2]);
    N = 1; for (int i = 0; i < (int)ln; i++) N *= 10;
    D = 1; for (int i = 0; i < (int)ld; i++) D *= 10;
    double t0 = omp_get_wtime();
    /* part 1: cube-cube pairs: (a+k)^3 - a^3 <= D, both of maximal exponent 3 */
    u64 amax = (u64)sqrt((double)D / 3.0) + 2;
    #pragma omp parallel for schedule(dynamic, 256)
    for (u64 a = 2; a <= amax; a++) {
        if (isperf(a)) continue;
        int ov; u128 P = ipow(a, 3, N, &ov); if (ov) continue;
        for (u64 c = a + 1;; c++) {
            u128 Q = ipow(c, 3, N, &ov); if (ov || Q - P > D) break;
            if (!isperf(c)) check(a, 3, c, 3, P, Q);
        }
    }
    fprintf(stderr, "cube-cube done, hits=%" PRIu64 "\n", hits);
    /* part 2: X = a^ea, a not a perfect power, ea >= 4 (so ea is the maximal exponent of X).
       Neighbours Y = r^e, r not a perfect power.  If e >= 4 take only Y above X (each pair once);
       if e == 3 take both sides. */
    for (int ea = 4; ea <= 120; ea++) {
        u64 ra = iroot(N, ea); if (ra < 2) break;
        #pragma omp parallel for schedule(dynamic, 1024)
        for (u64 a = 2; a <= ra; a++) {
            int ov; u128 P = ipow(a, ea, N, &ov); if (ov) continue;
            int aperf = -1;
            for (int e = 3; e <= 120; e++) {
                u64 r = iroot(P, e); if (r < 2) break;
                u128 lo = ipow(r, e, P, &ov);
                if (e == 3 && lo < P && P - lo <= D) {
                    if (aperf < 0) aperf = isperf(a);
                    if (!aperf && !isperf(r)) check(r, e, a, ea, lo, P);
                }
                u128 hi = ipow(r + 1, e, N, &ov);
                if (!ov && hi - P <= D) {
                    if (aperf < 0) aperf = isperf(a);
                    if (!aperf && !isperf(r + 1)) check(a, ea, r + 1, e, P, hi);
                }
            }
        }
        fprintf(stderr, "ea=%d done, hits=%" PRIu64 " sols=%" PRIu64 " t=%.0f\n", ea, hits, sols, omp_get_wtime() - t0);
    }
    printf("DONE N=1e%.0f D=1e%.0f pairs_within_D=%" PRIu64 " solutions=%" PRIu64 " coprime=%" PRIu64 " seconds=%.1f\n",
           ln, ld, hits, sols, coprime, omp_get_wtime() - t0);
    return 0;
}
