/*
 * O1: targeted search for A^x + B^y = C^z (one fixed order) with C^z <= N, N up to ~1e36 (128-bit).
 * Iterates over the two variables with the fewest values and tests whether the third term is a perfect power.
 * Prints every solution found, with gcd(A, B, C); a solution with gcd 1 would be a counterexample to Beal.
 *
 * Build: gcc -O3 -march=native -fopenmp -o o1_sig o1_sig.c -lm      Usage: o1_sig x y z log10N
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
    for (int i = 0; i < e; i++) { if (p > lim / b) { *over = 1; return 0; } p *= b; }
    return p;
}
/* largest r with r^k <= n, exact (n < 2^126) */
static u64 iroot(u128 n, int k) {
    long double x = powl((long double)n, 1.0L / k);
    u64 r = (u64)x;
    int ov;
    while (r > 0) { u128 p = ipow(r, k, n, &ov); if (!ov && p <= n) break; r--; }
    for (;;) { u128 p = ipow(r + 1, k, n, &ov); if (ov || p > n) break; r++; }
    return r;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static void print128(u128 v, char *buf) {
    char tmp[64]; int i = 0;
    if (v == 0) { buf[0] = '0'; buf[1] = 0; return; }
    while (v) { tmp[i++] = '0' + (int)(v % 10); v /= 10; }
    for (int j = 0; j < i; j++) buf[j] = tmp[i - 1 - j];
    buf[i] = 0;
}

int main(int argc, char **argv) {
    int x = atoi(argv[1]), y = atoi(argv[2]), z = atoi(argv[3]);
    double l10 = atof(argv[4]);
    u128 N = 1; for (int i = 0; i < (int)l10; i++) N *= 10;
    u64 RA = iroot(N, x), RB = iroot(N, y), RC = iroot(N, z);
    double t0 = omp_get_wtime();
    u64 found = 0, coprime = 0, tests = 0;
    /* choose which variable to solve for: the one with the largest range */
    int solve = (RA >= RB && RA >= RC) ? 0 : (RB >= RC ? 1 : 2);
    fprintf(stderr, "x=%d y=%d z=%d N=1e%.0f ranges A<=%" PRIu64 " B<=%" PRIu64 " C<=%" PRIu64 " solve=%c\n",
            x, y, z, l10, RA, RB, RC, "ABC"[solve]);
    if (solve == 2) {
        /* iterate A, B; C^z = A^x + B^y (<= N) */
        #pragma omp parallel for schedule(dynamic, 64) reduction(+:found, coprime, tests)
        for (u64 A = 1; A <= RA; A++) {
            int ov; u128 ax = ipow(A, x, N, &ov);
            for (u64 B = 1; B <= RB; B++) {
                u128 by = ipow(B, y, N, &ov);
                if (ov || ax + by > N) break;
                tests++;
                u128 s = ax + by; u64 C = iroot(s, z);
                if (ipow(C, z, s, &ov) == s && !ov) {
                    found++; u64 g = gcd64(gcd64(A, B), C);
                    if (g == 1) coprime++;
                    char b1[64]; print128(s, b1);
                    #pragma omp critical
                    printf("SOL %" PRIu64 "^%d + %" PRIu64 "^%d = %" PRIu64 "^%d (= %s) gcd=%" PRIu64 "\n", A, x, B, y, C, z, b1, g);
                }
            }
        }
    } else {
        /* solve for A (or B): iterate the other left variable and C; t = C^z - other^e must be a perfect power */
        int eo = (solve == 0) ? y : x, es = (solve == 0) ? x : y;
        u64 Ro = (solve == 0) ? RB : RA;
        #pragma omp parallel for schedule(dynamic, 16) reduction(+:found, coprime, tests)
        for (u64 C = 2; C <= RC; C++) {
            int ov; u128 cz = ipow(C, z, N, &ov);
            if (ov) continue;
            for (u64 O = 1; O <= Ro; O++) {
                u128 o = ipow(O, eo, cz, &ov);
                if (ov || o >= cz) break;
                tests++;
                u128 t = cz - o; u64 S = iroot(t, es);
                if (S >= 1 && ipow(S, es, t, &ov) == t && !ov) {
                    u64 A = (solve == 0) ? S : O, B = (solve == 0) ? O : S;
                    found++; u64 g = gcd64(gcd64(A, B), C);
                    if (g == 1) coprime++;
                    char b1[64]; print128(cz, b1);
                    #pragma omp critical
                    printf("SOL %" PRIu64 "^%d + %" PRIu64 "^%d = %" PRIu64 "^%d (= %s) gcd=%" PRIu64 "\n", A, x, B, y, C, z, b1, g);
                }
            }
        }
    }
    printf("DONE x=%d y=%d z=%d N=1e%.0f tests=%" PRIu64 " solutions=%" PRIu64 " coprime=%" PRIu64 " seconds=%.1f\n",
           x, y, z, l10, tests, found, coprime, omp_get_wtime() - t0);
    return 0;
}
