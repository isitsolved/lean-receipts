/*
 * O11: near misses inside one open signature.  For A^x + B^y = C^z (one order) with all terms <= N <= 10^36 and
 * gcd(P, Q) = 1, take every pair (P, Q) of the two iterated variables (as in o7_wheel.c), form
 * V = sp*P^ep + sq*Q^eq > 0, and let d be the distance from V to the nearest es-th power (d = 0: exact solution).
 * theta = log d / log V.  Random model: es-th powers near V are spaced es*V^(1-1/es) apart, so
 * P(d <= V^t) ~ min(1, 2 V^(t - 1 + 1/es) / es).  We print observed and expected counts of pairs with theta <= t on a
 * grid of t, and the 10 closest misses.
 * Build: gcc -O3 -march=native -fopenmp -o o11_near o11_near.c -lm      Usage: o11_near x y z log10N
 */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128; typedef uint64_t u64;
static u128 ipow(u64 b, int e, u128 lim, int *ov) {
    u128 p = 1; *ov = 0;
    for (int i = 0; i < e; i++) { if (b && p > lim / b) { *ov = 1; return 0; } p *= b; }
    return p;
}
static u64 iroot(u128 n, int k) {
    if (n < 2) return (u64)n;
    long double x = powl((long double)n, 1.0L / k); u64 r = (u64)x; int ov;
    while (r > 0) { u128 p = ipow(r, k, n, &ov); if (!ov && p <= n) break; r--; }
    for (;;) { u128 p = ipow(r + 1, k, n, &ov); if (ov || p > n) break; r++; }
    return r;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
/* is n a perfect k-th power (k >= 2)? */
static int isk(u64 n, int k) { if (k < 2) return 1; u64 r = iroot((u128)n, k); int ov; return ipow(r, k, (u128)-1, &ov) == n; }

#define NT 12
static const double TS[NT] = {0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50, 0.55, 0.60};
typedef struct { double th; u64 p, q; long double d; } Miss;

int main(int argc, char **argv) {
    int ex[3] = {atoi(argv[1]), atoi(argv[2]), atoi(argv[3])};
    double l10 = atof(argv[4]);
    u128 N = 1; for (int i = 0; i < (int)l10; i++) N *= 10;
    u64 R[3]; for (int i = 0; i < 3; i++) R[i] = iroot(N, ex[i]);
    int S = 0; for (int i = 1; i < 3; i++) if (R[i] > R[S]) S = i;
    int o1 = (S + 1) % 3, o2 = (S + 2) % 3, P = R[o1] <= R[o2] ? o1 : o2, Q = (P == o1) ? o2 : o1, sp, sq;
    if (S == 2) { sp = 1; sq = 1; } else if (P == 2) { sp = 1; sq = -1; } else { sp = -1; sq = 1; }
    int ep = ex[P], eq = ex[Q], es = ex[S];
    /* trivial near misses: if P^ep (or Q^eq) is itself an es-th power, V is within Q^eq (or P^ep) of an es-th power.
       Such pairs are excluded from the counts and reported separately. */
    int kp = es / (int)gcd64(es, ep), kq = es / (int)gcd64(es, eq);
    u64 trivial = 0;
    double obs[NT] = {0}, expd[NT] = {0}; u64 pairs = 0, exact = 0;
    Miss top[10]; int ntop = 0;
    double t0 = omp_get_wtime();
    #pragma omp parallel
    {
        double lo_[NT] = {0}, le_[NT] = {0}; u64 lp = 0, lx = 0; Miss lt[10]; int ln = 0;
        #pragma omp for schedule(dynamic, 1)
        for (u64 p = 1; p <= R[P]; p++) {
            int ov; u128 pp = ipow(p, ep, N, &ov); if (ov) continue;
            for (u64 q = 1; q <= R[Q]; q++) {
                u128 qq = ipow(q, eq, N, &ov); if (ov) break;
                u128 v;
                if (sp > 0 && sq > 0) { if (pp + qq > N) break; v = pp + qq; }
                else if (sp > 0) { if (qq >= pp) break; v = pp - qq; }
                else { if (qq <= pp) continue; v = qq - pp; }
                if (gcd64(p, q) != 1) continue;
                if (isk(p, kp) || isk(q, kq)) {
                    #pragma omp atomic
                    trivial++;
                    continue;
                }
                lp++;
                u64 s = iroot(v, es);
                u128 a = ipow(s, es, (u128)-1, &ov), b = ipow(s + 1, es, (u128)-1, &ov);
                u128 d = v - a < b - v ? v - a : b - v;
                if (d == 0) { lx++; continue; }
                double lv = log((double)v), th = log((double)d) / lv;
                for (int k = 0; k < NT; k++) {
                    if (th <= TS[k]) lo_[k] += 1;
                    double pr = 2.0 * exp((TS[k] - 1.0 + 1.0 / es) * lv) / es; le_[k] += pr < 1 ? pr : 1;
                }
                Miss m = {th, p, q, (long double)d};
                if (ln < 10) lt[ln++] = m;
                else { int mx = 0; for (int z = 1; z < 10; z++) if (lt[z].th > lt[mx].th) mx = z; if (th < lt[mx].th) lt[mx] = m; }
            }
        }
        #pragma omp critical
        {
            for (int k = 0; k < NT; k++) { obs[k] += lo_[k]; expd[k] += le_[k]; }
            pairs += lp; exact += lx;
            for (int z = 0; z < ln; z++) {
                if (ntop < 10) top[ntop++] = lt[z];
                else { int mx = 0; for (int y = 1; y < 10; y++) if (top[y].th > top[mx].th) mx = y; if (lt[z].th < top[mx].th) top[mx] = lt[z]; }
            }
        }
    }
    printf("SIG x=%d y=%d z=%d N=1e%.0f coprime_pairs=%" PRIu64 " trivial_excluded=%" PRIu64 " exact=%" PRIu64
           " seconds=%.1f\n", ex[0], ex[1], ex[2], l10, pairs, trivial, exact, omp_get_wtime() - t0);
    for (int k = 0; k < NT; k++) printf("theta<=%.2f observed=%.0f expected=%.2f\n", TS[k], obs[k], expd[k]);
    for (int i = 0; i < ntop; i++) for (int j = i + 1; j < ntop; j++) if (top[j].th < top[i].th) { Miss t = top[i]; top[i] = top[j]; top[j] = t; }
    for (int i = 0; i < ntop; i++) printf("MISS theta=%.4f P=%" PRIu64 " Q=%" PRIu64 " d=%.0Lf\n", top[i].th, top[i].p, top[i].q, top[i].d);
    return 0;
}
