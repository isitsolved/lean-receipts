/*
 * O2: near misses |u + v - w| for perfect powers u, v, w of exponent >= 3 (1 excluded), gcd(u, v) = 1, w <= N.
 *
 * For every coprime pair u <= v with u + v <= N, take the nearest perfect power w to s = u + v (w != s, since exact
 * coprime solutions do not exist below 10^18) and record delta = |s - w|, theta = log(delta) / log(s).
 * Random model: perfect powers near s have density about rho(s) = sum over exponents e >= 3 of (1/e) s^(1/e - 1),
 * so P(nearest power within delta) is about 2 delta rho(s). Expected number of pairs with theta <= t is
 * E(t) = sum over pairs of min(1, 2 s^t rho(s)). The program prints observed vs expected counts for t = 0.10, ...,
 * 0.60 and the 30 closest misses by theta.
 *
 * Build: gcc -O3 -march=native -fopenmp -o o2_near o2_near.c -lm      Usage: o2_near N
 */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef struct { u64 v; int e; } PE;
static int cmp(const void *a, const void *b) { const PE *x = a, *y = b; return x->v < y->v ? -1 : x->v > y->v; }
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }

#define NT 11
static const double TS[NT] = {0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50, 0.55, 0.60};
typedef struct { double th; u64 u, v, w; } Miss;
#define TOP 30
static Miss top[TOP]; static int ntop = 0;

int main(int argc, char **argv) {
    u64 N = strtoull(argv[1], NULL, 10);
    size_t cap = 1 << 16, n = 0; PE *P = malloc(cap * sizeof(PE));
    for (int e = 3; e <= 63; e++)
        for (u64 b = 2;; b++) {
            u128 p = 1; int over = 0;
            for (int i = 0; i < e; i++) { p *= b; if (p > 2 * (u128)N) { over = 1; break; } }
            if (over) break;
            if (n == cap) { cap *= 2; P = realloc(P, cap * sizeof(PE)); }
            P[n++] = (PE){(u64)p, e};
        }
    qsort(P, n, sizeof(PE), cmp);
    size_t m = 0; for (size_t i = 0; i < n; i++) if (m == 0 || P[i].v != P[m - 1].v) P[m++] = P[i];
    n = m;
    double obs[NT] = {0}, expd[NT] = {0}; u64 pairs = 0;
    double t0 = omp_get_wtime();
    #pragma omp parallel
    {
        double lobs[NT] = {0}, lexp[NT] = {0}; u64 lp = 0;
        Miss ltop[TOP]; int lnt = 0;
        #pragma omp for schedule(dynamic, 16)
        for (size_t i = 0; i < n; i++) {
            u64 u = P[i].v;
            if (u > N / 2) continue;
            size_t k = i;                                  /* pointer to first power >= s */
            for (size_t j = i; j < n; j++) {
                u64 v = P[j].v, s = u + v;
                if (s > N) break;
                if (gcd64(u, v) != 1) continue;
                lp++;
                while (k < n && P[k].v < s) k++;
                u64 d = UINT64_MAX, w = 0;
                if (k < n && P[k].v != s) { d = P[k].v - s; w = P[k].v; }
                if (k > 0 && s - P[k - 1].v < d) { d = s - P[k - 1].v; w = P[k - 1].v; }
                if (d == 0 || w == 0) continue;
                double ls = log((double)s), th = log((double)d) / ls;
                double rho = 0;
                for (int e = 3; e <= 63; e++) { double t = exp((1.0 / e - 1.0) * ls) / e; rho += t; if (t < 1e-30) break; }
                for (int q = 0; q < NT; q++) {
                    if (th <= TS[q]) lobs[q] += 1;
                    double pr = 2.0 * exp(TS[q] * ls) * rho; lexp[q] += pr < 1 ? pr : 1;
                }
                if (lnt < TOP) ltop[lnt++] = (Miss){th, u, v, w};
                else { int mx = 0; for (int z = 1; z < TOP; z++) if (ltop[z].th > ltop[mx].th) mx = z;
                       if (th < ltop[mx].th) ltop[mx] = (Miss){th, u, v, w}; }
            }
        }
        #pragma omp critical
        {
            for (int q = 0; q < NT; q++) { obs[q] += lobs[q]; expd[q] += lexp[q]; }
            pairs += lp;
            for (int z = 0; z < lnt; z++) {
                if (ntop < TOP) top[ntop++] = ltop[z];
                else { int mx = 0; for (int y = 1; y < TOP; y++) if (top[y].th > top[mx].th) mx = y;
                       if (ltop[z].th < top[mx].th) top[mx] = ltop[z]; }
            }
        }
    }
    printf("N=%" PRIu64 " powers=%zu coprime_pairs=%" PRIu64 " seconds=%.1f\n", N, n, pairs, omp_get_wtime() - t0);
    for (int q = 0; q < NT; q++) printf("theta<=%.2f observed=%.0f expected=%.1f ratio=%.3f\n", TS[q], obs[q], expd[q], obs[q] / expd[q]);
    for (int i = 0; i < ntop; i++) for (int j = i + 1; j < ntop; j++) if (top[j].th < top[i].th) { Miss t = top[i]; top[i] = top[j]; top[j] = t; }
    for (int i = 0; i < ntop; i++) {
        long long d = (long long)(top[i].u + top[i].v) - (long long)top[i].w;
        printf("MISS theta=%.4f  %" PRIu64 " + %" PRIu64 " - %" PRIu64 " = %+lld\n", top[i].th, top[i].u, top[i].v, top[i].w, d);
    }
    return 0;
}
