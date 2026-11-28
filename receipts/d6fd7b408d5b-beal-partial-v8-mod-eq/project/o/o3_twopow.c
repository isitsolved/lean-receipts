/*
 * O3: abc quality of triples with two perfect powers (exponent >= 3) and a free third term.
 *
 * Case A: u + v = w with u, w perfect powers, v = w - u free.   Case B: u + v = w with u, v perfect powers, w free.
 * Only coprime triples (gcd(u, v) = 1). Quality q = log w / log rad(u v w), rad(uvw) = rad(u) rad(v) rad(w).
 * A Beal counterexample would be such a triple with the free term also a perfect power and q > 1/(1/x+1/y+1/z).
 *
 * Filter: only triples that can reach q >= QMIN are factored completely (trial division by primes < 1000, then
 * Pollard rho with deterministic Miller-Rabin for 64-bit integers). Reports the top triples and counts above
 * several quality levels.
 *
 * Build: gcc -O3 -march=native -fopenmp -o o3_twopow o3_twopow.c -lm      Usage: o3_twopow N QMIN
 */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
static int is_prime(u64 n) {
    if (n < 2) return 0;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) { if (n % sp[i] == 0) return n == sp[i]; }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u64 x = powmod(sp[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { comp = 0; break; } }
        if (comp) return 0;
    }
    return 1;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static u64 rho(u64 n, u64 c) {
    u64 x = 2, y = 2, d = 1;
    while (d == 1) {
        x = (mulmod(x, x, n) + c) % n;
        y = (mulmod(y, y, n) + c) % n; y = (mulmod(y, y, n) + c) % n;
        d = gcd64(x > y ? x - y : y - x, n);
    }
    return d;
}
/* multiply into *rad the distinct prime factors of n (n has no prime factor < 1000) */
static void rad_big(u64 n, u64 *rad) {
    if (n == 1) return;
    if (is_prime(n)) { *rad *= n; return; }
    /* perfect square shortcut */
    u64 r = (u64)sqrtl((long double)n);
    while ((u128)r * r > n) r--;
    while ((u128)(r + 1) * (r + 1) <= n) r++;
    if ((u128)r * r == n) { u64 before = *rad; u64 tmp = 1; rad_big(r, &tmp); *rad = before * tmp; return; }
    u64 d = n;
    for (u64 c = 1; d == n; c++) d = rho(n, c);
    u64 r1 = 1, r2 = 1;
    rad_big(d, &r1); rad_big(n / d, &r2);
    /* combine without double counting: r1 and r2 may share primes */
    u64 g = gcd64(r1, r2);
    *rad *= r1 / g * r2;
}

static int SP[168];
static u64 radical(u64 n) {
    u64 rad = 1;
    for (int i = 0; i < 168 && (u64)SP[i] * SP[i] <= n; i++) {
        if (n % SP[i] == 0) { rad *= SP[i]; while (n % SP[i] == 0) n /= SP[i]; }
    }
    if (n > 1) {
        if (n < 1000 * 1000) rad *= n;            /* no factor < 1000 and < 10^6 -> prime */
        else rad_big(n, &rad);
    }
    return rad;
}

typedef struct { u64 v; u64 rad; int e; u64 base; } PP;
static int cmp_pp(const void *a, const void *b) {
    const PP *x = a, *y = b;
    if (x->v != y->v) return x->v < y->v ? -1 : 1;
    return y->e - x->e;
}

typedef struct { double q; u64 u, v, w; char kind; } Hit;
#define TOP 40
static Hit top[TOP]; static int ntop = 0;
static void push(double q, u64 u, u64 v, u64 w, char kind) {
    #pragma omp critical
    {
        if (ntop < TOP) { top[ntop++] = (Hit){q, u, v, w, kind}; }
        else {
            int mi = 0; for (int i = 1; i < TOP; i++) if (top[i].q < top[mi].q) mi = i;
            if (q > top[mi].q) top[mi] = (Hit){q, u, v, w, kind};
        }
    }
}

int main(int argc, char **argv) {
    u64 N = strtoull(argv[1], NULL, 10);
    double QMIN = atof(argv[2]);
    { int k = 0; for (int p = 2; k < 168; p++) { int ok = 1; for (int d = 2; d * d <= p; d++) if (p % d == 0) { ok = 0; break; }
        if (ok) SP[k++] = p; } }
    size_t cap = 1 << 16, n = 0; PP *a = malloc(cap * sizeof(PP));
    for (int e = 3; e <= 63; e++)
        for (u64 b = 2;; b++) {
            u128 p = 1; int over = 0;
            for (int i = 0; i < e; i++) { p *= b; if (p > N) { over = 1; break; } }
            if (over) break;
            if (n == cap) { cap *= 2; a = realloc(a, cap * sizeof(PP)); }
            a[n++] = (PP){(u64)p, 0, e, b};
        }
    qsort(a, n, sizeof(PP), cmp_pp);
    size_t m = 0;
    for (size_t i = 0; i < n; i++) if (m == 0 || a[i].v != a[m - 1].v) a[m++] = a[i];
    n = m;
    for (size_t i = 0; i < n; i++) a[i].rad = radical(a[i].base);
    fprintf(stderr, "N=%" PRIu64 " powers=%zu\n", N, n);
    double t0 = omp_get_wtime();
    u64 cntA[6] = {0}, cntB[6] = {0};
    const double lev[6] = {1.0, 1.1, 1.2, 1.3, 1.4, 1.5};
    u64 pairsA = 0, pairsB = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+:pairsA, pairsB)
    for (size_t i = 0; i < n; i++) {
        u64 u = a[i].v, ru = a[i].rad;
        u64 lA[6] = {0}, lB[6] = {0};
        /* case A: w = a[k] > u, v = w - u free */
        for (size_t k = i + 1; k < n; k++) {
            u64 w = a[k].v, v = w - u;
            pairsA++;
            if (gcd64(u, v) != 1) continue;
            double R0 = (double)ru * (double)a[k].rad;
            double T = pow((double)w, 1.0 / QMIN) / R0;      /* rad(v) must be <= T */
            if (T < 1) continue;
            /* small primes first */
            u64 vv = v, rv = 1;
            for (int s = 0; s < 168 && (u64)SP[s] * SP[s] <= vv; s++)
                if (vv % SP[s] == 0) { rv *= SP[s]; while (vv % SP[s] == 0) vv /= SP[s]; if ((double)rv > T) break; }
            if ((double)rv > T) continue;
            if (vv > 1) {
                if ((double)rv * 1009.0 > T && vv >= 1000) continue;
                if (vv < 1000 * 1000) rv *= vv; else rad_big(vv, &rv);
            }
            if ((double)rv > T) continue;
            double q = log((double)w) / log(R0 * (double)rv);
            for (int L = 0; L < 6; L++) if (q >= lev[L]) lA[L]++;
            if (q >= QMIN) push(q, u, v, w, 'A');
        }
        /* case B: v = a[j] >= u, w = u + v free (w <= 2N) */
        for (size_t j = i; j < n; j++) {
            u64 v = a[j].v, w = u + v;
            pairsB++;
            if (gcd64(u, v) != 1) continue;
            double R0 = (double)ru * (double)a[j].rad;
            double T = pow((double)w, 1.0 / QMIN) / R0;
            if (T < 1) continue;
            u64 ww = w, rw = 1;
            for (int s = 0; s < 168 && (u64)SP[s] * SP[s] <= ww; s++)
                if (ww % SP[s] == 0) { rw *= SP[s]; while (ww % SP[s] == 0) ww /= SP[s]; if ((double)rw > T) break; }
            if ((double)rw > T) continue;
            if (ww > 1) {
                if ((double)rw * 1009.0 > T && ww >= 1000) continue;
                if (ww < 1000 * 1000) rw *= ww; else rad_big(ww, &rw);
            }
            if ((double)rw > T) continue;
            double q = log((double)w) / log(R0 * (double)rw);
            for (int L = 0; L < 6; L++) if (q >= lev[L]) lB[L]++;
            if (q >= QMIN) push(q, u, v, w, 'B');
        }
        #pragma omp critical
        { for (int L = 0; L < 6; L++) { cntA[L] += lA[L]; cntB[L] += lB[L]; } }
    }
    printf("N=%" PRIu64 " powers=%zu pairsA=%" PRIu64 " pairsB=%" PRIu64 " seconds=%.1f\n", N, n, pairsA, pairsB,
           omp_get_wtime() - t0);
    for (int L = 0; L < 6; L++)
        printf("q>=%.1f  caseA(u,w powers)=%" PRIu64 "  caseB(u,v powers)=%" PRIu64 "\n", lev[L], cntA[L], cntB[L]);
    /* sort top by q */
    for (int i = 0; i < ntop; i++) for (int j = i + 1; j < ntop; j++) if (top[j].q > top[i].q) { Hit t = top[i]; top[i] = top[j]; top[j] = t; }
    for (int i = 0; i < ntop; i++)
        printf("TOP %c q=%.5f  %" PRIu64 " + %" PRIu64 " = %" PRIu64 "\n", top[i].kind, top[i].q, top[i].u, top[i].v, top[i].w);
    return 0;
}
