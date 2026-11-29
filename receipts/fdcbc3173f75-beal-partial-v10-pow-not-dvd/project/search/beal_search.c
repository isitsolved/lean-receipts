/*
 * Exhaustive search for A^x + B^y = C^z with C^z <= N.
 *
 * Mode "beal": x, y, z >= 3 (Beal's region). Every solution u + v = w with u, v, w perfect powers of exponent >= 3
 *   and w <= N is listed by value; a counterexample to Beal would be one with gcd(u, v) = 1 (then u, v, w are
 *   pairwise coprime, and so are the bases, which have the same prime factors as their powers).
 * Mode "fc": one of the three exponents may be 2, the other two >= 3 (with two exponents equal to 2 the signature
 *   is never hyperbolic). Lists the coprime solutions whose maximal exponents (p, q, r) satisfy 1/p + 1/q + 1/r < 1,
 *   i.e. the primitive solutions of the Fermat-Catalan equation in the hyperbolic case. This is the control: the ten
 *   known primitive solutions all have value < 10^15.
 *
 * Values: P = sorted distinct {b^e : b >= 1, e >= 3, b^e <= N} (1 included; its exponent counts as infinite).
 * Representations: emax(v) = largest e with v = b^e; bases are recovered from it.
 *
 * Build: gcc -O3 -march=native -fopenmp -o beal_search beal_search.c -lm
 * Usage: beal_search beal N      |   beal_search fc N
 */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

typedef struct { u64 v; int e; } PE;

static int cmp_pe(const void *a, const void *b) {
    const PE *x = a, *y = b;
    if (x->v != y->v) return x->v < y->v ? -1 : 1;
    return y->e - x->e; /* larger exponent first */
}

static u64 gcd64(u64 a, u64 b) {
    while (b) { u64 t = a % b; a = b; b = t; }
    return a;
}

static u64 isqrt64(u64 n) {
    u64 r = (u64)sqrt((double)n);
    while ((u128)r * r > n) r--;
    while ((u128)(r + 1) * (r + 1) <= n) r++;
    return r;
}

static unsigned char SQ64[64], SQ63[63], SQ65[65];
static void sq_tables(void) {
    for (int i = 0; i < 64; i++) SQ64[(i * i) % 64] = 1;
    for (int i = 0; i < 63; i++) SQ63[(i * i) % 63] = 1;
    for (int i = 0; i < 65; i++) SQ65[(i * i) % 65] = 1;
}
/* exact test; the residue filters reject about 97% of non-squares before the square root */
static int is_square(u64 n, u64 *root) {
    if (!SQ64[n & 63] || !SQ63[n % 63] || !SQ65[n % 65]) return 0;
    u64 r = isqrt64(n);
    if (r * r != n) return 0;
    *root = r;
    return 1;
}

/* largest e >= 2 with n = b^e (n >= 2); 0 if n is not a perfect power */
static int emax_any(u64 n, u64 *base) {
    if (n < 2) { *base = n; return 0; }
    for (int e = 63; e >= 2; e--) {
        u64 b = (u64)llroundl(powl((long double)n, 1.0L / e));
        for (u64 c = (b > 2 ? b - 1 : 1); c <= b + 1; c++) {
            if (c < 2) continue;
            u128 p = 1; int ok = 1;
            for (int i = 0; i < e; i++) { p *= c; if (p > n) { ok = 0; break; } }
            if (ok && p == n) { *base = c; return e; }
        }
    }
    *base = n;
    return 0;
}

static PE *P; static size_t NP;

static void build(u64 N) {
    size_t cap = 1 << 20; size_t n = 0;
    PE *a = malloc(cap * sizeof(PE));
    a[n++] = (PE){1, 1000};
    for (int e = 3; e <= 63; e++) {
        for (u64 b = 2;; b++) {
            u128 p = 1; int over = 0;
            for (int i = 0; i < e; i++) { p *= b; if (p > N) { over = 1; break; } }
            if (over) break;
            if (n == cap) { cap *= 2; a = realloc(a, cap * sizeof(PE)); }
            a[n++] = (PE){(u64)p, e};
        }
    }
    qsort(a, n, sizeof(PE), cmp_pe);
    size_t m = 0;
    for (size_t i = 0; i < n; i++)
        if (m == 0 || a[i].v != a[m - 1].v) a[m++] = a[i]; /* first one has the largest e */
    P = a; NP = m;
}

static size_t lower(u64 x) { /* first index with P[idx].v >= x */
    size_t lo = 0, hi = NP;
    while (lo < hi) { size_t mid = (lo + hi) / 2; if (P[mid].v < x) lo = mid + 1; else hi = mid; }
    return lo;
}

static void base_of(u64 v, int e, u64 *b) {
    if (v == 1) { *b = 1; return; }
    u64 c = (u64)llroundl(powl((long double)v, 1.0L / e));
    for (u64 d = (c > 2 ? c - 2 : 1); d <= c + 2; d++) {
        u128 p = 1; for (int i = 0; i < e; i++) p *= d;
        if (p == v) { *b = d; return; }
    }
    *b = 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s beal|fc N\n", argv[0]); return 2; }
    const char *mode = argv[1];
    u64 N = strtoull(argv[2], NULL, 10);
    double t0 = omp_get_wtime();
    sq_tables();
    build(N);
    fprintf(stderr, "N=%" PRIu64 " |P|=%zu (%.1fs)\n", N, NP, omp_get_wtime() - t0);

    if (!strcmp(mode, "beal")) {
        u64 total = 0, coprime = 0, pairs = 0;
        #pragma omp parallel for schedule(dynamic, 64) reduction(+:total, coprime, pairs)
        for (size_t i = 0; i < NP; i++) {
            u64 u = P[i].v;
            if (u > N - u) continue;              /* need u <= v and u + v <= N */
            size_t k = lower(u + u);
            for (size_t j = i; j < NP; j++) {
                u64 v = P[j].v;
                if (v > N - u) break;
                u64 s = u + v; pairs++;
                while (k < NP && P[k].v < s) k++;
                if (k < NP && P[k].v == s) {
                    total++;
                    u64 g = gcd64(u, v);
                    if (g == 1) {
                        coprime++;
                        #pragma omp critical
                        printf("COPRIME %" PRIu64 " + %" PRIu64 " = %" PRIu64 "\n", u, v, s);
                    }
                }
            }
        }
        printf("mode=beal N=%" PRIu64 " values=%zu pairs=%" PRIu64 " solutions=%" PRIu64 " coprime=%" PRIu64 " seconds=%.1f\n",
               N, NP, pairs, total, coprime, omp_get_wtime() - t0);
        return 0;
    }

    /* fc: (>=3, >=3, 2) via u + v square; (>=3, 2, >=3) via w - u square */
    u64 found = 0, cop_all = 0;
    #pragma omp parallel for schedule(dynamic, 64) reduction(+:found, cop_all)
    for (size_t i = 0; i < NP; i++) {
        u64 u = P[i].v;
        /* (a) u + v = r^2, u <= v */
        for (size_t j = i; j < NP; j++) {
            u64 v = P[j].v;
            if (v > N - u) break;
            u64 s = u + v, r;
            if (!is_square(s, &r)) continue;
            if (gcd64(u, v) != 1) continue;
            cop_all++;
            u64 bw; int ew = emax_any(s, &bw);
            double sm = (P[i].e >= 1000 ? 0.0 : 1.0 / P[i].e) + 1.0 / P[j].e + 1.0 / ew;
            if (sm < 1.0 - 1e-12) {
                u64 bu, bv; base_of(u, P[i].e >= 1000 ? 1 : P[i].e, &bu); base_of(v, P[j].e, &bv);
                found++;
                #pragma omp critical
                printf("FC %" PRIu64 "^%d + %" PRIu64 "^%d = %" PRIu64 "^%d   (%" PRIu64 " + %" PRIu64 " = %" PRIu64 ")\n",
                       bu, P[i].e >= 1000 ? 0 : P[i].e, bv, P[j].e, bw, ew, u, v, s);
            }
        }
        /* (b) u + r^2 = w, u < w, r^2 not a perfect power of exponent >= 3 handled in (a)/(beal) already */
        for (size_t k = i + 1; k < NP; k++) {
            u64 w = P[k].v, d = w - u, r;
            if (!is_square(d, &r)) continue;
            if (gcd64(u, d) != 1) continue;
            cop_all++;
            u64 bd; int ed = emax_any(d, &bd);
            double sm = (P[i].e >= 1000 ? 0.0 : 1.0 / P[i].e) + 1.0 / ed + 1.0 / P[k].e;
            if (sm < 1.0 - 1e-12) {
                u64 bu, bw; base_of(u, P[i].e >= 1000 ? 1 : P[i].e, &bu); base_of(w, P[k].e, &bw);
                found++;
                #pragma omp critical
                printf("FC %" PRIu64 "^%d + %" PRIu64 "^%d = %" PRIu64 "^%d   (%" PRIu64 " + %" PRIu64 " = %" PRIu64 ")\n",
                       bu, P[i].e >= 1000 ? 0 : P[i].e, bd, ed, bw, P[k].e, u, d, w);
            }
        }
    }
    printf("mode=fc N=%" PRIu64 " values=%zu coprime_with_one_square=%" PRIu64 " hyperbolic=%" PRIu64 " seconds=%.1f\n",
           N, NP, cop_all, found, omp_get_wtime() - t0);
    return 0;
}
