/*
 * O7: wheel-sieved search for A^x + B^y = C^z (one fixed order of the exponents) with C^z <= N = 10^L.
 * L is real and may exceed 38: the program never forms the big numbers; it only works with residues.
 *
 * The variable S with the largest range is solved for.  The other two are iterated: P (smaller range, outer loop)
 * and Q (inner).  With signs sp, sq in {+1, -1}:  S^es = sp * P^ep + sq * Q^eq.
 *
 * Filter.  For each modulus m let R_m = { s^es mod m : 0 <= s < m } be the COMPLETE set of es-th power residues.
 * If (P, Q) belongs to a solution then sp*P^ep + sq*Q^eq mod m lies in R_m for every m.  So:
 *   - Wheel: M1 is a product of small moduli (<= 65536).  For the current P we list the classes q1 = Q mod M1 that
 *     pass modulo M1, and visit only Q in those classes (about 1-2% of all Q for es = 3).
 *   - Each visited Q is then tested modulo K further moduli m_1..m_K (each rejects about 2/3 of the rest for es = 3).
 * Pairs (P, Q) that pass everything are written to the candidate file and checked exactly, with big integers, by
 * o7_check.py.  Since R_m is complete, the filter cannot reject a true solution; the exact check removes the rest.
 *
 * Build: gcc -O3 -march=native -fopenmp -o o7_wheel o7_wheel.c -lm
 * Usage: o7_wheel x y z L candfile
 */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;

static u64 powmod(u64 b, int e, u64 m) { u64 r = 1 % m; b %= m; for (int i = 0; i < e; i++) r = r * b % m; return r; }
static int isprime(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }

/* residue bitmap of es-th powers mod m (complete set) */
static u8 *resmap(u64 m, int e, u64 *count) {
    u8 *r = calloc(m, 1); u64 c = 0;
    for (u64 s = 0; s < m; s++) { u64 v = powmod(s, e, m); if (!r[v]) { r[v] = 1; c++; } }
    if (count) *count = c;
    return r;
}

#define MAXK 24
static int ex[3], S, P, Q, sp, sq, ep, eq, es, K;
static u64 M1, mi[MAXK], off[MAXK], passlen;
static u8 *res1, *resi[MAXK];
static u32 *pq1s, *pqis[MAXK];   /* sign-adjusted q^eq mod m */
static u16 *q1mod;               /* q1mod[q1 * K + i] = q1 mod mi[i] */
static long double logN;
static u64 RP, RQ;
static FILE *fout;
static u64 total_cand = 0;
static unsigned __int128 total_pairs = 0;

/* --- choice of moduli --- */
typedef struct { u64 q; int n; u64 m[8]; double f[8]; } PrimeOpt;
static PrimeOpt opts[64]; static int nopt = 0;
static double best_gain; static u64 best_sel[16], cur_sel[16]; static int best_n, cur_n;
static void dfs(int i, u64 prod, double gain) {
    if (gain > best_gain) { best_gain = gain; best_n = cur_n; memcpy(best_sel, cur_sel, sizeof(u64) * cur_n); }
    if (i == nopt) return;
    dfs(i + 1, prod, gain);
    for (int k = 0; k < opts[i].n; k++) {
        if (prod * opts[i].m[k] > 65536) break;
        cur_sel[cur_n++] = opts[i].m[k];
        dfs(i + 1, prod * opts[i].m[k], gain - log(opts[i].f[k]));
        cur_n--;
    }
}
static void choose_moduli(void) {
    /* level 1 (wheel): best product <= 65536 over primes < 128 and their powers */
    for (u64 q = 2; q < 128; q++) if (isprime(q)) {
        PrimeOpt o = {q, 0, {0}, {0}};
        for (u64 m = q; m <= 65536 && o.n < 8; m *= q) {
            u64 c; u8 *r = resmap(m, es, &c); free(r);
            double f = (double)c / m;
            if (f < 0.95) { o.m[o.n] = m; o.f[o.n] = f; o.n++; }
        }
        if (o.n) opts[nopt++] = o;
    }
    best_gain = 0; best_n = 0; cur_n = 0;
    dfs(0, 1, 0.0);
    M1 = 1; for (int i = 0; i < best_n; i++) M1 *= best_sel[i];
    /* levels 2..: unused primes q < 2000 with the smallest fraction of residues */
    typedef struct { u64 m; double f; } MF; MF c[400]; int nc = 0;
    for (u64 q = 3; q < 2000 && nc < 400; q++) if (isprime(q) && M1 % q != 0) {
        u64 cnt; u8 *r = resmap(q, es, &cnt); free(r);
        double f = (double)cnt / q;
        if (f < 0.75) c[nc++] = (MF){q, f};
    }
    for (int i = 0; i < nc; i++) for (int j = i + 1; j < nc; j++)
        if (c[j].f < c[i].f - 1e-12 || (fabs(c[j].f - c[i].f) < 1e-12 && c[j].m < c[i].m)) { MF t = c[i]; c[i] = c[j]; c[j] = t; }
    K = nc < MAXK ? nc : MAXK;
    for (int i = 0; i < K; i++) mi[i] = c[i].m;
}

static inline u64 addm(u64 a, u64 b, u64 m) { u64 v = a + b; return v >= m ? v - m : v; }

/* Q range for a given P (inclusive), with safety margins; returns 0 if empty */
static int qrange(u64 p, u64 *lo, u64 *hi) {
    long double lp = ep * logl((long double)p);
    if (sp > 0 && sq > 0) {                      /* S = C: P^ep + Q^eq <= N */
        if (lp >= logN) return 0;
        long double rest = expl(logN) - expl(lp);
        *lo = 1; *hi = (u64)floorl(powl(rest, 1.0L / eq)) + 2;
    } else if (sp > 0) {                         /* P = C: Q^eq < P^ep */
        *lo = 1; *hi = (u64)floorl(expl(lp / eq)) + 2;
    } else {                                     /* Q = C: Q^eq > P^ep, Q <= RQ */
        long double t = floorl(expl(lp / eq));
        *lo = t > 3 ? (u64)t - 2 : 1; *hi = RQ;
    }
    if (*hi > RQ + 2) *hi = RQ + 2;
    return *lo <= *hi;
}

#define KB 10                    /* levels handled 64 blocks at a time with bit masks */
static u64 toff[KB], tlen;
typedef struct { u32 *L1; int nL1; u8 *pass; u64 *T; u64 *buf; int nb; u64 cand; } Ctx;
#define BUFN 8192

static void flush(Ctx *c) {
    if (!c->nb) return;
    #pragma omp critical(out)
    { for (int i = 0; i < c->nb; i += 2) fprintf(fout, "%" PRIu64 " %" PRIu64 "\n", c->buf[i], c->buf[i + 1]); }
    c->nb = 0;
}
static void setup(Ctx *c, u64 p) {
    u64 a = powmod(p, ep, M1); if (sp < 0) a = (M1 - a) % M1;
    int n = 0;
    for (u64 q1 = 0; q1 < M1; q1++) if (res1[addm(a, pq1s[q1], M1)]) c->L1[n++] = (u32)q1;
    c->nL1 = n;
    for (int i = 0; i < K; i++) {
        u64 m = mi[i], b = powmod(p, ep, m); if (sp < 0) b = (m - b) % m;
        u8 *ps = c->pass + off[i];
        for (u64 r = 0; r < m; r++) ps[r] = resi[i][addm(b, pqis[i][r], m)];
    }
    int kb = K < KB ? K : KB;
    for (int i = 0; i < kb; i++) {
        u64 m = mi[i], sd = M1 % m, r = 0, t = 0;
        const u8 *ps = c->pass + off[i];
        u64 *Ti = c->T + toff[i];
        for (u64 step = 0; step < m + 64; step++) {     /* walk r -> r - s around the cycle */
            t = (t << 1) | ps[r];
            if (step >= 64) Ti[r] = t;
            r = (r >= sd) ? r - sd : r + m - sd;
        }
    }
}
/* scan blocks j0..j1 (block j covers Q in [j*M1, j*M1 + M1)), restricted to [lo, hi].
   Loop order: for each wheel class q1, walk Q = q1 + j*M1 over the blocks.  The residues of Q modulo the first
   three moduli are updated incrementally (no division, tables stay in L1 cache); deeper levels, reached by a
   small fraction of Q, use a division. */
static void scan(Ctx *c, const u32 *L1, int nL1, const u8 *pass, u64 p, u64 lo, u64 hi, u64 j0, u64 j1) {
    const int KI = K < 3 ? K : 3;
    u64 st[MAXK];
    for (int i = 0; i < K; i++) st[i] = M1 % mi[i];
    const u8 *ps0 = pass + off[0], *ps1 = KI > 1 ? pass + off[1] : NULL, *ps2 = KI > 2 ? pass + off[2] : NULL;
    const u64 m0 = mi[0], m1 = KI > 1 ? mi[1] : 1, m2 = KI > 2 ? mi[2] : 1;
    const u64 s0 = st[0], s1 = KI > 1 ? st[1] : 0, s2 = KI > 2 ? st[2] : 0;
    for (int k = 0; k < nL1; k++) {
        u64 q1 = L1[k];
        u64 r0 = (q1 % m0 + (j0 % m0) * s0) % m0;
        u64 r1 = KI > 1 ? (q1 % m1 + (j0 % m1) * s1) % m1 : 0;
        u64 r2 = KI > 2 ? (q1 % m2 + (j0 % m2) * s2) % m2 : 0;
        for (u64 j = j0; j <= j1; j++) {
            if (ps0[r0] && (KI < 2 || ps1[r1]) && (KI < 3 || ps2[r2])) {
                u64 qv = j * M1 + q1;
                if ((j == j0 || j == j1) && (qv < lo || qv > hi)) goto next;
                for (int i = 3; i < K; i++) if (!pass[off[i] + qv % mi[i]]) goto next;
                c->buf[c->nb++] = p; c->buf[c->nb++] = qv; c->cand++;
                if (c->nb >= BUFN) flush(c);
            }
        next:
            r0 += s0; if (r0 >= m0) r0 -= m0;
            r1 += s1; if (r1 >= m1) r1 -= m1;
            r2 += s2; if (r2 >= m2) r2 -= m2;
        }
    }
}

/* bit-parallel version of scan: 64 consecutive blocks j at a time; bit k of T_i[r_i] says whether
   Q = (j + k) * M1 + q1 passes level i.  Deeper levels (>= KB) are tested one by one. */
static void scan_bits(Ctx *c, const u32 *L1, int nL1, const u8 *pass, const u64 *T, u64 p, u64 lo, u64 hi,
                      u64 j0, u64 j1) {
    const int kb = K < KB ? K : KB;
    u64 st[KB], st64[KB], r[KB];
    for (int i = 0; i < kb; i++) { st[i] = M1 % mi[i]; st64[i] = (64 % mi[i]) * st[i] % mi[i]; }
    for (int k = 0; k < nL1; k++) {
        u64 q1 = L1[k];
        for (int i = 0; i < kb; i++) r[i] = (q1 % mi[i] + (j0 % mi[i]) * st[i]) % mi[i];
        for (u64 jb = j0; jb <= j1; jb += 64) {
            u64 mask = ~0ULL;
            for (int i = 0; i < kb; i++) mask &= T[toff[i] + r[i]];
            u64 nvalid = j1 - jb + 1;
            if (nvalid < 64) mask &= (1ULL << nvalid) - 1;
            while (mask) {
                int b = __builtin_ctzll(mask); mask &= mask - 1;
                u64 j = jb + b, qv = j * M1 + q1;
                if ((j == j0 || j == j1) && (qv < lo || qv > hi)) continue;
                int ok = 1;
                for (int i = kb; i < K; i++) if (!pass[off[i] + qv % mi[i]]) { ok = 0; break; }
                if (ok) {
                    c->buf[c->nb++] = p; c->buf[c->nb++] = qv; c->cand++;
                    if (c->nb >= BUFN) flush(c);
                }
            }
            for (int i = 0; i < kb; i++) { r[i] += st64[i]; if (r[i] >= mi[i]) r[i] -= mi[i]; }
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: o7_wheel x y z L candfile\n"); return 1; }
    ex[0] = atoi(argv[1]); ex[1] = atoi(argv[2]); ex[2] = atoi(argv[3]);
    long double L = strtold(argv[4], NULL);
    logN = L * logl(10.0L);
    u64 R[3];
    for (int i = 0; i < 3; i++) R[i] = (u64)floorl(expl(logN / ex[i])) + 1;
    S = 0; for (int i = 1; i < 3; i++) if (R[i] > R[S]) S = i;
    int o1 = (S + 1) % 3, o2 = (S + 2) % 3;
    P = (R[o1] <= R[o2]) ? o1 : o2; Q = (P == o1) ? o2 : o1;
    if (S == 2) { sp = 1; sq = 1; } else if (P == 2) { sp = 1; sq = -1; } else { sp = -1; sq = 1; }
    ep = ex[P]; eq = ex[Q]; es = ex[S]; RP = R[P]; RQ = R[Q];
    choose_moduli();
    u64 c1; res1 = resmap(M1, es, &c1);
    pq1s = malloc(M1 * sizeof(u32));
    for (u64 q = 0; q < M1; q++) { u64 v = powmod(q, eq, M1); pq1s[q] = (u32)(sq > 0 ? v : (M1 - v) % M1); }
    passlen = 0;
    double fK = 1;
    for (int i = 0; i < K; i++) {
        u64 cnt; resi[i] = resmap(mi[i], es, &cnt); fK *= (double)cnt / mi[i];
        pqis[i] = malloc(mi[i] * sizeof(u32));
        for (u64 q = 0; q < mi[i]; q++) { u64 v = powmod(q, eq, mi[i]); pqis[i][q] = (u32)(sq > 0 ? v : (mi[i] - v) % mi[i]); }
        off[i] = passlen; passlen += mi[i];
    }
    tlen = 0;
    for (int i = 0; i < KB && i < K; i++) { toff[i] = tlen; tlen += mi[i]; }
    fout = fopen(argv[5], "w");
    fprintf(fout, "# %d %d %d %.6Lf %d %d %d %d %d\n", ex[0], ex[1], ex[2], L, S, P, Q, sp, sq);
    int nt = omp_get_max_threads();
    fprintf(stderr, "x=%d y=%d z=%d L=%.3Lf  S=%c P=%c Q=%c  RP=%" PRIu64 " RQ=%" PRIu64 "  M1=%" PRIu64
            " f1=%.5f  K=%d fK=%.3g  threads=%d\n", ex[0], ex[1], ex[2], L, "ABC"[S], "ABC"[P], "ABC"[Q], RP, RQ,
            M1, (double)c1 / M1, K, fK, nt);
    double t0 = omp_get_wtime();
    if (RP >= (u64)64 * nt) {
        /* mode A: threads take whole values of P */
        #pragma omp parallel
        {
            Ctx c = {malloc(M1 * sizeof(u32)), 0, malloc(passlen), malloc(tlen * sizeof(u64) + 8), malloc(BUFN * sizeof(u64) + 16), 0, 0};
            unsigned __int128 pairs = 0;
            #pragma omp for schedule(dynamic, 8)
            for (u64 p = 1; p <= RP; p++) {
                u64 lo, hi; if (!qrange(p, &lo, &hi)) continue;
                setup(&c, p);
                if (hi / M1 - lo / M1 >= 256) scan_bits(&c, c.L1, c.nL1, c.pass, c.T, p, lo, hi, lo / M1, hi / M1);
                else scan(&c, c.L1, c.nL1, c.pass, p, lo, hi, lo / M1, hi / M1);
                pairs += hi - lo + 1;
            }
            flush(&c);
            #pragma omp critical(tot)
            { total_cand += c.cand; total_pairs += pairs; }
            free(c.L1); free(c.pass); free(c.T); free(c.buf);
        }
    } else {
        /* mode B: few values of P; split each Q range into chunks */
        Ctx s = {malloc(M1 * sizeof(u32)), 0, malloc(passlen), malloc(tlen * sizeof(u64) + 8), NULL, 0, 0};
        for (u64 p = 1; p <= RP; p++) {
            u64 lo, hi; if (!qrange(p, &lo, &hi)) continue;
            setup(&s, p);
            u64 j0 = lo / M1, j1 = hi / M1, nb = j1 - j0 + 1;
            u64 blk = nb / (u64)(16 * nt); if (blk < 4096) blk = 4096;
            blk = (blk + 63) / 64 * 64;
            u64 nch = (nb + blk - 1) / blk;
            #pragma omp parallel
            {
                Ctx c = {NULL, 0, NULL, NULL, malloc(BUFN * sizeof(u64) + 16), 0, 0};
                #pragma omp for schedule(dynamic, 1)
                for (u64 ch = 0; ch < nch; ch++) {
                    u64 a = j0 + ch * blk, b = a + blk - 1; if (b > j1) b = j1;
                    if (b - a >= 255) scan_bits(&c, s.L1, s.nL1, s.pass, s.T, p, lo, hi, a, b);
                    else scan(&c, s.L1, s.nL1, s.pass, p, lo, hi, a, b);
                }
                flush(&c);
                #pragma omp critical(tot)
                total_cand += c.cand;
                free(c.buf);
            }
            total_pairs += hi - lo + 1;
            fprintf(stderr, "  P=%" PRIu64 " done, Q in [%" PRIu64 ", %" PRIu64 "], t=%.0f s\n", p, lo, hi, omp_get_wtime() - t0);
        }
    }
    fprintf(fout, "# END\n");
    fclose(fout);
    printf("DONE x=%d y=%d z=%d L=%.3Lf pairs=%.4g candidates=%" PRIu64 " M1=%" PRIu64 " K=%d seconds=%.1f\n",
           ex[0], ex[1], ex[2], L, (double)total_pairs, total_cand, M1, K, omp_get_wtime() - t0);
    return 0;
}
