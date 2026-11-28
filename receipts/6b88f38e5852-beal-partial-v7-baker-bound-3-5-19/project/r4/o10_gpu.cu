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
 * GPU version (O10): the scan of each P runs as a CUDA kernel; setup and exact checks as in o7_wheel.c.
 * Build: nvcc -O3 -arch=sm_86 -o o10_gpu o10_gpu.cu
 * Usage: o10_gpu x y z L candfile
 */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;

static u64 powmod(u64 b, int e, u64 m) { u64 r = 1 % m; b %= m; for (int i = 0; i < e; i++) r = r * b % m; return r; }
static int isprime(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }

/* residue bitmap of es-th powers mod m (complete set) */
static u8 *resmap(u64 m, int e, u64 *count) {
    u8 *r = (u8 *)calloc(m, 1); u64 c = 0;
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
        if (f < 0.75) { MF t_; t_.m = q; t_.f = f; c[nc++] = t_; }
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

#include <cuda_runtime.h>
#include <time.h>
__constant__ u64 c_mi[MAXK], c_st[MAXK], c_st64[MAXK], c_toff[KB], c_off[MAXK], c_M1;
__constant__ int c_K;

/* one thread: wheel class L1[k], words ch*wch .. ch*wch + wch - 1 of the block range [j0, j1] */
__global__ void kscan(const u32 *L1, int nL1, const u64 *T, const u8 *pass, u64 lo, u64 hi, u64 j0, u64 j1,
                      u64 wch, u64 nch, unsigned long long *cnt, u64 *out, u64 cap) {
    u64 tid = blockIdx.x * (u64)blockDim.x + threadIdx.x;
    if (tid >= (u64)nL1 * nch) return;
    int k = (int)(tid % nL1); u64 ch = tid / nL1;
    u64 q1 = L1[k];
    u64 js = j0 + ch * wch * 64;
    if (js > j1) return;
    u64 je = js + wch * 64 - 1; if (je > j1) je = j1;
    u64 r[KB];
#pragma unroll
    for (int i = 0; i < KB; i++) { u64 m = c_mi[i]; r[i] = (q1 % m + (js % m) * c_st[i]) % m; }
    for (u64 jb = js; jb <= je; jb += 64) {
        u64 mask = ~0ULL;
#pragma unroll
        for (int i = 0; i < KB; i++) mask &= __ldg(&T[c_toff[i] + r[i]]);
        u64 nvalid = je - jb + 1;
        if (nvalid < 64) mask &= (1ULL << nvalid) - 1;
        while (mask) {
            int b = __ffsll((long long)mask) - 1; mask &= mask - 1;
            u64 qv = (jb + b) * c_M1 + q1;
            if (qv < lo || qv > hi) continue;
            bool ok = true;
            for (int i = KB; i < c_K; i++) if (!pass[c_off[i] + qv % c_mi[i]]) { ok = false; break; }
            if (ok) { unsigned long long idx = atomicAdd(cnt, 1ULL); if (idx < cap) out[idx] = qv; }
        }
#pragma unroll
        for (int i = 0; i < KB; i++) { r[i] += c_st64[i]; if (r[i] >= c_mi[i]) r[i] -= c_mi[i]; }
    }
}

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "CUDA %s at %d\n", cudaGetErrorString(e_), __LINE__); exit(1); } } while (0)

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: o10_gpu x y z L candfile\n"); return 1; }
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
    if (K < KB) { fprintf(stderr, "need at least %d levels\n", KB); return 1; }
    u64 c1; res1 = resmap(M1, es, &c1);
    pq1s = (u32 *)malloc(M1 * sizeof(u32));
    for (u64 q = 0; q < M1; q++) { u64 v = powmod(q, eq, M1); pq1s[q] = (u32)(sq > 0 ? v : (M1 - v) % M1); }
    passlen = 0;
    for (int i = 0; i < K; i++) {
        u64 cnt; resi[i] = resmap(mi[i], es, &cnt);
        pqis[i] = (u32 *)malloc(mi[i] * sizeof(u32));
        for (u64 q = 0; q < mi[i]; q++) { u64 v = powmod(q, eq, mi[i]); pqis[i][q] = (u32)(sq > 0 ? v : (mi[i] - v) % mi[i]); }
        off[i] = passlen; passlen += mi[i];
    }
    tlen = 0;
    for (int i = 0; i < KB; i++) { toff[i] = tlen; tlen += mi[i]; }
    u64 st[MAXK], st64[MAXK];
    for (int i = 0; i < K; i++) { st[i] = M1 % mi[i]; st64[i] = (64 % mi[i]) * st[i] % mi[i]; }
    CK(cudaMemcpyToSymbol(c_mi, mi, sizeof(mi)));
    CK(cudaMemcpyToSymbol(c_st, st, sizeof(st)));
    CK(cudaMemcpyToSymbol(c_st64, st64, sizeof(st64)));
    CK(cudaMemcpyToSymbol(c_toff, toff, sizeof(toff)));
    CK(cudaMemcpyToSymbol(c_off, off, sizeof(off)));
    CK(cudaMemcpyToSymbol(c_M1, &M1, sizeof(M1)));
    CK(cudaMemcpyToSymbol(c_K, &K, sizeof(K)));
    u32 *dL1; u64 *dT, *dout; u8 *dpass; unsigned long long *dcnt;
    const u64 cap = 1 << 22;
    CK(cudaMalloc(&dL1, M1 * sizeof(u32))); CK(cudaMalloc(&dT, tlen * sizeof(u64)));
    CK(cudaMalloc(&dpass, passlen)); CK(cudaMalloc(&dcnt, sizeof(unsigned long long)));
    CK(cudaMalloc(&dout, cap * sizeof(u64)));
    u64 *hout = (u64 *)malloc(cap * sizeof(u64));
    Ctx c = {(u32 *)malloc(M1 * sizeof(u32)), 0, (u8 *)malloc(passlen), (u64 *)malloc(tlen * sizeof(u64) + 8), NULL, 0, 0};
    fout = fopen(argv[5], "w");
    fprintf(fout, "# %d %d %d %.6Lf %d %d %d %d %d\n", ex[0], ex[1], ex[2], L, S, P, Q, sp, sq);
    fprintf(stderr, "GPU x=%d y=%d z=%d L=%.3Lf S=%c P=%c Q=%c RP=%llu RQ=%llu M1=%llu f1=%.5f K=%d\n", ex[0], ex[1], ex[2], L,
            "ABC"[S], "ABC"[P], "ABC"[Q], (unsigned long long)RP, (unsigned long long)RQ, (unsigned long long)M1, (double)c1 / M1, K);
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    for (u64 p = 1; p <= RP; p++) {
        u64 lo, hi; if (!qrange(p, &lo, &hi)) continue;
        setup(&c, p);
        u64 j0 = lo / M1, j1 = hi / M1, nb = j1 - j0 + 1, words = (nb + 63) / 64;
        u64 wch = words < 256 ? words : 256, nch = (words + wch - 1) / wch;
        CK(cudaMemcpy(dL1, c.L1, c.nL1 * sizeof(u32), cudaMemcpyHostToDevice));
        CK(cudaMemcpy(dT, c.T, tlen * sizeof(u64), cudaMemcpyHostToDevice));
        CK(cudaMemcpy(dpass, c.pass, passlen, cudaMemcpyHostToDevice));
        CK(cudaMemset(dcnt, 0, sizeof(unsigned long long)));
        u64 nthr = (u64)c.nL1 * nch;
        if (nthr) {
            u64 nblk = (nthr + 255) / 256;
            kscan<<<(unsigned)nblk, 256>>>(dL1, c.nL1, dT, dpass, lo, hi, j0, j1, wch, nch, dcnt, dout, cap);
            CK(cudaGetLastError());
        }
        unsigned long long n = 0;
        CK(cudaMemcpy(&n, dcnt, sizeof(n), cudaMemcpyDeviceToHost));
        if (n > cap) { fprintf(stderr, "candidate buffer overflow at P=%llu (%llu)\n", (unsigned long long)p, n); return 2; }
        if (n) {
            CK(cudaMemcpy(hout, dout, n * sizeof(u64), cudaMemcpyDeviceToHost));
            for (unsigned long long i = 0; i < n; i++) fprintf(fout, "%llu %llu\n", (unsigned long long)p, (unsigned long long)hout[i]);
        }
        total_cand += n; total_pairs += hi - lo + 1;
    }
    fprintf(fout, "# END\n"); fclose(fout);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double secs = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("DONE x=%d y=%d z=%d L=%.3Lf pairs=%.4g candidates=%llu M1=%llu K=%d seconds=%.1f GPU\n", ex[0], ex[1], ex[2], L,
           (double)total_pairs, (unsigned long long)total_cand, (unsigned long long)M1, K, secs);
    return 0;
}
