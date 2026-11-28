// Branch-and-bound search with a table of bounds for smaller instances.
// This program makes the table for the Lean proof. Lean does not trust the table.
// Usage: gen7 N R NMAX NMAX0. The Lean proof uses: gen7 17 7 12 12 > raw7.txt
// Each output line is one table entry: r q v key. The key has r numbers.
// G(r,p,q) is a maximum. Start with a prefix of length r with pattern p. Add q elements.
// G(r,p,q) is the maximum of the sum over triples i<j<k, k>=r, of 2^{(r+q)-1-k+i} [j is a peak or valley for i,k].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
#define RMAX 9
static int R, NMAX, NMAX0;              // max window, max table total size
static ll *tab[RMAX + 1][40];    // tab[r][q][patternIndex], -1 unknown
static int fact[11] = {1,1,2,6,24,120,720,5040,40320,362880};
static ll nodes; static int vmode; static char *ver[RMAX+1][40]; static ll ventries; static char *touched[RMAX+1][40]; static ll vnodes_entry;
typedef struct { int m; int pos[40]; ll d[40], u[40]; } St;   // sorted by value
static ll G(int r, int pidx, int q);
static int pat_index(const St *s, int r) {  // pattern of last r positions: sequence of ranks -> index (Lehmer)
    int m = s->m, seq[RMAX], c = 0;         // seq[t] = rank (within window) of position m-r+t
    for (int k = 0; k < m; k++) if (s->pos[k] >= m - r) seq[s->pos[k] - (m - r)] = c++;
    int idx = 0;
    for (int a = 0; a < r; a++) { int l = 0; for (int b = a + 1; b < r; b++) if (seq[b] < seq[a]) l++; idx = idx * (r - a) + l; }
    return idx;
}
static void push(const St *s, int slot, St *t) {
    int m = s->m; ll dn = 0; for (int k = slot; k < m; k++) dn += 1LL << s->pos[k];
    memcpy(t->pos, s->pos, slot * sizeof(int)); memcpy(t->d, s->d, slot * sizeof(ll)); memcpy(t->u, s->u, slot * sizeof(ll));
    t->pos[slot] = m; t->d[slot] = dn; t->u[slot] = ((1LL << m) - 1) - dn;
    memcpy(t->pos + slot + 1, s->pos + slot, (m - slot) * sizeof(int)); memcpy(t->d + slot + 1, s->d + slot, (m - slot) * sizeof(ll)); memcpy(t->u + slot + 1, s->u + slot, (m - slot) * sizeof(ll));
    t->m = m + 1;
}
// An upper bound on the remaining weight at state s. The total length is N.
static ll bound(const St *s, int N) {
    int m = s->m, q = N - m; ll bestb = -1;
    int rhi = m - 1 < R ? m - 1 : R; if (rhi < 0) rhi = 0;
    for (int r = 0; r <= rhi; r++) {
        if (r + q > NMAX && r > 0) continue;
        if (r == 0 && (m == 0 || q > NMAX0)) continue;
        ll mask = (1LL << (m - r)) - 1;
        ll g = 0; for (int k = 0; k < m; k++) g += s->u[k] & mask;
        ll M = g; for (int k = 0; k < m; k++) { g += (s->d[k] & mask) - (s->u[k] & mask); if (g > M) M = g; }
        ll b = 0; for (int k = m; k < N; k++) b += (1LL << (N - 1 - k)) * (M + (ll)(k - m) * mask);
        b += (r ? G(r, pat_index(s, r), q) : (q < 2 ? 0 : G(2, 0, q - 2))) << (m - r);
        if (bestb < 0 || b < bestb) bestb = b;
    }
    return bestb;   // -1 = no bound
}
static ll best;
static void dfs(const St *s, int N, ll gain, int sym) {
    nodes++;
    int m = s->m;
    if (m == N) { if (gain > best) best = gain; return; }
    ll b = bound(s, N);
    if (b >= 0 && gain + b <= best) return;
    ll g[41]; ll su = 0; for (int k = 0; k < m; k++) su += s->u[k];
    g[0] = su; for (int k = 1; k <= m; k++) g[k] = g[k - 1] + s->d[k - 1] - s->u[k - 1];
    St t;
    for (int slot = 0; slot <= m; slot++) {
        if (sym && m == 1 && slot == 0) continue;
        push(s, slot, &t); dfs(&t, N, gain + (g[slot] << (N - 1 - m)), sym);
    }
}
static St build(int r, int pidx) {
    int seq[RMAX], used[RMAX] = {0}, idx = pidx, dig[RMAX];
    for (int a = r - 1; a >= 0; a--) { dig[a] = idx % (r - a); idx /= (r - a); }
    for (int a = 0; a < r; a++) { int l = dig[a], c = 0; for (int v = 0; v < r; v++) if (!used[v]) { if (c == l) { seq[a] = v; used[v] = 1; break; } c++; } }
    St s; s.m = 0; St t;
    for (int a = 0; a < r; a++) { int slot = 0; for (int b = 0; b < a; b++) if (seq[b] < seq[a]) slot++; push(&s, slot, &t); s = t; }
    return s;
}
static ll G(int r, int pidx, int q) {
    if (vmode) { if (!touched[r][q]) touched[r][q] = calloc(fact[r], 1); touched[r][q][pidx] = 1; }
    if (!tab[r][q]) { tab[r][q] = malloc(sizeof(ll) * fact[r]); for (int i = 0; i < fact[r]; i++) tab[r][q][i] = -1; }
    if (tab[r][q][pidx] >= 0) {
        if (vmode) { if (!ver[r][q]) ver[r][q] = calloc(fact[r], 1);
            if (!ver[r][q][pidx]) { ver[r][q][pidx] = 1; ventries++; St s0 = build(r, pidx); ll save = best; best = tab[r][q][pidx]; dfs(&s0, r + q, 0, 0); best = save; } }
        return tab[r][q][pidx]; }
    // Make the prefix state from the pattern index.
    int seq[RMAX], used[RMAX] = {0}, idx = pidx, dig[RMAX];
    for (int a = r - 1; a >= 0; a--) { dig[a] = idx % (r - a); idx /= (r - a); }
    for (int a = 0; a < r; a++) { int l = dig[a], c = 0; for (int v = 0; v < r; v++) if (!used[v]) { if (c == l) { seq[a] = v; used[v] = 1; break; } c++; } }
    St s; s.m = 0; St t;
    for (int a = 0; a < r; a++) { int slot = 0; for (int b = 0; b < a; b++) if (seq[b] < seq[a]) slot++; push(&s, slot, &t); s = t; }
    ll save = best; best = -1;
    dfs(&s, r + q, 0, 0);
    ll res = best; best = save;
    tab[r][q][pidx] = res;
    return res;
}
int main(int argc, char **argv) {
    int N = atoi(argv[1]); R = atoi(argv[2]); NMAX = atoi(argv[3]); NMAX0 = atoi(argv[4]);
    ll v = 0;
    for (int n = 3; n <= N; n++) v = G(2, 0, n - 2);
    ll p1 = nodes; ll base = (1LL << N) - 1 - N - (ll)N * (N - 1) / 2;
    vmode = 1; nodes = 0; G(2, 0, N - 2);
    fprintf(stderr, "N=%d R=%d NMAX=%d NMAX0=%d opt=%lld tmax=%lld phase1 nodes=%lld  PROOF nodes=%lld entries=%lld\n", N, R, NMAX, NMAX0, v, v + base, p1, nodes, ventries);
    for (int r = 0; r <= RMAX; r++) for (int q = 0; q < 40; q++) if (touched[r][q]) for (int p = 0; p < fact[r]; p++) if (touched[r][q][p]) {
        int seq[RMAX], used[RMAX] = {0}, idx = p, dig[RMAX], ord[RMAX];
        for (int a = r - 1; a >= 0; a--) { dig[a] = idx % (r - a); idx /= (r - a); }
        for (int a = 0; a < r; a++) { int l = dig[a], c = 0; for (int x = 0; x < r; x++) if (!used[x]) { if (c == l) { seq[a] = x; used[x] = 1; break; } c++; } }
        for (int a = 0; a < r; a++) ord[seq[a]] = a;
        printf("%d %d %lld", r, q, tab[r][q][p]); for (int t = 0; t < r; t++) printf(" %d", ord[t]); printf("\n");
    }
}
