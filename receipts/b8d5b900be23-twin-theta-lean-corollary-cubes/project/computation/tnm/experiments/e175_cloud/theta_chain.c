/* E175 / D37: progi okna (m, m + m^theta], theta = P/Q, dla reguly Omega(n) + Omega(n+2) <= r. Jak e173_cloud/r_chain.c
   (lancuch: z m_j najwieksze dobre nieparzyste n_j w oknie, m_{j+1} = n_j; okno zle => m_{j+1} = m_j + 1), z warunkiem
   okna n - m <= m^theta sprawdzanym dokladnie: (n - m)^Q <= m^P w arytmetyce wielokrotnej precyzji (limby 64-bitowe).
   Pokrycie: jesli n_j - m_j <= m_j^theta i m_j <= m < n_j, to n_j - m < n_j - m_j <= m_j^theta <= m^theta.
   Omega jak w r_chain.c (sito liczbami pierwszymi do (n+2)^(1/3), reszta 1 / pierwsza (Miller-Rabin, 12 baz) / 2 czynniki).
   Uzycie: theta_chain r P Q M0 M_END */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) { u64 r = 1; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static int is_prime(u64 n) {
    static const u64 B[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n % B[i] == 0) return n == B[i]; }
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u64 x = powmod(B[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0; for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static u64 icbrt(u64 n) { u64 c = (u64)cbrtl((long double)n); while ((u128)(c + 1) * (c + 1) * (c + 1) <= n) c++; while ((u128)c * c * c > n) c--; return c; }
static u64 isqrt_(u64 n) { u64 r = (u64)sqrtl((long double)n); while ((u128)(r + 1) * (r + 1) <= n) r++; while ((u128)r * r > n) r--; return r; }
typedef struct { u64 w[8]; int n; } big;
static void big_set(big *b, u64 x) { b->w[0] = x; b->n = 1; }
static void big_mul(big *b, u64 x) {
    u64 carry = 0;
    for (int i = 0; i < b->n; i++) { u128 t = (u128)b->w[i] * x + carry; b->w[i] = (u64)t; carry = (u64)(t >> 64); }
    if (carry) b->w[b->n++] = carry;
}
static int big_cmp(const big *a, const big *b) {   /* -1, 0, 1 */
    int na = a->n, nb = b->n;
    while (na > 1 && a->w[na - 1] == 0) na--;
    while (nb > 1 && b->w[nb - 1] == 0) nb--;
    if (na != nb) return na < nb ? -1 : 1;
    for (int i = na - 1; i >= 0; i--) if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}
static int P_, Q_;
static int in_window(u64 m, u64 d) {   /* d^Q <= m^P */
    big a, b; big_set(&a, 1); big_set(&b, 1);
    for (int i = 0; i < Q_; i++) big_mul(&a, d);
    for (int i = 0; i < P_; i++) big_mul(&b, m);
    return big_cmp(&a, &b) <= 0;
}
static u64 dmax(u64 m) {               /* najwieksze d z d^Q <= m^P */
    u64 d = (u64)powl((long double)m, (long double)P_ / Q_);
    while (d > 0 && !in_window(m, d)) d--;
    while (in_window(m, d + 1)) d++;
    return d;
}
#define K 64
static u64 PR[400000]; static int NP = 0;
static u64 rem_[K + 3]; static int om_[K + 3]; static char done_[K + 3];
static void omega_block(u64 B0, int len) {
    u64 top = B0 + len - 1, c = icbrt(top);
    for (int i = 0; i < len; i++) { rem_[i] = B0 + i; om_[i] = 0; done_[i] = 0; }
    for (int k = 0; k < NP && PR[k] <= c; k++) {
        u64 p = PR[k], st = ((B0 + p - 1) / p) * p;
        for (u64 x = st; x <= top; x += p) { int i = (int)(x - B0); u64 r = rem_[i]; do { r /= p; om_[i]++; } while (r % p == 0); rem_[i] = r; }
    }
}
static int om_full(int i) {
    if (!done_[i]) { u64 r = rem_[i]; if (r > 1) om_[i] += is_prime(r) ? 1 : 2; done_[i] = 1; }
    return om_[i];
}
int main(int argc, char **argv) {
    int R = atoi(argv[1]); P_ = atoi(argv[2]); Q_ = atoi(argv[3]);
    u64 M0 = strtoull(argv[4], 0, 10), MEND = strtoull(argv[5], 0, 10);
    if (P_ <= 0 || Q_ <= 0 || P_ >= Q_ || Q_ > 7) { fprintf(stderr, "theta = P/Q, 0 < P < Q <= 7\n"); return 1; }
    u64 lim = icbrt(MEND + 4 * (u64)powl((long double)MEND, (long double)P_ / Q_) + 10) + 10;
    char *c = calloc(lim + 1, 1);
    for (u64 i = 2; i <= lim; i++) if (!c[i]) { PR[NP++] = i; for (u64 j = i * i; j <= lim; j += i) c[j] = 1; }
    u64 m = M0, steps = 0, nbad = 0, lastbad = 0, sum = 0; u64 dec_bad[30] = {0};
    while (m < MEND) {
        u64 top = m + dmax(m);
        u64 found = 0; u64 hi = top;
        while (!found && hi > m) {
            u64 lo = hi > m + K ? hi - K + 1 : m + 1;
            int len = (int)(hi - lo + 3);
            omega_block(lo, len);
            for (u64 n = hi; n >= lo && n > m; n--) {
                if (!(n & 1)) continue;
                int i = (int)(n - lo);
                int a = om_full(i);
                if (a <= R - 1 && a + om_full(i + 2) <= R) { found = n; break; }
            }
            hi = lo - 1;
        }
        steps++;
        if (!found) { nbad++; lastbad = m; int d = 0; u64 t = m; while (t >= 10) { t /= 10; d++; } dec_bad[d]++; m = m + 1; continue; }
        sum += found; m = found;
    }
    printf("r=%d theta=%d/%d M0=%llu M_END=%llu kroki=%llu zle_m=%llu ostatnie_zle_m=%llu suma=%llu\n", R, P_, Q_, M0, MEND, steps, nbad, lastbad, sum);
    printf("zle m wg liczby cyfr-1:"); for (int d = 0; d < 20; d++) if (dec_bad[d]) printf(" 1e%d:%llu", d, dec_bad[d]); printf("\n");
    return 0;
}
