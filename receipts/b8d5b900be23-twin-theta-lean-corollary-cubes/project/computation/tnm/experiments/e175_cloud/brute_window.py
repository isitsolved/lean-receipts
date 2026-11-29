"""E175: niezalezne sprawdzenie theta_chain.c wprost (Python): dla kazdego m w [1, M] czy okno (m, m + m^(P/Q)] zawiera
nieparzyste n z Omega(n) + Omega(n+2) <= r. Omega z sita najmniejszych dzielnikow pierwszych (do M + M^theta + 3).
Uzycie: brute_window.py r P Q M     (wypisuje liczbe zlych m i ostatnie zle m)"""
import sys
import numpy as np

r, P, Q, M = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])


def dmax(m):
    d = int(round(m ** (P / Q)))
    while d > 0 and d ** Q > m ** P: d -= 1
    while (d + 1) ** Q <= m ** P: d += 1
    return d


N = M + dmax(M) + 4
spf = np.zeros(N + 1, dtype=np.int64)
for p in range(2, int(N ** 0.5) + 1):
    if spf[p] == 0:
        blk = spf[p * p::p]
        blk[blk == 0] = p
spf_ = spf.copy()
idx = np.arange(N + 1)
spf_[spf_ == 0] = idx[spf_ == 0]
om = np.zeros(N + 1, dtype=np.int64)
for n in range(2, N + 1):            # Omega(n) = Omega(n / spf(n)) + 1
    om[n] = om[n // spf_[n]] + 1
good = np.zeros(N + 1, dtype=bool)
odd = np.arange(N + 1) % 2 == 1
good[:N - 1] = odd[:N - 1] & (om[:N - 1] + om[2:N + 1] <= r)
good[1] = False
cg = np.concatenate([[0], np.cumsum(good)])          # cg[k] = #dobrych n < k
bad = []
for m in range(1, M + 1):
    d = dmax(m)
    if cg[m + d + 1] - cg[m + 1] == 0:              # brak dobrego n w (m, m + d]
        bad.append(m)
print("r=%d theta=%d/%d M=%d zle_m=%d ostatnie_zle_m=%s pierwsze=%s" % (r, P, Q, M, len(bad), bad[-1] if bad else None, bad[:10]))
