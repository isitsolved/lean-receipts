\\ Round 14, m16: consistency checks for m12/m13 (header of m13 follows; the code above main is identical). For 2 <= C <= 13441 with a prime factor >= 5 and 6 !| C,
\\ and every prime p in S(C) (m12_SC.txt) with p != 23 (done for all C by m10), run the fixed-C test with exponent p,
\\ both signs. Per form f we use integer norms. This relaxes the test mod a prime P | p (it no longer asks that the same
\\ P works for every q), so it is still sound for elimination:
\\   q !| C, q != p (5 <= q <= 97):  p | Norm(a_q(f) - t) for some t in T_q(s C^p mod q)  (T_q with x a square);
\\   q | C, q != p:                   p | Norm(a_q(f) - (q + 1)) or p | Norm(a_q(f) + (q + 1));
\\   l | C, l = p:                    p | Norm(a_p(f)^2 - 1)   (E multiplicative at p, f ordinary at P);
\\   l | C, l > 97, l != p:           p | Norm((l + 1)^2 - a_l(f)^2).
\\ A pair (C, p) is settled if no form survives for s = +1 and for s = -1.
LMAX = 13441; Q = 97;
QS = primes([5, Q]);
BQ = vector(#QS, i, sqrtint(4 * QS[i]));
LEV = [[54], [288, 576], [288, 576, 864, 1728]];
TQ = vector(#QS);
{
  for (i = 1, #QS,
    my(q = QS[i], issq = vector(q, x, 0), T = vector(q, t, List()));
    for (x = 0, q - 1, issq[x^2 % q + 1] = 1);
    for (x = 0, q - 1, if (!issq[x + 1], next);
      for (y = 0, q - 1, my(tau = (x^2 + y^3) % q); if (tau == 0, next);
        listput(T[tau + 1], ellap(ellinit([0, 0, 0, 3*y, -2*x] * Mod(1, q))))));
    TQ[i] = vector(q, t, Set(Vec(T[t]))));
}
nrm(v) = if (type(v) == "t_POLMOD", norm(v), v);
\\ Per class c: FV[c][k] = coefficients a_1..a_LMAX of form k; FD[c][k][i] = vector of Norm(a_q - t), t = -b..b
\\ (index t + b + 1), then Norm(a_q - (q+1)) and Norm(a_q + (q+1)) at indices 2b + 2 and 2b + 3 (q = QS[i], b = BQ[i]).
FV = vector(3, c, List()); FD = vector(3, c, List()); FN = vector(3, c, List()); FP = vector(3, c, List());
{
  foreach([54, 288, 576, 864, 1728], N,
    my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), M = mfcoefs(mf, LMAX), PF = mffields(mf));
    for (k = 1, #L, my(co = M * mftobasis(mf, L[k]), v = vector(LMAX, n, co[n + 1]), D = vector(#QS));
      for (i = 1, #QS, my(q = QS[i], b = BQ[i], w = vector(2 * b + 3));
        for (t = -b, b, w[t + b + 1] = nrm(v[q] - t));
        w[2 * b + 2] = nrm(v[q] - q - 1); w[2 * b + 3] = nrm(v[q] + q + 1);
        D[i] = w);
      for (c = 1, 3, if (setsearch(Set(LEV[c]), N), listput(FV[c], v); listput(FD[c], D); listput(FN[c], [N, k]); listput(FP[c], if (poldegree(PF[k]) == 1, 0, nfinit(PF[k])))))));
  FV = vector(3, c, Vec(FV[c])); FD = vector(3, c, Vec(FD[c])); FN = vector(3, c, Vec(FN[c])); FP = vector(3, c, Vec(FP[c]));
  print("forms per class: ", vector(3, c, #FV[c]));
}
passes(c, k, C, s, p, fa) =
{
  for (i = 1, #QS, my(q = QS[i], b = BQ[i]);
    if (q == p, next);
    if (C % q == 0,
      if (FD[c][k][i][2 * b + 2] % p && FD[c][k][i][2 * b + 3] % p, return(0)),
      my(S = TQ[i][lift(Mod(s * C, q)^p) + 1], ok = 0);
      for (j = 1, #S, if (FD[c][k][i][S[j] + b + 1] % p == 0, ok = 1; break));
      if (!ok, return(0))));
  for (j = 1, #fa, my(l = fa[j]);
    if (l == p, if (nrm(FV[c][k][p]^2 - 1) % p, return(0)),
      if (l > Q, if (nrm((l + 1)^2 - FV[c][k][l]^2) % p, return(0)))));
  1;
}
\\ exact test mod a prime P | p (as in m5), for one form: 1 if some P | p passes
exact_passes(c, k, C, s, p, fa) =
{
  my(nf = FP[c][k], prs = if (nf === 0, [0], idealprimedec(nf, p)));
  for (j = 1, #prs,
    my(rd, ok = 1);
    if (nf === 0, rd = t -> Mod(t, p), my(mp = nfmodprinit(nf, prs[j])); rd = t -> nfmodpr(nf, lift(t * Mod(1, nf.pol)), mp));
    for (i = 1, #QS, my(q = QS[i], aq);
      if (q == p, next);
      aq = rd(FV[c][k][q]);
      if (C % q == 0,
        if (aq != rd(q + 1) && aq != rd(-q - 1), ok = 0; break),
        my(S = TQ[i][lift(Mod(s * C, q)^p) + 1], f = 0);
        for (u = 1, #S, if (rd(S[u]) == aq, f = 1; break));
        if (!f, ok = 0; break)));
    if (ok, for (u = 1, #fa, my(l = fa[u]);
      if (l == p, my(al = rd(FV[c][k][p])); if (al != rd(1) && al != rd(-1), ok = 0; break),
        if (l > Q, my(al = rd(FV[c][k][l])); if (al != rd(l + 1) && al != rd(-l - 1), ok = 0; break)))));
    if (ok, return(1)));
  0;
}
{
  my(SCL = read("m12_SC.txt"), t0 = getabstime(), viol = 0, ntest = 0, small = select(p -> p != 13, primes([11, 199])));
  \\ (a) p not in S(C), 11 <= p <= 199, p != 13: the per-form test must fail (Theorem 3 is implied by it)
  foreach(SCL, e,
    my(C = e[1], S = e[2], c = if (C % 2 == 0, 1, if (C % 3 == 0, 2, 3)), fa = factor(C)[, 1]~);
    if (C % 6 == 0, next);
    foreach(small, p, if (setsearch(S, p), next);
      ntest++;
      foreach([1, -1], s, for (k = 1, #FV[c], if (passes(c, k, C, s, p, fa), viol++)))));
  print("(a) pairs (C, p), p <= 199 not in S(C): ", ntest, "; forms passing (must be 0): ", viol, "; ", getabstime() - t0, " ms");
  \\ (b) exact test mod P on a sample of pairs (C, p) with p in S(C), p != 23: no form may pass
  setrand(20261129);
  my(pairs = List(), npass = 0, nrel = 0);
  foreach(SCL, e, foreach(setminus(e[2], [23]), p, listput(pairs, [e[1], p])));
  my(m = #pairs, idx = Set(vector(400, i, 1 + random(m))));
  foreach(idx, i,
    my(C = pairs[i][1], p = pairs[i][2], c = if (C % 2 == 0, 1, if (C % 3 == 0, 2, 3)), fa = factor(C)[, 1]~);
    foreach([1, -1], s, for (k = 1, #FV[c],
      if (exact_passes(c, k, C, s, p, fa), npass++);
      if (passes(c, k, C, s, p, fa), nrel++))));
  print("(b) sample of ", #idx, " pairs from ", m, ": forms passing the exact test: ", npass, ", the relaxed test: ", nrel, " (both must be 0)");
  \\ (c) the exact test must keep the true forms of the controls (p = 7, square condition dropped: see m15)
}
quit;
