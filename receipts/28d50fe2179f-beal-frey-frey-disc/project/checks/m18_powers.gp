\\ Round 14, m18: the 21 bases C = 2^a, 3^b <= 13441 (no prime factor >= 5, so no bound on p), every prime
\\ 11 <= p <= 1000, same test as m13 (header follows). 6 | C does not occur here. p = 13 needs [FNS, Prop. 2.4]. For 2 <= C <= 13441 with a prime factor >= 5 and 6 !| C,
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
FV = vector(3, c, List()); FD = vector(3, c, List()); FN = vector(3, c, List());
{
  foreach([54, 288, 576, 864, 1728], N,
    my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), M = mfcoefs(mf, LMAX));
    for (k = 1, #L, my(co = M * mftobasis(mf, L[k]), v = vector(LMAX, n, co[n + 1]), D = vector(#QS));
      for (i = 1, #QS, my(q = QS[i], b = BQ[i], w = vector(2 * b + 3));
        for (t = -b, b, w[t + b + 1] = nrm(v[q] - t));
        w[2 * b + 2] = nrm(v[q] - q - 1); w[2 * b + 3] = nrm(v[q] + q + 1);
        D[i] = w);
      for (c = 1, 3, if (setsearch(Set(LEV[c]), N), listput(FV[c], v); listput(FD[c], D); listput(FN[c], [N, k])))));
  FV = vector(3, c, Vec(FV[c])); FD = vector(3, c, Vec(FD[c])); FN = vector(3, c, Vec(FN[c]));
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
{
  my(B = vecsort(concat(vector(13, a, 2^a), vector(8, b, 3^b))), t0 = getabstime(), surv = List(), n = 0);
  foreach(B, C,
    my(c = if (C % 2 == 0, 1, 2), fa = factor(C)[, 1]~);
    forprime (p = 11, 1000,
      n++;
      my(alive = List());
      foreach([1, -1], s, for (k = 1, #FV[c], if (passes(c, k, C, s, p, fa), listput(alive, [s, FN[c][k]]))));
      if (#alive, listput(surv, [C, p, Vec(alive)]))));
  print("powers of 2 and 3: ", #B, " bases, ", n, " pairs (C, p), 11 <= p <= 1000; surviving pairs: ", #surv, "; ", getabstime() - t0, " ms");
  my(byC = Map());
  foreach(Vec(surv), e, mapput(byC, e[1], if (mapisdefined(byC, e[1]), mapget(byC, e[1]) + 1, 1)));
  print("surviving pairs per base: ", Mat(byC));
  for (i = 1, min(#surv, 30), print("   ", surv[i]));
  write("m18_survivors.txt", Vec(surv));
}
quit;
