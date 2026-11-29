\\ Round 14, m12: the exponent sets S(C) of Theorem 3 for every 2 <= C <= 13441.
\\ If a prime l >= 5 divides C and p >= 11, p != 13 is the exponent of a primitive solution, then for a newform f of a
\\ level of the class of C and a prime P | p:  a_l(f) = +-(l+1) mod P if p != l,  and a_l(f) = +-1 mod P if p = l
\\ (E multiplicative at p, f ordinary at P). Relaxation by norms:
\\   p != l:  p | N1(f,l) = Norm((l+1)^2 - a_l(f)^2)  (nonzero by Ramanujan);   p = l:  l | N0(f,l) = Norm(a_l(f)^2 - 1).
\\ E(c,l) = primes p >= 11, p != 13, p != l dividing some N1(f,l), f of class c; X(c,l) = [some f has l | N0(f,l)].
\\ S(C) = intersection over primes l >= 5 dividing C of  E(c,l) u ({l} if l >= 11, l != 13 and X(c,l)).
\\ (The union over f at each l, then intersection over l, contains the truly possible set.)
\\ Classes: c = 1: 2 | C, 3 !| C (level 54);  c = 2: 3 | C, 2 !| C (288, 576);  c = 3: gcd(C,6) = 1 (288, ..., 1728).
\\ 6 | C: no exponent at all (Theorem 2).  C = 2^a or 3^b: no prime l >= 5, no bound from this argument.
LMAX = 13441;
LEV = [[54], [288, 576], [288, 576, 864, 1728]];
FL = vector(3, i, List());
{
  foreach([54, 288, 576, 864, 1728], N,
    my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), M = mfcoefs(mf, LMAX));
    for (k = 1, #L, my(co = M * mftobasis(mf, L[k]), v = vector(LMAX, n, co[n + 1]));
      for (c = 1, 3, if (setsearch(Set(LEV[c]), N), listput(FL[c], v)))));
  print("forms per class: ", vector(3, c, #FL[c]));
}
nrm(v) = if (type(v) == "t_POLMOD", norm(v), v);
PL = primes([5, LMAX]);
EE = vector(3, c, vector(#PL));
XX = vector(3, c, vector(#PL));
{
  my(t0 = getabstime());
  for (c = 1, 3, for (i = 1, #PL,
    my(l = PL[i], S = Set(), x = 0);
    foreach(Vec(FL[c]), v,
      my(al = v[l], n1 = nrm((l + 1)^2 - al^2), n0 = nrm(al^2 - 1));
      if (n1 == 0, error("N1 = 0 at l = ", l));
      S = setunion(S, Set(select(q -> q >= 11 && q != 13 && q != l, factor(abs(n1))[, 1]~)));
      if (n0 % l == 0, x = 1));
    EE[c][i] = S; XX[c][i] = x));
  print("E and X tables: ", getabstime() - t0, " ms");
}
\\ p = l possible for which small l?
{
  for (c = 1, 3, print("class ", c, ": primes l <= 97 with p = l not excluded: ",
    select(l -> l >= 11 && l != 13 && XX[c][primepi(l) - 2], primes([5, 97]))));
}
\\ SC(C) returns [flag, S]: flag = 0 if no prime l >= 5 divides C (and 6 !| C), else 1.
SC(C) =
{
  my(c = if (C % 6 == 0, 0, if (C % 2 == 0, 1, if (C % 3 == 0, 2, 3))), fa = factor(C)[, 1], S = [], first = 1);
  if (c == 0, return([1, []]));
  for (j = 1, #fa, my(l = fa[j]); if (l < 5, next);
    my(i = primepi(l) - 2, T = EE[c][i]);
    if (l >= 11 && l != 13 && XX[c][i], T = setunion(T, [l]));
    if (first, S = T; first = 0, S = setintersect(S, T)));
  [!first, S];
}
{
  my(cnt = vector(4), empty = 0, nob = 0, pairs = 0, pairs23 = 0, mx = 0, mxC = 0, dist = Map(), allp = Set(), out = List());
  for (C = 2, LMAX,
    my(R = SC(C), S = R[2]);
    if (R[1] == 0, nob++; next);
    if (#S == 0, empty++, pairs += #S; pairs23 += #setminus(S, [23]); allp = setunion(allp, S);
      if (S[#S] > mx, mx = S[#S]; mxC = C));
    my(k = #S); mapput(dist, k, if (mapisdefined(dist, k), mapget(dist, k) + 1, 1));
    listput(out, [C, S]));
  print("C in [2, 13441]: no prime factor >= 5 and not 6 | C (no bound): ", nob, "; S(C) empty: ", empty);
  print("  pairs (C, p) with p in S(C): ", pairs, " (without p = 23: ", pairs23, "); distinct p: ", #allp, "; largest p: ", mx, " (C = ", mxC, ")");
  print("  distribution of #S(C): ", Mat(dist));
  print("  first entries: ", vector(40, i, out[i]));
  write("m12_SC.txt", Vec(out));
  write("m12_allp.txt", allp);
}
quit;
