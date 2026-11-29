\\ Round 14: control of the exact code path of m5_fixedC.gp (tables TQ, reduction of forms, survives()) on the
\\ known primitive solutions of a^2 + b^3 = c^7. Only differences from m5: p = 7, LMAX = 200, and the tables are built
\\ without the square condition on a (these a are not squares). The form matching each Frey curve must survive.
p = 7; Q = 97; LMAX = 200;
smallq = select(q -> q != 2 && q != 3 && q != p, primes([2, Q]));
TQ = vector(#smallq);
{
  for (i = 1, #smallq,
    my(q = smallq[i], T = vector(q, t, List()));
    for (x = 0, q - 1,
      for (y = 0, q - 1, my(tau = (x^2 + y^3) % q); if (tau == 0, next);
        listput(T[tau + 1], ellap(ellinit([0, 0, 0, 3*y, -2*x] * Mod(1, q))))));
    TQ[i] = vector(q, t, Set(Vec(T[t]))));
}
FORMS = List();
{
  foreach([288, 576, 864, 1728], N,
    my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), P = mffields(mf), M = mfcoefs(mf, LMAX));
    for (k = 1, #L,
      my(co = M * mftobasis(mf, L[k]), pol = P[k]);
      if (poldegree(pol) == 1,
        listput(FORMS, [N, k, 0, vector(LMAX, n, Mod(co[n + 1], p)), Mod(1, p)]),
        my(nf = nfinit(pol), prs = idealprimedec(nf, p));
        for (j = 1, #prs,
          my(mp = nfmodprinit(nf, prs[j]));
          listput(FORMS, [N, k, j, vector(LMAX, n, nfmodpr(nf, lift(co[n + 1]), mp)), nfmodpr(nf, 1, mp)])))));
}
red(F, t) = F[5] * t;
survives(F, C, s) =
{
  my(a = F[4]);
  for (i = 1, #smallq,
    my(q = smallq[i], aq = a[q]);
    if (C % q == 0,
      if (aq != red(F, q + 1) && aq != red(F, -q - 1), return(0)),
      my(tau = lift(Mod(s * C, q)^p), S = TQ[i][tau + 1], ok = 0);
      for (j = 1, #S, if (red(F, S[j]) == aq, ok = 1; break));
      if (!ok, return(0))));
  my(fa = factor(C)[, 1]);
  for (j = 1, #fa, my(l = fa[j]); if (l > Q && l != p,
    if (a[l] != red(F, l + 1) && a[l] != red(F, -l - 1), return(0))));
  1;
}
{
  my(nf = 0);
  foreach([[65, 1, 1728, 21], [113, 1, 576, 1], [17, 1, 864, 8]], T,
    my(C = T[1], s = T[2], alive = List());
    foreach(Vec(FORMS), Fm, if (survives(Fm, C, s), listput(alive, [Fm[1], Fm[2], Fm[3]])));
    my(ok = #select(x -> x[1] == T[3] && x[2] == T[4], Vec(alive)) > 0);
    print("C = ", C, " (p = 7): ", #alive, " of ", #FORMS, " forms survive: ", Vec(alive), "; matching form [", T[3], ", ", T[4], "] survives: ", ok));
}
quit;
