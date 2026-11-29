\\ Round 14, step 4 (fast version): the modular method for fixed C, p = 23, on the open curves of {3,4,23}.
\\ See m4_fixedC.gp for the statement of the test. Coefficients: one coefficient matrix per level (mfcoefs(mf, n)),
\\ eigenforms via mftobasis.  Local sets: T_q(tau) = { a_q(E_{x,y}) : x square, x^2 + y^3 = tau } precomputed.
p = 23; Q = 97; LMAX = 13441;
smallq = select(q -> q != 2 && q != 3 && q != p, primes([2, Q]));
TQ = vector(#smallq);
{
  for (i = 1, #smallq,
    my(q = smallq[i], issq = vector(q, x, 0), T = vector(q, t, List()));
    for (x = 0, q - 1, issq[x^2 % q + 1] = 1);
    for (x = 0, q - 1, if (!issq[x + 1], next);
      for (y = 0, q - 1, my(tau = (x^2 + y^3) % q); if (tau == 0, next);
        listput(T[tau + 1], ellap(ellinit([0, 0, 0, 3*y, -2*x] * Mod(1, q))))));
    TQ[i] = vector(q, t, Set(Vec(T[t]))));
  print("local tables done");
}
FORMS = List();
{
  foreach([54, 288, 576, 864, 1728], N,
    my(t0 = getabstime(), mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), P = mffields(mf), M = mfcoefs(mf, LMAX));
    for (k = 1, #L,
      my(co = M * mftobasis(mf, L[k]), pol = P[k]);
      if (poldegree(pol) == 1,
        listput(FORMS, [N, k, 0, vector(LMAX, n, Mod(co[n + 1], p)), Mod(1, p)]),
        my(nf = nfinit(pol), prs = idealprimedec(nf, p));
        for (j = 1, #prs,
          my(mp = nfmodprinit(nf, prs[j]));
          listput(FORMS, [N, k, j, vector(LMAX, n, nfmodpr(nf, lift(co[n + 1]), mp)), nfmodpr(nf, 1, mp)]))));
    print("level ", N, ": ", #L, " forms, ", getabstime() - t0, " ms"));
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
levels(C) = if (C % 6 == 0, [], if (C % 2 == 0, [54], if (C % 3 == 0, [288, 576], [288, 576, 864, 1728])));
\\ Round 14, m10: the same test (code above identical to m5_fixedC.gp) on EVERY base 2 <= C <= 13441 and both signs,
\\ independently of the elliptic-curve preliminaries of the earlier rounds.
{
  my(t0 = getabstime(), elim = 0, tot = 0, by = vector(4), byt = vector(4), surv = List());
  for (C = 2, 13441, foreach([1, -1], s,
    my(lv = Set(levels(C)), alive = List(), cls = if (C % 6 == 0, 1, if (C % 2 == 0, 2, if (C % 3 == 0, 3, 4))));
    tot++; byt[cls]++;
    foreach(Vec(FORMS), Fm, if (setsearch(lv, Fm[1]), if (survives(Fm, C, s), listput(alive, [Fm[1], Fm[2], Fm[3]]))));
    if (#alive == 0, elim++; by[cls]++, listput(surv, [C, s, Vec(alive)]))));
  print("pairs (C, s), 2 <= C <= 13441: ", tot, "; eliminated: ", elim, "; ", getabstime() - t0, " ms");
  print("  class [6|C, 2|C only, 3|C only, gcd(C,6)=1]: totals ", byt, ", eliminated ", by);
  print("  survivors: ", #surv);
  for (i = 1, min(#surv, 60), print("   ", surv[i]));
  write("m10_survivors.txt", Vec(surv));
}
quit;
