\\ D10: certified saturation and a complete search of the Mordell curves of (3,4,p), p = 29, 31.
\\
\\ For a positive-rank curve E: Y^2 = X^3 + k (k = +-b^r) with independent points V (rank r = #V, the 2-descent
\\ upper bound of ellrank), ellsaturation(E, V, 100) makes [E(Q) : <V>] free of primes < 100.  If the index n were
\\ > 1 it would be >= 101, and the lattice E(Q)/torsion would contain a point of canonical height
\\   <= lam = R(V)/101^2 (r = 1),   <= (2/sqrt 3) sqrt(R(V))/101 (r = 2)          (Hermite's constant).
\\ Silverman (Math. Comp. 55, 1990, Thm 1.1, j = 0, b2 = 0) gives, in PARI's normalization (twice Silverman's),
\\   h(x(P)) - log|Delta|/6 - 1.946 <= hhat(P) <= h(x(P)) + log|Delta|/6 + 2.14,  Delta = -432 k^2.
\\ So such a point has h(x) <= lam + log|Delta|/6 + 1.946 (+0.5 margin), and ellratpoints(E, H) with H > exp of that
\\ finds it.  If it finds no non-torsion point of height <= lam, then n = 1: V is a basis of E(Q)/torsion.
\\ With a basis, the enumeration of all points of height <= Hmax (qfminim) is complete, and every point that comes
\\ from a solution has height <= Hmax.  Output line per curve.
read("d7b_ranks.gp");

cert(p, L, infile, fname, quick) =
{
  my(m = (p - p % 6) / 6, lines = readstr(infile), F, b, s, k, E, V, r, T, M, reg, lam, hxs, H, pts, bad, Hx, Hmax,
     Q, found, nv, status, src);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 6, next);
    if (eval(F[6]) == 0, next);
    b = eval(F[2]); s = eval(F[3]); k = eval(F[4]);
    E = ellinit([0, 0, 0, 0, k]);
    if (eval(F[5]) != eval(F[6]) && quick,
      write(fname, Str(p, " ", b, " ", s, " undetermined_2descent ", F[5], "..", F[6])); next);
    if (eval(F[5]) != eval(F[6]),
      my(ar = ellanalyticrank(E));
      write(fname, Str(p, " ", b, " ", s, " undetermined_2descent ", F[5], "..", F[6], " analytic_rank ", ar[1],
                       " leading_value ", precision(ar[2], 15)));
      next);
    r = eval(F[5]);
    my(cv = Vec(lines[i]), nsp = 0, kk = 0);
    for (j = 1, #cv, if (cv[j] == " ", nsp++; if (nsp == 8, kk = j; break)));
    V = eval(concat(cv[kk + 1 .. #cv])); src = "ellrank";
    if (!quick,
      for (eff = 1, 4, if (#V < r, my(R2 = ellrank(E, eff)); if (#R2[4] > #V, V = R2[4])));
      if (#V < r && r == 1, V = [ellheegner(E)]; src = "heegner"));
    if (#V < r, write(fname, Str(p, " ", b, " ", s, " rank ", r, " NO_GENERATORS")); next);
    V = ellsaturation(E, V, 100);
    M = ellheightmatrix(E, V); reg = matdet(M);
    lam = if (r == 1, reg / 101^2, 2 / sqrt(3) * sqrt(reg) / 101);
    hxs = lam + log(432 * k^2) / 6 + 1.946 + 0.5;
    H = ceil(exp(hxs)) + 1;
    pts = ellratpoints(E, H);
    bad = 0;
    foreach(pts, P, if (ellorder(E, P) == 0 && ellheight(E, P) <= lam, bad++));
    status = if (bad == 0, "saturated", "NOT_CERTIFIED");
    T = elltors(E);
    Hx = max(L * log(10) / 3, 2 * m * log(b));
    Hmax = Hx + log(432 * k^2) / 6 + 2.14 + 1;
    Q = qfminim(M, Hmax, 10^7, 2); found = 0; nv = 0;
    foreach(Q[3], v,
      my(P = [0]);
      for (j = 1, #V, if (v[j], P = elladd(E, P, ellmul(E, V[j], v[j]))));
      foreach([1, -1], sg,
        my(Ps = ellmul(E, P, sg)); nv++;
        if (T[1] == 1, found += sol(Ps, p, b, s),
          for (j = 0, T[1] - 1, found += sol(elladd(E, Ps, ellmul(E, T[3][1], j)), p, b, s)))));
    write(fname, Str(p, " ", b, " ", s, " rank ", r, " gens ", src, " reg ", round(reg * 1000) / 1000., " lam ",
                     precision(lam, 6), " H ", H, " ratpoints ", #pts, " ", status, " Hmax ", round(Hmax),
                     " lattice_points ", nv, " solutions ", found)));
}
cert(23, 94.955, "d11_p23.txt", "d11_cert23.txt", 1);
write("d11_cert_done.txt", "ALLDONE");
quit;
