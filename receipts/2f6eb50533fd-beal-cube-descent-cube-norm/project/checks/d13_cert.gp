\\ D13: certification of the Mordell curves of (3,4,23) with the Voutier-Yabuta lower bound for the canonical height
\\ (Acta Arith. 173 (2016), Thm 1.2).  For k' sixth-power free and P non-torsion on Y^2 = X^3 + k', in Silverman's
\\ normalization hhat(P) > min of the four case bounds (a)-(d) (every Tamagawa number at p > 3 divides 12 here):
\\   b<0: (1/6)L - log2 - log3/2,  (1/24)L - log2/4 - 5log3/48,  (1/18)L - 2log2/9 - log3/4 - 0.004,  (1/36)L - 0.2247
\\   b>0: (1/6)L - 2log2/3 - 3log3/4 - 0.006, (1/24)L - log2/6 - log3/6 - 0.002, (1/18)L - log2/3 - log3/6 - 0.004,
\\        (1/36)L - 0.2262,                    L = log|k'|.
\\ PARI's ellheight is twice Silverman's, so hmin(PARI) = 2 * that.  If V are independent points with regulator R(V)
\\ (PARI normalization) on a curve of rank r, the index n = [E(Q) : <V>] satisfies
\\   r = 1: n^2 <= hhat(V)/hmin;   r = 2: n^2 <= R(V) * (2/sqrt 3)^2 / hmin^2   (Hermite: hmin <= gamma_2 sqrt(det)).
\\ So ellsaturation(E, V, nmax) with nmax = floor of that bound gives a basis: no ellratpoints search is needed.
\\ Then qfminim enumerates all lattice points of height <= Hmax (Silverman's upper bound, as in D10/D11).
read("d7b_ranks.gp");
NOSEARCH = 0; NOHEEGNER = 0;  \\ 1: use only the points stored by the D11 2-descent (no ellrank, no ellheegner)

sixfree(k) = {my(f = factor(abs(k)), r = sign(k)); for (i = 1, #f~, r *= f[i, 1]^(f[i, 2] % 6)); r;}

hminpari(k) =
{
  my(k6 = sixfree(k), L = log(abs(k6)), c);
  c = if (k6 < 0,
    [L/6 - log(2) - log(3)/2, L/24 - log(2)/4 - 5*log(3)/48, L/18 - 2*log(2)/9 - log(3)/4 - 0.004, L/36 - 0.2247],
    [L/6 - 2*log(2)/3 - 3*log(3)/4 - 0.006, L/24 - log(2)/6 - log(3)/6 - 0.002, L/18 - log(2)/3 - log(3)/6 - 0.004,
     L/36 - 0.2262]);
  2 * vecmin(c);
}

\\ one curve: returns a status string.  V = known independent points (may be empty), r = rank used.
cert1(p, L, b, s, k, r, V0) =
{
  my(m = (p - p % 6) / 6, E = ellinit([0, 0, 0, 0, k]), V = V0, src = "ellrank", hm, M, reg, nmax, T, Hx, Hmax, Q,
     found = 0, nv = 0);
  if (NOSEARCH && #V < r, return(Str("rank ", r, " NO_STORED_GENERATORS")));
  if (#V < r, my(R2 = ellrank(E, 1)); if (#R2[4] > #V, V = R2[4]));
  if (#V < r && r == 1 && !NOHEEGNER,
    my(hp = iferr(ellheegner(E), err, 0));
    if (hp != 0, V = [hp]; src = "heegner"));
  if (#V < r, return(Str("rank ", r, " NO_GENERATORS")));
  hm = hminpari(k);
  if (hm <= 0, return(Str("rank ", r, " HMIN_NONPOSITIVE")));
  M = ellheightmatrix(E, V); reg = matdet(M);
  nmax = floor(if (r == 1, sqrt(reg / hm), sqrt(reg) * (2 / sqrt(3)) / hm));
  if (nmax >= 2, V = ellsaturation(E, V, nmax); M = ellheightmatrix(E, V); reg = matdet(M));
  T = elltors(E);
  Hx = max(L * log(10) / 3, 2 * m * log(b));
  Hmax = Hx + log(432 * k^2) / 6 + 2.14 + 1;
  Q = qfminim(M, Hmax, 10^7, 2);
  foreach(Q[3], v,
    my(P = [0]);
    for (j = 1, #V, if (v[j], P = elladd(E, P, ellmul(E, V[j], v[j]))));
    foreach([1, -1], sg,
      my(Ps = ellmul(E, P, sg)); nv++;
      if (T[1] == 1, found += sol(Ps, p, b, s),
        for (j = 0, T[1] - 1, found += sol(elladd(E, Ps, ellmul(E, T[3][1], j)), p, b, s)))));
  Str("rank ", r, " gens ", src, " reg ", precision(reg, 8), " hmin ", precision(hm, 6), " nmax ", nmax,
      " Hmax ", round(Hmax), " lattice_points ", nv, " solutions ", found);
}

\\ all curves of infile with rank interval lo..hi in the given list of kinds; rank used = r
run13(p, L, infile, fname, lo, hi, r, bmin, bmax) =
{
  my(lines = readstr(infile), F, b, s, k, V);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 6 || F[5] != Str(lo) || F[6] != Str(hi), next);
    b = eval(F[2]); if (b < bmin || b > bmax, next);
    s = eval(F[3]); k = eval(F[4]);
    my(cv = Vec(lines[i]), nsp = 0, kk = 0);
    for (j = 1, #cv, if (cv[j] == " ", nsp++; if (nsp == 8, kk = j; break)));
    V = if (kk, eval(concat(cv[kk + 1 .. #cv])), []);
    write(fname, Str(p, " ", b, " ", s, " ", cert1(p, L, b, s, k, r, V))));
}
