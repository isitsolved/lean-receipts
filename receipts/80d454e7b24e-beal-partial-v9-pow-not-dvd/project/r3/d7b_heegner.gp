\\ D7b, rank-1 curves of (3,4,29) where ellrank found no generator: find a point with ellheegner, then rerun the
\\ lattice search of d7b_pos.gp on it.  Lines: p b s height(Heegner point) Hmax lattice_points solutions.
read("d7b_ranks.gp");
heeg(p, L, fname, infile) =
{
  my(m = (p - p % 6) / 6, lines = readstr(infile), F, b, s, k, E, G, V, M, T, Hx, Hmax, Q, found, nv);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 6 || eval(F[5]) != 1 || eval(F[6]) != 1, next);
    my(cv = Vec(lines[i]), nsp = 0, kk = 0);
    for (j = 1, #cv, if (cv[j] == " ", nsp++; if (nsp == 8, kk = j; break)));
    if (#eval(concat(cv[kk + 1 .. #cv])) >= 1, next);           \\ generator already known
    b = eval(F[2]); s = eval(F[3]); k = eval(F[4]);
    E = ellinit([0, 0, 0, 0, k]);
    G = iferr(ellheegner(E), err, []);
    if (G == [], write(fname, Str(p, " ", b, " ", s, " heegner failed")); next);
    V = ellsaturation(E, [G], 100);
    M = ellheightmatrix(E, V); T = elltors(E);
    Hx = max(L * log(10) / 3, 2 * m * log(b));
    Hmax = 2 * (Hx / 2 + log(432 * k^2) / 12 + 1.07) + 1;
    Q = qfminim(M, Hmax, 10^6, 2); found = 0; nv = 0;
    foreach(Q[3], v,
      my(P = ellmul(E, V[1], v[1]));
      foreach([1, -1], sg,
        my(Ps = ellmul(E, P, sg)); nv++;
        if (T[1] == 1, found += sol(Ps, p, b, s),
          for (j = 0, T[1] - 1, found += sol(elladd(E, Ps, ellmul(E, T[3][1], j)), p, b, s)))));
    write(fname, Str(p, " ", b, " ", s, " height ", round(ellheight(E, V[1]) * 100) / 100., " Hmax ", round(Hmax),
                     " lattice_points ", nv, " solutions ", found)));
}
heeg(29, 68.991, "d7b_heeg29.txt", "d7b_p29.txt");
write("d7b_heeg_done.txt", "ALLDONE");
quit;
