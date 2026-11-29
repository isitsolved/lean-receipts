\\ Certified L(E,1) != 0 for curves Y^2 = X^3 + k with root number +1.
\\ L(E,1) = 2 sum_{n>=1} a_n/n exp(-2 pi n / sqrt(N))  (N = conductor, w = +1).
\\ Hasse-Deligne: |a_n| <= d(n) sqrt(n) <= 2n, so the tail after M terms is at most
\\   T(M) = 4 exp(-2 pi (M+1)/sqrt N) / (1 - exp(-2 pi / sqrt N)).
\\ The a_n are exact integers (ellan); the sum is computed with 60 significant digits, so the rounding error is
\\ below M * 10^-55.  Certified when |S_M| > T(M) + M*10^-55.  Output: p b s k N M S_M T(M) status
default(realprecision, 60);
lcert(p, infile, fname) =
{
  my(lines = readstr(infile), F, E, N, M, an, S, T, x);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 7 || F[5] != "0" || F[6] != "2", next);
    E = ellinit([0, 0, 0, 0, eval(F[4])]);
    if (ellrootno(E) != 1, write(fname, Str(lines[i], " ROOTNO_NOT_PLUS1")); next);
    N = ellglobalred(E)[1];
    x = 2 * Pi / sqrt(N);
    M = ceil((log(4 / (1 - exp(-x))) + 30 * log(10)) / x);
    an = ellan(E, M);
    S = 2 * sum(n = 1, M, an[n] / n * exp(-x * n));
    T = 4 * exp(-x * (M + 1)) / (1 - exp(-x));
    write(fname, Str(p, " ", F[2], " ", F[3], " ", F[4], " ", N, " ", M, " ", precision(S, 12), " ",
                     precision(T, 3), " ", if (abs(S) > T + M * 10^-55, "certified", "NOT_CERTIFIED"))));
}
lcert(29, "t2_root29.txt", "c1_L29.txt");
lcert(23, "t2_root23.txt", "c1_L23.txt");
write("c1_done.txt", "DONE");
quit;
