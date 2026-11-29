\\ Timing test: the Thue equations of the unit case j = +-1 for a few C = 2, 3 mod 4 (eps in Z[sqrt C]).
\\ eps^j (u + v sqrt C)^3 has sqrt(C)-coefficient e*(3u^2 v + C v^3) + f*(u^3 + 3 C u v^2) =: F(u, v); it must equal
\\ +-C^m, m = (n - 1)/2.
formF(C, s) =
{
  my(e = quadunit(4 * C), a = real(e), b = s * imag(e));
  \\ F(x, 1) as a polynomial in x = u/v: b*x^3 + 3a*x^2 + 3bC*x + aC
  b * x^3 + 3 * a * x^2 + 3 * b * C * x + a * C;
}
{
  foreach([11, 14, 23, 31], C,
    foreach([1, -1], s,
      my(P = formF(C, s), t0 = getabstime(), T = thueinit(P, 1), sol = concat(thue(T, C^11), thue(T, -C^11)));
      print("C=", C, " j=", s, " solutions: ", sol, "  time ", getabstime() - t0, " ms")));
}
quit;
