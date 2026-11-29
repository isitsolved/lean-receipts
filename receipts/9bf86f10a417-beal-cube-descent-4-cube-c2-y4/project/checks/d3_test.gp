\\ Test of the unit argument (Theorem D2): for C = 5 mod 8 in the family, every coprime solution of X^2 - C Y^2 = +-Z^3
\\ with Z odd (so X even, Y odd) should have X + Y sqrt(C) = +-gamma^3, i.e. the unit exponent j = 0.
{
  my(tested = 0, bad = 0);
  foreach([5, 13, 29, 53, 61], C,
    my(K = nfinit(t^2 - C));
    for (X = 0, 600, for (Y = 1, 600,
      if (gcd(X, C * Y) != 1, next);
      my(N = X^2 - C * Y^2, Z);
      if (N == 0 || !ispower(abs(N), 3, &Z) || Z % 2 == 0, next);
      tested++;
      if (#nfroots(K, x^3 - (X + Y * t)) == 0 && #nfroots(K, x^3 + (X + Y * t)) == 0, bad++;
        print("not a cube: C=", C, " X=", X, " Y=", Y)))));
  print("unit test (D2): ", tested, " coprime solutions with Z odd; X + Y sqrt(C) not a cube: ", bad);
}
quit;
