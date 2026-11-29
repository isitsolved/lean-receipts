\\ Round 8, Theorem A checks (short).
\\ (1) The family F: b squarefree, b != 7 mod 8, 3 does not divide b, 3 does not divide h(Q(sqrt(-b))); b <= 13441.
\\ (2) Descent lemma test: every X^2 + b Y^2 = Z^3 with gcd(X, bY) = 1, Z odd, small X, Y, for b in F,
\\     has X + Y sqrt(-b) = gamma^3 with gamma in the ring of integers.
inF(b) =
{
  my(D);
  if (!issquarefree(b) || b % 8 == 7 || b % 3 == 0, return(0));
  D = if (b % 4 == 3, -b, -4 * b);
  qfbclassno(D) % 3 != 0;
}
{
  my(cnt = 0, tot = 0, L = List());
  for (b = 2, 13441, if (issquarefree(b) && b % 8 != 7 && b % 3 != 0, tot++; if (inF(b), cnt++; listput(L, b))));
  print("squarefree b <= 13441 with b != 7 mod 8 and 3 not dividing b: ", tot, "; in F (3 not dividing h): ", cnt);
  write("a1_F.txt", Vec(L));
}
\\ descent lemma test
{
  my(bad = 0, tested = 0);
  foreach([2, 5, 10, 11, 13, 14, 19, 22], b,
    if (!inF(b), print("b = ", b, " not in F, skipped"); next);
    for (X = -300, 300, for (Y = 1, 300,
      if (gcd(X, b * Y) != 1, next);
      my(N = X^2 + b * Y^2, Z);
      if (N % 2 == 0 || !ispower(N, 3, &Z), next);
      tested++;
      my(K = nfinit(t^2 + b), r = nfroots(K, x^3 - (X + Y * t)));
      if (#r == 0, bad++; print("NOT A CUBE: b=", b, " X=", X, " Y=", Y)))));
  print("descent lemma: ", tested, " solutions tested, ", bad, " not cubes");
}
quit;
