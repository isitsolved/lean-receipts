\\ Round 14, step 2: (a) complete the level census with B up to 260 (all residues of B mod 256, b mod 256 and 243),
\\ (b) the weight-2 newforms of levels 288, 576, 864, 1728: dimensions and coefficient fields.
{
  my(S = Map());
  for (B = 1, 260, for (b = -260, 260,
    if (b == 0 || gcd(B, b) != 1, next);
    my(a = B^2, c = a^2 + b^3);
    if (c == 0 || gcd(c, 6) != 1, next);
    my(N = ellglobalred(ellinit([0, 0, 0, 3*b, -2*a]))[1], key = [valuation(N, 2), valuation(N, 3)]);
    mapput(S, key, 1)));
  print("levels (v2, v3) found with B <= 260, |b| <= 260: ", Mat(S)[,1]~);
}
{
  foreach([288, 576, 864, 1728], N,
    my(t0 = getabstime(), mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), P = mffields(mf));
    print("N = ", N, ": dim new = ", mfdim(mf), ", Galois orbits = ", #L, ", degrees = ", apply(poldegree, P),
          "  (", getabstime() - t0, " ms)"));
}
quit;
