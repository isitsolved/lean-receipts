\\ Round 11, Theorem D: C squarefree, 3 does not divide C, C != 1 mod 8, 3 does not divide h(Q(sqrt C)),
\\ C^n = 5 or 7 mod 9 (for n = 5 mod 6: C = 2, 4 mod 9), and the fundamental unit eps is NOT a cube in O_K/9.
iscube9(a, b, C) =
{
  \\ is a + b sqrt(C) a cube in (Z/9)[s]/(s^2 - C) ?
  for (x = 0, 8, for (y = 0, 8,
    my(g = Mod(Mod(x, 9) + Mod(y, 9) * s, s^2 - C), h = g^3);
    if (lift(polcoeff(lift(h), 0)) == a % 9 && lift(polcoeff(lift(h), 1)) == b % 9, return(1))));
  0;
}
epsab(C) =
{
  \\ eps = a + b sqrt(C) with a, b mod 9 (2 is invertible mod 9)
  my(D = if (C % 4 == 1, C, 4 * C), e = quadunit(D), x = real(e), y = imag(e));
  if (D % 4 == 0, [x % 9, y % 9], [lift(Mod(2 * x + y, 9) / 2), lift(Mod(y, 9) / 2)]);
}
inD(C, nmod6) =
{
  my(Cn, ab);
  if (!issquarefree(C) || C % 3 == 0 || C % 8 == 1, return(0));
  Cn = lift(Mod(C, 9)^nmod6);
  if (Cn != 5 && Cn != 7, return(0));
  if (quadclassunit(if (C % 4 == 1, C, 4 * C)).no % 3 == 0, return(0));
  ab = epsab(C);
  !iscube9(ab[1], ab[2], C);
}
{
  my(L = List());
  for (C = 2, 13441, if (inD(C, 5), listput(L, C)));
  print("Theorem D family for n = 5 mod 6 (e.g. p = 23), C <= 13441: ", #L, "; first: ", Vec(L)[1..min(15, #L)]);
  write("d2_FD.txt", Vec(L));
}
quit;
