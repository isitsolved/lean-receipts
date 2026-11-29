\\ Round 10: Theorem C family (3 does not divide C, any prime exponents), C <= 13441.
\\ c = squarefree part of C (C = f^2 c), c != 7 mod 8, 3 does not divide h(Q(sqrt(-c))) (c = 1: Q(i), h = 1).
inC(C) =
{
  my(c = core(C), D);
  if (C % 3 == 0 || c % 8 == 7, return(0));
  if (c == 1, return(1));
  D = if (c % 4 == 3, -c, -4 * c);
  qfbclassno(D) % 3 != 0;
}
{
  my(L = List(), n3mod8 = 0);
  for (C = 2, 13441, if (inC(C), listput(L, C); if (core(C) % 8 == 3, n3mod8++)));
  print("Theorem C family, C <= 13441: ", #L, " (of which c = 3 mod 8, needing prime n >= 7: ", n3mod8, ")");
  write("c2_FC.txt", Vec(L));
}
quit;
