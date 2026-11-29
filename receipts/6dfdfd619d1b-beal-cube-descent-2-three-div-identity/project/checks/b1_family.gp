\\ Round 9: the extended family of Theorem B, C <= 13441.
\\ C >= 2, every prime exponent of C odd, c = rad(C) = squarefree part, c != 7 mod 8, 3 does not divide h(Q(sqrt(-c))),
\\ and either 3 does not divide C, or v_3(C) = 1 and C = 6 mod 9.
inB(C) =
{
  my(f = factor(C), c = 1, D);
  for (i = 1, #f~, if (f[i, 2] % 2 == 0, return(0)); c *= f[i, 1]);
  if (c % 8 == 7, return(0));
  if (C % 3 == 0, if (valuation(C, 3) != 1 || C % 9 != 6, return(0)));
  D = if (c % 4 == 3, -c, -4 * c);
  qfbclassno(D) % 3 != 0;
}
inA(C) = issquarefree(C) && C % 8 != 7 && C % 3 != 0 && qfbclassno(if (C % 4 == 3, -C, -4 * C)) % 3 != 0;
{
  my(LB = List(), nA = 0, n3 = 0, nsq = 0);
  for (C = 2, 13441, if (inB(C), listput(LB, C); if (inA(C), nA++, if (C % 3 == 0, n3++, nsq++))));
  print("Theorem B family, C <= 13441: ", #LB, " (Theorem A: ", nA, "; new with 3 | C: ", n3, "; new non-squarefree: ", nsq, ")");
  write("b1_FB.txt", Vec(LB));
}
quit;
