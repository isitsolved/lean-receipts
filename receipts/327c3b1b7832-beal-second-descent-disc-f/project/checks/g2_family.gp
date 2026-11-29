\\ Round 13, Theorem G family: F* = {C squarefree, C = 2 mod 3, C = 2, 3 mod 4, 3 does not divide h(Q(sqrt(-3C)))},
\\ and the root numbers of E_C and E_{C^5} (Theorem G: w = +1 gives rank 0 for all primes p = r mod 6).
inFstar(C) = issquarefree(C) && C % 3 == 2 && (C % 4 == 2 || C % 4 == 3) && qfbclassno(if ((-3*C) % 4 == 1, -3*C, -12*C)) % 3 != 0;
{
  my(n = 0, n5 = 0, n1 = 0, nboth = 0, L5 = List(), L1 = List(), Lb = List(), oddrule = 1);
  for (C = 2, 13441,
    if (!inFstar(C), next);
    n++;
    my(w1 = ellrootno(ellinit([0,0,0,0,C])), w5 = ellrootno(ellinit([0,0,0,0,C^5])));
    if (w5 == 1, n5++; listput(L5, C));
    if (w1 == 1, n1++; listput(L1, C));
    if (w1 == 1 && w5 == 1, nboth++; listput(Lb, C));
    if (C % 2 == 1, if ((w5 == 1) != (C % 9 == 2) || (w1 == 1) != (C % 9 == 5), oddrule = 0)));
  print("F*, C <= 13441: ", n, "; w(E_{C^5}) = +1 (all p = 5 mod 6): ", n5, "; w(E_C) = +1 (all p = 1 mod 6): ", n1,
        "; both (all primes p >= 5): ", nboth);
  print("odd C: w(E_{C^5}) = +1 iff C = 2 mod 9 and w(E_C) = +1 iff C = 5 mod 9 holds for all: ", oddrule);
  print("first with w5 = +1: ", Vec(L5)[1..min(12, #L5)]);
  print("first with w1 = +1: ", Vec(L1)[1..min(12, #L1)]);
  print("first with both: ", Vec(Lb)[1..min(12, #Lb)]);
  write("g2_G5.txt", Vec(L5)); write("g2_G1.txt", Vec(L1)); write("g2_Gboth.txt", Vec(Lb));
}
quit;
