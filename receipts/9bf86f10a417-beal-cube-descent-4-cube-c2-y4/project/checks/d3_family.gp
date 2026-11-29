\\ Round 11, Theorem D2 (2-adic): C squarefree, C = 5 mod 8, 3 does not divide C, 3 does not divide h(Q(sqrt C)),
\\ and the fundamental unit is not in Z[sqrt C] (i.e. it reduces to a primitive cube root of unity in O_K/2 = F_4).
inD2(C) =
{
  my(e);
  if (!issquarefree(C) || C % 8 != 5 || C % 3 == 0, return(0));
  if (quadclassunit(C).no % 3 == 0, return(0));
  e = quadunit(C);              \\ x + y w, w = (1 + sqrt C)/2; e in Z[sqrt C] iff y even
  imag(e) % 2 == 1;
}
{
  my(L = List(), tot = 0);
  for (C = 2, 13441, if (issquarefree(C) && C % 8 == 5 && C % 3 != 0 && quadclassunit(C).no % 3 != 0, tot++);
                    if (inD2(C), listput(L, C)));
  print("C = 5 mod 8, squarefree, 3 not dividing C or h: ", tot, "; with eps not in Z[sqrt C] (Theorem D2): ", #L,
        "; first: ", Vec(L)[1..min(12, #L)]);
  write("d3_FD2.txt", Vec(L));
}
quit;
