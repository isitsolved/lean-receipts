\\ T2: local root numbers at 2 and 3 of y^2 = x^3 + k, for one k in every class of
\\ Q2*/Q2*^6 x Q3*/Q3*^6 (k = s * 2^v2 * 3^v3 * u, u a unit mod 72), both signs.
\\ Output per curve: k w2 w3
{
  for (v2 = 0, 5,
    for (v3 = 0, 5,
      for (u = 1, 71,
        if (gcd(u, 6) == 1,
          forstep (sg = 1, -1, -2,
            my(k = sg * 2^v2 * 3^v3 * u, E = ellinit([0, 0, 0, 0, k]));
            write("t2_local.txt", Str(k, " ", ellrootno(E, 2), " ", ellrootno(E, 3))))))));
}
write("t2_local_done.txt", "DONE");
quit;
