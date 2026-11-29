\\ Round 14, m6b: is p = 13 excluded too? For each class and prime 5 <= l <= 97: does 13 divide some
\\ Norm((l+1)^2 - a_l(f)^2) (l != 13), resp. some Norm(a_13(f)^2 - 1) (l = 13)? (irreducibility at 13: [FNS, Prop. 2.4])
LEV = [[54], [288, 576], [288, 576, 864, 1728]];
NAMES = ["2|C, 3!|C", "3|C, 2!|C", "gcd(C,6)=1"];
{
  my(FL = vector(3, i, List()));
  foreach([54, 288, 576, 864, 1728], N,
    my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), M = mfcoefs(mf, 100));
    for (k = 1, #L, my(co = M * mftobasis(mf, L[k]));
      for (c = 1, 3, if (setsearch(Set(LEV[c]), N), listput(FL[c], co)))));
  for (c = 1, 3,
    my(bad = List());
    forprime (l = 5, 97,
      my(hit = 0);
      foreach(Vec(FL[c]), co,
        my(al = co[l + 1], v = if (l == 13, al^2 - 1, (l + 1)^2 - al^2), n = if (type(v) == "t_POLMOD", norm(v), v));
        if (n % 13 == 0, hit = 1));
      if (hit, listput(bad, l)));
    print("class ", NAMES[c], ": primes l <= 97 for which p = 13 is NOT excluded: ", Vec(bad)));
}
quit;
