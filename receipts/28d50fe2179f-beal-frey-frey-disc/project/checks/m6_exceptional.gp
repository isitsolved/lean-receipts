\\ Round 14: exceptional primes p for a prime l >= 5 dividing C.
\\ If l | C, a solution with exponent p (p >= 11, p != 13, p != l) forces a_l(f) = +-(l+1) mod P for a newform f of the
\\ relevant level; so p divides N_f(l) = Norm((l+1)^2 - a_l(f)^2), which is nonzero (Ramanujan) and at most (sqrt(l)+1)^4.
\\ E(l, class) = set of primes p >= 11, p != 13, p != l dividing some N_f(l), f of the levels of the class of C:
\\   class "2": 2 | C, 3 !| C (level 54); class "3": 3 | C, 2 !| C (288, 576); class "1": gcd(C,6) = 1 (288..1728).
LEV = [[54], [288, 576], [288, 576, 864, 1728]];
NAMES = ["2|C, 3!|C", "3|C, 2!|C", "gcd(C,6)=1"];
{
  my(FL = vector(3, i, List()));
  foreach([54, 288, 576, 864, 1728], N,
    my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), M = mfcoefs(mf, 1000));
    for (k = 1, #L, my(co = M * mftobasis(mf, L[k]));
      for (c = 1, 3, if (setsearch(Set(LEV[c]), N), listput(FL[c], co)))));
  for (c = 1, 3,
    print("class ", NAMES[c], " (", #FL[c], " forms):");
    forprime (l = 5, 100,
      my(S = Set());
      foreach(Vec(FL[c]), co,
        my(al = co[l + 1], v = (l + 1)^2 - al^2, n = if (type(v) == "t_POLMOD", norm(v), v));
        S = setunion(S, Set(select(q -> q >= 11 && q != 13 && q != l, factor(abs(n))[, 1]~))));
      print("  l = ", l, ": bound (sqrt(l)+1)^4 = ", floor((sqrt(l) + 1)^4), ", exceptional p: ", S)));
}
quit;
