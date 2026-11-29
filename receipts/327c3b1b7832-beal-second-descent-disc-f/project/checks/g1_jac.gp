\\ Jacobian of F_eps(u,v) = C^{r'} w^3 versus E_{-27 C^r}, r = 2r' + 1 (via ellfromeqn).
sixthpow(q) = my(a = numerator(q), b = denominator(q)); a > 0 && ispower(a, 6) && ispower(b, 6);
jaccheck(C, rp) =
{
  my(eu = quadunit(4*C), e = real(eu), f = imag(eu), lam = C^rp, r = 2*rp + 1, P, E, k);
  P = f*x^3 + 3*e*x^2 + 3*f*C*x + e*C - lam*y^3;
  E = ellinit(ellfromeqn(P));
  if (E.c4 != 0, return("j != 0"));
  k = -E.c6 / 864;
  sixthpow(k / (-27*C^r));
}
{
  foreach([2, 11, 14, 23, 35, 38], C,
    for (rp = 0, 2, print("C=", C, " r'=", rp, ": Jacobian isomorphic to E_{-27 C^", 2*rp + 1, "}: ", jaccheck(C, rp))));
}
quit;
