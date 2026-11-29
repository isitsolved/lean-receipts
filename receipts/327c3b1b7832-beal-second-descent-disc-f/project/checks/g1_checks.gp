\\ Round 13 checks.
\\ (1) disc of F(u,v) = f u^3 + 3e u^2 v + 3fC u v^2 + eC v^3 equals -108 C (e^2 - C f^2)^2.
{
  my(F = f*x^3 + 3*e*x^2 + 3*f*C*x + e*C);
  print("disc check: ", simplify(poldisc(F, x) + 108*C*(e^2 - C*f^2)^2) == 0);
}
\\ (2) Jacobian of F_eps(u,v) = lambda w^3 is E_{-27 C^r}, lambda = C^{r'}, r = 2r' + 1 (ellfromeqn).
sixthpow(q) = { my(a = numerator(q), b = denominator(q)); ispower(abs(a), 6) && ispower(b, 6) && a > 0; }
{
  foreach([2, 11, 14, 23, 35, 38], C,
    my(eu = quadunit(4*C), e = real(eu), f = imag(eu));
    for (rp = 0, 2,
      my(lam = C^rp, P = f*x^3 + 3*e*x^2 + 3*f*C*x + e*C - lam*y^3, ab = ellfromeqn(P), E = ellinit(ab),
         k = -E.c6/864, r = 2*rp + 1);
      if (E.c4 != 0, print("C=", C, " r'=", rp, ": j != 0 ?!"); next);
      print("C=", C, " r'=", rp, " Jacobian k/(-27 C^", r, ") is a sixth power: ", sixthpow(k / (-27*C^r))))));
}
\\ (3) family F*: C squarefree, C = 2 mod 3, C = 2, 3 mod 4, 3 does not divide h(Q(sqrt(-3C))).
inFstar(C) = issquarefree(C) && C % 3 == 2 && (C % 4 == 2 || C % 4 == 3) && qfbclassno(if ((-3*C) % 4 == 1, -3*C, -12*C)) % 3 != 0;
\\ prediction test on the curve data: E_{+b^r} with b in F*: w = +1 => rank 0; always rank <= 1.
test(fn, r) =
{
  my(lines = readstr(fn), F, b, s, lo, hi, w, nplus = 0, nminus = 0, badplus = 0, badrank2 = 0, ok0 = 0, rk1 = 0, und = 0);
  for (i = 1, #lines,
    F = strsplit(lines[i], " "); b = eval(F[2]); s = eval(F[3]); lo = eval(F[5]); hi = eval(F[6]); w = eval(F[7]);
    if (s != 1 || !inFstar(b), next);
    if (w == 1, nplus++; if (lo >= 1, badplus++), nminus++);
    if (lo >= 2, badrank2++);
    if (w == -1 && lo == 1 && hi == 1, rk1++);
    if (w == -1 && lo != hi, und++));
  print(fn, ": F* curves with w=+1: ", nplus, " (with 2-descent rank >= 1: ", badplus, "); w=-1: ", nminus,
        " (rank 1 proven: ", rk1, ", undetermined: ", und, "); any F* curve with rank >= 2: ", badrank2);
}
test("t2_root23.txt", 5);
test("t2_root29.txt", 5);
test("t2_root31.txt", 1);
{
  my(L = List()); for (C = 2, 13441, if (inFstar(C), listput(L, C)));
  print("F*, C <= 13441: ", #L); write("g1_Fstar.txt", Vec(L));
}
quit;
