\\ D7b: Mordell curves for the remaining (3,4,p), p = 6m + r prime.
\\ For a primitive solution with the p-th power term equal to b^p (b >= 2, b^p below the Baker bound):
\\   A^3 + B^4 = b^p  gives (X, Y) = (-A/b^(2m), B^2/b^(3m)) on Y^2 = X^3 + b^r   (sign +1)
\\   A^3 + b^p = C^4  gives (X, Y) = ( A/b^(2m), C^2/b^(3m)) on Y^2 = X^3 + b^r   (sign +1)
\\   A^4 + b^p = C^3  gives (X, Y) = ( C/b^(2m), A^2/b^(3m)) on Y^2 = X^3 - b^r   (sign -1)
\\ (Lean: BealSieve.mordell_i, mordell_ii, mordell_iii).  If the rank is 0, every rational point is torsion; we check
\\ that no torsion point gives a primitive solution.  Output, one line per curve:
\\   p b sign k rank_lower rank_upper torsion_order torsion_gives_solution generators

\\ does the rational point P on Y^2 = X^3 + s b^r give a primitive solution of one of the three orders?
sol(P, p, b, s) =
{
  my(m = (p - p % 6) / 6, X, Y, A, B, C, t);
  if (#P < 2, return(0));
  X = P[1] * b^(2*m); Y = P[2] * b^(3*m);
  if (denominator(X) != 1 || denominator(Y) != 1 || Y == 0, return(0));
  if (!issquare(abs(Y), &t), return(0));
  if (s == 1,
    \\ order A^3 + B^4 = b^p: A = -X, B = t;  order A^3 + b^p = C^4: A = X, C = t
    if (X < 0 && gcd(-X, b) == 1 && (-X)^3 + t^4 == b^p, return(1));
    if (X > 0 && gcd(X, b) == 1 && X^3 + b^p == t^4, return(1)),
    \\ order A^4 + b^p = C^3: C = X, A = t
    if (X > 0 && gcd(X, b) == 1 && t^4 + b^p == X^3, return(1)));
  0;
}

run(p, bmax, fname) =
{
  my(r = p % 6, E, R, T, k, ts);
  for (b = 2, bmax,
    foreach([1, -1], s,
      k = s * b^r;
      E = ellinit([0, 0, 0, 0, k]);
      R = ellrank(E);
      T = elltors(E);
      ts = 0;
      foreach(T[3], g, for (j = 1, T[1], ts += sol(ellmul(E, g, j), p, b, s)));
      write(fname, Str(p, " ", b, " ", s, " ", k, " ", R[1], " ", R[2], " ", T[1], " ", ts, " ", R[4]))));
}
