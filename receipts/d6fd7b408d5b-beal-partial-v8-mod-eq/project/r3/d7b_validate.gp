\\ Validation of the lattice search: the known non-primitive solution 6973568802^3 + 14348907^4 = 9^31 gives the
\\ point (-2, 1) on Y^2 = X^3 + 9.  Enumerate the lattice as in d7b_pos.gp and report every point whose
\\ scaled coordinates are integral with Y a square, primitive or not.
E = ellinit([0, 0, 0, 0, 9]);
R = ellrank(E);
V = ellsaturation(E, R[4], 100);
M = ellheightmatrix(E, V);
T = elltors(E);
m = 5; b = 9; p = 31;
Hx = max(62.892 * log(10) / 3, 2 * m * log(b));
Hmax = Hx + log(432 * 81) / 6 + 3.14;
Q = qfminim(M, Hmax, 10^6, 2);
print("rank ", R[1], " generators ", V, " lattice vectors ", Q[1], " Hmax ", Hmax);
{
  foreach(Q[3], v,
    my(P = [0]);
    for (j = 1, #V, if (v[j], P = elladd(E, P, ellmul(E, V[j], v[j]))));
    foreach([1, -1], sg,
      my(Ps = ellmul(E, P, sg), Pt);
      for (jt = 0, T[1] - 1,
        Pt = if (T[1] == 1, Ps, elladd(E, Ps, ellmul(E, T[3][1], jt)));
        if (#Pt == 2,
          my(X = Pt[1] * b^(2*m), Y = Pt[2] * b^(3*m), t);
          if (denominator(X) == 1 && denominator(Y) == 1 && Y != 0 && issquare(abs(Y), &t),
            if (X < 0 && (-X)^3 + t^4 == b^p, print("order A^3+B^4=b^p: A=", -X, " B=", t, " gcd=", gcd(-X, b), "  point ", Pt));
            if (X > 0 && X^3 + b^p == t^4, print("order A^3+b^p=C^4: A=", X, " C=", t, " gcd=", gcd(X, b), "  point ", Pt)))))));
}
quit;
