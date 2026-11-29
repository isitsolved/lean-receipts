\\ D11: Mordell curves Y^2 = X^3 +- b^5 for (3,4,23) (23 = 6*3 + 5), b in [b0, b1]; same output format as d7b_ranks.gp.
read("d7b_ranks.gp");
run2(p, b0, b1, fname) =
{
  my(r = p % 6, E, R, T, k, ts);
  for (b = b0, b1,
    foreach([1, -1], s,
      k = s * b^r;
      E = ellinit([0, 0, 0, 0, k]);
      R = ellrank(E);
      T = elltors(E);
      ts = 0;
      foreach(T[3], g, for (j = 1, T[1], ts += sol(ellmul(E, g, j), p, b, s)));
      write(fname, Str(p, " ", b, " ", s, " ", k, " ", R[1], " ", R[2], " ", T[1], " ", ts, " ", R[4]))));
}
