read("d13_cert.gp");
worst = 10^9; wb = 0;
{
for (b = 2, 300,
  for (t = 0, 1,
    my(s = 1 - 2*t, k = s * b^5, E = ellinit([0,0,0,0,k]), R = ellrank(E), V, h, q);
    if (R[1] >= 1 && #R[4] >= 1 && hminpari(k) > 0,
      V = ellsaturation(E, R[4], 50);
      h = vecmin(vector(#V, j, ellheight(E, V[j])));
      q = h / hminpari(k);
      if (q < worst, worst = q; wb = [b, s, h, hminpari(k)]))));
}
print("min ratio (smallest saturated generator height)/hmin = ", worst, " at ", wb);
quit;
