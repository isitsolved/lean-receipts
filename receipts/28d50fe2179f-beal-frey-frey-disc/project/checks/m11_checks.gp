\\ Round 14: checks of the local analysis of E_{a,b}: Y^2 = X^3 + 3bX - 2a, a = B^2, c = a^2 + b^3 = s C^p.
\\ (1) Diagnosis of the anomalies of m7b_levels.gp (same construction, copied): there c was fixed modulo a high power
\\     of one prime only, so at the other prime v(c) was not controlled, or gcd(a, b) > 1.
{
  my(B = 11, a = B^2, b = truncate(sqrtn(-a^2 + O(2^40), 3)));
  if (b > 2^39, b -= 2^40); b += 2^40;
  my(c = a^2 + b^3);
  print("(1) m7b 2-block B = 11: v2(c) = ", valuation(c, 2), ", v3(c) = ", valuation(c, 3), ", gcd(a,b) = ", gcd(a, b));
  foreach([1, 10], B,
    my(a = B^2, r = -a^2, b = truncate(sqrtn(r + O(3^30), 3)));
    if (b > 3^30 / 2, b -= 3^30); b += 3^30;
    my(c = a^2 + b^3);
    print("(1) m7b 3-block B = ", B, ": v3(c) = ", valuation(c, 3), ", v2(c) = ", valuation(c, 2), ", gcd(a,b) = ", gcd(a, b)));
}
addto(~M, key, val) = if (mapisdefined(M, key), mapput(M, key, setunion(mapget(M, key), Set([val]))), mapput(M, key, Set([val])));
\\ (2) Tate's algorithm at 2 for c odd: predicted type II (f2 = 6) for B odd, type II (f2 = 6) for B even and
\\     b = 3 mod 4, type III (f2 = 5) for B even and b = 1 mod 4.  Key [B mod 2, b mod 4], value [f2, Kodaira code].
{
  my(M = Map());
  for (B = 0, 2^8 - 1, for (b = 0, 2^8 - 1,
    my(BB = B + 2^8, bb = b + 3 * 2^8, a = BB^2, c = a^2 + bb^3);
    if (c % 2 == 0, next);
    my(r = elllocalred(ellinit([0, 0, 0, 3*bb, -2*a]), 2));
    addto(~M, [B % 2, b % 4], [r[1], r[2]])));
  print("(2) at 2, c odd: [B mod 2, b mod 4] -> {[f2, Kodaira]}: ", Mat(M));
}
\\ (3) Tate's algorithm at 3 for 3 !| c: f3 = 3 (type II) iff 9 !| a(a^2 + 3b + 2), else f3 = 2 (type III).
\\     Predicted: 3 | B -> 2; B = +-1 mod 9 -> 3; B = +-2 mod 9 -> 2 iff 3 | b; B = +-4 mod 9 -> 2 iff b = 1 mod 3.
{
  my(M = Map(), bad = 0);
  for (B = 0, 3^5 - 1, for (b = 0, 3^5 - 1,
    my(BB = B + 3^5, bb = b + 2 * 3^5, a = BB^2, c = a^2 + bb^3);
    if (c % 3 == 0, next);
    my(r = elllocalred(ellinit([0, 0, 0, 3*bb, -2*a]), 3), pred = if ((a * (a^2 + 3*bb + 2)) % 9 == 0, 2, 3));
    if (r[1] != pred, bad++);
    addto(~M, [B % 9, b % 3], [r[1], r[2]])));
  print("(3) at 3, 3 !| c: [B mod 9, b mod 3] -> {[f3, Kodaira]}: ", Mat(M));
  print("(3) mismatches with the rule 9 | a(a^2+3b+2) <=> f3 = 2: ", bad);
}
\\ (4) 2 | C: v2(c) = 23 or 46 (B odd, b odd). Predicted: multiplicative, f2 = 1, type I_n with n = v2(c) - 6.
{
  my(S = Map());
  forstep (B = 1, 2^9 - 1, 2,
    my(a = B^2, b0 = truncate(sqrtn(-a^2 + O(2^80), 3)));
    foreach([23, 46], k,
      foreach([1, 3, 5], t,
        my(b = b0 + t * 2^k + 2^81, c = a^2 + b^3, r = elllocalred(ellinit([0, 0, 0, 3*b, -2*a]), 2));
        addto(~S, [valuation(c, 2)], [r[1], r[2] - 4]))));
  print("(4) 2 | C: [v2(c)] -> {[f2, n of I_n]}: ", Mat(S));
}
\\ (5) 3 | C: v3(c) = 23 or 46 (needs B = +-1 mod 9). Predicted: additive, potentially multiplicative, f3 = 2,
\\     type I_n^* with n = v3(c) - 3 (Kodaira code -(n + 4) in PARI).
{
  my(S = Map(), cnt = 0);
  for (B = 1, 3^6 - 1,
    if (B % 3 == 0, next);
    my(a = B^2, r0 = -a^2);
    if (r0 % 9 != 8 && r0 % 9 != 1, next);
    cnt++;
    my(b0 = truncate(sqrtn(r0 + O(3^80), 3)));
    foreach([23, 46], k,
      foreach([1, 2, 4], t,
        my(b = b0 + t * 3^(k - 1) + 3^81, c = a^2 + b^3, r = elllocalred(ellinit([0, 0, 0, 3*b, -2*a]), 3));
        addto(~S, [valuation(c, 3)], [r[1], -r[2] - 4]))));
  print("(5) 3 | C (", cnt, " residues B mod 729 with -B^4 a 3-adic cube): [v3(c)] -> {[f3, n of I_n^*]}: ", Mat(S));
  print("(5) B mod 9 must be +-1: ", Set(select(B -> B % 3 && (((-B^4) % 9) == 8 || ((-B^4) % 9) == 1), [1..8])));
}
\\ (6) 6 | C: v2(c) = v3(c) = 23 by CRT; predicted 2,3-part of the conductor 2 * 3^2 = 18.
{
  my(out = List());
  foreach([1, 17, 19, 35, 37, 53], B,
    my(a = B^2, b2 = truncate(sqrtn(-a^2 + O(2^80), 3)) + 2^23, b3 = truncate(sqrtn(-a^2 + O(3^80), 3)) + 3^22);
    my(b = lift(chinese(Mod(b2, 2^60), Mod(b3, 3^50))) + 2^60 * 3^50, c = a^2 + b^3, E = ellinit([0, 0, 0, 3*b, -2*a]));
    listput(out, [B, valuation(c, 2), valuation(c, 3), 2^elllocalred(E, 2)[1] * 3^elllocalred(E, 3)[1]]));
  print("(6) 6 | C: [B, v2(c), v3(c), 2-3 part of N]: ", Vec(out));
}
quit;
