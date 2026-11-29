\\ Round 14: exhaustive local conductor exponents of E_{a,b}: Y^2 = X^3 + 3bX - 2a, a = B^2.
\\ At 2 with c = a^2 + b^3 odd (2 !| C): v2(Delta) = 6, the model is minimal, Ogg gives f2 = 7 - m in {2,4,5,6}.
\\ We enumerate B mod 2^10 and b mod 2^10 (representatives), keeping c odd, and record f2 = elllocalred(E,2)[1].
\\ Stability check: the same with representatives shifted by 2^10 and 2^11 gives the same set.
f2set(sh) =
{
  my(S = Map());
  for (B = 0, 2^10 - 1, for (b = 0, 2^10 - 1,
    my(BB = B + sh, bb = b + sh, a = BB^2, c = a^2 + bb^3);
    if (c % 2 == 0 || gcd(BB, bb) % 2 == 0, next);
    my(f = elllocalred(ellinit([0, 0, 0, 3*bb, -2*a]), 2)[1]);
    mapput(S, f, 1)));
  Mat(S)[, 1]~;
}
print("f2 with c odd (shift 0): ", f2set(0));
print("f2 with c odd (shift 2^10): ", f2set(2^10));
print("f2 with c odd (shift 3*2^10+7): ", f2set(3 * 2^10 + 7));
\\ At 3 with c = a^2 + b^3 prime to 3 (3 !| C): v3(Delta) = 3, additive, Ogg gives f3 in {2, 3}.
f3set(sh) =
{
  my(S = Map());
  for (B = 0, 3^6 - 1, for (b = 0, 3^6 - 1,
    my(BB = B + sh, bb = b + sh, a = BB^2, c = a^2 + bb^3);
    if (c % 3 == 0 || gcd(BB, bb) % 3 == 0, next);
    my(f = elllocalred(ellinit([0, 0, 0, 3*bb, -2*a]), 3)[1]);
    mapput(S, f, 1)));
  Mat(S)[, 1]~;
}
print("f3 with c prime to 3 (shift 0): ", f3set(0));
print("f3 with c prime to 3 (shift 3^6+1): ", f3set(3^6 + 1));
quit;
