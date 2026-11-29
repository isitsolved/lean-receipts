\\ Round 14, control (B): levels when 2 | C or 3 | C. Construct a = B^2, b with a^2 + b^3 = 0 mod 2^40 (resp. 3^30),
\\ i.e. c = a^2 + b^3 highly divisible by 2 (resp. 3), as for c = C^p with p = 23, and read off the conductor at 2 and 3.
{
  foreach([1, 3, 5, 7, 9, 11, 13, 15, 17, 19], B,
    my(a = B^2, b = truncate(sqrtn(-a^2 + O(2^40), 3)));
    if (b > 2^39, b -= 2^40); b += 2^40;
    my(E = ellinit([0, 0, 0, 3*b, -2*a]), N = ellglobalred(E)[1], c = a^2 + b^3);
    print("B = ", B, ": v2(c) = ", valuation(c, 2), ", v2(N) = ", valuation(N, 2), ", v3(N) = ", valuation(N, 3)));
  foreach([1, 2, 4, 5, 7, 8, 10, 11, 13, 14], B,
    my(a = B^2, r = -a^2);
    if (r % 9 != 1 && r % 9 != 8, print("B = ", B, ": -a^2 not a cube mod 9, skip"); next);
    my(b = truncate(sqrtn(r + O(3^30), 3)));
    if (b > 3^30 / 2, b -= 3^30); b += 3^30;
    my(E = ellinit([0, 0, 0, 3*b, -2*a]), N = ellglobalred(E)[1], c = a^2 + b^3);
    print("B = ", B, ": v3(c) = ", valuation(c, 3), ", v2(N) = ", valuation(N, 2), ", v3(N) = ", valuation(N, 3)));
  \\ both 2 and 3 dividing c
  foreach([1, 5, 7, 11, 13], B,
    my(a = B^2, m = 2^40 * 3^30, r = -a^2);
    if (r % 9 != 1 && r % 9 != 8, next);
    my(b2 = truncate(sqrtn(r + O(2^40), 3)), b3 = truncate(sqrtn(r + O(3^30), 3)), b = lift(chinese(Mod(b2, 2^40), Mod(b3, 3^30))));
    if (b > m / 2, b -= m); b += m;
    my(E = ellinit([0, 0, 0, 3*b, -2*a]), N = ellglobalred(E)[1]);
    print("B = ", B, ", 6-divisible c: v2(N) = ", valuation(N, 2), ", v3(N) = ", valuation(N, 3)));
}
quit;
