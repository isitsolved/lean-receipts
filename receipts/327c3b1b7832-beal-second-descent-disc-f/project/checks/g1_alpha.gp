\\ Rank-1 side of the dichotomy: for E = E_{+b^5} (p = 23) with b in F* and w = -1, the image of a stored point P under
\\ alpha(P) = y - sqrt(D) (D = b^5, sqrt(D) = b^2 sqrt(b)) should be eps^{+-1} times a cube in K = Q(sqrt b).
inFstar(C) = issquarefree(C) && C % 3 == 2 && (C % 4 == 2 || C % 4 == 3) && qfbclassno(if ((-3*C) % 4 == 1, -3*C, -12*C)) % 3 != 0;
iscubeK(K, a) = #nfroots(K, x^3 - lift(a)) > 0;
{
  my(lines = readstr("d11_p23.txt"), F, b, s, cnt = 0, eps1 = 0, triv = 0, other = 0);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 9 || F[3] != "1" || F[5] != "1" || F[6] != "1", next);
    b = eval(F[2]);
    if (!inFstar(b), next);
    my(cv = Vec(lines[i]), nsp = 0, kk = 0);
    for (j = 1, #cv, if (cv[j] == " ", nsp++; if (nsp == 8, kk = j; break)));
    my(V = eval(concat(cv[kk + 1 .. #cv])));
    if (#V == 0, next);
    my(P = V[1], K = nfinit(t^2 - b), eu = quadunit(4*b), ep = Mod(real(eu) + imag(eu)*t, t^2 - b), a = Mod(P[2] - b^2*t, t^2 - b));
    cnt++;
    if (iscubeK(K, a), triv++,
      if (iscubeK(K, a * ep) || iscubeK(K, a / ep), eps1++, other++));
    if (cnt >= 60, break));
  print("F*, w = -1, p = 23: points tested ", cnt, "; alpha(P) = eps^{+-1} * cube: ", eps1, "; alpha(P) a cube: ", triv,
        "; other: ", other);
}
quit;
