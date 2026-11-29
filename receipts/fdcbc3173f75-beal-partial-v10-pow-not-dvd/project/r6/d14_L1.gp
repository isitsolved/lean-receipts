\\ D14: L(E,1) for the p = 23 curves Y^2 = X^3 + k whose 2-descent leaves rank 0 or 2 (w = +1).
\\ L(E,1) != 0 gives rank 0 by Kolyvagin, so the base b is ruled out.  Output per curve: b s k L1
{
  my(lines = readstr("t2_root23.txt"), F, E, L);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 7 || F[5] != "0" || F[6] != "2", next);
    E = ellinit([0, 0, 0, 0, eval(F[4])]);
    L = ellL1(E);
    write("d14_L1.txt", Str(F[2], " ", F[3], " ", F[4], " ", L)));
}
write("d14_done.txt", "DONE");
quit;
