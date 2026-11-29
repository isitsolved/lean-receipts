\\ T2: root numbers of the Mordell curves Y^2 = X^3 + k used in D7b/D10/D11 (k = +-b^r).
\\ Output per curve: p b sign k rank_lo rank_hi rootno
rt(infile, fname) =
{
  my(lines = readstr(infile), F, k, E);
  for (i = 1, #lines,
    F = strsplit(lines[i], " ");
    if (#F < 6, next);
    k = eval(F[4]);
    E = ellinit([0, 0, 0, 0, k]);
    write(fname, Str(F[1], " ", F[2], " ", F[3], " ", k, " ", F[5], " ", F[6], " ", ellrootno(E))));
}
rt("d7b_p31.txt", "t2_root31.txt");
rt("d7b_p29.txt", "t2_root29.txt");
rt("d11_p23.txt", "t2_root23.txt");
write("t2_done.txt", "ALLDONE");
quit;
