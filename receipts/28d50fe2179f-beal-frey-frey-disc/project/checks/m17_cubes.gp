{
  foreach([1, -1, 27, -27], k,
    my(E = ellinit([0, 0, 0, 0, k]), r = ellrank(E), T = elltors(E));
    print("y^2 = x^3 + ", k, ": rank bounds ", r[1..2], ", torsion ", T[1], ", torsion points ", T[3], ", analytic rank ", ellanalyticrank(E)[1]));
}
quit;
