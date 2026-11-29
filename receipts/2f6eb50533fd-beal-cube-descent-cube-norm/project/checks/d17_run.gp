read("d13_cert.gp");
NOSEARCH = 0; NOHEEGNER = 0;
\ rank 1 and 2 curves still open for p = 23, smallest b first; generators by ellrank(E, 1) only
run13(23, 94.95, "d17_open.txt", "d17_r1.txt", 1, 1, 1, 2, 13441);
write("d17_done.txt", "DONE");
quit;
