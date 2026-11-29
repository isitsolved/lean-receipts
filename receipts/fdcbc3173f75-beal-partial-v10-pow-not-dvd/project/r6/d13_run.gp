read("d13_cert.gp");
NOSEARCH = 1;
run13(23, 94.95, "d11_p23.txt", "d13_r1.txt", 1, 1, 1, 3698, 13441);
run13(23, 94.95, "d11_p23.txt", "d13_r2.txt", 2, 2, 2, 3698, 13441);
write("d13_done.txt","DONE");
quit;
