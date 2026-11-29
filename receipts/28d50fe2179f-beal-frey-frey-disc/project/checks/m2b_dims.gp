print("dim S_2(Gamma_0(18)) = ", mfdim([18, 2], 1), ", new part at 18: ", mfdim([18, 2], 0), "; new part at 54: ", mfdim([54, 2], 0), ", fields ", apply(poldegree, mffields(mfinit([54, 2], 0))));
quit;
