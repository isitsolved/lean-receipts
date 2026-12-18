"""Direct determinant via derivative of the branch polynomial. Independent
of chi sums through degrees two, three or four. Reuse Verify's field model.
"""
from pathlib import Path
from collections import defaultdict
import json
from Verify import Model, U, np
if not __debug__:raise SystemExit("Enable assertions")

def determinant(M,V):
    p=M.p
    z=np.array([V @ M.Z[[(i*j)%7 for j in range(1,6)]]%p for i in range(1,7)])
    val=np.zeros(len(V),dtype=np.int64)
    for i in M.reps:
        local=np.tile(M.Z[0],(len(V),1))
        for j in range(1,7):
            if i!=j:local=M.times(local,(z[i-1]-z[j-1])%p)
        indices=M.logs(local)
        assert np.all(indices>=0)
        val+=pow(i,-1,7)*indices
    return np.array(U)[val%7]