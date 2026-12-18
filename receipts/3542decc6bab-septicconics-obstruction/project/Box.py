from Verify import Model,mul,root,np
from pathlib import Path
import subprocess
def finite(V,p):
    M=Model(p)
    Z=M.Z
    m=np.hstack([Z[[(i*j)%7 for j in range(1,6)]]for i in range(1,7)])
    r=[[p,M.d],*[ [i-1,pow(i,-1,7)] for i in M.reps],*Z,*Z[:4],[len(V)]]
    header='\n'.join(' '.join(map(str,row)) for row in r)+'\n'
    cmd=Path(__file__).resolve().with_name('CurveScan.exe')
    body=np.column_stack((np.arange(len(V)),V@m%p))
    data=header+''.join(' '.join(map(str,row))+'\n' for row in body.tolist())
    out=subprocess.check_output([str(cmd)],input=data.encode()).decode().splitlines()
    assert out[0]=='p'+str(p) and len(out)==len(V)+1
    F=np.zeros((len(V),4),dtype=np.int16)
    for i,line in enumerate(out[1:]):
        j,a,*w=map(int,line.split())
        assert j==i
        if a<0:continue
        e,b,h,D=w
        assert e==mul(h,D)
        F[i]=a,e,mul(b,D),D
    return F
