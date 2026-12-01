"""Enumerate all cyclic subgroups of order four in the affine group of Z/78."""
from itertools import product
from math import gcd
from pathlib import Path
import json,subprocess,sys,time
from replay_orbits import verify


def inverse(a,b):
    z=pow(a,-1,78);return z,-b*z%78


def group(a,b):return min((a,b),inverse(a,b))


def reflection(a,b):return group(a,(a-1-b)%78)


def groups():
    out=set()
    for a,b in product(range(78),repeat=2):
        if gcd(a,78)!=1:continue
        sq=(a*a%78,(a+1)*b%78)
        if sq!=(1,0) and sq[0]**2%78==1 and (1+sq[0])*sq[1]%78==0:out.add(group(a,b))
    return sorted(out)


def patterns(k):return [(1,)*(k-4*j-2*i)+(2,)*i+(4,)*j for j in range(k//4,-1,-1) for i in range((k-4*j)//2,-1,-1)]


def main():
    exe=sys.argv[1];k=int(sys.argv[2]);gs=groups();assert len(gs)==104
    for a,b in gs:
        if (a,b)>reflection(a,b):continue
        for pat in patterns(k):
            start=time.monotonic();out=subprocess.check_output([exe,'78',str(a),str(b),''.join(map(str,pat))],text=True).split();row=dict(modulus=78,multiplier=a,shift=b,cycles=pat,result=out[0],nodes=int(out[1]),seconds=round(time.monotonic()-start,3));
            if out[0]=='SAT':
                w=list(map(int,out[2:]));verify(w,78,a,b,pat);row['word']=w
                if k==7:Path('witness78.json').write_text(json.dumps(w)+'\n')
            print(json.dumps(row),flush=True)
            if out[0]=='SAT':break


if __name__=='__main__':main()
