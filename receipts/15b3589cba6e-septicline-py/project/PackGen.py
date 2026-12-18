"""Emit intermediate residues for a kernel-only proof of the packed equality."""
from pathlib import Path
from Check import *
z0=2**2048
m=sum(z0**j for j in range(7))
t=2**272
def at(r):
    if isinstance(r,K):return sum(u*z0**i for i,u in enumerate(r.v))%m
    return int(r)%m
def ev(v):return sum(at(a)*t**i for i,a in enumerate(v))%m
c,g=candidate(A)
b=[[1]]+[[]]*6
out=['import Packed','namespace Packed','set_option maxHeartbeats 8000000','set_option maxRecDepth 8192','def b0 : List Nat := [1,0,0,0,0,0,0]']
for j in range(1,7):
    h=c.times(g,b)
    b=[c.scale(q,j if i else j-7) for i,q in enumerate(h)]
    out.append('def b%d : List Nat := ['%j+',\n'.join(hex(ev(q)) for q in b)+']')
    out.append(f'theorem eq{j} : step {j} b{j-1} = b{j} := by decide +kernel')
assert ev(c.times(g,b)[0])==ev(c.adj(g)[1])*720%m
out+=['theorem last : mult b6 0 = (720*343*branch^3*S^2)%m := by decide +kernel',
'theorem packed_norm : mult (step 6 (step 5 (step 4 (step 3 (step 2 (step 1 b0)))))) 0 = (720*343*branch^3*S^2)%m := by',
'  rw [eq1,eq2,eq3,eq4,eq5,eq6,last]',
*[f'#print axioms eq{i}' for i in range(1,7)],'#print axioms last','#print axioms packed_norm','end Packed']
Path('PackedNorm.lean').write_bytes(('\n'.join(out)+'\n').encode())
