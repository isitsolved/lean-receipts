"""Cross-check brute-force trees, coefficient certificates, paths and spectra. Run without -O."""
from minima import *
def rearrange(p,v):
    # Apply the cycle to coordinate indices directly.
    if p=='e':return tuple(v)
    out=list(v)
    for i,j in zip(p,p[1:]+p[:1]):out[int(j)-1]=v[int(i)-1]
    return tuple(out)
def branch(t,v,b):
    s,l,r=t
    x,y,z=rearrange(s,v)
    if b:return rearrange(r,[x,y,x+z])
    return rearrange(l,[y,z,x+z])
def check_tree(row):
    t=tuple(row[k] for k in ('sigma','tau0','tau1'))
    nmax=12 if t[0]=='e' else 8
    v=[(1,1,1)];states=[7];T=dfa(t)
    C,H=[coeff(families[row[k]]['P'],families[row[k]]['Q'],nmax+1) for k in 'CH']
    for n in range(nmax+1):
        m=max(map(max,v))
        hits=[];coords=[]
        for j,u in enumerate(v):
            assert all(x>0 for x in u)
            found=[i+1 for i,x in enumerate(u) if x==1]
            assert sum(2**(i-1) for i in found)==states[j]
            if found:
                hits.append((j,found))
                coords.extend((j,[i]) for i in found)
        assert len(hits)==H[n] and len(coords)==C[n] and hits
        assert 0<=C[n]-H[n]<=2
        if n>=6:assert any(max(v[i])==m for i,_ in hits)==bool(row['joint_from_6'])
        if n==3:assert ((states[0]==states[-1]==0)==bool(row['Q20']))
        for bynode,L in enumerate((coords,hits)):
            for k in {1,len(L),(len(L)+1)//2}:
                path,js=locate(t,n,k,bynode)
                assert len(path)==n and (int(path or '0',2),js)==L[k-1]
        if n<nmax:
            v=[branch(t,u,b) for u in v for b in (0,1)]
            states=[j for u in states for j in T[u]]
def check_closure(row):
    t=tuple(row[k] for k in ('sigma','tau0','tau1'));T=dfa(t)
    for h,k in enumerate('CH'):
        f=families[row[k]];p,q=f['P'],f['Q']
        seq1=coeff(p,q,501);seq2=[v[7] for v in weights(T,500,h)]
        assert seq1==seq2 and (add(mul(p,f['A']),mul(q,f['B']))==add([1],mul([17],f['V'])))
        assert q[0]==1 and abs(q[-1]) in (1,2) and p[-1] and gcd(p,q)==[1]
    # Mark pairs distinguishable by some suffix, without partition refinement.
    reachable={7}
    for _ in range(8):reachable|={v for u in reachable for v in T[u]}
    distinguish={(i,j) for i in reachable for j in reachable if bool(i)!=bool(j)}
    while True:
        old=len(distinguish)
        distinguish.update((i,j) for i in reachable for j in reachable
            if any((T[i][b],T[j][b]) in distinguish for b in range(2)))
        if len(distinguish)==old:break
    assert row['Moore_states']==len(reachable)
    assert row['DFA_states']==sum(all((j,i) in distinguish for j in reachable if j<i) for i in reachable)
def check_literals():
    for k,f in families.items():
        p,q=f['P'],f['Q'];seq=coeff(p,q,201)
        def explicit(n):
            if k in ('C1','H1'):return 2*n+2*(k=='C1')
            if k in ('C2','H2'):return (3+n%2)*2**(n//2)-2*(k=='H2')
            if k in ('C4','H4','H11'):return n+3-(k=='H11')
            if k in ('C5','H5'):return (3+n%3)*2**(n//3)
            if k in ('C6','H6'):return 2**n+2*(k=='C6')
            if k in ('C9','H9'):return (2+n%2)*2**(n//2)+(k=='C9')
            if k in ('C11','H12'):return 4
        if explicit(5)!=None: assert all(explicit(i)==seq[i] for i in range(5,201))
    for (a,b),r in pairs.items():
        c,h=[families[r[k]] for k in 'CH']
        gap=add(mul(c['P'],h['Q']),mul([-1],mul(h['P'],c['Q'])))
        assert not div(mul([1,-1],gap),mul(c['Q'],h['Q']))[1]
        if a in ('e','132') and b in ('123','132'):
            block='01' if r['C']!='C5' else '001'
            t=('e',a,b)
            assert trail(t,block)==trail(t,block*2)!=[]
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    for path,data in files().items():assert (base/path).read_bytes()==data.encode()
    rows=list(table())
    assert len(rows)==len(set(tuple(r.values())[:3] for r in rows))==216
    assert sum(r['Q20'] for r in rows)==24 and sum(r['joint_from_6'] for r in rows)==72
    for row in rows:
        check_tree(row);check_closure(row)
    check_literals()
    for k in 'CH':print(k,Counter(r[k] for r in rows))
    print('All checks passed: full trees at depths 0..8 (216), 0..12 (36), masks vs fractions through 500.')

