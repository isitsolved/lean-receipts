"""Independent CNF from equalities of unordered pairs in arithmetic progressions."""
from itertools import combinations
from pathlib import Path
import argparse,hashlib,json,math,subprocess,tempfile,time


def position_map(mod,a,b):
    start=int(mod==79)
    return [(a*(i+start)+b)%mod-start for i in range(78)]


def encode(mod,a,b,parts):
    f=position_map(mod,a,b);assert sorted(f)==list(range(78));blocks=[];owner={}
    for i in range(78):
        if i in owner:continue
        members=[];j=i
        while j not in owner:
            owner[j]=(len(blocks),len(members)); members.append(j);j=f[j]
        assert j==i;blocks.append(members)
    k=sum(parts);pi=[];cycles=[]
    for length in parts:
        start=len(pi);cycle=list(range(start,start+length));cycles.append(cycle);pi.extend(cycle[1:]+cycle[:1])
    power=[list(range(k))]
    for _ in range(math.lcm(*parts)):
        power.append([pi[c] for c in power[-1]])
    def move(c,t):return power[t%(len(power)-1)][c]
    clauses=[];ids={}
    def var(key):
        if key not in ids:ids[key]=len(ids)+1
        return ids[key]
    def x(i,c):return var(('label',i,c))
    for i,orbit in enumerate(blocks):
        opts=[x(i,c) for c in range(k)]; clauses.append(opts);clauses.extend([-u,-v] for u,v in combinations(opts,2))
        for c in range(k):
            if move(c,len(orbit))!=c:clauses.append([-x(i,c)])
    for i in range(len(blocks)):
        previous={}
        for cycle in cycles:
            root=cycle[0]
            for c in cycle[1:]:clauses.append([-x(i,c)]+[x(j,root) for j in range(i)])
            if len(cycle) in previous:
                prev=previous[len(cycle)];clauses.append([-x(i,root)]+[x(j,prev) for j in range(i)])
            previous[len(cycle)]=root
    equal={}
    def atom(p,q):
        i,t=owner[p];j,u=owner[q]
        if i>j:i,j,t,u=j,i,u,t
        shift=(t-u)%(len(power)-1);key=(i,j,shift)
        if key in equal:return equal[key]
        e=var(('equal',*key));equal[key]=e
        for c in range(k):
            d=move(c,shift);h=x(i,c);g=x(j,d)
            if i==j:clauses.append([-h,e if c==d else -e])
            else:clauses.extend(([-h,-g,e],[-e,-h,g],[-e,h,-g]))
        return e
    forbidden=set();count=0
    for left in range(78):
        for right in range(left+3,78,3):
            step=(right-left)//3;points=[left+step*j for j in range(4)]
            events=[atom(p,q) for p,q in combinations(points,2)]
            for e,h in combinations(events,2):forbidden.add(tuple(sorted({-e,-h})))
            count+=1
    assert count==975
    clauses.extend(sorted(forbidden));return len(ids),clauses


def serialize(n,clauses):
    return ('p cnf %s %s\n'%(n,len(clauses))+''.join(' '.join(map(str,row))+' 0\n' for row in clauses)).encode()


def cases():
    return [(79,23,0),(78,1,26)]+[(78,55,b) for b in range(0,78,2) if b<=(54-b)%78]


def main():
    p=argparse.ArgumentParser();p.add_argument('cadical');p.add_argument('checker');p.add_argument('--palette',type=int,default=7);p.add_argument('--output',type=Path,required=True);p.add_argument('--order',type=int,choices=[3,4],default=3);p.add_argument('--skip-translation',action='store_true');p.add_argument('--only-translation',action='store_true');args=p.parse_args()
    known={}
    if args.output.exists():
        for line in args.output.read_text().splitlines():
            r=json.loads(line);known[r['modulus'],r['multiplier'],r['shift'],tuple(r['cycles'])]=r
    from fourfold import groups,reflection,patterns
    actions=cases() if args.order==3 else [(78,a,b) for a,b in groups() if (a,b)<=reflection(a,b)]
    pats=[(1,)*(args.palette-3*j)+(3,)*j for j in range(args.palette//3,-1,-1)] if args.order==3 else patterns(args.palette)
    for mod,a,b in actions:
        if (args.skip_translation and a==1) or (args.only_translation and a!=1):continue
        for parts in pats:
            if (mod,a,b,parts) in known:continue
            start=time.monotonic();n,clauses=encode(mod,a,b,parts);data=serialize(n,clauses)
            with tempfile.TemporaryDirectory(prefix='iis160-lrat-') as tmp:
                folder=Path(tmp);cnf=folder/'input.cnf';pr=folder/'trace.lrat';cnf.write_bytes(data)
                r=subprocess.run([args.cadical,'-q','--lrat','--binary=false',str(cnf),str(pr)],capture_output=True,check=False)
                assert r.returncode==20 and b's UNSATISFIABLE' in r.stdout,(mod,a,b,parts,r.returncode,r.stdout[:200])
                verify=subprocess.run([args.checker,str(cnf),str(pr)],capture_output=True,check=True)
                assert b'c VERIFIED' in verify.stdout,(mod,a,b,parts,verify.stdout[-200:]);h=hashlib.sha256()
                with pr.open('rb') as f:
                    for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
                record=dict(modulus=mod,multiplier=a,shift=b,cycles=parts,variables=n,clauses=len(clauses),cnf_sha256=hashlib.sha256(data).hexdigest(),lrat_sha256=h.hexdigest(),proof_bytes=pr.stat().st_size,proof_checker='VERIFIED',seconds=round(time.monotonic()-start,2))
            with args.output.open('a') as f:print(json.dumps(record),file=f)
            print('verified',mod,a,b,parts,flush=True)


if __name__=='__main__':main()
