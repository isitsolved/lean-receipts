"""Route certified outcomes through incidence permutations. Lean verifies
all generated witnesses including every pair of cut positions."""
from MakeDiagrams import base,d,m,templates,l,header,tail

def inverse(t,q,p):
    n=len(t)*2//3
    ip=[p.index(i) for i in range(len(p))]
    pos=list(range(n))
    v=[]
    for a in range(n):
        rows=sorted(ip[i] for i,r in enumerate(q) if a in r)
        b=next(b for b in pos if [i for i,r in enumerate(t) if b in r]==rows)
        v.append(b)
        pos.remove(b)
    return f'⟨{l(v)},{l(ip)}⟩'

def actions():
    code='import Hobbs.R2.TMachine\n'+''.join(f'import Hobbs.R2.TVerify{i:02d}\n' for i in range(10))+header
    for u,(source,(i,j),t,S,old,new,out) in enumerate(d):
        r=templates.index(source)
        n=len(source[0])*2//3
        links=','.join(f'({templates.index(to)},{inverse(t,to[0],p)})' for R,to,p in out)
        code+=f'''
theorem move{u:03d} : Allowed d{r:02d} {n} {i} {j} :=
  step_ok shape{u:03d} checked{u:03d} [{links}] (by decide +kernel)
'''
    (base/'TActions.lean').write_text(code+tail,encoding='utf8')
    code='import Hobbs.R2.TActions\n'+header
    for h,source in enumerate(templates):
        t=source[0]
        n=len(t)*2//3
        pairs=[k for k,z in enumerate(d) if z[0]==source]
        ready='Ready.nil'
        for k in reversed(pairs):ready=f'(Ready.cons move{k:03d} {ready})'
        entries=[]
        for (a,b),p,k in sorted(m[h]):
            assert len(entries)==a*len(t)-a*(a+1)//2+b
            i,j=d[k][1]
            entries.append(f'({i},{j},{inverse(t,t,p)})')
        code+=f'''
def entries{h:02d} : List Entry := [{','.join(entries)}]
theorem cover{h:02d} : Cover d{h:02d} {n} :=
  cover_ok {ready} entries{h:02d} (by decide +kernel)
'''
    code+='''
theorem all_covers {D : Pattern} {k : Nat} (h : D ∈ patterns) (r : 2*D.rows.length = 3*k) :
    Cover D k := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with '''+'|'.join(['rfl']*12)+'\n'
    for i,(t,_) in enumerate(templates):
        k=2*len(t)//3
        code+=f'  · change {3*k} = _ at r\n    rw [show k = {k} by omega]\n    exact cover{i:02d}\n'
    (base/'TCovers.lean').write_text(code+tail,encoding='utf8')
if __name__=='__main__':
    actions()
