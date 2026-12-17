"""Incidence ranks for r=1, h=1. See HalfSums.md. Pure binary elimination."""
from Weak import mul, F, rank

def relations(columns):
    piv={}
    for j,col in enumerate(columns):
        r=1<<j
        while col:
            i=col.bit_length()-1
            if i not in piv:
                piv[i]=col,r
                break
            c,t=piv[i]
            col^=c
            r^=t
        if not col:
            yield [i for i in range(len(columns)) if r>>i&1]

def check(m,j,transpose):
    # W has basis 0..n-1. The bit 8 records the extra weak shear.
    n=4<<m
    X=[0,j] if m==1 else [0,1,j,j^1]
    reps=[0,2,4,6] if m==1 else [0,next(z for z in F if z not in X)]
    l=len(reps)
    norm=(1<<n)-1
    def NZ(a):return sum(1<<(a^z) for z in F)
    def H(v,a):return 1<<a if m==1 else (1<<a)^(1<<(a^8^v))
    def B0(a):return sum(H(0,a)<<(n*r) for r in range(l))
    # For transpose we compress the seven B_v with v nonzero and T
    # to one slot since their output entries coincide.
    slots=l+2 if transpose else 9+l
    aux=n*slots
    constants=[norm<<(n*i) for i in range(slots)]
    def matrices(i):
        # deformation b=1+[i]. i=0 is the zero deformation.
        top=[]; correction=[]
        for r,u in enumerate(reps) if not transpose else [(None,None)]:
            for v0 in ([None] if not transpose else range(1,8)):
                for a in range(n):
                    h=0 if transpose else NZ(a)<<(n*(8+r))
                    g=0
                    for t,z,v in ([(r,u,v) for v in F] if not transpose
                                  else [(t,z,v0) for t,z in enumerate(reps)]):
                        c=a^mul(z,v)
                        d=c^mul(j,v)
                        shift=n*(t if transpose else v)
                        h^=(H(v,c)^H(v,d))<<shift
                        g^=(H(v,d)^H(v,d^i))<<shift
                    top.append(h)
                    correction.append(g)
        if transpose:
            # Inputs on the V-orbits.
            for r in range(l):
                for a in range(n):
                    top.append(NZ(a)<<(n*r))
                    correction.append(0)
        normal=len(top)
        if transpose:
            # U_0 leading coefficient q in the augmentation ideal.
            # Append b_bar*q in the auxiliary coordinates.
            for a in range(1,8):
                top.append(B0(0)^B0(a))
                correction.append((1^(1<<a)^(1<<(i%8))^(1<<(a^(i%8))))<<aux)
        return top,correction,normal
    top,_,normal=matrices(0)
    assert rank(top[:normal])==rank(top)==13
    bottom=top[:normal].copy()
    if transpose:
        bottom.append(constants[l]^constants[l+1]) # S
    else:
        bottom.extend(constants[v]^constants[-1] for v in F) # B_v
        bottom.append(sum(constants[8:])) # T
    lower=bottom.copy()
    assert rank(lower)==(14 if transpose else 15)
    rel=list(relations(top))
    for i in range(1,n):
        _,c,_=matrices(i)
        for r in rel:
            z=0
            for t in r:z^=c[t]
            bottom.append(z)
    def actual_rank(space):
        return rank(space)-rank([x>>aux for x in space])
    if transpose:
        # U_0 second coefficient q'.  First allow augmentation zero.
        bottom.extend(B0(0)^B0(a) for a in range(1,8))
        special=B0(0)^constants[l]
        # Trace from U_0 attains 2, forcing one independent contribution.
        assert actual_rank(bottom+constants+[special])==actual_rank(bottom+constants)+1
        bottom.append(special)
    s=l+1 if transpose else 9
    lo=rank(lower+constants)-slots+int(transpose)
    hi=actual_rank(bottom+constants)-slots
    assert 13+lo+s==13+hi+s==28
    assert 13+actual_rank(bottom)==28
    print(m,j,'DT' if transpose else 'D', 'radical 28, order 28')

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for m in (1,2):
        for j in ([1] if m==1 else range(2,8)):
            for t in (False,True):check(m,j,t)
