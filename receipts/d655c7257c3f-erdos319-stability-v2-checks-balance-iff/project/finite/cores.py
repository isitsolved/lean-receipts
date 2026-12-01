from math import lcm,isqrt

def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def split(block,limit=15):
    if not block: return []
    L=lcm(*block)
    for p in reversed(range(2,max(block)+1)):
        if not prime(p) or L%p:continue
        q=p
        while L%(p*q)==0:q*=p
        layer=[j for j in block if j%q==0]
        if len(layer)>=len(block) or len(layer)>limit:continue
        weights=[L//k for k in layer]
        common=__import__('functools').reduce(__import__('math').gcd,weights)
        weights=[w//common for w in weights]
        values={0}
        for w in weights:values={v+s*w for v in values for s in (-1,0,1)}
        if not any(v and v%p==0 for v in values):
            rest=[j for j in block if j%q]
            return split(rest,limit)+split(layer,limit)
    return [block]
if __name__=='__main__':
    for n in [15,25,30,35,40,45,50,60,70,80,100,120]:
        parts=sorted(split(list(range(1,n+1)),9),key=len,reverse=True)
        print(n,len(parts[0]),parts[0],flush=True)
