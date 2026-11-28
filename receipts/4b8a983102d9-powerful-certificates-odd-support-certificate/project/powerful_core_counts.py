"""Independent census via unique n=a^ell * product p^(ell+r), 1<=r<ell."""
from powerful_perfect import primes_to


def iroot(n,k):
    lo,hi=0,1<<((n.bit_length()+k-1)//k)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**k<=n:
            lo=m
        else:
            hi=m-1
    return lo


def count(bound,k):
    ps=primes_to(iroot(bound,k+1))
    def kernels(cap,idx):
        s=iroot(cap,k)
        for i in range(idx,len(ps)):
            p=ps[i]
            t=p**(k+1)
            if t>cap: break
            for _ in range(1,k):
                if t>cap: break
                s+=kernels(cap//t,i+1)
                t*=p
        return s
    return kernels(bound,0)


if __name__=='__main__':
    expected=[21663503,198767,21661,5770,2326,1172,689,453]
    for k,want in enumerate(expected,2):
        actual=count(10**14,k)
        assert actual==want
        print(k,actual)
