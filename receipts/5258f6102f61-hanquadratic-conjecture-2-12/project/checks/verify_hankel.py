"""An independent finite sample, using direct multiplication and Bareiss elimination.
Python 3.10+, run with assertions enabled. No symbolic or proof libraries are required.
"""

def verify(c,n):
    # Shift by one and multiply all factors contributing below degree 2n.
    a=[0,1]+[0]*(2*n-2)
    k=1
    while k < len(a):
        for j in range(len(a)-1,k-1,-1):
            a[j]+=2*a[j-k]+(c*a[j-2*k] if j>=2*k else 0)
        k*=2
    H=[0,0]
    A=[a[i:i+n] for i in range(n)]
    # A single row swap affects all leading minors of order >= 2 by the same sign.
    A[0],A[1]=A[1],A[0]
    prev=1
    for s in range(n):
        pivot=A[s][s]
        assert pivot!=0
        if s:
            H.append(-pivot)
        for i in range(s+1,n):
            for j in range(s+1,n):
                num=pivot*A[i][j]-A[i][s]*A[s][j]
                A[i][j],rem=divmod(num,prev)
                assert rem==0
        prev=pivot
    assert H[2]==-1 and H[3]==4*(c-1)
    for j in range(2,n+1):
        m=j//2
        assert (-1)**(m+(j%2)*m.bit_count())*H[j]>0
        if j%2 and j<n:
            assert H[j+1]*H[j-1] <= (1-c)*H[j]*H[j]
    print("Checked",c,"through order",n)

if __name__=="__main__":
    assert __debug__
    for c in [2,3,4,5,6,7,11,18,61,123]:
        verify(c,52)
