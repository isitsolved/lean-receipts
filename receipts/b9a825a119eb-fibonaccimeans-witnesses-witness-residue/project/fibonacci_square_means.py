"""Exact tests for the two stride-three square means (Python 3, standard library)."""


def fib_pair(k, modulus):
    """Return F_k,F_(k+1) by fast doubling in Z/modulus."""
    a, b = 0, 1
    for bit in bin(k)[2:]:
        c = a * (2*b - a) % modulus
        d = (a*a + b*b) % modulus
        a, b = (c, d) if bit == '0' else (d, (c+d) % modulus)
    return a, b


def residues(n):
    assert n > 0 and n % 2
    m = 20*n
    f, g = fib_pair(6*n, m)
    # L_(k+1)=2F_k+F_(k+1), L_(k-1)=3F_k-F_(k+1).
    first = (2*f+g-9) % m
    second = (3*f-g+9) % m
    assert first % 20 == second % 20 == 0
    return first//20, second//20


def literal(n):
    f, g = 0, 1
    sums = [0, 0]
    for k in range(1, 3*n+1):
        f, g = g, (f+g) % n
        if k % 3:
            sums[2-k%3] += f*f
    return tuple(s % n for s in sums)


def direct_block(n):
    """Square and compose blocks of Fibonacci updates, summing both squares."""
    # Start x=F_1, y=F_2. After three steps (x,y) -> (x+2y,2x+3y).
    # The vector is (x²,xy,y², accumulated y², accumulated x²).
    mat=[[1,4,4,0,0],[2,7,6,0,0],[4,12,9,0,0],
         [0,0,1,1,0],[1,0,0,0,1]]
    vec=[1,1,1,0,0]
    k=n
    while k:
        if k%2:
            vec=[sum(a*b for a,b in zip(row,vec))%n for row in mat]
        mat=[[sum(a*b for a,b in zip(row,col))%n for col in zip(*mat)]
             for row in mat]
        k//=2
    return tuple(vec[3:])


if __name__ == '__main__':
    for n in range(1, 2002, 2):
        assert residues(n) == literal(n)
    for n in (258163,4856977,26359603,41326933,
              10746306683562733203036660980572774916552278570437493):
        answer=residues(n)
        assert answer==direct_block(n) and answer[1]==0
        print(n,*answer)
    print("Direct square sums agree with the Lucas test through 2001.")
