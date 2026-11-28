"""Gao–Gu Conjecture 4.13. Compute the exact weighted Catalan number."""
import sys


def weighted_catalan(n):
    # Ways to reach each height after t steps. A rising step from h has
    # weight (2h+1)^2. All falling steps have weight 1.
    row=[1]
    for t in range(2*n):
        top=min(t+1,2*n-t-1)
        new=[0]*(top+1)
        for h in range(t%2,len(row),2):
            if h < top:
                new[h+1]+=row[h]*(2*h+1)**2
            if h:
                new[h-1]+=row[h]
        row=new
    return row[0]


def valuation(n):
    e=0
    while n%5==0:
        n//=5
        e+=1
    return e


def even_height_transfer(n):
    """Independent modular evaluation with Postnikov's symmetric up/down weights."""
    m=5**10
    size=9
    matrix=[[0]*size for _ in range(size)]
    for j in range(size):
        h=2*j
        matrix[j][j]=(2*h+1)**2+((2*h-1)**2 if h else 0)
        if j+1<size:
            x=(2*h+1)*(2*h+3)
            matrix[j+1][j]=matrix[j][j+1]=x
    v=[1]+[0]*(size-1)
    while n:
        if n%2:
            v=[sum(x*y for x,y in zip(row,v))%m for row in matrix]
        n//=2
        cols=list(zip(*matrix))
        matrix=[[sum(x*y for x,y in zip(row,col))%m for col in cols]
                for row in matrix]
    return v[0]


if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    assert [weighted_catalan(i) for i in range(8)]==[
        1,1,10,325,22150,2586250,461242900,116651486125]
    n=785
    actual=weighted_catalan(n)
    assert actual%5**10==7812500
    assert valuation(actual)==9 and valuation(4*n-15)+3==8
    assert even_height_transfer(n)==actual%5**10
    print(actual)
    print(f'{len(str(actual))} digits, L_785 mod 5^10 = {actual%5**10}')
    print('Predicted valuation 8. Actual valuation 9.')
    large=(5**101+15)//4
    assert large==9860761315262647567646607066034827870915080438862787559628486633300785
    assert large%2==1 and 4*large-15==5**101
    assert even_height_transfer(large)==4687500==12*5**8
    print('Record-family input:',large)
    print('L_n mod 5^10 = 4687500; actual valuation 8.')
