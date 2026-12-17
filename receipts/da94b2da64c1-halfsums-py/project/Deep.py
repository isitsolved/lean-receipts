"""Trace and different arithmetic in HalfSums.md, conditional on the given layers."""
if not __debug__:raise SystemExit('enable assertions')
for m,h in [(1,0),(1,1),(2,1)]:
    e=1<<m
    n=64*e
    d=2*(n-1)+n-n//(8<<h)+h*7*n//16
    x=2*(e-1)+4*e*h
    f=2*(e-1)+e*h//2
    ne=(d-x)//e-8*14
    wf=(d-14)//8-8*f
    assert (ne+8*14)*e+x==d
    assert (wf+8*f)*8+14==d
    a=ne//8
    s=ne-8*a+1
    assert (ne-s)//8==a-1 and (ne+1-s)//8==a
    t=(wf//8+f)//e
    assert 8*(min(3,t)-1)>=a
    assert -s*e>=-14
    print(m,h,'differents',d,x,ne,14,wf,f,14,'trace thresholds',t,a-1,a)
for i in range(73):
    for j in range(73-i):
        if (108-j-3*i)%2:continue
        k=(108-j-3*i)//2
        l=72-i-j-k
        if min(k,l)>=0 and i+l<72:
            assert max(i,l)<=35
