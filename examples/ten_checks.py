"""Small exact calculations for Chapter 10. Python 3.10+, standard library only."""
from itertools import product,combinations
from fractions import Fraction as F
from pathlib import Path
import json

def check_clocks():
    for n in range(1,6):
        for tail in product([0,1],repeat=n-1):
            C=[i for i,ok in enumerate((1,)+tail) if ok]
            for a in range(n):
                changes=[(2*a<=2*b,2*a+1<=2*b) for b in C]
                left=any(p!=q for p,q in changes)
                right=any(p for p,q in changes)!=any(q for p,q in changes)
                assert (left,right)==(a in C,a==max(C))
                assert (left!=right)==(a in C and a<max(C))
    # Test every possible sequence of rungs on a five-tick interval.
    for start,end in product(range(6),repeat=2):
        ok=False
        for rungs in product((0,1),repeat=5):
            x,y=0,start%2
            for t,r in enumerate(rungs):
                x^=r
                y^=r^(t==2)
            ok |= (x,y)==(0,end%2)
        assert ok==(start%2!=end%2)
    assert [(0x13B & v).bit_count()%2 for v in (0x6ea,0x6eb)]==[1,0]

# Rational pairs stand for a+b*alpha, where alpha^2=alpha-1.
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c+b*d)
def trace(x):
    return 2*x[0]+x[1]
one=(1,0);alpha=(0,1);conj=(1,-1)
def component(word,sign):
    x=one
    for bit,s in zip(word,sign):
        if bit:x=mul(x,alpha if s else conj)
    return x
def check_tensor():
    words=list(product([0,1],repeat=3))
    terms=[]
    for pair in product([0,1],repeat=2):
        sign=(1,)+pair
        c=one
        for s in sign:
            t=(-1)**(1-s)
            c=mul(c,(F(t,3),F(-2*t,3)))
        values=[component(w,sign)for w in words]
        z=[mul(c,x)for x in values]
        p=[a for a,b in values];r=[b for a,b in values];s=[a+b for a,b in values]
        terms.extend([(p,p,[trace(mul(q,conj))for q in z]),
                      (r,r,[-trace(q)for q in z]),
                      (s,s,[trace(mul(q,alpha))for q in z])])
    assert len(terms)==12
    support=[0,0]
    for i,j,k in product(range(8),repeat=3):
        coords=list(zip(words[i],words[j],words[k]))
        plain=all(sum(x)<3 for x in coords)
        other=all(0<sum(x)<3 for x in coords)
        support[0]+=plain;support[1]+=other
        if k==7:assert plain==other
        assert sum(u[i]*v[j]*w[k]for u,v,w in terms)==other
        assert sum((-1)**len(A) for a in range(4)for A in combinations(range(3),a)
                   if all(sum(coords[h])==3 for h in A))==plain
    assert support==[343,216]
def matrix(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def inverse(x):
    a,b,c,d=x
    assert a*d-b*c==1
    return (d,-b,-c,a)
def comm(x,y):
    return matrix(matrix(x,y),matrix(inverse(x),inverse(y)))
def check_link():
    eye=(1,0,0,1);X=(1,2,0,1);Y=(1,0,-2,1)
    for r in range(5):
        for f,count in [(eye,0),(Y,16),(comm(X,Y),256)]:
            a,b,c,d=comm((1,2*r,0,1),f)
            assert a+d-2==count*r*r
if __name__=='__main__':
    assert __debug__
    check_clocks();check_tensor();check_link()
    table=json.loads((Path(__file__).parent/'clock/examples/positive-both.json').read_text(encoding='utf-8'))
    assert (table['checked_ports'],table['tag_counts_by_mode'],table['peak_K15_by_mode'])==(128,[[20,20],[20,19]],['0000','0001'])
    assert (48*4095,48*4096)==(196560,196608)
    print("PASS | five ticks | 128 ports | two three-bit decompositions, 512 entries each | three connectors")

