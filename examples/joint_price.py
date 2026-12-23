"""Examples for Theorems 17.3 and 17.4 and Proposition 18.1.
Only standard-library exact rational arithmetic. The universal bounds are proofs.
Run without -O. No oracle, network, Lean build or saved matrix data required.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Assertions are required.")
m,q = 8,12
Q = 2**q
idx = range(m)

def mat(f):
    return [[F(f(i,j)) for j in idx] for i in idx]

def add(*xs):
    return mat(lambda i,j: sum(x[i][j] for x in xs))

def scale(c,x):
    return mat(lambda i,j: c*x[i][j])

def neg(x):
    return scale(-1,x)

def rank(x):
    a=[row[:] for row in x]
    r=0
    for j in idx:
        i=next((i for i in range(r,m) if a[i][j]),None)
        if i is None:
            continue
        a[r],a[i]=a[i],a[r]
        p=a[r][j]
        a[r]=[v/p for v in a[r]]
        for i in range(r+1,m):
            t=a[i][j]
            a[i]=[x-t*y for x,y in zip(a[i],a[r])]
        r+=1
    return r

I=mat(lambda i,j:i==j)
O=mat(lambda i,j:0)
# Same replacement difference on every branch, off the dyadic lattice.
D=mat(lambda i,j:F((i+2)*(j+1)-17,7))

def audit(left,right,g,h,l,s):
    # Each triple holds the paid matrix, its width and its height.
    C1=add(*(a for a,_,_ in left))
    C2=add(*(a for a,_,_ in right))
    assert add(C1,g,l)==add(I,neg(D)) and add(C2,h,s)==D
    assert all((v/Q).denominator==1 for row in add(g,h) for v in row)
    assert all(abs(v)<=F(1,Q) for row in add(l,s) for v in row)
    parts=left+right
    for a,w,b in parts:
        assert 0<=rank(a)<=w and b>=0
        assert all((2**b*v).denominator==1 for row in a for v in row)
    k=rank(add(C1,C2))
    w=sum(w for a,w,b in parts)
    price=sum((q+b)*w for a,w,b in parts)
    assert q*m<=q*k+sum(b*rank(a) for a,w,b in parts)<=price-q*(w-k)
    return k,w,price,k<rank(C1)+rank(C2)

def trial(k,d):
    t=k-1
    P=mat(lambda i,j:i==j and i<t)
    C=mat(lambda i,j:F(Q**i,Q**j) if min(i,j)>=t else 0)
    G=mat(lambda i,j:-C[i][j] if i>j else 0)
    L=mat(lambda i,j:-C[i][j] if i<j else 0)
    return audit([(C,1,q*(m-k)),(O,d,0)],[(P,t,0)],add(P,G,neg(D)),add(D,neg(P)),L,O)

if __name__=="__main__":
    for k,d in product(range(1,m+1),range(3)):
        assert trial(k,d)==(k,k+d,q*(m+d),False)
    P=mat(lambda i,j:i==j==0)
    x=audit([(scale(2,P),1,0),(add(I,neg(P)),m-1,0)],[(neg(P),1,0)],
            neg(add(D,P)),add(D,P),O,O)
    assert x==(8,9,108,True)
    y=trial(8,0)
    print("PASS 24 fixed-run examples. (rank, width, price, paid overlap)")
    print("B:",y," X:",x)

