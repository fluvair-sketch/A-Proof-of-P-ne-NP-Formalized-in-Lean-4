"""Exact test of the external Cauchy--Walsh list readout, without solver advice.
The decoder gets only the address table and the pole list. Its small
interpolation box is selected for this fixture, not a worst-case bound.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Fr
import sys
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE))
import source as k15
from fieldops import Q,mul,inv,power,total,peval,packword,unword
if not __debug__:raise SystemExit('Enable assertions')

def sign(y,a):return 1-2*((a&y).bit_count()&1)

def walsh(v):
    # In-place unnormalized integer transform.
    n=len(v);step=1
    while step<n:
        for j in range(0,n,step+step):
            for i in range(j,j+step):
                a=v[i];b=v[i+step];v[i]=a+b;v[i+step]=a-b
        step*=2
    return v

def denom(x,poles):
    a=1
    for p in poles:a=mul(a,x^p)
    return a

def value(cs,poles,x):return total(mul(c,inv(x^p))for c,p in zip(cs,poles,strict=True))

def fixture(n,poles):
    # Only solve the linear relaxation and gate the first four public slots.
    # Keep the entire surviving list, never call the full decoder here.
    pool=[w for w in k15.parity_pool() if all(k15.read(v)for v in k15.patterns(w)[:4])]
    assert len(pool)==3
    print('First four exact rows only, parity elsewhere:',pool)
    src=[packword(w) for w in pool]
    for x in range(Q):
        if x in poles:continue
        a,b,c=[value(t,poles,x)for t in src]
        row=[-1 if sign(a,i)+sign(b,i)+sign(c,i)>0 else 1 for i in range(Q)]
        yield x,row

def annihilator(points,A,B):
    # Homogeneous linear system Q(x,y)=0. Do not feed the source words in.
    basis={};idx=[(i,j)for i in range(A+1)for j in range(B+1)];L=len(idx)
    for x,y in points:
        a=[mul(power(x,i),power(y,j))for i,j in idx]
        for k in range(L):
            if a[k]==0:continue
            if k in basis:
                c=a[k];a=[t^mul(c,b)for t,b in zip(a,basis[k])]
            else:
                v=inv(a[k]);basis[k]=[mul(t,v)for t in a];break
    free=next(k for k in range(L)if k not in basis)
    sol=[0]*L;sol[free]=1
    for k in sorted(basis,reverse=True):sol[k]=total(mul(c,v)for c,v in zip(sol,basis[k]))
    poly={z:c for z,c in zip(idx,sol)if c};assert poly
    assert all(not total(mul(c,mul(power(x,i),power(y,j)))for (i,j),c in poly.items()) for x,y in points)
    return poly,len(basis)

def normalized(poly):
    d=min(i for i,j in poly)
    return {(i-d,j):c for (i,j),c in poly.items()}

def descend(poly,b):
    # Replace Y by b+XY, in characteristic two.
    nxt=Counter()
    for (i,j),c in poly.items():
        for k in range(j+1):
            if k&j==k:nxt[i+k,k]^=mul(c,power(b,j-k))
    return normalized({key:c for key,c in nxt.items()if c})

def lift(poly,t):
    stage=[((),normalized(poly))]
    bound=max(j for i,j in poly)
    for d in range(t):
        nxt=[]
        for seq,P in stage:
            coefficients=[P.get((0,j),0) for j in range(1+max(j for i,j in P))];assert any(coefficients)
            for b in range(Q):
                if peval(coefficients,b)==0:nxt.append((seq+(b,),descend(P,b)))
        assert len(nxt)<=bound
        stage=nxt;print('root lifting depth',d+1,'prefixes',len(stage))
    # Substitution retains a zero constant-in-Y column exactly for real roots.
    return [seq for seq,p in stage if not any(j==0 for i,j in p)]

def main():
    n=k15.n;assert n==15
    poles=tuple(range((n+7)//8));t=len(poles);Z=Q-t;eps=Fr(7,16)
    A=int(eps*Z/5);B=int(eps*Z/(5*(t-1)));assert Z>100*(t-1)/eps**4
    assert (A+1)*(B+1)>4*Z/eps**2
    print('GF size',Q,'n',n,'blocks',t,'nonpoles',Z,'threshold',eps,'safe box',A,B)
    observed={};counts=Counter();points=[]
    for x,row in fixture(n,poles):
        transform=walsh(row)
        assert sum(v*v for v in transform)==Q*Q
        peaks={j:v for j,v in enumerate(transform)if v}
        observed[x]=peaks
        heavy=[b for b,v in peaks.items() if abs(v)>=Q*eps/2]
        counts[len(heavy)]+=1
        assert len(heavy)<=4/eps**2
        D=denom(x,poles);points.extend((x,mul(D,y))for y in heavy)
    assert len(observed)==Z
    print('All sign entries evaluated:',Z*Q,'lists by size',dict(sorted(counts.items())),'interpolation points',len(points))
    P,rank=annihilator(points,4,4)
    print('Measured interpolation 5x5 unknowns; rank',rank,'nonzero terms',len(P))
    # Test that the root-count inequality also works in this narrower box.
    assert 4+(t-1)*4<eps*Z/2
    roots=lift(P,t);answers=[];known=[]
    for polynomial in sorted(roots):
        cs=[mul(peval(polynomial,p),inv(denom(p,[x for x in poles if x!=p]))) for p in poles]
        w=unword(cs,n)
        if not w:continue
        assert all(peval(polynomial,x)==mul(denom(x,poles),value(cs,poles,x))for x in observed)
        corr=Fr(sum(row.get(value(cs,poles,x),0)for x,row in observed.items()),Q*Z)
        accepted=k15.verify(w)
        known.append(w)
        if accepted:answers.append((w,corr))
        print('decoded',w,'signed correlation',corr,'original verifier',int(accepted))
    assert len(known)==4 and len(answers)==1 and any(c<=-eps for w,c in answers)
    print('PASS: negative bias suffices; output verified on the original formula, not the interpolation data.')
if __name__=='__main__':main()
