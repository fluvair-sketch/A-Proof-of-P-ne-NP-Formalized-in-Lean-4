"""One actual subset-sum equation with reciprocals of pairwise coprime poles.
No input other than the public 15 edges is needed to create the weights.
The inverse needs the ordered integer list only, not the hidden assignment.
"""
from pathlib import Path
from itertools import product
from math import prod,isqrt,gcd
from fractions import Fraction
import sys,json
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D))
from source import edges,n,verify,patterns,errors,parity_pool,packword,invalid_words
if not __debug__:raise RuntimeError('Assertions required')

def poles(m):
    P=[]
    for x in range(5,4*(m+3)**2+1,2):
        if all(x%i for i in range(3,isqrt(x)+1,2)):
            P.append(x)
            if len(P)==m:return P
    raise AssertionError('prime bound')

def regular(H,m):
    assert len(H)==m and m>0 and all(len(set(e))==len(e)==3 for e in H)
    assert all(0<=i<m for e in H for i in e)
    assert all(sum(i in e for e in H)==3 for i in range(m))
    seen=set();adj=[set()for _ in range(m)]
    for row in H:
        for a in row:
            for b in row:
                if a<b:
                    assert (a,b)not in seen;seen.add((a,b));adj[a].add(b);adj[b].add(a)
    v={0};q=[0]
    for a in q:
        for b in adj[a]:
            if b not in v:q.append(b);v.add(b)
    assert len(v)==m

def encode(H,m):
    regular(H,m);p=poles(m);d=prod(p);W=[0]*m
    for e,t in zip(H,p,strict=True):
        for i in e:W[i]+=d//t
    return W,sum(d//t for t in p)

def read(weights,target):
    p=poles(len(weights));d=prod(p);assert target==sum(d//t for t in p)
    result=[]
    for t in p:
        alpha=d//t%t;assert alpha
        assert all(w%t in (0,alpha) for w in weights)
        result.append([i for i,w in enumerate(weights)if w%t==alpha])
    assert encode(result,len(weights))==(weights,target)
    return result

def audit(weights,target,w):
    p=poles(len(weights));d=prod(p)
    diff=sum(t*int(a) for t,a in zip(weights,w,strict=True))-target
    tr=[diff*pow(d//r,-1,r)%r for r in p]
    err=[-1 if x==r-1 else x for x,r in zip(tr,p,strict=True)]
    assert set(err)<={-1,0,1,2}
    return diff,err

def main():
    A,B=encode(edges,n);p=poles(n);d=prod(p)
    print('poles',p,'D',d,'B',B,'D bits',d.bit_length())
    print('weights',A);assert read(A,B)==edges
    print('public reconstruction: 15/15 edges, all 45 incidences; sum weights',sum(A));assert sum(A)==3*B
    solutions=[];all_bad=0;diffs=set();rowcounts=[0]*n
    for value in range(1<<n):
        w=format(value,'015b');y=[v.bit_count()-1 for v in patterns(w)]
        diff,dec=audit(A,B,w);assert y==dec and diff==sum(y[j]*(d//p[j])for j in range(n))
        assert (diff==0)==verify(w);diffs.add(diff)
        if not diff:solutions.append(w)
        if sum(y)==0 and diff!=0:all_bad+=1
    print('2^15 direct checks, solutions',solutions,'false positives under weight only',all_bad,'distinct differences',len(diffs))
    assert solutions==['100000101001001'] and all_bad==3002
    u=solutions[0];assert sum(A[j]for j in (0,6,8,11,14))==B
    for w in [u,u[0]+'1'+u[2:],'110000001001001','1'*15]:
        diff,er=audit(A,B,w);print('candidate',w,'sum',B+diff,'gap',diff,'residual',[(i,v)for i,v in enumerate(er)if v], 'Q',*[f'{c:03X}'for c in invalid_words(w)])
    live=[w for w in parity_pool() if sum(a*int(z)for a,z in zip(A,w))==B];assert live==solutions
    # Robust reconstruction of the original problem size from a canonical packet.
    out=D/'question.json';data=(json.dumps({'weights':A,'target':B},indent=2)+'\n').encode()
    if not out.exists():out.open('xb').write(data)
    assert out.read_bytes()==data
    # Fixed-sum spectrum: two equal sums give the same incidence counts and conversely.
    # All poles are >=5, hence even two arbitrary local counts can be distinguished.
    print('PASS. The packet has no answer, decoder index, gate trace or kernel address.')
if __name__=='__main__':main()
