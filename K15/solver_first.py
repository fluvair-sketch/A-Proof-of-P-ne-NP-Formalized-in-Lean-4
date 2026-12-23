"""Case IV. These two total attempts are fixed before testing an input.
They use only the public list and target. They never read a candidate,
a verification circuit, a proof board, response logs or the stored witness.
"""
from math import isqrt,prod
from pathlib import Path
import json


def check(A,b,x):
    return len(x)==len(A) and all(i in (0,1) for i in x) and sum(w*i for i,w in zip(x,A))==b


def greedy(A,b):
    out=[0]*len(A);left=b
    for i in sorted(range(len(A)),key=lambda i:(-A[i],i)):
        if A[i]<=left:out[i]=1;left-=A[i]
    return tuple(out)


def incidence(A,b):
    n=len(A);P=[]
    for z in range(5,4*(n+3)**2+1,2):
        if all(z%p for p in range(3,isqrt(z)+1,2)):P.append(z)
        if len(P)==n:break
    if len(P)!=n:return None
    D=prod(P);C=[D//p for p in P]
    if sum(C)!=b:return None
    rows=[];rebuild=[0]*n
    for p,c in zip(P,C):
        e=[i for i,w in enumerate(A)if w%p==c%p]
        if len(e)!=3:return None
        for i in e:rebuild[i]+=c
        rows.append(e)
    return rows if list(A)==rebuild else None


def repair(A,b):
    # Try at most n candidates of the parity system. No advice about
    # the current input size or a bound hardwired from its true answer.
    g=greedy(A,b);n=len(A)
    if check(A,b,g):return g
    E=incidence(A,b)
    if E is None:return g
    M=[sum(1<<i for i in row)|(1<<n) for row in E];P=[]
    for k in range(n):
        j=next((i for i in range(len(P),len(M)) if M[i]>>k&1),None)
        if j is None:continue
        i=len(P);M[i],M[j]=M[j],M[i];P.append(k)
        for j in range(len(M)):
            if j!=i and M[j]>>k&1:M[j]^=M[i]
    T=[i for i in range(n)if i not in P]
    for t in range(min(n,1<<len(T))):
        y=(1<<n)|sum(((t>>j)&1)<<v for j,v in enumerate(T))
        for row,i in zip(M,P):y|=((row&y).bit_count()%2)<<i
        x=tuple((y>>i)&1 for i in range(n))
        if check(A,b,x):return x
    return g


def trials(packet):
    A=tuple(packet['weights']);b=packet['target']
    records=[]
    for f in (greedy,repair):
        x=f(A,b);v=sum(a*t for a,t in zip(A,x))
        records.append((f.__name__,x,v,v-b,check(A,b,x)))
    return tuple(records)

if __name__=='__main__':
    data=json.loads((Path(__file__).parent/'question.json').read_bytes())
    for name,x,v,d,h in trials(data):print(name,''.join(map(str,x)),'score',v,'gap',d,'accepted',int(h))
