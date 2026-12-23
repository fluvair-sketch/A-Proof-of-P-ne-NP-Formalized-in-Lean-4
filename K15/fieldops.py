"""The same twelve-bit field as the paper, with explicit coordinate conventions."""
from functools import reduce
from operator import xor
M=0x1053;Q=4096

def bitmul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
        if x&Q:x^=M
    return z

def primitive():
    for g in range(2,Q):
        x=1;seq=[]
        for _ in range(Q-1):
            seq.append(x);x=bitmul(x,g)
            if x==1:break
        if len(seq)==Q-1 and len(set(seq))==Q-1 and x==1:return seq
    raise AssertionError('field failure')

exp=primitive();log=[-1]*Q
for i,x in enumerate(exp):log[x]=i
exp+=exp

def mul(x,y):return exp[log[x]+log[y]]if x and y else 0
def inv(x):
    assert x;return exp[Q-1-log[x]]
def total(xs):return reduce(xor,xs,0)
def dot(x,y):return total(mul(i,j)for i,j in zip(x,y,strict=True))
def power(x,n):return 1 if n==0 else (exp[log[x]*n%(Q-1)] if x else 0)

V=tuple(z for z in range(Q) if power(z,8)==z)
K=tuple(mul(power(2,8)^2,inv(v^2))for v in V)
assert K==(0x081,0x0fe,0xd1a,0x914,0xb0f,0x407,0x9f5,0x28d)

def enc(b):return total(c for j,c in enumerate(K)if b>>j&1)
unpack={enc(b):b for b in range(256)};assert len(unpack)==256 and enc(255)==1

def peval(c,x):
    y=0
    for a in reversed(c):y=mul(y,x)^a
    return y

def ptimes(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]^=mul(x,y)
    return c

def interpolate(X,Y):
    assert len(set(X))==len(X)==len(Y)
    f=[0]*len(X);D=[1]
    for x,y in zip(X,Y):
        coef=mul(y^peval(f,x),inv(peval(D,x)))
        for i,d in enumerate(D):f[i]^=mul(coef,d)
        D=ptimes(D,[x,1])
    return f

def packword(w):return [enc(int(w[i:i+8].ljust(8,'0')[::-1],2))for i in range(0,len(w),8)]
def unword(c,n):
    if not all(x in unpack for x in c):return None
    a=''.join(f'{unpack[x]:08b}'[::-1]for x in c)
    return a[:n] if '1'not in a[n:] else None
