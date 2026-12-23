"""Local trit evaluation, binary structural audit and matrix tests. No dependencies."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
COUNT=3**12
ALL=(1<<COUNT)-1

def J(name):return json.loads(Path(name).read_bytes())

def check_word(p):
    assert len(p)==14 and set(p)<=set('01')
    formula='1101'+'00'+'11'*4+'01'+'00'+'11'*8+'0110'
    return ''.join(c+c for c in formula)+'01'+p

def truth(p):return int(p[0]=='1' or p[4]=='0' or p[8]=='0')

def explicit(j,p):
    assert 0<=j<COUNT
    op=[(j//3**k)%3 for k in range(9)];seed=[0,1,j//3**9%3,j//3**10%3,j//3**11%3]
    w=check_word(p);row=[seed[2]]*94+[seed[3]]+[seed[int(x)] for x in w]+[seed[4]]*2
    assert len(row)==189
    while len(row)>1:row=[op[u*3+v] for u,v in zip(row,row[1:])]
    return row[0]

def law(t):
    f=lambda a,b:t[2*a+b];g=lambda a,b,c:f(f(a,b),f(b,c))
    for z in (0,1):
        if all(f(i,z)==f(z,i)==z for i in range(2)):return True
    for d in (0,1):
        if all(g(*a)==f(a[d],a[d+1]) for a in product(range(2),repeat=3)):return True
    if all(g(g(a,b,c),g(b,c,d),g(c,d,e))==g(b,c,d) for a,b,c,d,e in product(range(2),repeat=5)):return True
    return t in ((0,1,1,0),(1,0,0,1),(1,0,1,0),(1,1,0,0))

def angles(P):
    assert all(law(t) for t in product(range(2),repeat=4))
    assert all(len(check_word(p))==92 and set(check_word(p))==set('01') for p in P)
    assert len({check_word(p)[0] for p in P})==1
    for r in (94,8836):
        assert len({sum(int(x) for i,x in enumerate(check_word(p),1) if ((r+i)&(2*r))==r+i)%2 for p in P})==1
    print('binary structural check: all original 1,026 level-two observations coincide on',len(P),'rows')

def matrix(path,P):
    raw=Path(path).read_bytes();n=(COUNT+7)//8
    assert len(raw)==2*n*len(P) and len(set(P))==len(P)
    print('full trit cache:',path,len(raw),sha256(raw).hexdigest())
    assert sha256(raw).hexdigest()=='f58b9d77cb2cab0e3fca5999e2dfc05918ef1cd59d9fcdeedfe485f5f80faee2'
    Z={}
    for j,p in enumerate(P):
        a=int.from_bytes(raw[(2*j)*n:(2*j+1)*n],'little');b=int.from_bytes(raw[(2*j+1)*n:(2*j+2)*n],'little')
        assert a|b<=ALL and not a&b;Z[p]=(ALL^a^b,a,b)
    return Z

def menu(P,Z):
    # Track for which probes each of the three outputs has occurred on either truth side.
    unions=[[0,0,0],[0,0,0]]
    for x in P:
        W=unions[truth(x)];t=Z[x]
        for i in range(3):W[i]|=t[i]
    bad=0
    for a,b in zip(*unions):bad|=a&b
    return ALL^bad

def constant(P,Z):
    V=[ALL]*3
    for x in P:
        for i in range(3):V[i]&=Z[x][i]
    return V[0]|V[1]|V[2]
