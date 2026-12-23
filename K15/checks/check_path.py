"""Exact small Reader check. No new observation field.
Python 3.10+, stdlib. --slow replays every binary table as a full triangle.
"""
from itertools import product
from functools import reduce
from operator import xor
import argparse
if not __debug__:raise RuntimeError('Use without -O')

# x_1=x_2=0, x_3=1. The prefix fixes x_0=0. Zero-based indices.
F=tuple(((v,i),)*3 for i,v in enumerate((0,0,1),1))

def doubled(s):return ''.join(c+c for c in s)
def enc(f):return ''.join(''.join(doubled(str(v)+'1'*j)+'01' for v,j in row)+'10' for row in f)
def pair(x,p):return doubled(x)+'01'+p

def witness(p):
    return len(p)<=len(enc(F))+1 and all(any((int(p[j]) if j<len(p) else 0)==b for b,j in row) for row in F)

def live(p):
    return len(p)<=len(enc(F))+1 and any(witness(p+''.join(ext)) for ext in product('01',repeat=max(0,4-len(p))))

ops=[lambda x,y:0,lambda x,y:~(x|y),lambda x,y:(~x)&y,lambda x,y:~x,
     lambda x,y:x&~y,lambda x,y:~y,lambda x,y:x^y,lambda x,y:~(x&y),
     lambda x,y:x&y,lambda x,y:~(x^y),lambda x,y:y,lambda x,y:(~x)|y,
     lambda x,y:x,lambda x,y:x|(~y),lambda x,y:x|y,lambda x,y:-1]

def symbol(w,x):return 2 if x<0 else 3 if x==0 else int(w[x-1]) if x<=len(w) else 4

def fast(w,d,seed,j):
    R=(len(w)+2)**d
    if j in [0,2,4]:return 0
    if j in [11,13,15]:return 1
    if j in [3,12]:return seed[2]
    if j in [5,10]:return seed[4]
    if j in [1,7]:
        a,b,c=[seed[symbol(w,i)] for i in (-1,0,1)]
        return b|(a&c) if j==1 else b&(a|c)
    if j==8:return min(seed)
    if j==14:return max(seed)
    assert j in [6,9]
    i=2*R;acc=int(j==9)
    while True:
        acc^=seed[symbol(w,i-R)]
        if not i:return acc
        i=(i-1)&(2*R)


def direct(w,d,seed,j):
    R=(len(w)+2)**d;row=''.join(str(seed[symbol(w,i)]) for i in range(R,-R-1,-1))
    v=int(row,2);op=ops[j]
    for _ in range(2*R):v=op(v,v>>1)
    return v&1


def signature(w,slow=False):
    assert '0' in w and '1' in w
    out=[]
    for d in (1,2):
        out.append(0)  # sole one-state probe
        for seed in product(range(2),repeat=5):
            for j in range(16):
                b=fast(w,d,seed,j)
                if slow:assert direct(w,d,seed,j)==b,(w,d,seed,j)
                out.append(b)
    return tuple(out)


def three(w):
    # Independent direct three-state d=1 rule: output left parent +1 mod 3.
    R=len(w)+2;row=[0 for i in range(2*R+1)]
    for _ in range(2*R):row=[(x+1)%3 for x in row[:-1]]
    return row[0]


def runs(sigseq,word):
    last={};changes={}
    for key,v in zip(sigseq,word,strict=True):
        changes[key]=changes.get(key,0)+int(key in last and v!=last[key]);last[key]=v
    return max(changes.values(),default=0)

def test(slow):
    x=enc(F);start='0';truth='0001'
    assert len(x)==78 and witness(truth) and not any(witness(truth[:k]) for k in range(4))
    assert [start+''.join(t) for t in product('01',repeat=3) if witness(start+''.join(t))]==[truth]
    for j,op in enumerate(ops):
        assert all((op(u,v)&1)==(j>>(2*u+v)&1) for u,v in product((0,1),repeat=2))
    left_trials=[truth[:i]+'0' for i in range(1,4)]
    queries=[pair(x,p) for p in left_trials]
    sigs=[signature(w,slow) for w in queries]
    assert all(len(s)==1026 for s in sigs)
    assert sigs[0]==sigs[2] and sigs[0]!=sigs[1]
    assert [live(p) for p in left_trials]==[True,True,False]
    assert runs(sigs,truth[1:])==1
    # Every fixed decoder over the two observed left-query signatures fails on this path.
    assert all(''.join((a,b,a))!=truth[1:] for a,b in product('01',repeat=2))
    third=[three(u) for u in queries];assert third[0]!=third[2]
    print('formula length',len(x),'start',start,'first possible accepted word',truth)
    print('trial, public pair length, live bit, signature index, next required bit, ternary d=1 output')
    for i,p in enumerate(left_trials):print(p,len(queries[i]),int(live(p)),sigs.index(sigs[i]),truth[i+1],third[i])
    print('equal coordinates',sum(b==c for b,c in zip(sigs[0],sigs[2])),'of',len(sigs[0]))
    print('minimum switches on a single signature:',runs(sigs,truth[1:]))
    print('PASS')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--slow',action='store_true');test(ap.parse_args().slow)
