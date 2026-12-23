"""Triangle evaluator shared with checks/check_path.py.
Original SHA-256: 262e94ddfccee8f0afc8a009d716973abaac216d0c3fee56ed0f9bfa55d4f22a
No example instance or test data imported.
"""
from itertools import product

def doubled(s):return ''.join(c+c for c in s)
def enc(f):return ''.join(''.join(doubled(str(v)+'1'*j)+'01' for v,j in row)+'10' for row in f)
def pair(x,p):return doubled(x)+'01'+p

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
