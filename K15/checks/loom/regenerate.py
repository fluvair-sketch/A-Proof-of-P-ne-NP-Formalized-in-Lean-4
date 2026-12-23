"""Regenerate all normalized trit words, using a shared left triangle and bit planes.
Run python3 -I -B regenerate.py NEWFILE.bin in this folder. Standard library, no other data needed.
"""
from pathlib import Path
from hashlib import sha256
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from checker import COUNT,J,check_word,explicit

def ternary(d):
    N=COUNT;one=(1<<N)-1;b=3**d
    block=(1<<b)-1;rep=one//((1<<(3*b))-1)
    u=rep*block;return u,u<<b,u<<(2*b)

def main(dest):
    one=(1<<COUNT)-1;T=[ternary(i) for i in range(12)];Z=[(one,0,0),(0,one,0),*T[9:]]
    A,B,C,D,E,F,G,H,I=T[:9]
    def op(x,y):
        a,b,c=x;p,q,r=y
        u=a&((p&A[1])|(q&B[1])|(r&C[1]))|b&((p&D[1])|(q&E[1])|(r&F[1]))|c&((p&G[1])|(q&H[1])|(r&I[1]))
        v=a&((p&A[2])|(q&B[2])|(r&C[2]))|b&((p&D[2])|(q&E[2])|(r&F[2]))|c&((p&G[2])|(q&H[2])|(r&I[2]))
        return (one^u^v,u,v)
    K=J('core.json');pts=[K['sample_rows'][str(j)] for j in K['layers'][-1]]
    words=[check_word(p) for p in pts];assert len({u[:-14] for u in words})==1
    left=[Z[2]]*94+[Z[3]]+[Z[int(x)] for x in words[0][:-14]];rim=[]
    while left:
        rim.append(left[-1]);left=[op(l,r) for l,r in zip(left,left[1:])]
    size=(COUNT+7)//8
    with Path(dest).open('xb') as f:
        for i,p in enumerate(pts):
            q=[Z[int(x)] for x in p]+[Z[4]]*2
            for a in rim:q=[op(a,q[0])]+[op(l,r) for l,r in zip(q,q[1:])]
            while len(q)>1:q=[op(l,r) for l,r in zip(q,q[1:])]
            a,b,c=q[0];assert a|b|c==one and not b&c
            for j in [i,COUNT-i-1,315123]:assert ((b>>j)&1)+2*((c>>j)&1)==explicit(j,p)
            f.write(b.to_bytes(size,'little'));f.write(c.to_bytes(size,'little'))
            if i%16==15:print('processed',i+1,'of',len(pts),flush=True)
    h=sha256(Path(dest).read_bytes()).hexdigest();print('SHA256',h)
    assert h=='f58b9d77cb2cab0e3fca5999e2dfc05918ef1cd59d9fcdeedfe485f5f80faee2'
    print('PASS: regenerated all 67 x 531441 actual trit readings')
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:raise SystemExit('use: python3 -I -B regenerate.py NEWFILE.bin')
    main(sys.argv[1])
