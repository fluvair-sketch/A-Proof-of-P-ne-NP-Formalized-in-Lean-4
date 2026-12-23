"""Rebuild the two native Q endpoints; check the controlled extension mechanism.
Python 3.10+, standard library. Run in the checks directory. Coordinates are
written first-to-last, not as most-significant-first machine integers.
"""
from itertools import product
from pathlib import Path
from collections import Counter
from math import comb
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from check_path import enc,pair,signature


def bits(n):
    return (''.join(b) for b in product('01',repeat=n))


def residual(w,theta):
    x,y,z,t=map(int,w)
    out=((1^x)*(1^y),(1^z)*(1^t),x*z,x*t,y*z,y*t)
    return tuple(c^int(b) for c,b in zip(out,theta,strict=True))


def errors(u,v,r):
    return tuple(sum(int(h)*c for h,c in zip(a,r,strict=True))%2 for a in (u,v))


def gate(w,theta,u,v):
    # The first eight slots contribute opposite labels P,Q; the labels
    # cancel from the mismatch, so set them to zero for this check.
    L=residual(w,'000000');a=tuple(map(int,u));b=tuple(map(int,v));th=tuple(map(int,theta))
    E1=tuple((1^k)*z for k,z in zip(a,L,strict=True))
    dot=lambda f,g:sum(x*y for x,y in zip(f,g,strict=True))&1
    OC=dot(b,th);TC=dot(a,th);OD=sum(L+E1)&1;TD=dot(b,L)^dot(a,E1)
    return OD^TC,OC^TD


def full_ternary(s,probe):
    # Each bit position in a Python integer represents one cell in the row.
    # Materialize the complete bottom including both blank regions.
    seed=probe['seed'];N=len(s);assert probe['degree']==1
    R=N+2;bottom=[seed[2]]*R+[seed[3]]+[seed[int(b)] for b in s]+[seed[4]]*2
    assert len(bottom)==2*R+1
    row=tuple(int(''.join(str(int(v==d))for v in reversed(bottom)),2)for d in range(3))
    cells=tuple(tuple(divmod(j,3) for j,c in enumerate(probe['op']) if c==str(d))for d in (1,2))
    mask=(1<<len(bottom))-1
    for _ in range(2*R):
        mask>>=1
        right=tuple(v>>1 for v in row)
        one=sum(row[a]&right[b] for a,b in cells[0]);two=sum(row[a]&right[b] for a,b in cells[1])
        row=(mask^one^two,one,two)
    assert sum(row)==1
    return row[1]+2*row[2]


def board():
    raw=(here/'q-relation.cnf').read_text().splitlines();assert raw[0]=='p cnf 21 201'
    clauses=[tuple(map(int,line.split()[:-1])) for line in raw[1:]]
    assert len(clauses)==201 and all(len(c)==3 for c in clauses)
    formula=enc([tuple((int(v>0),abs(v)-1)for v in clause)for clause in clauses]);assert len(formula)==5174
    prefixes=('1100000010000110','1100000011100110')
    check=lambda w:all(any((w[abs(v)-1]=='1')==(v>0)for v in c)for c in clauses)
    sols=[[s[:4] for s in bits(5) if check(p+s)] for p in prefixes];assert sols==[['0101'],[]]
    def negative(w):return errors('100001','100011',residual(w,'000001'))
    assert negative('0101')==(0,0) and [negative(w) for w in ('0110','0111')]==[(1,0),(0,1)]
    q=[pair(formula,p) for p in prefixes];assert len(q[0])==len(q[1])==10366
    a,b=map(signature,q);assert len(a)==1026 and a==b
    probes=json.loads((here/'q-observations.json').read_text());assert len(probes['menu'])==36
    rows=[''.join(str(full_ternary(w,t)) for t in probes['menu']) for w in q]
    assert rows[0]==rows[1]=='012222221221102201022100000212010212'
    probe=probes['extra'];assert probe=={'seed':[0,1,1,0,0],'op':'020210211','degree':1}
    assert [full_ternary(w,probe) for w in q]==[2,0]
    print('Original board: 201 clauses; both 10366-bit words. All 64 completions checked.')
    print('Live/dead = 1/0. Level 2: 1026 equal. Selected ternary: 36 equal. Extra splitter: 2/0.')


def check_terminal():
    u,v='100110','011101'
    for t,w in product(bits(6),bits(4)):
        assert gate(w,t,u,v)==errors(u,v,residual(w,t))
    bad=Counter(errors(u,v,residual(w,'000000')) for w in bits(4))
    assert bad=={(0,1):6,(1,0):6,(1,1):4}
    live=[w for w in bits(4) if not any(residual(w,'100000'))]
    assert live==['0001','0010','0011']
    C=0
    for mask in range(256):
        # Arbitrary verifier on a three-bit trial, including the empty truth set.
        rows=[residual(w,str(mask>>z&1)+'00000') for z in range(8) for w in bits(4)]
        assert sum(not any(r) for r in rows)==3*mask.bit_count()
        assert all(any(errors(u,v,r)) for r in rows)==(mask==0)
        C+=len(rows)
    print('Unpinned reverse board counts (00,01,10,11): 0,6,6,4. Positive board: 3 witnesses.')
    print('Two fixed directions, 1024 gate identities; compiled truth-table rows:',C)


def check_switches():
    # Illustrative two-state transformation identity (independent of header).
    rules=tuple(product(range(2),repeat=4))
    def trans(s):
        def end(t,q):
            for b in s:q=t[2*q+int(b)]
            return q
        return tuple(end(t,q) for t in rules for q in (0,1))
    # Search a comparable pair of blocks, changing only odd positions.
    for size in range(2,80):
        chain={}
        for i in range(size+1):
            s='10'*i+'00'*(size-i);report=trans(s)
            if report in chain:
                lo,hi=chain[report],s;break
            chain[report]=s
        else:continue
        break
    else:raise AssertionError('no switch')
    assert all(a<=b for a,b in zip(lo,hi,strict=True)) and trans(lo)==trans(hi)
    # After homogenization: a block size divisible by 4 and 3 handles degrees 1,2.
    for p in (2,3):assert all(comb(12,j)%p==0 for j in (1,2))
    # Here the actual finite test family is narrower than the general proof.
    # Masks on the two raw switches of each region are 0 or 12 copies of 1.
    families=[lambda x:sum(x)>=4,lambda x:sum(x)>=30,lambda x:sum(x)>=67]
    R=len(families)+1
    def readings(raw):return tuple(test(raw)for test in families)
    stops=[readings((1,)*(24*j)+(0,)*(24*(R-j)))for j in range(R+1)]
    i=next(i for i in range(R)if stops[i]==stops[i+1]);off=(1,)*(24*i)+(0,)*(24*(R-i))
    on=(1,)*(24*i+12)+(0,)*(24*(R-i)-12)
    def live(x):return any(any(x[j:j+12]) and not any(x[j+12:j+24])for j in range(0,len(x),24))
    assert readings(on)==readings(off) and live(on) and not live(off)
    a,b=[''.join(hi if t else lo for t in val)for val in (on,off)]
    assert trans(a)==trans(b)
    for j in range(17):
        tail=('01'*8)[:j];assert trans(a+tail)==trans(b+tail)
    print('Illustrative switch:',lo,hi,'; matched 16 two-state transition tables at 17 horizons.')
    print('PASS: finite controls only. A full public reader can recover the activation bit.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    check_terminal();check_switches();board()
