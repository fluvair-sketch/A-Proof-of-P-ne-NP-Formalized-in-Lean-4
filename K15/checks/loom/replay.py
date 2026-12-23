"""Independent finite verifier for minimal obstructions, D's graph, and the time cut.
Only Python 3.10+ stdlib needed to replay. Audits against full normalized observers,
not the search-time partition representatives. See ../../README.md to regenerate the full trit cache.
"""
from pathlib import Path
import json,sys,math,random
from collections import Counter
from functools import lru_cache
from itertools import product,combinations
sys.path.insert(0,str(Path(__file__).resolve().parent))
from checker import check_word,truth,explicit,J,angles,menu,constant,matrix,ALL,COUNT

@lru_cache(None)
def read(p,k):return explicit(k,p)

def gray(n,k,t):
    assert 0<=k<=n and 0<=t<math.comb(n,k)
    if k==0:return 0
    if k==n:return (1<<n)-1
    l=math.comb(n-1,k)
    if t<l:return gray(n-1,k,t)
    return (1<<(n-1))|gray(n-1,k-1,math.comb(n,k)-1-t)

def phase(n,k,mask):
    if not k or k==n:return 0
    if mask>>(n-1):return math.comb(n,k)-1-phase(n-1,k-1,mask^1<<(n-1))
    return phase(n-1,k,mask)

def block_checks():
    n=52;k=26;N=math.comb(n,k);high=(1<<n)-1
    rr=random.Random(50397)
    for i in [0,1,26,N//2-1,N//2,N-2,N-1]+[rr.randrange(N) for _ in range(1500)]:
        u=gray(n,k,i);assert u.bit_count()==k and phase(n,k,u)==i and (u^gray(n,k,(i+1)%N)).bit_count()==2
        for j in ((-i)%N,(1-i)%N,rr.randrange(N)):
            v=high^gray(n,k,(-j)%N);assert v.bit_count()==k
            assert ((u|v)==high)==((i+j)%N==0)
    for n in (2,4,6,8,10):
        k=n//2;M=math.comb(n,k);U=[gray(n,k,i) for i in range(M)]
        assert len(set(U))==M and all((U[t-1]^u).bit_count()==2 for t,u in enumerate(U))
        for i,u in enumerate(U):
            for j in range(M):assert bool((u|((1<<n)-1)^U[-j])==(1<<n)-1)==((i+j)%M==0)
    print('time phase test: 52 choose 26 =',N,'; bits for exact phase =',(N-1).bit_length(),'; complete smaller cyclic tests passed')

def run():
    k=J('core.json');f=J('fabric.json');A,B,C=k['layers'];assert set(A)<set(B)<set(C) and list(map(len,[A,B,C]))==[2,14,67]
    rows={int(i):p for i,p in k['sample_rows'].items()};assert set(rows)==set(C) and len(set(rows.values()))==67
    angles([rows[i] for i in C]);assert len({truth(rows[i]) for i in A})==2
    Z=matrix('critical.bin',[rows[i] for i in C])
    def codes(P):return [rows[i] for i in P]
    def one(P):return menu(codes(P),Z)
    def mono(P):return len(set(map(truth,codes(P))))==1
    assert not one(B) and one(A)
    # Check the adaptive lower bound: every first probe is constant on one bad subboard.
    bad=0
    for s in f['cover']:
        assert set(s)<=set(C) and not one(s)
        bad|=constant(codes(s),Z)
    assert bad==ALL
    print('D cover:',len(f['cover']),'blocks with no one-read solver; every one of',bad.bit_count(),'normalized first probes fails')
    # Reverse witnesses: leaving ANY point out returns an actual solver with one fewer read.
    for i in B:
        v=k['one_if_drop'][str(i)];assert v>=0
        tab={}
        for j in B:
            if i==j:continue
            val=read(rows[j],v);y=truth(rows[j]);assert tab.setdefault(val,y)==y
        assert tab[read(rows[i],v)]!=truth(rows[i])
    ledger={};pulses=[]
    for i in C:
        c=k['two_if_drop'][str(i)];tab=c['decoder'];pred=[]
        for j in C:
            p=rows[j];x=read(p,c['first']);v=c['seconds'][x];key=str(x) if v==-1 else f'{x}{read(p,v)}'
            assert key in tab
            pred.append(tab[key]^truth(p))
        assert sum(pred)==1 and pred[C.index(i)]==1
        pulses.append(pred)
    assert all(sum(a*b for a,b in zip(pulses[i],pulses[j]))==int(i==j) for i in range(67) for j in range(67))
    print('direct trit evaluation: all 14 one-read and 67 two-read omission repairs checked, exact 67-by-67 identity')
    # Verify the true three-read upper bound and the chosen hardest path by ordinary unrolled evaluation.
    inner=f['inner'];D=inner['policy'];U=D['ids']
    for j in C:
        p=rows[j];s=''.join(str(read(p,i)) for i in U);assert D['decoder'][s]==truth(p)
    S=C[:];path=[];root_counts=[]
    for j,b in enumerate(inner['steps']):
        parts=[[p for p in S if read(rows[p],b['probe'])==v] for v in range(3)]
        val=[-1 if not Y else 0 if mono(Y) else 1 if one(Y) else 2 for Y in parts]
        assert val==b['branch_costs'] and [len(Y) for Y in parts]==b['branch_sizes']
        assert b['residual']==max(val)==val[b['reply']]==2-j
        x,y=b['edge'];assert x in S and y in S and truth(rows[x])!=truth(rows[y])
        path.append([int((read(rows[x],k)==u['reply'])!=(read(rows[y],k)==u['reply'])) for k,u in zip(U,inner['steps'])])
        S=parts[b['reply']];root_counts.append(len(S))
    assert mono(S) and path==inner['matrix']==[[1,0,0],[0,1,0],[0,0,1]]
    print('optimal route: 67 ->',root_counts,'; actual branch witnesses x test matrix = I3')
    # For every prefix of the audit order, lower from the last completed core, upper from the next core minus one.
    order=f['time']['order'];assert order[:2]==A and set(order[:14])==set(B) and set(order)==set(C)
    assert len(order)==67 and f['time']['cost']==[sum(j>=h for h in (2,14,67)) for j in range(68)]
    assert [v for v in f['time']['time_difference'] if any(v)]==path
    print('demand windows: 67 unit insertions, upgrades at 2, 14, 67 only. All 67 final choices of last point induce a genuine 2 -> 3 jump.')
    # Distinct branches at levels 1..3 are nonempty after excluding any single point.
    assert all(not mono([p for p in B if i!=p]) for i in B)
    assert all(not one([p for p in C if i!=p]) for i in C)
    block_checks();print('PASS: full-column lower bounds and direct constructive upper bounds, no unrestricted machine claim.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    run()
