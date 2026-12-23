"""End-to-end address, projection, slot-clock and external-kernel tests.
Start again from the integer packet, without the hypergraph or answer as input
to the reconstruction. The stored board is read only for comparison. Both finite prediction controls have the same source.
"""
from pathlib import Path
from fractions import Fraction as R
import json,sys,itertools,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D));import single as q,source as s,predict as p
from fieldops import enc,unpack,packword,unword,Q,K,power,mul,total,inv
if not __debug__:raise RuntimeError('Need assertions')

def main():
    packet=json.loads((D/'question.json').read_text());A=packet['weights'];B=packet['target'];n=len(A)
    H=q.read(A,B);assert H==s.edges
    solutions=[w for w in itertools.product('01',repeat=n)if sum(x*int(y)for x,y in zip(A,w))==B]
    assert len(solutions)==1;w=''.join(solutions[0]);assert s.verify(w)
    print('Reconstructed from weights, no witness supplied:',w,'positions',[i for i,b in enumerate(w) if int(b)])
    record=json.loads((D/'release/board.json').read_bytes());runs=record['receipts']
    assert len(runs)==32 and all(row['accepted_body'][997:1012]==w for row in runs)
    for j,row in enumerate(runs):assert row['accepted_body'][992:997]==f'{j:05b}'
    print('All 32 locked receipts project to the identical fifteen positions.')
    pool=s.parity_pool();assert len(pool)==8 and w in pool
    # In the Chapter 4 batch take the private parity coordinates in lex order.
    # Each private address is a 6 by 4 binary matrix. Vectors include the
    # three-bit index 000, with a leading one to distinguish every direction.
    IDs={x:j for j,x in enumerate(pool)}
    assert IDs[w]==4
    ranks={}
    for v in range(1,64):
        lifts=[sum(((v>>r)&1)*(8+i)<<(4*r) for r in range(6))for i in range(8)]
        assert len(set(lifts))==8 and min(lifts)>0
        masks=[x for x in lifts];ranks[v]=lifts
    assert len(set(sum(ranks.values(),[])))==504
    print('Eight parity candidates: live ID',format(IDs[w],'03b'),'; 504 distinct nonzero lifted characters (63 x 8).')
    # Same source, compare the negative majority of all eight parity models
    # with the negative majority remaining after four (preselected) gates.
    # A tied majority is assigned -1. No correct solution in the predictor.
    poles=(0,1);cs=[packword(v) for v in pool];true=cs[IDs[w]];Z=Q-len(poles)
    hits=[0,0];hists=[{},{}];traces=0
    for x in range(2,Q):
        values=[p.value(v,poles,x) for v in cs];beta=values[IDs[w]]
        # The odd system is affine; its image is an affine space under
        # the linear combination at x. On the annihilator the majority is
        # the common character. Else the sum vanishes, and the vote is -1.
        a0=values[0];sub={y^a0 for y in values};assert all((a^b)in sub for a in sub for b in sub)
        assert all(values.count(a^a0)*len(sub)==8 for a in sub)
        # For nontrivial coset: y=-1 off annihilator, and -chi on it.
        # At beta!=0 the correlation is -1/|sub|. On a subspace y=-1 everywhere.
        hits[0]+=(-Q if not beta else 0) if a0 in sub else -Q//len(sub)
        # A public alternative: tie -> +1, so y is negative common character
        # on annihilator and +1 elsewhere. Results differ on subspace rows.
        hits[1]+=((Q if not beta else 0)-2*Q//len(sub))if a0 in sub else -Q//len(sub)
        key=(len(sub),int(a0 in sub));hists[0][key]=hists[0].get(key,0)+1
        if x<=18 or a0 in sub or len(sub)<8:
            v=[sum(p.sign(y,a) for y in values)for a in range(Q)]
            for alt in (0,1):
                row=[1 if (t<0 or (t==0 and alt))else -1 for t in v]
                exact=sum(a*p.sign(beta,j)for j,a in enumerate(row));traces+=1
                pred=((Q if not beta else 0)-2*Q//len(sub)if alt else (-Q if not beta else 0))if a0 in sub else -Q//len(sub)
                assert exact==pred
    r=[R(x,Z*Q)for x in hits];assert max(map(abs,r))<R(7,16)
    print('All eight, negative majority (tie -1, tie +1):',*[str(a)for a in r],'; exact coset types',hists[0],'direct row rechecks',traces)
    print('First four exact slots, negative majority of the surviving three: controlled recovery in predict.py.')
    # Scaled Cauchy read at zero of the cumulative misses. Use the actual grid.
    grid=record['grid'];assert all(e['accepted_body'][997:1012]==w for e in grid['strips'])
    for k in range(5):
        miss=[grid['truth'][2*i]-grid['H'][2*i][k] for i in range(16)]
        assert miss==[int(i//4>=k)for i in range(16)]
        v=sum((1<<(15-i))*a for i,a in enumerate(miss))
        print('Grid cutoff',k,'orientation-preserving rational read',R(v,65535),'numerator',f'{v:04X}')
    print('PASS: all checks use one public instance. Finite examples do not decide P versus NP.')
if __name__=='__main__':main()
