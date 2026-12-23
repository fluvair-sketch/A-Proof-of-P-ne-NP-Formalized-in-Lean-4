"""Check actual prefix marks, signature collisions and deterministic pruning.

Python 3.10+, assertions on. Uses only check_path.py from this package.
All tests concern explicitly specified finite instances, not all levels.
"""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_path import signature, enc, pair, F, witness


def filter_paths(cap, lookup, accept, bound):
    front=['']
    stats=[]
    if accept(''):
        return '', stats
    for j in range(1,cap+1):
        groups={}
        for p in front:
            for b in '01':
                u=p+b
                groups.setdefault(lookup(u),[]).append(u)
        front=[u for group in groups.values() if len(group)<=bound for u in group]
        stats.append((sum(map(len,groups.values())),len(groups),len(front)))
        for u in front:
            if accept(u):
                return u,stats
        if not front:break
    return None,stats


def main():
    x=enc(F)
    assert len(x)==78 and witness('0001')
    obs=lambda a:signature(pair(x,a))
    keys={u:obs(u) for u in ['0','1','00','01','10','11']}
    assert keys['0']!=keys['1'] and len(set(keys[u] for u in ['00','01','10','11']))==1
    assert all(len(sig)==1026 for sig in keys.values())
    m=len(x)
    accept=lambda a:len(a)==m and witness(a)
    good='0001'+'0'*(m-4)
    zero='0'*m
    assert accept(good) and not accept(zero)
    w,params=filter_paths(m,obs,accept,1)
    assert w is None and params==[(2,2,2),(4,1,0)]
    print('Fixed length',m,': F has witness 0001 then zeros; (generated, types, kept)',params)
    # The mark of either possible start 00 or 10 separates a collided pair.
    for q in ['0001','1001']:
        assert witness(q)
        a=q[:2];b=a[:1]+'1'
        assert keys[a]==keys[b] and (int(q.startswith(a))^int(q.startswith(b)))==1
    print('Every genuine output must begin 00 or 10; either would violate a two-row test at this level.')
    # First four symbols do not suffice to preserve a whole padded word.
    w,stats=filter_paths(m,lambda a:(obs(a),a[:4]),accept,1)
    assert w is None and not stats[-1][-1]
    print('First four bits alone: frontier empty at depth',len(stats))
    # Compare two prefix marks from elementary candidate algorithms.
    # These refinements are not asserted to be the complete third level.
    for proposal in [zero,good]:
        w,steps=filter_paths(m,lambda a:(obs(a),proposal.startswith(a)),accept,1)
        assert len(steps)==m and ((proposal==good and w==good) or (proposal==zero and w is None))
        print('Additional prefix mark for',proposal[:4]+' then zeros:',len(steps),'levels, success',w is not None)
    # Exhaust all Boolean labellings of a fixed three-bit leaf set. Collisions
    # are computed on the generated frontier, not on unvisited ambient nodes.
    leaves=[''.join(a) for a in product('01',repeat=3)]
    observed=0
    for mask in range(256):
        wanted={p for i,p in enumerate(leaves) if mask>>i&1}
        for mark in leaves:
            tau=lambda a: (len(a)%2,mark.startswith(a))
            for width in [1,2,3]:
                got,counts=filter_paths(3,tau,wanted.__contains__,width)
                assert got is None or got in wanted
                if mark in wanted:assert got is not None
                assert all(n<=8*width and s<=4*width for n,_,s in counts)
                observed+=1
    print('Toy mark-preservation and soundness checks:',observed)
    print('PASS: a fixed low-level failure is not an all-level argument.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Use with assertions enabled.')
    main()
