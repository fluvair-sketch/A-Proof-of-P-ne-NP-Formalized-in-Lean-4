"""Chapter 7: actual Case-IV frontiers and their levelwise opposing endpoints.
Python 3.10+, standard library only. Run without -O.
The liveness oracle below belongs to a separate, finite audit after each search.
"""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_path import pair, enc, signature, F


def frontier(root, cap, report, accepts, keep_one):
    '''Return a value and the generated cells. No liveness test is used here.'''
    assert len(root)<=cap
    retained=[root]; trace=[]
    for depth in range(len(root)+1,cap+1):
        by_name={}
        for prefix in sorted(retained):
            for b in '01':
                r=prefix+b
                by_name.setdefault(report(r),[]).append(r)
        cells=list(by_name.values())
        retained=[group[-1] for group in cells if keep_one or len(group)==1]
        trace.append((depth,cells,retained))
        if not retained: break
    for value in retained:
        if len(value)==cap and accepts(value):return value,trace
    return None,trace


def loss(trace, live):
    for depth,cells,kept in trace:
        if any(live(r) for r in kept):continue
        for group in cells:
            for r in group:
                if live(r):
                    assert group[-1] in kept and not live(group[-1])
                    return (depth,r,group[-1])
        raise AssertionError('No live generated prefix at the first loss')
    return None


def native():
    text=enc(F);m=len(text);assert m==78
    def yes(x):return len(x)==m and x[1:4]=='001'
    def live(r):return any(a.startswith(r) or r.startswith(a) for a in ('0001','1001'))
    sig=lambda a:signature(pair(text,a))
    report=[sig(r) for r in ('00','01','10','11')]
    assert len(report[0])==1026 and len(set(report))==1
    assert [int(live(a)) for a in ('00','01','10','11')]==[1,0,1,0]
    assert yes('0001'+'0'*74) and not any(live('01'+c) for c in '01')
    print('Chapter 7, length 78: 00 01 10 11; one 1026-coordinate report, truths 1010.')
    for p in ('','0'):
        # Use exactly the published report from the empty root; for nonempty
        # roots add the original root, paired jointly with the current prefix.
        def name(r):return (sig(r),signature(pair(pair(text,p),r))) if p else sig(r)
        for single in (True,False):
            v,trace=frontier(p,m,name,yes,not single)
            assert v is None and not yes('1'*m)  # Even the specified default fails.
            if single:assert not trace[-1][-1] and trace[-1][0]==2
            else:
                first=loss(trace,live);assert first==(2,'00','01' if p else '11')
                a,b=first[1:];assert len(a)==len(b) and name(a)==name(b)
                assert len(trace)==m-len(p) and yes(a+'01'+'0'*74)
                # All candidate assignments at b falsify the unit not x_1.
                assert b[1]=='1'
                print('Representative replay, root',p or 'empty',': first lost pair',a,b,'at depth',first[0])
    # The old output mark is not the truth column. A bad candidate can
    # acquire a mark and separate a mixed pair while remaining invalid.
    zero='0'*m; assert not yes(zero) and zero.startswith('00') and not zero.startswith('01')
    # Directly follow each actual rejected return before any replay.
    for candidate, expected in [(zero,('0001','0000')),('01'+'0'*76,('00','01'))]:
        assert len(candidate)==m and not yes(candidate)
        depth=next(d for d in range(1,m+1) if not live(candidate[:d]))
        minus=candidate[:depth]
        plus=minus[:-1]+str(1-int(minus[-1]))
        assert (plus,minus)==expected and live(plus) and not live(minus)
        assert sig(plus)==sig(minus) and len(sig(plus))==1026
        assert (candidate.startswith(plus),candidate.startswith(minus))==(False,True)
        assert [int(yes(candidate) and candidate.startswith(p)) for p in (plus,minus)]==[0,0]
        print('Actual first dead step',depth,': positive/negative',plus,minus,'; equal level 2, distinct raw marks.')
    # A tautology with precisely the same clause widths tests the converse.
    taut=tuple(((0,i),(1,i),(1,i))for i in (1,2,3));t=enc(taut);assert len(t)==m
    tag=lambda r:signature(pair(t,r));vt,ts=frontier('',m,tag,lambda z:True,False)
    vr,tr=frontier('',m,tag,lambda z:True,True)
    assert vt is None and ts[-1][0]==2 and vr is not None and loss(tr,lambda r:True)is None
    print('Same-width tautology: singleton deletion loses all at depth 2; one representative succeeds.')


def exhaustive():
    # Every nonempty three-bit language. The report sees only generated words.
    leaves=[''.join(v) for v in product('01',repeat=3)]
    reports=[lambda p:0,lambda p:p[0],lambda p:p[-1],lambda p:p.count('1')%2,lambda p:p[:2]]
    misses=marks=assays=repairs=0
    for mask in range(1,256):
        wanted={leaf for j,leaf in enumerate(leaves) if (mask>>j)&1}
        accepts=wanted.__contains__;live=lambda r:any(z.startswith(r) for z in wanted)
        for tag in reports:
            word,trace=frontier('',3,tag,accepts,True);first=loss(trace,live);assays+=1
            assert (word is None)==(first is not None)
            if first:
                depth,a,b=first;assert tag(a)==tag(b) and len(a)==len(b)==depth
                assert live(a) and not live(b);misses+=1
            # Replay is an ordinary total candidate algorithm including fallback.
            z=word or '111';guard=lambda r:(tag(r),z.startswith(r))
            out,_=frontier('',3,guard,accepts,False)
            if accepts(z):assert out in wanted;repairs+=1
            if out is None:assert not accepts(z) and first is not None
            for mark in wanted:
                augmented=lambda r:(tag(r),mark.startswith(r))
                for keep_one in (False,True):
                    answer,_=frontier('',3,augmented,accepts,keep_one)
                    assert answer in wanted;marks+=1
    print('Three-bit audits:',assays,'representative runs,',misses,'losses, all with mixed pairs.')
    print('Successful replay marks retained by refined singleton search:',repairs)
    print('Verified-path survival checks across both searches:',marks)
    print('PASS: finite actual-loss extraction. No claim of failure at every level.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    native();exhaustive()
