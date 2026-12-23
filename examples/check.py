"""Reproduce finite illustrations using only the Python 3.10+ standard library.

Independent sanity checks. No Lean imports, no claim about general SAT machines
or the implementations of the two games.  Run from any directory.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from pathlib import Path
import argparse, json, struct, sys

if not __debug__:
    raise SystemExit("Do not disable assertions (remove -O or PYTHONOPTIMIZE).")

def kernel():
    k = [129,254,2324,3354,2831,1031,653,2549]
    def code(mask):
        z=0
        for i,a in enumerate(k):
            if (mask>>i)&1:z ^= a
        return z
    assert [m for m in range(256) if code(m)==1]==[255]
    def conv(a,b):
        out=0
        for i,j in product(range(8),repeat=2):
            if (a>>i)&(b>>j)&1:out^=1<<(i^j)
        return out
    odds=[m for m in range(256) if m.bit_count()%2]
    for f in odds:
        assert conv(f,f)==1
        for g in range(256):
            assert (code(conv(f,g))==1)==(g==255)
    return {"odd_fillings":len(odds),"scans":len(odds)*256,"sum":code(255)}

def four():
    # Direct evaluation of the five implications for a single data clause.
    def block(a,l):
        for u in product((0,1),repeat=4):
            if ((not a[0] or not a[1] or u[0]) and (not u[0] or not a[2] or u[1])
                and (not u[1] or not a[3] or u[2]) and (not u[2] or l[0] or u[3])
                and (not u[3] or l[1] or l[2])):return True
        return False
    pins=list(product((0,1),repeat=4))
    for a in pins:
        for l in product((0,1),repeat=3):
            assert block(a,l)==(not all(a) or any(l))
    trials=[]
    for sat in (False,True):
        # Two unit clauses written with repetitions, x and either x or not x.
        def ok(a):
            return any(block(a,(x,x,x)) and block(a,(x if sat else 1-x,)*3) for x in (0,1))
        feasible=[a for a in pins if ok(a)]
        for idx in product(range(4),repeat=3):
            assert {tuple(a[i] for i in idx) for a in feasible}=={tuple(a[i] for i in idx) for a in pins}
        assert ((1,1,1,1) in feasible)==sat
        items={}
        for word in ('111100','111010','111000','111110'):
            a=tuple(map(int,word))
            items[word]=int(a[:4] in feasible and (not a[2] or not (a[4] or a[5])))
        assert list(items.values())==[int(sat),0,1,0]
        trials.append({"source":sat,"controls":len(feasible),"requests":items})
    return trials

def partitions(a=(0,)):
    if len(a)==8:
        yield a
    else:
        for k in range(max(a)+2):
            yield from partitions(a+(k,))

def labels():
    seen=[set() for _ in range(4)]
    total=0
    for a in partitions():
        total+=1
        freq=Counter(a)
        singles=sum((1<<i) for i,v in enumerate(a) if freq[v]==1)
        for b in range(4):
            if len(freq)>2**b:continue
            # Any subset of singleton rows may have its diagonal accepted.
            keep=singles
            while True:
                seen[b].add(255^keep)
                if keep==0:break
                keep=(keep-1)&singles
    assert total==4140
    output=[]
    for b,possible in enumerate(seen):
        d=0 if b==3 else 8-2**b+1
        assert possible=={s for s in range(256) if s.bit_count()>=d}
        output.append([b,d,len(possible),12*d,12*(8-d)])
    return {"partitions":total,"bits_minimum_sets_first_second":output}

def clocks():
    def f(x):return struct.unpack('!f',struct.pack('!f',x))[0]
    t=f(2048);step=2**-12; duration=f(.2);alarm=f(t+duration)
    assert f(t-2**-13)==t-2**-13 and f(t+2**-13)==t
    assert alarm==f(t+819*step)
    assert f(alarm-t)<duration<=f(alarm+step-t)
    def cap(t,tau):
        return Q(1,2)+Q(1,2**(t+2))-(Q(2,2**(tau+2)) if tau is not None and t>=tau else 0)
    for t in range(10):
        rivals=[s for s in range(12) if all(cap(i,s)==cap(i,None) for i in range(t)) and cap(t,s)<=Q(1,2)]
        assert rivals==[t]
    return {"binary32_ticks":[819,820],"seconds_apart":step,
            "round_three_percent":[float(100*cap(3,t)) for t in (None,3)]}

def bills():
    rows=[]
    for E in (1,2,3,4,5,6):
        m,q=2**E,4*E
        R=2**q
        # In the uncompressed block cost=qt. In the tail the first row
        # index is t and entry(i,j)=R^i/R^j. Check every entry by exact
        # rational arithmetic at each possible width.
        for t in range(m):
            h=q*(m-1-t); worst=0
            for i,j in product(range(t,m),repeat=2):
                a=Q(R**i,R**j)
                g= -a if i>j else Q(0)
                l= -a if i<j else Q(0)
                assert ((2**h)*a).denominator==1 and (g/R).denominator==1
                assert a+g+l==int(i==j)
                worst=max(worst,abs(l))
            assert worst==(Q(1,R) if t<m-1 else 0)
            assert q*t+q+h==m*q
        rows.append({"E":E,"widths":m,"prices":[q*(2*m-1),q*(m+1),q*m]})
    return rows

def clocks_at_eight():
    E=3;W=96*E**3+700*E**2+404*E+72
    assert W==10176
    for d in range(1,W.bit_length()):
        r=(W+2)**d
        assert W//2+r < 1<<r.bit_length()
    return {"length":W,"finite_checks":W.bit_length()-1}

def mana():
    # Illustrative branch only. Perfect draws and two successful Discover
    # selections are assumptions. No engine timing, targeting or RNG model.
    mana=1
    path=[]
    for name,cost in [('two Counterfeit Coins',-2),('Preparation + Passage',0),
                      ('Dancer + Coin',1),('Shadowstep + Dancer + Coin',-1),
                      ('Preparation + Passage',0),('Brann',3),
                      ('Shadowstep + Dancer + Coins',-2),('Pupil',2)]:
        mana-=cost
        assert 0<=mana<=10
        path.append([name,mana])
    assert mana==0
    for _ in range(4):mana+=2
    assert mana-4-3==1
    return {"illustrative_opening":path,"before_ETC":mana,"after_ETC_and_Enthusiast":mana-7}

def run():
    return dict(kernel=kernel(),four=four(),labels=labels(),clocks=clocks(),
                geometry=bills(),eight=clocks_at_eight(),conditional_mana=mana())
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--print',action='store_true')
    args=parser.parse_args()
    result=run()
    if args.print:
        print(json.dumps(result,indent=2))
    else:
        expected=json.loads(Path(__file__).with_name('reference.json').read_text(encoding='utf8'))
        assert result==expected
        print("PASS: kernel, controls, label masks, clocks, widths through 64, conditional mana")
