"""K15 blown up without changing the source truth function.

1. On the original 23808-row compilation open one 111 corner per clause
   (three replicas each). Every declared word now extends uniquely.
2. In a circuit compilation just three rows carry the entire truth bit.
   Read the gate order back from incidence alone. Compute exact integer
   targets without materializing a quadratic number of weight bits.
"""
from pathlib import Path
import sys, json, hashlib, itertools
from math import isqrt
from collections import Counter
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from reduction.regular import CUT, INNER, Reduction, structure, sample_cnf, bits, one
from fieldops import enc
from single import read
if not __debug__:raise SystemExit('Assertions must be enabled.')

def parity_dimension(rows,width):
    piv={}
    for row in rows:
        m=0
        for i in row:m^=1<<i
        while m:
            k=m.bit_length()-1
            if k not in piv:piv[k]=m;break
            m^=piv[k]
    return width-len(piv)

def check_clause():
    for a,b,c in itertools.product((0,1),repeat=3):
        V=[]
        for s,t,z,u,w in itertools.product((0,1),repeat=5):
            if a+s+t==s+1-b+z==t+b+w==1 and (t+1-c+u)%2==1:V.append((s,t,z,u,w))
        s=(1-a)*b;t=(1-a)*(1-b)
        assert V==[(s,t,b-s,t^c,1-b-t)] and (t+1-c+(t^c)==3)==(a==b==c==0)
    assert enc(0x16)^enc(0x96)==0x28D

def lift(y,r):
    w=[y[i]for i in r.orig]
    for i,j,k in r.blocks:
        assert w[i]==w[j]==w[k];w.extend(INNER[w[i]])
    return w

def relaxed(r,x):
    y=[0,1]+[t for a in x for t in (a,1-a)]
    for i,j,k in r.inputs:
        a,b,c=y[i],y[j],y[k];s=(1-a)*b;t=(1-a)*(1-b)
        y.extend([s,t,b-s,t^c,1-b-t])
    return y

def execute(mid,y):return [i for i,(a,b,c)in enumerate(mid)if y[a]+y[b]+y[c]!=1]

def packet_from_template(template):
    # Reuse the occurrence compiler with the same CUT and disjoint indices.
    h=len(template);original=[v for row in template for _ in range(3)for v in row]
    refs=[[]for _ in range(max(original)+1)]
    for j,v in enumerate(original):refs[v].append(j)
    rows=[(j,j+1,j+2)for j in range(0,len(original),3)];groups=[]
    for L in refs:
        N=len(L);assert N and N%3==0
        for shift in (0,1):
            for a in range(shift,N,3):
                p=tuple(L[(a+j)%N] for j in range(3));start=len(original)+14*len(groups)
                indices=tuple(range(start,start+14))+p
                rows.extend(tuple(indices[v] for v in e)for e in CUT);groups.append(p)
    assert len(rows)==93*h
    structure(rows,len(rows))
    return rows,original,groups

def contract(rows):
    # This decoder receives ONLY the public incidence rows, ordered as in
    # the packet. Terminal labels are recovered by which indices lie <9h.
    h,rem=divmod(len(rows),93);assert rem==0
    assert all(sorted(rows[j])==list(range(3*j,3*j+3))for j in range(3*h))
    parent=list(range(9*h))
    def root(x):
        while x!=parent[x]:parent[x]=parent[parent[x]];x=parent[x]
        return x
    for g in range(6*h):
        grid=rows[3*h+15*g:3*h+15*(g+1)];n=9*h+14*g
        p=tuple(next(x for x in grid[j]if x<9*h) for j in (1,2,8))
        idx=tuple(range(n,n+14))+p
        assert all(sorted(row)==sorted(idx[j]for j in e)for row,e in zip(grid,CUT,strict=True))
        for x in p[1:]:parent[root(x)]=root(p[0])
    # In the compiler the groups are ordered by internal variable. Each
    # representative corresponds to a consecutive run of device blocks.
    order={}
    for g in range(6*h):
        wire=root(next(x for x in rows[3*h+15*g+1] if x<9*h))
        order.setdefault(wire,len(order))
    mapping=[order[root(j)]for j in range(9*h)]
    mid=[tuple(mapping[9*i:9*i+3])for i in range(h)]
    assert all(tuple(mapping[9*i+3*k:9*i+3*k+3])==e for i,e in enumerate(mid)for k in range(3))
    return mid

def circuit(cnf,n):
    M=[(0,0,1)]+[(2*i,2*i+1,0)for i in range(1,n+1)];v=2+2*n
    def nor(a,b):
        nonlocal v
        s,z,w,t,u=range(v,v+5);v+=5
        M.extend([(a,s,t),(s,opposite[b],z),(t,b,w),(t,u,0)])
        opposite[t]=u;opposite[u]=t
        return t
    opposite={i:i^1 for i in range(v)}
    def literal(a):return 2*abs(a)+int(a<0)
    outs=[]
    for clause in cnf:
        a,b,c=[literal(l)for l in clause+clause[-1:]*(3-len(clause))]
        ab=nor(a,b);abc=nor(opposite[ab],c)
        outs.append(opposite[abc])
    o=outs[0]
    for j in outs[1:]:o=nor(opposite[o],opposite[j])
    y=opposite[o];M.append((1,y,y))
    return M

def parse(M):
    assert M[0]==(0,0,1);n=0
    while M[n+1]==(2*n+2,2*n+3,0):n+=1
    pos=2*n+2;opposite={i:i^1 for i in range(pos)};gates=[]
    for j in range(n+1,len(M)-1,4):
        a=M[j][0];b=M[j+2][1];s,z,w,t,u=range(pos,pos+5);pos+=5
        assert a in opposite and b in opposite and M[j:j+4]==[(a,s,t),(s,opposite[b],z),(t,b,w),(t,u,0)]
        gates.append((a,b));opposite[t]=u;opposite[u]=t
    assert M[-1]==(1,M[-1][1],M[-1][1]) and M[-1][1]in opposite
    return n,gates,M[-1][1]

def evaluate(spec,x):
    n,gates,z=spec;assert len(x)==n
    y=[0,1]+[t for a in x for t in (a,1-a)]
    for i,j in gates:
        a,b=y[i],y[j];s=(1-a)*b;t=(1-a)*(1-b)
        y.extend([s,b-s,1-b-t,t,1-t])
    return y,y[z]

def primes(n):
    limit=32*n+100
    sieve=bytearray([1])*(limit+1)
    for k in range(2,isqrt(limit)+1):
        if sieve[k]:sieve[k*k::k]=bytes((limit-k*k)//k+1)
    a=[i for i in range(5,limit+1)if sieve[i]][:n];assert len(a)==n
    return a

def balanced(P):
    if len(P)==1:return P[0],1
    d=len(P)//2;a,b=balanced(P[:d]);c,e=balanced(P[d:]);return a*c,b*c+e*a

def digest(n):return hashlib.sha256(n.to_bytes((n.bit_length()+7)//8,'big')).hexdigest()

def main():
    packet=json.loads((ROOT/'question.json').read_bytes());H=read(packet['weights'],packet['target'])
    assert [tuple(r)for r in H]==[tuple(e) for e in json.loads((ROOT/'K15.json').read_bytes())['triples']]
    C=sample_cnf();r=Reduction(15,C);h=len(r.mid);check_clause()
    null1=parity_dimension(r.mid,r.nmid);null2=parity_dimension(r.rows,r.size)
    assert null1==76 and null2==null1+12*h==3148
    print('Full parity: 23808 variables, nullity',null2,'=',null1,'+ 2 x',len(r.blocks),'internal freedom.')
    defects=Counter();through=Counter();truth=[];summary={}
    for i in range(1<<15):
        x=bits(i,15);y=relaxed(r,x)
        false=[j for j,cl in enumerate(C)if not any(x[abs(l)-1]==(l>0)for l in cl)]
        marked=[16+4*j+2 for j in false]
        assert execute(r.mid,y)==marked and all(sum(y[v]for v in r.mid[j])==3 for j in marked)
        defects[len(false)]+=1
        if not false:truth.append(i)
        if i in (0x4941,0x4943,0,0x7fff):
            w=lift(y,r);bad=execute(r.rows,w);assert bad==[3*j+t for j in marked for t in range(3)]
            assert sum(w)-len(r.rows)//3==2*len(false)
            print(f'local {i:04x}: false clauses',false,'physical defects',len(bad),'weight',sum(w))
    assert truth==[0x4941]
    print('One logical corner per clause: all 32768 words; unsatisfied-count histogram',dict(sorted(defects.items())))
    M=circuit(C,15);rows,orig,blocks=packet_from_template(M);recovered=contract([sorted(row) for row in rows]);assert M==recovered
    spec=parse(recovered);assert spec[0]==15 and len(spec[1])==179
    h=len(M);N=len(rows);assert h==733 and N==68169
    J=list(range(3*h-3,3*h));print('Global switch: NOR gates',len(spec[1]),'intermediate',h,'regular rows/variables',N,'three row indices',J)
    for i in range(1<<15):
        x=bits(i,15);y,z=evaluate(spec,x)
        assert z==int(not r.sat(x)) and execute(recovered,y)==([h-1] if z else [])
        through[z]+=1
        if i in (0x4941,0x4943,0,0x7fff):
            w=[y[j]for j in orig]
            for a,b,c in blocks:
                assert w[a]==w[b]==w[c];w.extend(INNER[w[a]])
            assert execute(rows,w)==(J if z else []) and sum(w)==N//3+2*z
            print(f'global {i:04x}: flag {z}, physical defects',execute(rows,w),'weight',sum(w),'word SHA256',hashlib.sha256(bytes(w)).hexdigest())
    assert through=={0:1,1:32767}
    P=primes(N);D,B=balanced(P);delta=2*sum(D//P[i]for i in J)
    print('On a single set of weights: target B has',through[0],'preimage; target B+delta has',through[1],'preimages.')
    print('Three primes', [P[j]for j in J],'; targets computed by balanced exact products; SHA256 in minimal unsigned big-endian:')
    for key,value in [('D',D),('B',B),('delta',delta),('B+delta',B+delta)]:
        print(key,'bit length',value.bit_length(),'sha256',digest(value))
    assert all(delta%P[j]!=0 for j in J)
    print('PASS. The integer target statement uses the proven residue argument, not enumeration of the full expanded cube.')
if __name__=='__main__':main()
