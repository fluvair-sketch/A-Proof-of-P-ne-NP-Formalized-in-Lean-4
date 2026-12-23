"""The actual attempt is executed and frozen before certificates are built.
Every score below is on the same 68169-row expansion. A successful
return must give no positive gap, despite a difference from many records.
"""
from pathlib import Path
import sys,json
from collections import Counter
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from solver_first import trials,incidence,check
if not __debug__:raise RuntimeError('Enable assertions')

def main():
    # Only this public packet, without the audit data, is read before the calls.
    data=json.loads((ROOT/'question.json').read_bytes());A=tuple(data['weights']);b=data['target'];n=len(A)
    frozen=trials(data)
    for name,x,v,g,h in frozen:
        print('COMMITTED',name,''.join(map(str,x)),'score',v,'gap',g,'accepted',int(h))
    # Postprocessing starts here. Decode directly from the packet, without
    # opening a record, and build one template shared by the two runs.
    from switchboard import circuit,packet_from_template,contract,parse,evaluate,execute,primes,balanced,INNER
    from fieldops import enc
    E=incidence(A,b);C=[]
    for row in E:
        i,j,k=[v+1 for v in row];C.extend([(i,j,k),(-i,-j),(-i,-k),(-j,-k)])
    M=circuit(C,n);rows,orig,blocks=packet_from_template(M);spec=parse(contract([sorted(r) for r in rows]));N=len(rows)
    J=list(range(3*len(M)-3,3*len(M)));P=primes(N);D,B=balanced(P);delta=2*sum(D//P[j] for j in J)
    assert N==68169 and J==[2196,2197,2198] and 0<delta<B
    def expand(x):
        y,z=evaluate(spec,x);v=[y[i]for i in orig]
        for i,j,k in blocks:
            assert v[i]==v[j]==v[k];v.extend(INNER[v[i]])
        er=[sum(v[j]for j in r)-1 for r in rows]
        assert all(e==2*int(i in J)*z for i,e in enumerate(er))
        score=B+sum(e*(D//P[j])for j,e in enumerate(er)if e)
        return score, sum(v)
    # This excludes arbitrary Boolean words, not just the consistent lifts.
    impossible=[((B-delta)*pow(D//P[i],-1,P[i]))%P[i] for i in J]
    assert impossible==[P[i]-1 for i in J] and min(impossible)>3
    print('B-Delta would require counts',impossible,'modulo',[P[i]for i in J],'; each row has only 3 positions.')
    outcomes=[]
    for name,x,v,g,h in frozen:
        rho,wt=expand(x);assert rho==B+delta*(not h)
        bits=[int(sum(x[j]for j in e)!=1) for e in E]
        packs=[enc(sum(f<<j for j,f in enumerate(bits[k:k+8]))) for k in range(0,15,8)]
        print(name,'original failed rows',[i for i,f in enumerate(bits) if f],'packets',*[f'{a:03X}' for a in packs])
        print(name,'actual lift weight',wt,'score',('B'if h else 'B+Delta'),'test target',('B-Delta'if h else 'B'))
        outcomes.append(rho)
    # The score on an arbitrary assignment is evaluated by the proven
    # local template. Additionally verify all gates for every 15-bit word.
    hist=[Counter()for _ in frozen];wins=[[]for _ in frozen];live=[]
    for u in range(1<<n):
        w=tuple(map(int,f'{u:0{n}b}'));ok=check(A,b,w)
        y,z=evaluate(spec,w);assert execute(M,y)==([len(M)-1] if z else []) and z==int(not ok)
        if ok:
            live.append(w);assert expand(w)==(B,N//3)
        for k,(_,x,_,_,h)in enumerate(frozen):
            diff=outcomes[k]-(B+delta*z);assert not diff%delta
            signed=diff//delta;hist[k][signed]+=1
            assert (signed==1)==(ok and not h) and (signed==-1)==(h and not ok)
            if signed==1:wins[k].append(w)
    assert len(live)==1 and wins==[live,[]]
    for k,(name,x,_,_,_)in enumerate(frozen):
        print(name,'signed gap histogram (-1,0,+1)',[hist[k][j]for j in (-1,0,1)],'positive witnesses',[''.join(map(str,w))for w in wins[k]])
    x=frozen[0][1];w=live[0];first=next(j+1 for j,(s,t) in enumerate(zip(w,x)) if s!=t)
    assert first==2
    print('First dead bit of actual greedy return: depth',first,'surviving 10 vs actual 11.')
    print('Control: repair has 32767 nonzero differences, none a counterexample.')
    print('PASS. A fixed-input check of two programs only. No existential supply inferred from construction.')
if __name__=='__main__':main()
