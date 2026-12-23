"""One canonical K15 question throughout. No answer or preferred record in K15.json."""
from pathlib import Path
import json,itertools,sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from fieldops import K,total,packword,unword,enc,unpack
if not __debug__:raise RuntimeError('Enable assertions')
board=json.loads((base/'K15.json').read_bytes());n=board['vertices'];edges=board['triples']
assert n==15 and board['control']=='6EB' and board['index_base']==0
assert all(sum(i in e for e in edges)==3 for i in range(n))
assert all(len(e)==len(set(e))==3 for e in edges)
assert max(len(set(a)&set(b))for a,b in itertools.combinations(edges,2))==1
H=tuple(total(K[v^j]for j in (1,2,4))for v in range(8))
assert H[0]==0x6eb and H[0]^K[7]==0x466
read=lambda v,c=0x13b:(H[v]&c).bit_count()%2
assert [v for v in range(8)if read(v)]==[1,2,4]
assert [v for v in range(8)if read(v,0x1b4)]==[1,2,4,7]

def patterns(w):return [4*int(w[i])+2*int(w[j])+int(w[k])for i,j,k in edges]
def errors(w):return [i for i,v in enumerate(patterns(w)) if not read(v)]
def verify(w):return len(w)==n and set(w)<=set('01') and not errors(w)
def invalid_words(w):return packword(''.join(str(int(not read(v)))for v in patterns(w)))

def parity_pool():
    # Only the odd setting, not the one-in-three answer. Binary elimination.
    rows=[sum(1<<j for j in e)|(1<<n)for e in edges];piv=[]
    for j in range(n):
        k=next((i for i in range(len(piv),len(rows)) if rows[i]>>j&1),None)
        if k is None:continue
        pos=len(piv);rows[pos],rows[k]=rows[k],rows[pos];piv.append(j)
        for i in range(len(rows)):
            if i!=pos and rows[i]>>j&1:rows[i]^=rows[pos]
    assert not any(rows[len(piv):]);free=[i for i in range(n) if i not in piv];assert len(free)==3
    pool=[]
    for r in range(8):
        v=1<<n|sum(((r>>j)&1)<<b for j,b in enumerate(free))
        for j,row in zip(piv,rows):v|=((row&v).bit_count()%2)<<j
        pool.append(format(v&((1<<n)-1),'015b')[::-1])
    return sorted(pool)

def main():
    print('K15: H_f(v) in increasing integer-name order:',*[f'{a:03X}'for a in H])
    pool=parity_pool();print('Using only the parity relaxation:')
    for w in pool:
        assert all(read(v,0x1b4)for v in patterns(w))
        print(w,'bad rows',errors(w),'external packed residuals',*[f'{x:03X}'for x in invalid_words(w)])
    sol=[w for w in pool if verify(w)];assert len(sol)==1
    w,=sol;bad=w[0]+str(1-int(w[1]))+w[2:];assert errors(bad)==[0,3,4]
    print('Original:',w,'slot patterns',patterns(w),'two message words',*[f'{x:03X}'for x in packword(w)])
    print('Defect:',bad,'bad rows',errors(bad),'packed residuals',*[f'{x:03X}'for x in invalid_words(bad)])
    print('PASS')
if __name__=='__main__':main()
