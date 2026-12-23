"""Actual fixed-width Q translation of the Chapter 7 formula, not a surrogate.
The public prefix uses a unary length field and padded data, both tiled.
All clauses are ordinary signed DIMACS triples. Formula variables are 1-based.
"""
from itertools import product
from pathlib import Path
from hashlib import sha256
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_path import F,enc,signature


def pair(s,p):
    # Same doubled-bit encoding, without allocating millions of little strings.
    return s.replace('0','00').replace('1','11')+'01'+p
from check_qbase import errors,residual


def code(p,m):
    u=('1'*len(p)).ljust(m,'0')+p.ljust(m,'0')
    return ''.join('0100' if b=='1' else '0010' for b in u)


class Board:
    def __init__(self,m):
        self.m=m
        self.cl=[];self.ops=[]
        self.z=[8*m+i+1 for i in range(m)]
        self.w=[9*m+i+1 for i in range(4)]
        self.n=9*m+4
        raw=[]
        for j in range(2*m):
            a,b,c,d=range(4*j+1,4*j+5)
            self.add(-a);self.add(-d);self.add(b,c);self.add(-b,-c)
            raw.append(b)
        length=raw[:m];data=raw[m:]
        ok=self.AND(-self.z[1],-self.z[2]);ok=self.AND(ok,self.z[3])
        for i,(h,d,z) in enumerate(zip(length,data,self.z,strict=True)):
            if i:self.add(-h,length[i-1])
            self.add(h,-d)
            mis=self.AND(h,self.XOR(d,z))
            ok=self.AND(ok,-mis)
        self.a=ok
        x,y,z,t=self.w
        B=[self.AND(l,r) for l,r in [(-x,-y),(-z,-t),(x,z),(x,t),(y,z),(y,t)]]
        self.B=B
        self.add(-ok,B[0]);self.add(ok,-B[0])
        for u in B[1:]:self.add(-u)
        self.padding=0
        base=2*len(self.encode())+4+8*m
        while base%1024:
            self.add(1,-1,1);self.padding+=1
            assert self.padding<=255
            base+=28
        self.f=self.encode()
        assert base==2*len(self.f)+4+8*m
        assert max(abs(v) for row in self.cl for v in row)==self.n
    def add(self,*row):self.cl.append(row+(row[-1],)*(3-len(row)))
    def AND(self,x,y):
        self.n+=1;z=self.n;self.ops.append((z,x,y,False))
        self.add(-x,-y,z);self.add(-z,x);self.add(-z,y);return z
    def XOR(self,x,y):
        self.n+=1;z=self.n;self.ops.append((z,x,y,True))
        self.add(x,y,-z);self.add(x,-y,z);self.add(-x,y,z);self.add(-x,-y,-z);return z
    def encode(self):return enc([tuple((int(x>0),abs(x)-1)for x in row)for row in self.cl])
    def fill(self,prefix,z,w):
        vals=[0]+list(map(int,code(prefix,self.m)+z+w))
        def t(i):return vals[abs(i)]^int(i<0)
        for i,l,r,op in self.ops:
            assert i==len(vals)
            vals.append(t(l)^t(r) if op else t(l)&t(r))
        assert len(vals)==1+self.n
        verified=all(any(t(i) for i in row)for row in self.cl)
        return vals[self.a],tuple(vals[i]for i in self.B),verified


def main():
    m=len(enc(F));assert m==78
    J=Board(m);M=m*8
    print('Compiled variables',J.n,'clauses',len(J.cl),'tautologies',J.padding,'prefix',M)
    print('Common formula bits',len(J.f),'SHA256',sha256(J.f.encode()).hexdigest())
    cnt=0
    for pos,neg in [('0001','0000'),('00','01'),('00','11')]:
        sig=[]
        for r in (pos,neg):
            q=pair(J.f,code(r,m));sig.append(signature(q));assert (len(q)+2)%1024==0
            hits=0
            for zz in product('01',repeat=4):
                z=''.join(zz)+'0'*(m-4)
                # At depth <= 4 all later assignment bits are irrelevant.
                good=int(z.startswith(r) and z[1:4]=='001')
                for w in product('01',repeat=4):
                    w=''.join(w);a,B,accepts=J.fill(r,z,w)
                    R=residual(w,str(a)+'00000')
                    assert a==good and B==residual(w,'000000') and accepts==(not any(R))
                    if r==neg:assert any(errors('100110','011101',R))
                    hits+=int(accepts);cnt+=1
            assert bool(hits)==(r==pos)
        assert sig[0]==sig[1] and len(sig[0])==1026
        print('Recompiled',pos,neg,'truths 1/0, same',len(q),'bits and 1026 identical level-2 entries.')
    print('Witness, residual and clause checks:',cnt)
    print('PASS: actual Case-IV endpoints, one fixed formula. No all-level extrapolation.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    main()
