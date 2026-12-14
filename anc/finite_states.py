#!/usr/bin/env python3
"""Independent finite-state proof for two detecting moduli. Standard Python >=3.9."""
from itertools import product
from math import lcm, prod, gcd
from pathlib import Path
import re
import argparse
if not __debug__:
    raise SystemExit('Assertions must be enabled.')
OUT=Path(__file__).resolve().parents[1]/'evidence'
P=(2,3,5,7,11)
FOUR=[[m] for m in (2,3,4,5,16,13,7,9,37,19,27,73,17,64,11,25,31,241,29,43,49,
    109,271,243,163,487,3889,6561,17497,101,751,3125,343,197,1373,16807,97,2048)]
FIVE=[[2],[3,4],[16,5],[13,7,9],[37,19,27],[73,32],[17,64],[11,25,31,41,61,241],
      [29,43,49,71,337],[109,81,271],[163,243,811],[487,3889,729],[97,128,673],
      [193,256,449,577],[512,641,1153],[1024,257,769],[2048,10753,17921],
      [23,67,89,121,199,331,353,397],[125,101,151,401],[343,197,491,883],
      [4096,15361,25601],[2187,1459,2917],[1331,727,1453,2179],[625,251,751],
      [2401,1373,7547],[8192,18433],[6561,17497,21871],[14641,2663,15973],
      [3125,11251,13751],[16807,14407,28813],[16384,12289,61441],[161051],
      [15625,37501],[32768,40961]]

def valuation(n,p):
    k=0
    while n%p==0:
        k+=1
        n//=p
    return k

def classify(primes,groups,check=False):
    # Keep one of each pair of role vectors interchanged by swapping the summands.
    F=[(r,tuple(int(j!=3) for j in r)) for r in product(range(4),repeat=len(primes))
          if r<=tuple(1-j if j<2 else j for j in r)]
    K,L,tests=[1]*len(primes),1,0
    M=lcm(*(m for g in groups for m in g))
    print('S',primes,'roots',len(F),'M',M)
    print('step    moduli    period    tested    surviving')
    for step,group in enumerate(groups,1):
        H,D=K.copy(),L
        for m in group:
            for i,p in enumerate(primes):
                if m%p:
                    d=next(j for j in range(1,m) if pow(p,j,m)==1)
                    D=lcm(D,d)
                else:
                    k=next(j for j in range(1,m) if p**j==m)
                    H[i]=max(H[i],k)
        m=lcm(*group)
        assert M%m==D%L==0 and all(h>=k for h,k in zip(H,K))
        assert all(pow(p,h+D,m)==pow(p,h,m) for p,h in zip(primes,H))
        G=[]
        old=tests
        for r,y in F:
            vals=[]
            for p,e,k,h in zip(primes,y,K,H):
                assert 0<=e<k+L
                # Below the old threshold the exponent is exact. Otherwise
                # these are the singletons below h, then one full period.
                lifts=(e,) if e<k else range(e,h+D,L)
                vals.append([(u,pow(p,u,m)) for u in lifts])
            for terms in product(*vals):
                tests+=1
                v=[1]*4
                for j,(_,w) in zip(r,terms):
                    v[j]*=w
                if (v[0]+v[1]-v[2])%m==0:
                    G.append((r,tuple(u for u,w in terms)))
        K,L,F=H,D,G
        print(step,group,L,tests-old,len(F))
    R=[]
    for r,y in F:
        assert all(e<k for e,k in zip(y,K))
        a,b,c=tuple(prod(p**e for p,e,j in zip(primes,y,r) if j==i) for i in range(3))
        assert a+b==c and gcd(a,b)==1
        R.append((min(a,b),max(a,b),c))
    assert len(R)==len(set(R))
    print('total refinements',tests,'thresholds',K)
    for p in primes:
        best=max(R,key=lambda t:valuation(prod(t),p))
        e=valuation(prod(best),p)
        print('prime',p,'maximum exponent',e,'witness',best,'modulus valuation',valuation(M,p))
        assert e+1==valuation(M,p)
    out=['a,b,c,radical,hit']
    for a,b,c in sorted(R,key=lambda t:(t[2],t[0])):
        rad=prod(p for p in primes if a*b*c%p==0)
        out.append(f'{a},{b},{c},{rad},{int(rad<c)}')
    target=OUT/('solutions-'+str(len(primes))+'.csv')
    data=('\n'.join(out)+'\n').encode('ascii')
    if check:
        if data!=target.read_bytes():
            raise ValueError('Regenerated list differs from '+target.name)
    else:
        target.write_bytes(data)
    for i in range(2,len(primes)+1):
        B=[(a,b,c) for a,b,c in R if all(a*b*c%p for p in primes[i:])]
        hits=sum(prod(p for p in primes if a*b*c%p==0)<c for a,b,c in B)
        print(primes[:i],len(B),sum(1+(a!=b) for a,b,c in B),max(c for a,b,c in B),hits)
        assert (len(B),hits)==[(4,1),(17,4),(63,17),(190,39)][i-2]
        if i<=4:
            src=(OUT.parent/'anc/lean/SUnitData.lean').read_text()
            line=next(x for x in src.splitlines() if x.startswith('def S'+''.join(map(str,primes[:i]))+'SolsLE '))
            assert set(B)=={tuple(map(int,m)) for m in re.findall(r'\((\d+), (\d+), (\d+)\)',line)}
    return M

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='Compare both CSVs without writing')
    opts=parser.parse_args()
    if not opts.check:
        OUT.mkdir(exist_ok=True)
    four=classify(P[:4],FOUR,opts.check)
    assert 'def modulus : ℕ := '+str(four)+'\n' in (OUT.parent/'anc/lean/Detection.lean').read_text()
    classify(P,FIVE,opts.check)
