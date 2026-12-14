"""Example extension primes. Verify by full factorization of n-1 and an order witness."""
from finite_states import FOUR
from math import lcm, prod
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def factors(n):
    # Only used on small multipliers and the smooth base modulus.
    p,fs=2,{}
    while p*p<=n:
        while n%p==0:
            fs[p]=fs.get(p,0)+1
            n//=p
        p+=1
    if n>1:
        fs[n]=1
    return fs

m=lcm(*[g[0] for g in FOUR])
primes=[]
for i in range(2):
    for k in range(1,10000):
        n=k*m*prod(primes)+1
        if pow(2,n-1,n)!=1:
            continue
        fs=factors(k*m)
        for p in primes:
            fs[p]=fs.get(p,0)+1
        assert prod(p**e for p,e in fs.items())==n-1
        g=next((g for g in range(2,500) if pow(g,n-1,n)==1 and
                all(pow(g,(n-1)//p,n)!=1 for p in fs)),None)
        if g is None:
            continue
        # g now has order n-1 in the unit group. This forces n prime.
        assert n%m==1 and all(n%p==1 for p in primes)
        print('index',i+1,'multiplier',k,'witness',g,'prime',n,'factorization of n-1',fs)
        primes.append(n)
        break
    else:
        raise RuntimeError('No order certificate found')
