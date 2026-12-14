"""Count the 2-power weights used in the Chebotarev argument."""
from pathlib import Path
from math import isqrt, gcd
from collections import Counter
import csv
if not __debug__:
    raise SystemExit('Run with assertions enabled.')
for j,A in [(4,11),(5,15)]:
    counts=Counter()
    with (Path(__file__).resolve().parents[1]/'evidence'/f'solutions-{j}.csv').open() as f:
        for entry in csv.DictReader(f):
            a,b,c=(int(entry[t]) for t in 'abc')
            for u,v in [(c,a),(c,b),(b,a)]:
                assert u>=v>0 and gcd(u,v)==1
                if u==v:
                    continue
                n,h=u*v,0
                while isqrt(n)**2==n:
                    n=isqrt(n)
                    h+=1
                counts[h]+=1
    W=sum(k*(2**h) for h,k in counts.items())
    assert W<2**(A-3)
    print(j,'primes. Multiplicities by h',sorted(counts.items()),'W',W,'<',2**(A-3))
