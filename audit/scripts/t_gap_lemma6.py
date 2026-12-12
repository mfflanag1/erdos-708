# Independent checks: (2) pointwise gap; (6) as a true infimum over all shifts.
from fractions import Fraction as Fr
from itertools import product
import random, sys
random.seed(1)

def Hlist(ws):
    dist={Fr(0):1}
    for w in ws:
        nd=dict(dist)
        for s,c in dist.items(): nd[s+w]=nd.get(s+w,0)+c
        dist=nd
    tot=sum(dist.values())
    return 2*sum(max(Fr(0),s-1)*c for s,c in dist.items())/tot

# (2): 2g >= min(1,(t-1)_+) on random rational lists in [0,1]
worst=None
for trial in range(20000):
    k=random.randint(1,9)
    ws=[Fr(random.randint(0,12),12) for _ in range(k)]
    t=sum(ws); g=max(Fr(0),t-1)-Hlist(ws)
    m=2*g-min(Fr(1),max(Fr(0),t-1))
    assert m>=0,(ws,m)
    if worst is None or m<worst[0]: worst=(m,ws)
print('(2) ok on 20000 lists; min slack',worst[0])

def primes(n): return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
def vp(x,p):
    e=0
    while x%p==0: x//=p; e+=1
    return e

def R(r,N):
    tot=Fr(0)
    for m in range(1,N+1):
        t=m; s=0
        for q in primes(r-1):
            while t%q==0: t//=q; s+=1
        if t>1: tot+=Fr(1,2**s)
    return tot

def inf_shift(r,N):
    # infimum over all shifts K>=0 of sum_{m=1..N} 2^{-Omega_{<r}(K+m)}.
    # Per prime q<r: residue c mod q^E (E=floor(log_q N)) fixes v_q up to E;
    # among positions divisible by q^E (if any) one may have arbitrarily large v_q -> factor 0.
    qs=primes(r-1)
    opts=[]
    for q in qs:
        E=0
        while q**(E+1)<=N: E+=1
        mod=q**E
        cfgs=set()
        for c in range(mod):
            vals=[]
            for m in range(1,N+1):
                x=c+m; v=0
                while v<E and x%q==0: x//=q; v+=1
                vals.append(v)
            deep=[i for i,v in enumerate(vals) if v==E and E>0] if E>0 else list(range(N))
            # E=0 cannot happen (q<r<=N)
            base=tuple(Fr(1,2**v) for v in vals)
            cfgs.add(base)
            for i in deep:
                b=list(base); b[i]=Fr(0); cfgs.add(tuple(b))
        opts.append(sorted(cfgs))
    best=None
    def rec(k,cur):
        nonlocal best
        if k==len(opts):
            s=sum(cur)
            if best is None or s<best: best=s
            return
        for cfg in opts[k]:
            rec(k+1,[a*b for a,b in zip(cur,cfg)])
    rec(0,[Fr(1)]*N)
    return best

Nmax=int(sys.argv[1]) if len(sys.argv)>1 else 16
cnt=0; tight=[]
for N in range(1,Nmax+1):
    for r in primes(N):
        inf=inf_shift(r,N); ref=R(r,N); cnt+=1
        assert inf>=ref,(r,N,inf,ref)
        tight.append((inf-ref,r,N))
tight.sort()
print('(6) true infimum >= R_r(N) for all',cnt,'(r,N), N<=',Nmax,'; tightest',tight[:5])
# negative control: the unsifted comparison (sum over [1,N] incl. smooth part) must fail somewhere
bad=[(r,N) for N in range(1,Nmax+1) for r in primes(N) if inf_shift(r,N)<R(r,N)+sum(Fr(1,2**sum(vp(m,q) for q in primes(r-1))) for m in range(1,N+1) if all(q<r for q in primes(m) if m%q==0))]
print('negative control (unsifted F_r(N)) fails at',len(bad),'cases, e.g.',bad[:3])
