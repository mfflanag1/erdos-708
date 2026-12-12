# End-to-end: my own implementation of the Section 1 construction (random maximal matching,
# greedy E_i, HiGHS dual-simplex vertex, round up). Claim: |B| <= 2n always.
import random, math, numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
rng=random.Random(11)
def primes(n): 
    s=bytearray([1])*(n+1); s[:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytes(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR=primes(200000)
def fac(x):
    f={}
    for p in PR:
        if p*p>x: break
        while x%p==0: f[p]=f.get(p,0)+1; x//=p
    if x>1: f[x]=f.get(x,0)+1
    return f
def vp(x,p):
    e=0
    while x%p==0: x//=p; e+=1
    return e
def run(A,M,K):
    n=len(A); I=range(K+1,K+M+1)
    fa={a:fac(a) for a in A}
    # random maximal matching
    edges=[(a,p) for a in A for p in fa[a]]; rng.shuffle(edges)
    ua=set(); up=set(); match=[]
    for a,p in edges:
        if a not in ua and p not in up: ua.add(a); up.add(p); match.append((p,a))
    match.sort()
    used=set(); U=[]
    for i,(p,a) in enumerate(match):
        m=a//p
        sites=[b for b in I if b%m==0 and b not in used]
        rng.shuffle(sites)
        need=1 if i==0 else 2
        assert len(sites)>=need
        E=sites[:need]; used.update(E); U.append(E[0])
    P=[p for p,a in match]
    if not P: return 0,n
    D={p:sum(fa[a].get(p,0) for a in A) for p in P}
    r={p:D[p]-sum(vp(b,p) for b in U) for p in P}
    # unmatched primes covered by U?
    for a in A:
        for q,e in fa[a].items():
            if q not in P:
                assert sum(vp(b,q) for b in U)>=sum(fa[x].get(q,0) for x in A)
    J=[b for b in I if b not in set(U) and any(b%p==0 for p in P)]
    rows=[p for p in P if r[p]>0]
    if rows:
        Aub=-np.array([[vp(b,p) for b in J] for p in rows],float)
        res=linprog(np.ones(len(J)),A_ub=Aub,b_ub=-np.array([r[p] for p in rows],float),bounds=(0,1),method='highs-ds')
        assert res.status==0
        chosen=[b for b,x in zip(J,res.x) if x>1e-9]
    else: chosen=[]
    B=set(U)|set(chosen)
    assert len(B)==len(U)+len(chosen)
    # exact cover check
    for p in set(q for a in A for q in fa[a]):
        assert sum(vp(b,p) for b in B)>=sum(fa[a].get(p,0) for a in A),(A,M,K,p)
    return len(B),n
worst=(0,None); cnt=0
def test(A,M,K,tag):
    global worst,cnt
    A=sorted(set(a for a in A if 1<=a<=M))
    if not A: return
    nb,n=run(A,M,K); cnt+=1
    assert nb<=2*n,('FAIL',tag,A,M,K,nb,n)
    if nb/(2*n)>worst[0]: worst=(nb/(2*n),(tag,M,n,nb))
for it in range(400):
    M=rng.randint(2,400)
    for K in (0,M,rng.randint(0,10**9),rng.randint(0,10**15)):
        k=rng.randint(1,min(M,40))
        test(rng.sample(range(1,M+1),k),M,K,'random')
        test([a for a in range(1,M+1) if a%rng.choice([2,3,6,4,12])==0][-rng.randint(1,30):],M,K,'multiples')
        test([a for a in range(M//2,M+1) if sum(fac(a).values())>=3],M,K,'top-composite')
# K_k pair families: products of consecutive primes > R, all > M/2
for R0,k in [(11,5),(29,7),(50,9),(100,12),(200,15),(400,20)]:
    ps=[p for p in PR if p>R0][:k]
    A=[ps[i]*ps[j] for i in range(k) for j in range(i,k)]
    M=max(A)
    A=[a for a in A if a>M//2]
    for K in (0,M,rng.randint(0,10**12)):
        for rep in range(3): test(A,M,K,'Kk')
print('cases',cnt,'all |B|<=2n; worst |B|/2n',worst)
