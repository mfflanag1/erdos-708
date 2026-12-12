# Direct check of (1): sum_{b in I} H(b) >= sum_{a<=M} (L(a)-2)_+, independent of Sections 2-3.
from fractions import Fraction as Fr
import random
random.seed(7)
def primes(n): return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
def vp(x,p):
    e=0
    while x%p==0: x//=p; e+=1
    return e
def Hlist(ws):
    dist={Fr(0):1}
    for w in ws:
        if not w: continue
        nd=dict(dist)
        for s,c in dist.items(): nd[s+w]=nd.get(s+w,0)+c
        dist=nd
    tot=sum(dist.values())
    return 2*sum(max(Fr(0),s-1)*c for s,c in dist.items())/tot
def crt_shift(M,ps,rng):
    # K with K+m deeply divisible by prime powers at random positions
    K,L=0,1
    for p in ps:
        e=1
        while p**e<=M: e+=1
        d=p**(e+rng.randint(0,4))
        r=(-rng.randint(1,M))%d
        K+=L*((r-K)*pow(L,-1,d)%d); L*=d
    return K
worst=None; cases=0; ctrl_fail=0
for M in list(range(1,41))+[60,90,120]:
    ps=primes(M)
    for trial in range(12 if M<=40 else 4):
        z={p:Fr(random.choice([0,0,1,1,1,random.randint(1,7)]),random.choice([1,1,2,4,8])) for p in ps}
        z={p:min(Fr(1),w) for p,w in z.items()}
        L=lambda x: sum(z[p]*vp(x,p) for p in ps)
        src=sum(max(Fr(0),L(a)-2) for a in range(1,M+1))
        for K in [random.randint(0,10**6), crt_shift(M,ps,random), crt_shift(M,ps,random)]:
            tgt=sum(Hlist([z[p] for p in ps for _ in range(vp(b,p))]) for b in range(K+1,K+M+1))
            cases+=1
            assert tgt>=src,(M,K,z)
            # negative control: naive shift-invariance of sum H fails sometimes
            srcH=sum(Hlist([z[p] for p in ps for _ in range(vp(a,p))]) for a in range(1,M+1))
            ctrl_fail+= tgt<srcH
            if src>0:
                ratio=tgt/src
                if worst is None or ratio<worst[0]: worst=(ratio,M,K.bit_length(),src,tgt)
print('(1) holds in',cases,'cases; min target/source ratio',float(worst[0]),worst[1:3])
print('control: sum_I H < sum_[1,M] H in',ctrl_fail,'cases (shows (1) is not trivial)')
