"""Arithmetic proof checks and diagnostics for the exact all-width note. Python 3.10+."""
from array import array
from itertools import accumulate
from fractions import Fraction as Q
import ast
from pathlib import Path

def check(truth, *context):
    if not truth:
        raise ValueError(context)

def controls():
    tree=ast.parse(Path(__file__).read_text())
    for node in ast.walk(tree):
        if isinstance(node,ast.Constant):
            check(not isinstance(node.value,(float,complex)))
        if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Div):
            raise ValueError("ordinary division")
    try:
        check(False,"planted error")
    except ValueError:
        return
    raise ValueError("checks disabled")

def sieve(X):
    p=bytearray([1])*(X+1)
    p[:2]=bytes(2)
    for i in range(2,X+1):
        if i*i>X: break
        if p[i]:p[i*i::i]=bytes((X-i*i)//i+1)
    return [i for i,v in enumerate(p) if v],array('i',accumulate(p))

def expbounds(x):
    check(0<x<20)
    t=s=Q(1)
    for i in range(1,101):
        t=t*x*Q(1,i)
        s+=t
    return s,s+2*t*x*Q(1,101)

def constants(P):
    check(expbounds(Q(145,10))[1]<2000000)
    check(expbounds(Q(268,100))[0]>Q(145,10))
    check(expbounds(Q(694,1000))[0]>2)
    check(expbounds(Q(161,100))[0]>5)
    check(expbounds(Q(7,10))[0]>2)
    check(expbounds(Q(921,100))[1]<10000)
    check(expbounds(Q(222,100))[1]<Q(921,100))
    check(sum((Q(1,p) for p in P if p<=10000),Q(0))-Q(222,100)+Q(1,162)<Q(27,100))
    check(sum((Q(1,p*(p-1)) for p in P if p<=1000),Q(0))+Q(1,1000)<Q(777,1000))
    t=Q(29,2)
    check(Q(27,100)+Q(777,1000)+Q(1,2)*t**-2<Q(105,100))
    def rs(u):
        return 1+Q(3,2)*u**-1
    v=t-Q(161,100)
    # (12): log(N/10) = t-log 10 < v since log 10 > 1.61, so the pi(N/10) factor uses v-0.7.
    check(expbounds(Q(161,100))[1]<10)
    check(rs(v)*Q(1,4)+rs(v-Q(7,10))*Q(1,10)*v*(v-Q(7,10))**-1<Q(2,5))
    check(rs(t)<Q(111,100))
    check(rs(t-Q(7,10))*t*(t-Q(7,10))**-1*Q(1,2)<Q(59,100))
    for c,r in [(59,905),(111,610)]:
        b=1-Q(c,100)*t**-1
        check(b>Q(694,1000))
        check(t*b>Q(r,1000)*expbounds(Q(694,1000)*Q(373,100)*b**-1)[1])
    print('Analytic constants passed')

def small(P,B):
    # stored values F, G, lower, upper, with common scale
    K=1<<60
    rows=[[(0,0,0,0)]*len(P)]
    count=0
    for n in range(1,B+1):
        a,b,c,d=n*K,K,n*K,n*K
        row=[]
        for i,p in enumerate(P):
            if p>n:
                if a!=b: raise ValueError(n)
                break
            if c<a-b:raise ValueError((n,p,c,a-b))
            count+=1
            row.append((a,b,c,d))
            v=p;j=1
            while v<=n:
                A,G,L,U=rows[n//v][i]
                W=rows[(n+v-1)//v][i][3]
                if (A|G|L|W)%(1<<j): raise ValueError("scale")
                a-=A>>j
                b+=G>>j
                c-=W>>j
                d-=L>>j
                v*=p;j+=1
            c-=K>>(j-1)
        if a!=b:raise ValueError((n,a,b))
        while len(row)<len(P):
            row.append((a,b,max(c,0),d))
            c-=K
        rows.append(row)
    check(count==497055)
    print("Short interval cuts",count)

def medium(P,pi,X):
    om=bytearray(X+1)
    for p in P:
        v=p
        while v<=X:
            for m in range(v,X+1,v):om[m]+=1
            v*=p
    S=0
    for n in range(1,X+1):
        S+=om[n]
        if n<=2500:continue
        check(2*pi[n//5]>=pi[n//4]+pi[n//10],n)
        for a,b in [(3,2),(2,1)]:
            right=2*(pi[n]-pi[n//a])+(pi[n//2]-pi[n//3] if a==3 else 0)
            left=n-pi[n//b]
            mass=S-(pi[n]-pi[n//b])
            for k in range(1,7):
                if (k+2)*left-mass>=right<<k:break
            else:raise ValueError(n,a,b)
    print('Intermediate lengths',X-2500)

def vp(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e

def prod(vals):
    v=1
    for x in vals:v*=x
    return v

def crt(moduli,residues):
    k,L=0,1
    for d,r in zip(moduli,residues):
        k+=L*((r-k)*pow(L,-1,d)%d)
        L*=d
    check(all(k%d==r%d for d,r in zip(moduli,residues)))
    check(k.bit_length()>=260)
    return k

def H(ws):
    a=[0]
    for w in ws:a+=[v+w for v in a]
    return Q(2*sum(max(0,v-60) for v in a),len(a))

def mixed(ws,c,d):
    return H(ws+[c,d])-H(ws+[c])-H(ws+[d])+H(ws)


def table():
    def br(q,n):
        if q==2:return n
        # Equivalent direct interval minimum with one arbitrarily deep even hit.
        return sum((Q(1,1<<vp(i,2)) for i in range(1,n)),Q(0))
    def rr(q,n):
        if q==2:return max(n-1,0)
        return sum((Q(1,1<<vp(i,2)) for i in range(1,n+1) if i&(i-1)),Q(0))
    for h,value in enumerate((10,6,14,10,17,13,13),3):
        c=sum(Q(1,1<<i)*(br(q,(h+1)//q**i)-rr(q,h//q**i)) for q in [2,3] for i in range(1,5))
        check(c==Q(value,8),h,c)


def sampled_scaled(ws):
    # Evaluate 2 E[(S-60)+] via E[S]-E[min(S,60)].
    counts={0:1}
    for w in ws:
        new=counts.copy()
        for v,n in counts.items():
            x=min(60,v+w)
            new[x]=new.get(x,0)+n
        counts=new
    return sum(ws)-Q(2*sum(v*n for v,n in counts.items()),1<<len(ws))

def codes():
    # Check (9) with repetitions of 2,3,5 below r=7. A code is a
    # triple of last selected indices, with index 0 for empty selection.
    from itertools import product
    c,d=41,34
    weights=[7,15,19]
    prefix=[c,d]
    bounds=[4,3,2]
    coeff={}
    for masks in product(*(range(1<<b) for b in bounds)):
        code=tuple(m.bit_length() for m in masks)
        ws=[w for w,m in zip(weights,masks) for i in range(m.bit_count())]
        def hinge(u):return max(0,u-60)
        delta=0
        for u in (0,c,d,c+d):
            t=sum(ws)+u
            delta+=hinge(t+c+d)-hinge(t+c)-hinge(t+d)+hinge(t)
        coeff[code]=coeff.get(code,0)+Q(delta,8<<sum(code))
    check(min(coeff.values())>=0)
    for exps in product(*(range(b+1) for b in bounds)):
        lower=[w for w,v in zip(weights,exps) for i in range(v)]
        rhs=sum(Q(v,1<<(sum(exps)-sum(code))) for code,v in coeff.items()
                if all(a<=b for a,b in zip(code,exps)))
        check(rhs==mixed(prefix+lower,c,d),exps)
    print('Largest-index divisor expansion passed')

def fixtures(P):
    M=401
    primes=[p for p in P if p<=M]
    mods=[p**(M.bit_length()+1 if p==2 else 1+vp_bound(M,p)) for p in primes]
    for case in range(8):
        rs=[-(201 if case==0 else 1+(i*i*19+case*(i+5)**3)%M) for i,p in enumerate(primes)]
        K=crt(mods,rs)
        w={p:(60 if case==0 else ((17*p+case*23+case*p*p)%61)) for p in primes}
        lhs=rhs=cost=Q(0)
        for a in range(1,M+1):
            hits=[(p,vp(a,p)) for p in primes if a%p==0]
            ws=[w[p] for p,t in hits for _ in range(t)]
            h=H(ws)
            loss=Q(0)
            if len(hits)>=2:
                c,d=w[hits[-1][0]],w[hits[-2][0]]
                rest=ws.copy()
                rest.remove(c);rest.remove(d)
                loss=mixed(rest,c,d)
            check(h-loss>=max(0,sum(ws)-120),case,a)
            lhs+=max(0,sum(ws)-120)
            cost+=h-loss
            # Independent telescoping over the prime exponents
            total=sum((H([w[p]]*e) for p,e in hits),Q(0))
            for l,(p,e) in enumerate(hits):
                for j,(r,f) in enumerate(hits[:l]):
                    lower=[w[q] for q,t in hits[:j] for _ in range(t)]
                    for u in range(e):
                        for v in range(f):
                            delta=mixed(lower+[w[p]]*u+[w[r]]*v,w[p],w[r])
                            check(delta>=0)
                            total+=delta
            check(total==h)
            b=K+a
            bw=[w[p] for p in primes if b%p==0 for _ in range(vp(b,p))]
            sample=sampled_scaled(bw)
            gap=max(0,sum(bw)-60)-sample
            check(2*gap>=min(60,max(0,sum(bw)-60)))
            rhs+=sample
        check(lhs<=cost<=rhs,case)
        for r in [2,3,5,7,13,31,71,181,401]:
            low=[p for p in primes if p<r]
            for n in [1,4,13,42,103,211,401]:
                ref=target=Q(0)
                for m in range(1,n+1):
                    t=m
                    for p in low:
                        while t%p==0:t//=p
                    if t>1:ref+=Q(1,1<<sum(vp(m,p) for p in low))
                    target+=Q(1,1<<sum(vp(K+m,p) for p in low))
                check(target>=ref,case,r,n)
        print('CRT',case,'bits',K.bit_length(),'source, certificate, sampled target (scale 60)',lhs,cost,rhs)
    # An unsifted exact comparison would already fail in length one.
    check(Q(1,2**vp(8,2))<1)
    # The recurrence with no infinite tail would overstate the lower bound.
    check(Q(1,2**vp(2,2))<1)
    # Omitting two pair terms is invalid for a triple of full prices.
    check(H([60]*3)-2*mixed([60],60,60)<60)
    # Reserving a square first in the two-unit model loses a site.
    check(63*84%(3*7*21)==0 and any(x%9==0 for x in range(50,92)))
    check(all(x%49 for x in range(50,92)))
    check([x for x in range(2422,2441) if any(x%p==0 for p in (11,13,17))]==[2431])
    check(2431==11*13*17)
    print('Negative controls passed')

def vp_bound(n,p):
    k=0
    while n>=p:n//=p;k+=1
    return k



def LP(C,r):
    # Maximize omissions y on the sites outside the reservations.
    # Constraints C y <= C 1 - r and y <= 1. Dictionary tableau, Bland's rule.
    n=len(C[0])
    h=len(r)
    b=[sum(row)-rhs for row,rhs in zip(C,r)]+[1]*n
    check(min(b)>=0)
    A=[{j:Q(v) for j,v in enumerate(row) if v} for row in C]+[{i:Q(1)} for i in range(n)]
    b=list(map(Q,b))
    basis=[n+i for i in range(n+h)]
    cost={j:Q(1) for j in range(n)}
    def subtract(row,f,vec):
        for j,v in vec.items():
            w=row.get(j,0)-f*v
            if w:row[j]=w
            else:row.pop(j,None)
    for iteration in range(10000):
        e=min((j for j,v in cost.items() if v>0),default=None)
        if e is None:break
        i=min((i for i,row in enumerate(A) if row.get(e,0)>0),
              key=lambda i:(b[i]*A[i][e]**-1,basis[i]))
        a=A[i].pop(e)
        A[i][basis[i]]=Q(1)
        basis[i]=e
        b[i]*=a**-1
        A[i]={j:v*a**-1 for j,v in A[i].items()}
        for k,row in enumerate(A):
            if k!=i and e in row:
                f=row.pop(e)
                b[k]-=f*b[i]
                subtract(row,f,A[i])
        subtract(cost,cost.pop(e),A[i])
    else:raise ValueError('iteration limit')
    xt=[Q(1)]*n
    for j,v in zip(basis,b):
        if j<n:xt[j]-=v
    z=[min(Q(1),-cost.get(n+i,Q(0))) for i in range(h)]
    return xt,z

def plus(x):
    return max(0,x)

def full_H(V,z):
    # Direct complementary sampling by distribution convolution.
    mass={Q(0):1}
    for k,w in zip(V,z):
        if not w:continue
        for _ in range(k):
            m=mass.copy()
            for s,num in mass.items():m[s+w]=m.get(s+w,0)+num
            mass=m
    return 2*sum(plus(s-1)*Q(num,sum(mass.values())) for s,num in mass.items())

def exact_case(P,M,K,A,descending=False):
    check(A and min(A)>0 and max(A)<=M and len(set(A))==len(A))
    fac={a:[p for p in P if p<=a and a%p==0] for a in A}
    pairs={}
    for a in A:
        options=set(fac[a])-set(pairs)
        if options:pairs[(max if descending else min)(options)]=a
    Qs=sorted(pairs)
    check(all(a in pairs.values() or set(fac[a])<=set(Qs) for a in A))
    I=list(range(K+1,K+M+1))
    U=set()
    W=set()
    E={}
    for i,q in enumerate(Qs):
        m=pairs[q]//q
        sites=[b for b in I if b%m==0 and b not in W]
        want=1 if i==0 else 2
        check(len(sites)>=want)
        U.add(sites[0])
        E[q]=sites[:want]
        W.update(E[q])
    check(len(U)==len(Qs) and len(W)==max(0,2*len(U)-1))
    if not Qs:
        check(prod(A)==1)
        return (0,0,0,0)
    unused=[b for b in I if b not in U and any(b%p==0 for p in Qs)]
    # Columns omitted here have zero coefficient in every remaining row.
    C=[[vp(b,p) for b in unused] for p in Qs]
    r=[sum(vp(a,p) for a in A)-sum(vp(b,p) for b in U) for p in Qs]
    outside={p for a in A for p in fac[a]}-set(Qs)
    check(all(sum(vp(b,p) for b in U)>=sum(vp(a,p) for a in A) for p in outside))
    x,z=LP(C,r)
    def vv(b):return [vp(b,p) for p in Qs]
    def L(b):return sum(w*v for w,v in zip(z,vv(b)))
    check(all(0<=u<=1 for u in x+z))
    check(all(sum(u*v for u,v in zip(x,row))>=rhs for row,rhs in zip(C,r)))
    check(sum(x)==sum(w*v for w,v in zip(z,r))-sum(plus(L(b)-1) for b in unused))
    check(all(L(b)==1 for b,v in zip(unused,x) if 0<v<1))
    B=U|{b for b,v in zip(unused,x) if v>0}
    slack=sum(1-w for w in z)
    check(len(B)<=len(U)+sum(x)+slack)
    Ht={b:full_H(vv(b),z) for b in I}
    g={b:plus(L(b)-1)-Ht[b] for b in I}
    check(min(g.values())>=0)
    check(sum(Ht.values())>=sum(plus(L(a)-2) for a in range(1,M+1)))
    rhs=sum(L(a) for a in A)-sum(plus(L(b)-1) for b in I)+sum(plus(1-L(b)) for b in U)
    check(rhs==len(U)+sum(x))
    positive=0
    for i,q in enumerate(Qs):
        a=pairs[q]
        m=a//q
        loss=1-z[i]+plus(1-L(E[q][0]))-plus(2-L(a))
        check(loss<=min(1-z[i],plus(L(m)-1)))
        check(loss<=sum(g[b] for b in E[q])+(Q(1,2) if i==0 else 0))
        positive+=int(loss>0)
    check(rhs+slack<=2*len(A)+Q(1,2))
    check(len(B)<=2*len(A) and prod(B)%prod(A)==0 and B<=set(I))
    if M==154 and not descending:
        check(E=={2:[77],7:[56,58],11:[60,62]} and r==[8,4,5])
        check(z==[0,Q(1,2),1] and rhs==Q(17,2) and g[77]==Q(1,4))
        check({b for b,u in zip(unused,x) if u==1}=={121,154,176,196})
        check({b for b,u in zip(unused,x) if u==Q(1,2)}=={98,198,209})
        check(len(B)==10 and len(B)-rhs==slack)
        print('Worked example passed')
    return len(B),sum(0<u<1 for u in x),len(outside),positive

def rounding(P):
    tests=[(154,55,[154,14,22,7,11,77,28,44,56,88]),(1,0,[1]),(2,1,[2]),(42,49,[3,7,21]),(19,2421,[11,13,17]),
           (54,406,[48,54]),(30,20,[30]),(60,53,[6,10,15,30,60]),
           (120,239,[30,60,90,120,70,105,42,66,84,110])]
    ps=[p for p in P if p<=239]
    mods=[p**(vp_bound(239,p)+1) for p in ps]
    for i in range(16):
        K=crt(mods,[-(111 if i==0 else 1+(i*p+3*p*p+i**3)%239) for p in ps])
        a=[v for v in range(2,240) if (v*71+i*13)%239<20+5*i]
        tests.append((239,K,a))
    outcomes=[]
    for M,K,A in tests:
        for order in (False,True):
            outcomes.append(exact_case([p for p in P if p<=M],M,K,A,order))
    check(outcomes[0][1] and outcomes[0][3],outcomes[:2])
    for i in (1,2,3):
        check(any(o[i] for o in outcomes),i)
    print('Exact LP cases',len(outcomes),'with fractional sites',sum(o[1]>0 for o in outcomes),
          'with unmatched primes',sum(o[2]>0 for o in outcomes),
          'with positive charges',sum(o[3]>0 for o in outcomes))
    # Two sites for every prime cannot always be allocated.
    # Matched 2->10 and 3->15 require four multiples of 5 at width 15.
    check(sum(x%5==0 for x in range(1,16))==3)
    # Price-zero matched prime, two price-one factors in m. One site leaves 1/2.
    check(1-full_H([1,1],[Q(1),Q(1)])==Q(1,2))
    # Reserving the same site twice would fail for the two unmatched 5 occurrences.
    check(vp(15,5)<vp(10,5)+vp(15,5))
    print('Matching controls passed')

if __name__=='__main__':
    controls()
    P,pi=sieve(2000000)
    constants(P)
    table()
    codes()
    rounding(P)
    fixtures(P)
    small([p for p in P if p<=2500],2500)
    medium(P,pi,2000000)
    print('PASS')
