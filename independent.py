"""Second implementation of the finite interval checks. Python 3. No imports from verify.py."""
from fractions import Fraction as F
from itertools import accumulate
from bisect import bisect_right
from array import array

def require(case,*args):
    if not case:
        raise ValueError(args)

def trialprimes(n):
    return [v for v in range(2,n+1) if all(v%q for q in range(2,v))]

def logbounds(x):
    # log(x) = k log(2) + log(u), 1 <= u < 2.
    # log(u) = 2 atanh((u-1)/(u+1)). Use a geometric tail estimate.
    x=F(x)
    require(x>=1)
    k=0
    while x>=2:
        k+=1
        x*=F(1,2)
    def enclosure(y):
        h=(y-1)*(y+1)**-1
        total=sum(2*h**(2*j+1)*F(1,2*j+1) for j in range(18))
        return total,total+2*h**37*F(1,37)*(1-h*h)**-1
    return tuple(k*a+b for a,b in zip(enclosure(F(2)),enclosure(x)))

def numerical():
    t=F(29,2)
    require(logbounds(2000000)[0]>t and logbounds(t)[1]<F(268,100))
    require(logbounds(2)[1]<F(694,1000) and logbounds(5)[1]<F(161,100))
    p=trialprimes(10000)
    y=logbounds(10000)[0]
    require(y>F(921,100) and logbounds(y)[0]>F(222,100))
    B=sum(F(1,q) for q in p)-F(222,100)+F(1,162)
    tail=sum(F(1,q*(q-1)) for q in p if q<=1000)+F(1,1000)
    require(B<F(27,100) and tail<F(777,1000))
    require(F(1047,1000)+F(1,2)*t**-2<F(105,100))
    v=t-F(161,100)
    w=t-F(7,10)
    # (12): log(N/10) < v because log 10 > 1.61; bound the pi(N/10) factor at v-0.7.
    require(logbounds(10)[0]>F(161,100))
    u=v-F(7,10)
    require((1+F(3,2)*v**-1)*F(1,4)+(1+F(3,2)*u**-1)*v*u**-1*F(1,10)<F(2,5))
    require(2*t+3<F(222,100)*t and t*(2*w+3)<F(236,100)*w*w)
    for c,d in [(F(905,1000),F(59,100)),(F(61,100),F(111,100))]:
        require(t-d>F(694,1000)*t)
        require(logbounds((t-d)*c**-1)[0]*(t-d)>F(694,1000)*F(373,100)*t)
    for h,expected in enumerate((10,6,14,10,17,13,13),3):
        v=0
        for q in (2,3):
            e=1
            while q**e<=h+1:
                m=(h+1)//q**e
                n=h//q**e
                if q==2:
                    bound=m
                    r=max(0,n-1)
                else:
                    # Direct B_3 recurrence and R_3 for n <= 3.
                    bound=m-sum(F((m+2**i-1)//2**i,2**i) for i in (1,2))-F(1,4)
                    r=int(n==3)
                v+=(bound-r)*F(1,2**e)
                e+=1
        require(8*v==expected,h,v)
    print('Logarithm enclosures and small saving table passed')

def short(n,largest):
    # Process one prime at a time for ALL lengths. Evaluate R by directly
    # updating the contribution of each integer, without using (10).
    lower=list(range(n+1))
    upper=lower.copy()
    value=[0]+[1]*n
    cases=0
    close=None
    for p in trialprimes(n):
        running=0
        for x in range(1,n+1):
            if x>=p:
                # remove terms which are smooth for the present prime
                if largest[x]>=p: running+=value[x]
                cases+=1
                margin=lower[x]-running
                require(margin>=0,p,x,margin)
                if close is None or margin<close[0]:close=(margin,p,x)
        # Step from p to the next prime by subtracting only p's term,
        # including the geometric tail in the lower bound.
        # An already clipped zero stays zero after further subtractions.
        for x in range(n,0,-1):
            power=p
            j=1
            while power<=x:
                upper[x]-=F(lower[x//power],1<<j)
                lower[x]-=F(upper[(x-1)//power+1],1<<j)
                power*=p
                j+=1
            lower[x]=max(0,lower[x]-F(1,1<<(j-1)))
            t=x
            while t%p==0:
                value[x]*=F(1,2)
                t//=p
    require(cases==497055,cases)
    print('Direct R with rational bounds:',cases,'cuts. Smallest margin and (r,N)',close)

def mid(n):
    # Linear sieve with smallest prime factor and additive recurrence.
    primes=[]
    spf=array('I',[0])*(n+1)
    mass=array('I',[0])*(n+1)
    for a in range(2,n+1):
        if spf[a]==0:
            spf[a]=a
            primes.append(a)
        mass[a]=mass[a//spf[a]]+1
        for p in primes:
            if p>spf[a] or a*p>n:break
            spf[a*p]=p
    require(len(primes)==148933)
    total=array('I',accumulate(mass))
    def pi(v):return bisect_right(primes,v)
    # Prove intervals [l,u] at once via outward bounds. Bisect until certified.
    stack=[(2501,n)]
    cnt=leaves=0
    while stack:
        l,u=stack.pop()
        good=2*pi(l//5)>=pi(u//4)+pi(u//10)
        for b in (1,2):
            D=l-pi(u//b)
            V=total[u]-pi(l)+pi(u//b)
            T=2*pi(u)-2*pi(l//(b+1))
            if b==2:T+=pi(u//2)-pi(l//3)
            good &= any((k+2)*D>=V+(1<<k)*T for k in range(1,7))
        if good:
            cnt+=u-l+1
            leaves+=1
        else:
            require(l<u,l,u)
            m=(l+u)//2
            stack.extend([(l,m),(m+1,u)])
    require(cnt==1997500)
    print('Outward block check:',cnt,'lengths in',leaves,'certified intervals')

if __name__=='__main__':
    numerical()
    largest=[1]*2501
    for i in range(2,2501):
        x=i
        q=2
        while x>1:
            if x%q==0:
                largest[i]=q
                x//=q
            else:q+=1
    short(2500,largest)
    mid(2000000)
    print('PASS')
