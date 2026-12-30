#!/usr/bin/env python3
"""Finite checks for Sharp Furstenberg bounds for affine flats in all dimensions.

Standard library only. No files, network, external imports or subprocesses.
These are regression tests, not a decision procedure for the analytic theorem.
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, prod
from random import Random

if not __debug__:
    sys.exit("Run without -O. The checks require assertions.")

checks = Counter()
rng = Random(28122026)


def tally(key, n=1):
    checks[key] += n


def projection(t, d, l, scale):
    # Exponents except d,l are integers in units of 1/scale.
    j, v = divmod(t, d * scale)
    return l * scale * j + min(v, l * scale)


def twice_gain(k, m, s, t, scale):
    # Twice the gain in units of 1/scale.
    h0, frac0 = divmod(s - 1, scale)
    sig = frac0 + 1
    residual = max(0, t - (k - h0 - 1) * m * scale)
    j, v = divmod(residual, (h0 + 2) * scale)
    return 2 * j * scale + min(2 * v, sig + v, 2 * scale)


def index_checks():
    e = 8
    # Compare recursive expressions to an inverse cost calculation.
    for m in range(1, 8):
        for k in range(1, 8):
            for s in range(1, k * e + 1):
                h = (s + e - 1) // e
                sig = s - (h - 1) * e
                old = 0
                for t in range((k + 1) * m * e + 1):
                    gain = twice_gain(k, m, s, t, e)
                    assert old <= gain <= old + 2
                    assert 0 <= gain <= 2 * min(t, m * e)
                    previous = (twice_gain(k,m,s-1,t,e) if s>1
                                else 2*max(t-k*m*e,0))
                    assert previous<=gain
                    tally("profile monotonicity")
                    old = gain
                    if s <= (k - 1) * e:
                        smaller = twice_gain(k - 1, m, s, max(0, t - m*e), e)
                        assert gain == smaller
                        tally("column removal")
                    else:
                        pairs = projection(t, k + 1, 2, e)
                        assert gain == twice_gain(1, m, sig, pairs, e)
                        tally("line slice")
                    # Direct branch using positive remainders at multiples.
                    r = t - (k - h) * m * e
                    if r <= 0:
                        assert gain == 0
                    else:
                        j = (r - 1) // ((h + 1) * e)
                        v = r - (h + 1) * e * j
                        ans = 2 * (s + j * e) + min(2*v, sig+v, 2*e)
                        assert 2*s + gain == ans
                        assert 0 <= j < m and 0 < v <= (h+1)*e
                        assert (k-h)*m*e + j*(h+1)*e + v == t
                    tally("index and upper allocation")
                assert old == 2*m*e
    for d in range(2, 16):
        for m in range(1, 13):
            for t in range(m*d*e + 1):
                a = projection(t, d, 1, e)
                assert 0 <= t - a <= m*(d-1)*e
                for l in range(2, d+1):
                    assert a + projection(t-a, d-1, l-1, e) == projection(t, d, l, e)
                    tally("multiple column recurrence")
                j = min(t // (d * e), m-1)
                r = d - 1
                n = r + m
                L = r+j+1
                t0 = min(t, (d*j + 1)*e)
                assert 2 <= L <= n and a == t0 - r*j*e
                assert n*(L-1) - (n-1)*L == -(m-j-1)
                assert (m*e-a) >= (m-j-1)*e
                assert a < d*(L-1)*e
                assert -r*j*e-m*e+t0+m*e-a == 0
                tally("direct graph exponents (earlier proof)")
                ar = projection(t,d,r,e)
                tcap = min(t,(d*j+r)*e)
                assert tcap-ar==j*e and ar<=r*(j+1)*e
                assert r*(j+2)<=r*(m+1)
                for ell in range(1,r+1):
                    al = projection(t,d,ell,e)
                    assert al==projection(ar,r,ell,e)
                    assert r*al>=ell*ar
                    tally("flag moments and narrow cancellation")
                if a:
                    # Compare integral powers in (8a), in units of 1/e.
                    for Q in (0,e,2*e,4*e):
                        first,second=(t-a)*Q,t*Q-e*e
                        assert (first>=second)==(a*Q<=e*e)
                        if a*Q>=e*e:
                            assert a*second==(t-a)*e*e+t*(a*Q-e*e)
                        tally("overlap powers")
    for m in range(3, 30):
        for t in range(1, 2*m*e+1):
            if t <= 2*e:
                assert projection(t, m, 2, e) == t
            elif t >= (m+1)*e:
                assert projection(t, m, 1, e) == 2*e
            else:
                assert projection(t, m, 2, e) >= 2*e
                assert projection(t, m, m-2, e) >= t-2*e
                for i,j in product(range(7), repeat=2):
                    exponent = t*min(i,j) + max(i-j,0)*2*e + max(j-i,0)*(t-2*e)
                    assert exponent == 2*e*i + (t-2*e)*j
                    tally("rectangular change of basis")
            if t > 2*e:
                for s in range(1, e+1):
                    assert twice_gain(1,m,s,t,e) == 2*e + twice_gain(1,m-1,s,t-2*e,e)
            tally("row induction ranges")
    # Table in the theorem, including both sides of integer s.
    assert [2*s + twice_gain(2,2,s,28,8) for s in [4,12]] == [24,48]


def discrete_geometry():
    # Discrete Loomis--Whitney with extra common indices. Choose weights
    # as (L-1)-st powers so the root and the entire comparison are exact.
    for n in range(2, 8):
        for L in range(2, n+1):
            for size in (2,3):
                keys = list(product(range(size), repeat=n-1))
                for trial in range(8):
                    rows = [{x: (int(sum(x)==0) if trial==0 else rng.randrange(8))
                             for x in keys} for _ in range(L)]
                    lhs = sum(prod(rows[i][x[:i]+x[i+1:]] for i in range(L))
                              for x in product(range(size), repeat=n))
                    rhs = prod(sum(v**(L-1) for v in row.values()) for row in rows)
                    assert lhs**(L-1) <= rhs
                    if trial == 0:
                        assert lhs**(L-1) == rhs
                    tally("Loomis Whitney comparisons")
    # Enumerate tangent graphs contained in a tilted (r+j)-space.
    # Horizontal basis has vertical part S0, vertical kernel is spanned
    # by the columns of an integer shear of the first j coordinates.
    for r,m,j in [(1,3,0),(2,3,1),(3,3,1),(2,4,2),(2,3,3)]:
        for K in (2,3,4):
            slopes=set()
            for free in product(range(K),repeat=r*j):
                S=[]
                for a in range(r):
                    w=list(free[j*a:j*(a+1)])+[0]*(m-j)
                    u=[w[i]+(w[i-1] if i else 0) for i in range(m)]
                    col=tuple(x+2*a-i for i,x in enumerate(u))
                    S.append(col)
                    out=[]
                    for i,value in enumerate(col):
                        out.append(value-2*a+i-(out[-1] if i else 0))
                    assert out[j:]==[0]*(m-j)
                # Unique b at a specified point on each graph.
                b=tuple(7-sum((a+1)*S[a][i] for a in range(r)) for i in range(m))
                slopes.add((b,tuple(S)))
            assert len(slopes) == K**(r*j)
            tally("tilted narrow graphs",len(slopes))
    # Exact homogeneous chart for line restriction (§7).
    for k in range(2,8):
        for _ in range(250):
            z=[rng.randint(-5,5) for _ in range(k-1)]
            a=[rng.randint(-3,3) for _ in range(k-1)]
            R=[rng.randint(-4,4) for _ in range(k+1)]
            b=R[0]+sum(x*y for x,y in zip(z,R[2:]))
            v=R[1]+sum(x*y for x,y in zip(a,R[2:]))
            x=F(rng.randint(-32,32),32)
            assert b+v*x == R[0]+R[1]*x+sum(w*(u+q*x) for w,u,q in zip(R[2:],z,a))
            C=((5,1),(-1,4))
            out=[]
            for i in range(2):
                vec=[C[0][i],C[1][i]]+[u*C[0][i]+q*C[1][i] for u,q in zip(z,a)]
                out.append(sum(w*c for w,c in zip(R,vec)))
            assert (4*out[0]+out[1],-out[0]+5*out[1])==(21*b,21*v)
            tally("homogeneous chart and right inverse")


def prefix(v,n,q):
    return tuple(x >> (n-q) for x in v)


def density_peel(atoms,n,m,t,uprime):
    # atoms carry arbitrary integral weights. The exponent uprime is
    # integral here. Ties are resolved in favor of the coarser cell.
    assert t > m + uprime and uprime > 0
    mass=sum(atoms.values())
    initial=defaultdict(int)
    for M,w in atoms.items():
        for q in range(n+1):
            initial[q,prefix(M,n,q)]+=w
    constant=max(w*(1 << (t*q)) for (q,_),w in initial.items())
    table=defaultdict(int)
    for M,w in atoms.items():
        for q in range(n+1):
            table[q,prefix(M,n,q),M[-m:]]+=w
    active=atoms.copy()
    active_mass=mass
    labels=defaultdict(int)
    while active_mass*n>=mass:
        winner=max(table,key=lambda key:(table[key] << (key[0]*uprime),-key[0]))
        q,Q,v=winner
        w=table[winner]
        score=w << (q*uprime)
        assert score * (1 << (n*m)) >= active_mass
        assert score * (1 << ((t-uprime)*q)) <= constant
        assert mass*(1 << ((t-uprime)*q)) <= n * constant*(1 << (n*m))
        piece={M:z for M,z in active.items() if M[-m:]==v and prefix(M,n,q)==Q}
        assert sum(piece.values()) == w
        for i in range(q,n+1):
            observed=Counter()
            for M,z in piece.items():
                observed[prefix(M[:-m],n,i)]+=z
            for cell,x in observed.items():
                assert x << ((i-q)*uprime) <= w
                # The fixed column completes this descendant uniquely.
                assert table[i,cell+prefix(v,n,i),v] == x
                tally("selected descendants")
        labels[q]+=w
        for M,z in piece.items():
            for i in range(n+1):
                key=(i,prefix(M,n,i),v)
                table[key]-=z
                if not table[key]:
                    del table[key]
            active.pop(M)
        active_mass-=w
        tally("maximizing pieces")
    assert sum(labels.values())+active_mass==mass
    return labels,constant


def low_step():
    # Each column encodes a coarse prefix. A fixed column by itself
    # can leave a conditional distribution in a single coarse cell.
    n=6
    atoms={}
    for a,b in product(range(4),repeat=2):
        for j in range(128):
            M=(16*a+(j&15),16*b+(j>>4),4*a+b)
            atoms[M]=1
    cells=Counter(M[-1] for M in atoms)
    assert all(len({prefix(M[:-1],n,2) for M in atoms if M[-1]==c})==1 for c in cells)
    assert all(w==128 for w in cells.values())
    labels,_=density_peel(atoms,n,1,3,1)
    assert set(labels)=={2} and labels[2]==14*128  # the final two columns lie below the stop threshold
    # Exact uniform 3-dimensional grid of coefficients at depth 3,
    # mixed nonuniform inputs, and two-dimensional columns.
    for n in (3,4,5,6):
        atoms=Counter((i,j,k) for i,j,k in product(range(1<<min(n,3)),repeat=3))
        density_peel(atoms,n,1,3,1)
    for m,t,up in [(1,3,1),(2,4,1),(2,5,2)]:
        for _ in range(5):
            n=5
            atoms=Counter()
            for i in range(600):
                A=tuple(rng.randrange(32) for _ in range(3*m))
                if i%3:
                    A=A[:-m]+tuple((A[j]//8)*4+A[j+m]//8 for j in range(m))
                atoms[A]+=rng.randrange(1,8)
            density_peel(atoms,n,m,t,up)
    # Subtraction in a pin fiber. All values, bin floors and losses exact.
    for n in range(2,10):
        D=1<<n
        for q in range(n+1):
            for _ in range(100):
                b,a,c,x,y=[F(rng.randrange(4*D),4*D) for i in range(5)]
                B,A=[F(v*(1<<q)//1,1<<q) for v in (b,a)]
                true=(1<<q)*((b-B)+(a-A)*x)
                approx=(1<<q)*(F((b+a*x+c*y)*D//1,D)-B
                               -A*F(x*D//1,D)-F(c*D//1,D)*F(y*D//1,D))
                assert abs(true-approx) <= F(4,1<<(n-q))
                tally("column subtraction and rounding")



def mixed_depth():
    # Scaled integer arithmetic for (14)--(18), including t>2 at two rows.
    den=8
    for c in range(1,4*den+1):
        alpha=max(0,min(den,c-den))
        beta=c-alpha
        for s in range(1,den+1):
            A=twice_gain(1,2,s,c,den)
            assert 2*beta >= A
            for n in range(1,16):
                for ell in range(n+1):
                    for p in range(ell+1):
                        if c<=2*den:
                            assert (den-alpha)*ell+(den-beta)*p <= (2*den-c)*n
                        else:
                            for i in range(n+1):
                                assert den*max(ell,i)+beta*max(p,i) >= den*(ell+p)+(c-2*den)*i
                        # Work in twice-scaled bits. Use a negative deficit.
                        A1=A-3
                        b=den+1 if c==2*den else 0
                        B=twice_gain(1,2,s,b,den)-3
                        h=n+2 if b else 0
                        j=min(h,p+1)
                        neg_log_b=2*(alpha*ell+beta*p+b*j)-1
                        fine=A1*(n-ell)+B*(h-j)+2*(c*ell+b*j)-neg_log_b
                        coarse=A1*p+B*j
                        assert fine+coarse-(A1*n+B*h)==1+(2*beta-A1)*(ell-p)
                        tally("box caps and entropy cancellation")
    # Direct product-cell check for unequal clocks. Matrix rows are integral
    # grid coordinates. Cells may have very different masses.
    for n,h in [(3,5),(5,2),(4,4),(2,0)]:
        rows=Counter()
        for _ in range(150):
            U=tuple(rng.randrange(2**n) for a in range(4))
            B=(U[0]%(2**h),rng.randrange(2**h))
            rows[U,B]+=rng.randrange(1,7)
        masses=Counter()
        for (U,B),w in rows.items():
            for i,j in product(range(n+1),range(h+1)):
                masses[i,j,prefix(U,n,i),prefix(B,h,j)]+=w
        total=sum(rows.values())
        # integer exponents c=2,b=1
        C=max(w << (2*i+j) for (i,j,u,v),w in masses.items())
        for i,j in product(range(n+1),range(h+1)):
            for (U,B),weight in list(rows.items())[::11]:
                parent=masses[i,j,prefix(U,n,i),prefix(B,h,j)]
                localC=F(C,parent << (2*i+j))
                assert localC>=1
                for di,dj in product(range(n-i+1),range(h-j+1)):
                    small=masses[i+di,j+dj,prefix(U,n,i+di),prefix(B,h,j+dj)]
                    assert F(small << (2*di+dj),parent)<=localC
                    tally("nested unequal-depth masses")
                # Ratios whose binary logs give the cancellation in §5.2.
                assert F(total,parent)/localC == F(total << (2*i+j),C)
    # Common orthonormal frames, tilted narrow components and finite
    # transfer from two observation rows to a scalar row.
    for cs,sn,z in [(1,0,1),(3,4,5),(5,-12,13),(20,21,29),(0,1,1)]:
        assert cs*cs+sn*sn == z*z
        for n in range(3,10):
            D=1<<n
            for _ in range(120):
                X=F(rng.randrange(4*D),4*D)
                p=rng.randint(0,n)
                ell=rng.randint(p,n)
                width=F(1,1<<ell)
                thin=F(rng.randint(-8,8),8)*width
                wide=F(rng.randint(-8,8),8<<p)
                a=(cs*thin-sn*wide)/z
                b=(sn*thin+cs*wide)/z
                f=(-sn+cs*X)/z
                assert a+b*X==thin*(cs+sn*X)/z+wide*f
                assert abs(f*wide)<=abs(a+b*X)+2*width
                Y=F((a+b*X)*D//1,D)
                v=F(rng.randint(0,16),64)
                a1,b1=F(1,5),F(3,7)
                Y1=F((a1+b1*X)*D//1,D)
                ua=F((a+v*a1)*D//1,D)
                ub=F((b+v*b1)*D//1,D)
                x0=F(X*D//1,D)
                assert abs(Y+v*Y1-ua-ub*x0) <= F(7,D)
                tally("tilted recovery and scalar observation")


def fiber_tests():
    # Check the actual bookkeeping of a first-column split used in Lemma 2.
    # The fixed first test column and its left inverse are coordinate vectors.
    # An independent lookup computes all original cell masses and the
    # marginal in the chosen column. No projection theorem is assumed.
    for n in [3,4,5]:
        for t,a in [(2,1),(3,1),(4,2),(5,2)]:
            atoms=Counter()
            for _ in range(360):
                m=tuple(rng.randrange(2**n) for j in range(6))
                atoms[m]+=rng.randint(1,9)
            total=sum(atoms.values())
            mu=Counter()
            table=Counter()
            for M,w in atoms.items():
                for i in range(n+1):
                    mu[i,prefix(M,n,i)] += w
                    table[i,prefix(M,n,i),M[:2]] += w
            C=max(weight << (i*t) for (i,Q),weight in mu.items())
            # Keep the exact smallest local overload factor in these tests.
            scale=max(weight << (a*n+(t-a)*i) for (i,Q,V),weight in table.items())
            ratio=max(F(1),F(scale,C))
            fibers=Counter()
            for M,w in atoms.items():
                for i in range(n+1):
                    fibers[M[:2],i,prefix(M[2:],n,i)] += w
            for (V,i,B),w in fibers.items():
                assert w == table[i,prefix(V,n,i)+B,V]
                assert w << (a*n+(t-a)*i) <= ratio*C
                assert F(w << ((t-a)*i),table[0,(0,)*6,V]) <= ratio*F(C,table[0,(0,)*6,V] << (a*n))
                tally("original and conditional projection weights")
            assert sum(w for (V,i,B),w in fibers.items() if i==0)==total
    # Charging heavy neighborhoods after deleting atoms (Lemma 2).
    for B in (1,2,3):
        for masses in product(range(4),repeat=6):
            keep=[min(B,x) for x in masses]
            drop=[x-y for x,y in zip(masses,keep)]
            charged=sum(keep[i] for i in range(6) if sum(drop[max(i-1,0):i+2])>B)
            assert charged <= 3*sum(drop)
            tally("neighborhood charges")


def slicing():
    # In integer coordinates x,y the mark grid is 1/D. With a uniform
    # scalar slope in [0,1], exactly integrate equality of floor labels.
    for D in [4,8]:
        pts=list(product(range(D),repeat=2))
        cuts=sorted({F(k,j) for j in range(1,D+1) for k in range(j+1)})
        hit=defaultdict(F)
        for l,r in zip(cuts,cuts[1:]):
            a=(l+r)/2
            by_label=defaultdict(list)
            for x,y in pts:
                by_label[(y-a*x)//1].append((x,y))
            for group in by_label.values():
                for u,v in product(group,repeat=2):
                    hit[u,v]+=r-l
        for u,v in product(pts,repeat=2):
            x,y=u
            xx,yy=v
            dx=abs(x-xx)
            dy=abs(y-yy)
            assert not hit[u,v] or dy<=dx+1
            assert hit[u,v]<=min(F(1),F(2,max(dx,1)))
            tally("integrated slice pairs")
        for R in [1,2,4,8]:
            if R>D:
                continue
            for u in pts:
                num=sum(hit[u,v] for v in pts if abs(u[0]-v[0])<=R)
                # s=2, k=2, hence sigma=1. A bounded number of
                # vertical grid points per horizontal position.
                assert num<=2*R+1
                tally("conditional slice collisions")
    # Exact check of the bounded ambiguity of Z_a given rounded X,
    # including signed slopes, and of reading the slice observation.
    for D in (4,8,16):
        for _ in range(400):
            a=F(rng.randrange(-32,33),32)
            x,y=(F(rng.randint(-10*D,10*D),10*D) for i in range(2))
            b,c,d=(F(rng.randint(-8,8),8) for i in range(3))
            z=F((y-a*x)*D//1,D)
            x0=F(x*D//1,D)
            y0=F(y*D//1,D)
            out=F((b+c*x+d*y)*D//1,D)
            assert abs(z-y0+a*x0)<=F(3,D)
            assert abs(out-(b+d*z)-(c+d*a)*x)<=F(2,D)
            tally("signed slice recovery")


def functional_information():
    # Compare chain-rule steps without logs. For an empirical law of
    # total weight T, entropy corresponds to 2**(T*H), a rational.
    for seed in range(40):
        data=[]
        for i in range(55):
            m=rng.randrange(7)
            x=(m+rng.randrange(5))%6
            y=(x,(m*x+seed)%4)
            label=(m//2)
            cls=label%2
            data.append((m,y,label,cls,x))
        def entropy(*cols):
            bins=Counter(tuple(z[j] for j in cols) for z in data)
            return F(len(data)**len(data),prod(w**w for w in bins.values()))
        def info(i,j,*given):
            return entropy(i,*given)*entropy(j,*given)/(entropy(*given)*entropy(i,j,*given))
        assert info(0,1)==info(3,1)*info(2,1,3)*info(0,1,2)
        assert info(0,1)>=info(2,1,3)*info(0,1,2)
        assert info(0,1)==info(0,4)*info(0,1,4)
        assert entropy(1)>=info(0,1)*entropy(0,4)/entropy(0)
        tally("exact information chains")


def cover_and_examples():
    # Compare a capacitated tree with all antichain covers at depth 3.
    # Internal costs are integers 3^(n-i)*2^i, i.e. a common multiple
    # of the costs with 2^{-v}=2/3.
    def choices(i,q,n):
        start=q << (n-i)
        width=1 << (n-i)
        mask=((1<<width)-1)<<start
        ans=[(mask,3**(n-i)*2**i)]
        if i==n:
            return ans+[(0,0)]
        return ans+[(a|b,x+y) for a,x in choices(i+1,q*2,n)
                    for b,y in choices(i+1,q*2+1,n)]
    covers=choices(0,0,3)
    for subset in range(1,256):
        cost=[8*int(bool(subset&(1<<i))) for i in range(8)]
        for i in [2,1,0]:
            cost=[min(3**(3-i)*2**i,a+b) for a,b in zip(cost[::2],cost[1::2])]
        assert cost[0]==min(x for mask,x in covers if mask&subset==subset)
        tally("finite cover minima")
    for Q in (3,5,9,15,26):
        times=sorted({F(p,q) for q in range(1,Q+1) for p in range(q+1)})
        assert all(y-x>=F(1,Q*Q) for x,y in zip(times,times[1:]))
        for time in times:
            p,q=time.numerator,time.denominator
            assert gcd(p,q)==1
            for M in (2,3,7,11,24):
                nums={(q-p)*i+p*j for i,j in product(range(M+1),repeat=2)}
                assert len(nums)<=min((M+1)**2,q*M+1)
                for N in (8,64,1024):
                    out={z*N//(q*M) for z in nums}
                    assert len(out)<=min((M+1)**2,q*M+1,N+1)
                    tally("Farey trace bounds")


def slice_selection():
    # Section 7 at s=2 and t=2. Compare the full conditional masses
    # with the bounds obtained from original, unnormalized numerators.
    n=3
    D=1<<n
    loss=4
    param_loss=4
    totals=Counter()
    for slope in (F(-4,5), F(-1,3), F(0), F(1,4), F(1), F(7,6)):
        # One-dimensional output suffices for the change-of-law test.
        params=[(b,c,(b+2*c)%D) for b,c in product(range(D),repeat=2)]
        marks=list(product(range(D),repeat=2))
        def label(x,y):
            return (y-slope*x)//1
        def image(M,z,i):
            b,c,d=M
            unit=1<<(n-i)
            return ((b+F(d*z,D))//unit,(c+d*slope)//unit)
        orig=Counter()
        event=Counter()
        for M in params:
            for x,y in marks:
                # Nonuniform probabilities depend on both the mark and
                # the plane. Labels at the edge have very small mass.
                w=1+int((x+y+M[0])%3==0)
                if M[0]==0 and y==x:
                    w+=32
                event[M,label(x,y),x]+=w
                orig[M]+=w
        total=sum(orig.values())
        def ip(x,i):
            return x>>(n-i)
        Z={z for M,z,x in event}
        original_image=Counter()
        x_cell=Counter()
        mass=Counter()
        for M in params:
            for z in Z:
                for i in range(n+1):
                    original_image[z,i,image(M,z,i)]+=orig[M]
        for (M,z,x),w in event.items():
            mass[M,z]+=w
            for i in range(n+1):
                x_cell[M,z,i,ip(x,i)]+=w
        kept=Counter()
        pairs=Counter()
        for (M,z,x),w in event.items():
            if mass[M,z]*D>loss*orig[M]:
                totals['heavy']+=w
                continue
            if any(original_image[z,i,image(M,z,i)]*(1<<(2*i))>param_loss*total
                   for i in range(n+1)):
                totals['bad_projection']+=w
                continue
            if any(x_cell[M,z,i,ip(x,i)]*D*(1<<i)>loss*orig[M] for i in range(n+1)):
                totals['localized']+=w
                continue
            kept[M,z,x]=w
            pairs[M,z]+=w
        z_weight=Counter()
        for (M,z),w in list(pairs.items()):
            if w*loss*D<orig[M]:
                totals['light_pair']+=w
                pairs[M,z]=0
            else:
                z_weight[z]+=w
        for z,w in list(z_weight.items()):
            if w*loss*D<total:
                totals['light_label']+=w
                z_weight[z]=0
        cond_m=Counter()
        cond_x=Counter()
        for (M,z,x),w in kept.items():
            if not pairs[M,z] or not z_weight[z]:
                continue
            totals['kept']+=w
            for i in range(n+1):
                cond_m[z,i,image(M,z,i)]+=w
                cond_x[M,z,i,ip(x,i)]+=w
        for (z,i,cell),w in cond_m.items():
            assert w*D<=loss*original_image[z,i,cell]
            assert w*(1<<(2*i))<=loss**2*param_loss*z_weight[z]
            tally("slice parameter numerators")
        for (M,z,i,cell),w in cond_x.items():
            assert w*(1<<i)<=loss**2*pairs[M,z]
            tally("conditional mark numerators")
        totals['original']+=total
    assert sum(totals.values())==2*totals['original']
    assert all(totals[key]>0 for key in ['kept','heavy','bad_projection','localized','light_pair','light_label'])


def pivot_checks():
    for m in range(1,7):
        for k in range(1,7):
            for h in range(1,k+1):
                for tau in (F(1,5), F(1,2), F(1), F(3,2), F(m), F(m+1)):
                    t=(h-1)*m+tau
                    if t>(k+1)*m:
                        continue
                    alpha=min(F(1),tau)
                    critical=h-1+1/alpha
                    assert critical>=h and tau*(critical-h+1)>=1
                    assert all(t-i*m-1>0 for i in range(h-1))
                    for q in (0, h-1, critical, critical+1, F(h-1+critical,2)):
                        gain=min(q, h-1+alpha*(q-h+1), h)
                        assert 0<=gain<=q
                        if q>=critical:
                            assert t*q-gain==t*q-h
                        if tau>=1 and t<=min(h*m,k+1):
                            assert t*q-gain==max((t-1)*q,t*q-h)
                        tally("pivot exponents")
    # Fixed graph in the k=m=2 chart. Direct enumeration of the
    # median choices includes all ties and repeated selections.
    mats=[((a,b,c),(a-c,b+c,a+b)) for a,b,c in product(range(-2,3),repeat=3)]
    for x,y in product(range(-2,3),repeat=2):
        active=[M for M in mats if all(abs(2*a+b*x+c*y)<=2 for a,b,c in M)]
        def score(M):
            return max(b*b+c*c for a,b,c in M)
        med=sorted(map(score,active))[len(active)//2]
        count=0
        for U in active:
            if score(U)<med:
                continue
            _,v,w=max(U,key=lambda row:row[1]**2+row[2]**2)
            if v==w==0:
                v=1
            def cross(M):
                return max(abs(v*c-w*b) for _,b,c in M)
            rest=[M for M in active if score(M)<=med]
            next_med=sorted(map(cross,rest))[len(rest)//2]
            for V in rest:
                if cross(V)<next_med:
                    continue
                left=[M for M in rest if cross(M)<=next_med]
                assert 4*len(left)>=len(active)
                assert all(cross(M)<=cross(V) for M in left)
                count+=1
        assert 8*count>=len(active)**2
        tally("median pivot tuples", count)


def strip_checks():
    for m in range(2,8):
        for i in range(8*m+1):
            t=m+F(i,8)
            theta=min(t-m,F(1,2))
            b=m+theta
            assert b>4*theta and 2*b<=2*m+1
            for k in range(2,2*m+1):
                assert 2*b-k>=2*theta
                for q in (F(2),F(7,3),F(3),F(13,4),F(8),F(9)):
                    a_exp=2*b-2*theta-1+m*(q-2)
                    w_exp=2*theta-1+theta*(q-2)
                    assert a_exp==m*q-1 and w_exp==theta*q-1
                    assert t*q-min(2,1+q*theta)==max(m*q-1,t*q-2)
                    if t>=m+F(1,2):
                        assert t*q-2>=m*q-1
                    tally("strip and moment exponents")

    # Full coefficient rows. Gram determinants compare transverse
    # lengths for each fixed first pivot without rounding.
    def norm2(r):
        return sum(x*x for x in r)

    def median(items,weights,score):
        total=sum(weights[i] for i in items)
        c=0
        for i in sorted(items,key=score):
            c+=weights[i]
            if 2*c>=total:
                return score(i)
        raise AssertionError

    enlarged=0
    for _ in range(50):
        pts=[((0,0,0),(0,0,0))]
        for _ in range(9):
            pts.append(tuple(tuple(rng.randrange(-2,3) for i in range(3))
                             for j in range(2)))
        weights=[rng.randrange(1,7) for pt in pts]
        for u in ((1,0,0),(1,1,1),(2,1,-1)):
            def dot(r,v):
                return sum(x*y for x,y in zip(r,v))
            active=[i for i,P in enumerate(pts) if max(abs(dot(r,u)) for r in P)<=2]
            size=sum(weights[i] for i in active)
            def first(i):
                return max(map(norm2,pts[i]))
            mid=median(active,weights,first)
            lower=[i for i in active if first(i)<=mid]
            total=0
            for i in active:
                if first(i)<mid:
                    continue
                v=max(pts[i],key=norm2) if first(i) else (1,0,0)
                def perp(j):
                    return max(norm2(v)*norm2(r)-dot(v,r)**2 for r in pts[j])
                mid2=median(lower,weights,perp)
                for j in lower:
                    if perp(j)<mid2:
                        continue
                    total+=weights[i]*weights[j]
                    w=max(perp(i),perp(j))
                    enlarged+=int(w>perp(j))
                    assert w<=norm2(v)*first(i)
                    assert 4*sum(weights[a] for a in active
                                 if first(a)<=first(i) and perp(a)<=w)>=size
                    tally("weighted two-pivot selections")
            assert 8*total>=size**2
    assert enlarged>0


def simultaneous_examples():
    # Test the nested schedules in (23), including every intermediate depth.
    for m,k in ((1,1),(2,2),(2,3),(3,2)):
        dim=m*(k+1)
        for P,N in ((0,3),(1,4),(3,6),(2,10)):
            L=N-P
            for h in range(k+1):
                slots=list(product(range(m),range(h+1,k+1),range(L)))
                for row in range(m):
                    cols=(0,h) if h else (0,)
                    slots.extend((row,c,i) for i in range(L) for c in cols)
                    slots.extend((row,c,i) for c in range(1,h) for i in range(L))
                assert len(set(slots))==len(slots)==dim*L
                prev=set()
                for a in range(12*dim+1):
                    t=F(a,12)
                    budget=int(t*N)-int(t*P)
                    active=set(slots[:budget])
                    assert prev<=active
                    prev=active
                    for l in range(L+1):
                        n=int(t*P)+sum(i<l for _,_,i in active)
                        assert n>t*(P+l)-1
                        tally("nested prefixes")
                    if h==0:
                        assert sum(c==0 for _,c,_ in active)==max(0,budget-k*m*L)
                        continue
                    rem=max(F(0),t-(k-h)*m)
                    j,u=divmod(rem,h+1)
                    if j==m:
                        j,u=m-1,F(h+1)
                    visible={(r,c,i) for r,c,i in active if c<=h}
                    assert all(r<=j for r,_,_ in visible)
                    assert sum(r<j for r,_,_ in visible)==j*(h+1)*L
                    count=int(u*N)-int(u*P)
                    assert sum(r==j for r,_,_ in visible)==count
                    if u<=2:
                        assert sum(r==j and c==0 for r,c,_ in visible)==(count+1)//2
                        assert sum(r==j and c==h for r,c,_ in visible)==count//2
                    tally("visible rows")
    # The intercept and slope have different grid sizes for odd b.
    for b in range(13):
        M=1<<((b+1)//2)
        for q in range(1,13):
            for p in range(q+1):
                if gcd(p,q)!=1:
                    continue
                nums={q*x+p*y*(M//(1<<(b//2)))
                      for x,y in product(range(M),range(1<<(b//2)))}
                assert len(nums)<=min(1<<b,2*q*M)
                tally("interlaced numerator bounds")
    for d in range(1,24):
        for s in range(1,13):
            assert d+min(s,d,24-d)==min(2*d,s+d,24)
            tally("two-ends exponent")
    assert all(twice_gain(2,2,s,24,12)==(0 if s<=12 else 24)
               for s in range(1,25))
    tally("evaluation jump")


def main():
    index_checks()
    discrete_geometry()
    low_step()
    mixed_depth()
    fiber_tests()
    slicing()
    slice_selection()
    functional_information()
    cover_and_examples()
    simultaneous_examples()
    pivot_checks()
    strip_checks()
    for name,value in checks.items():
        print(f"{name:<48} {value:>9,}")
    print("PASS. Finite arithmetic and model checks only.")


if __name__ == "__main__":
    main()

