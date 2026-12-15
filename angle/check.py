"""Independent finite tests for weighted interpolation and generalized Gram samples.
Run with Python 3 and mpmath >=1.3, without -O. These checks do not prove asymptotics.
"""
import mpmath as mp
if not __debug__: raise RuntimeError("Enable assertions")
mp.mp.dps = 36
pi=mp.pi
def z(t):
    return mp.zeta(mp.mpc(mp.mpf(1)/2,t))
def weight(y,B,m=0):
    window = mp.sinc(B*y)**2 if m==0 else mp.sinc(B*y/2)**2*mp.sinc(B*y/(2*m))**(2*m)
    return mp.exp(B*(1-mp.cosh(pi*y))-y*y)*window
def check_grid():
    # Verify both Poisson identities by independent quadrature on the Fourier side.
    # sinc interpolation multiplies by a box on the Fourier side. Integrate the
    # product w*sinc directly, so the quadrature uses no lattice samples.
    n=0
    worst=mp.mpf(0)
    wrong_sign=mp.mpf(0)
    for L,B,m in [(mp.mpf(6),1,0),(mp.mpf(8),mp.mpf('1.5'),0),
                  (mp.mpf(8),mp.mpf('1.5'),4),(mp.mpf(8),mp.mpf('1.5'),16)]:
        h=pi/L
        for cardinal in (False,True):
            def W(x):
                return weight(x,B,m)*(mp.sinc(L*x) if cardinal else 1)
            for lam in [0,L-mp.log(2),L]:
                def transform(u):
                    return 2*mp.quad(lambda x: W(x)*mp.cos(u*x),
                        [0,mp.mpf('.25'),mp.mpf('.5'),1,mp.mpf('1.5'),2])
                vals={l:transform(2*l*L-lam) for l in range(-8,9)}
                for delta in [0,mp.mpf(1)/2,mp.mpf('-0.37')]:
                    yy=[(i+delta)*h for i in range(-15,16)]
                    left=h*mp.fsum(W(x)*mp.exp(1j*lam*x) for x in yy)
                    right=mp.fsum(mp.exp(2j*pi*l*delta)*v for l,v in vals.items())
                    worst=max(worst,abs(left-right))
                    wrong_sign=max(wrong_sign,abs(left-mp.conj(right)))
                    n+=1
    assert worst<mp.mpf('1e-14') and wrong_sign>mp.mpf('.01')
    print(n,"Poisson identities with independent quadrature and finite truncation")
    print("maximum observed absolute discrepancy",mp.nstr(worst,6))
    print("wrong phase control, largest discrepancy",mp.nstr(wrong_sign,6))
def check_gram():
    count=0; pos=0; neg=0
    imag=mp.mpf(0); peak=mp.mpf(0); err=mp.mpf(0)
    for cut in ['24.00000001','61.99999999','150.3333333333']:
        X=mp.mpf(cut); t=2*pi*X**2; L=mp.log(X); h=pi/L
        T=mp.siegeltheta(t)
        ns=range(1,int(X)+1)
        logn=[mp.log(n) for n in ns]
        coef=[mp.exp(-1j*t*l-l/2) for l in logn]
        for theta in [0,pi/2,pi,3*pi/2,-T,pi/2-T]:
            k=int(mp.nint((T+theta)/pi)); delta=k-(theta+T)/pi
            assert abs(delta)<mp.mpf('.50000001')
            for j in [-1,0,1]:
                y=h*(j+delta)
                target=(k+j)*pi-theta
                v=mp.findroot(lambda x:mp.siegeltheta(x)-target,t+y)
                val=z(v)*mp.exp(-1j*theta)
                sign=(-1)**(k+j)
                # Compare the exact rotated value with both Hardy's formula
                # and the TWO different frequency conventions in the proof.
                hardy=mp.siegelz(v)
                assert abs(sign*hardy-val)<mp.mpf('1e-24')
                model=2*mp.re(mp.exp(1j*T)*mp.fsum(
                    a*mp.exp(1j*(L-l)*y) for a,l in zip(coef,logn)))
                direct=2*mp.re(mp.exp(-1j*theta)*mp.fsum(
                    a*mp.exp(-1j*l*y) for a,l in zip(coef,logn)))
                assert abs(sign*model-direct)<mp.mpf('1e-24')
                imag=max(imag,abs(mp.im(val)))
                err=max(err,abs(val-direct)*t**mp.mpf('.25'))
                peak=max(peak,abs(v-t-y)*t*L/(1+y*y))
                count+=1
                if mp.re(val)>0:pos+=1
                if mp.re(val)<0:neg+=1
    assert pos and neg and err<10 and peak<1
    print(count,"true generalized Gram samples.",pos,"positive and",neg,"negative")
    print("largest residual imaginary part",mp.nstr(imag,5))
    print("largest model error times t^(1/4)",mp.nstr(err,6))
    print("largest normalized grid displacement",mp.nstr(peak,6))
def high_grid():
    worst=0; raw=0; tests=0
    for L in [10,17,51,120]:
        h=pi/L;t=2*pi*mp.exp(2*L)
        for B in [1,mp.log(t)/10]:
            H=mp.log(mp.log(t)/B)/pi
            for delta in [0,mp.mpf('.5'),mp.mpf('-0.132')]:
                yy=[(j+delta)*h for j in range(-2*L,2*L+1)]
                for n in [1,2,7,mp.sqrt(mp.exp(L)),mp.exp(L)]:
                    a=mp.log(n)
                    main=mp.fsum(weight(y,B)*mp.sinc(L*y)*mp.exp(1j*y*(L-a)) for y in yy)
                    dc=mp.fsum(weight(y,B)*mp.exp(-1j*a*y) for y in yy)
                    E=mp.exp(4*B-a/2)/(1+a)**2
                    worst=max(worst,abs(main-1)/E,abs(dc)/(L*E))
                    if n==1 and delta==mp.mpf('.5'):raw=max(raw,abs(main-1))
                    tests+=1
                tail=mp.fsum(weight(y,B) for y in yy if abs(y)>H-h)
                # Small-height values of h can be too coarse to use the asymptotic cutoff.
                if L>=51:assert tail*t**mp.mpf('.25')<1
    assert worst<10 and raw>mp.mpf('.99')
    print(tests,"interpolation and cancellation estimates on frequency grids")
    print("maximum normalized discrepancy",mp.nstr(worst,5))
    print("control at frequency edge and half-grid shift",mp.nstr(raw,5))
def localized():
    # Bound the inner tail by the sinc power alone, and test that the previous
    # Gaussian/cosh factor is unnecessary for this particular estimate.
    samples=0
    for logt in [120,1000,10000,1000000]:
        Omega=(logt-mp.log(2*pi))/2
        h=pi/Omega
        m=int(mp.ceil(mp.log(logt)))
        for B in [mp.mpf('1.125')*mp.log(logt),mp.sqrt(logt),logt/mp.mpf(32)]:
            edge=8*m/B
            assert edge+h<=10*m/B
            for delta in [0,mp.mpf('.5'),mp.mpf('-.316')]:
                for sign in [1,-1]:
                    j=int(mp.ceil(edge/h-sign*delta))
                    for shift in range(50):
                        y=h*(sign*(j+shift)+delta)
                        assert abs(y)>=edge*(1-mp.mpf('1e-30'))
                        u=B*y/(2*m)
                        assert abs(mp.sinc(u))**(2*m)<=mp.mpf(4)**(-2*m)
                        samples+=1
        assert Omega*mp.mpf(4)**(-2*m)<mp.mpf(1)/logt
    print(samples,"localized window tail comparisons at four log heights")
def alternating():
    # Exhaust ordered sublists by allowing 0 for an ignored node. A mark goes
    # immediately after the old sign even if several ignored nodes follow it.
    from itertools import product
    import math, cmath
    h=.091
    count=0; reject=0; worst=0.
    yy=[(i+.37)*h for i in range(-4,5)]
    for sign in product([-1,0,1],repeat=9):
        good=[j for j in range(9) if sign[j]]
        if not good: continue
        gaps=[i for i,j in zip(good,good[1:]) if sign[i]!=sign[j]]
        roots=[yy[i]+h/2 for i in gaps]
        orient=(-1)**len(roots)*sign[good[0]]
        coeff={0:complex(orient)}
        for b in roots:
            tmp={}
            for n,c in coeff.items():
                for delta in [-1,1]:
                    tmp[n+delta]=tmp.get(n+delta,0)+c*delta*cmath.exp(-1j*delta*b)/(2j)
            coeff=tmp
        assert sum(abs(c) for c in coeff.values())<=1+1e-14
        for j in good:
            value=orient*math.prod(math.sin(yy[j]-b) for b in roots)
            assert sign[j]*value>=(h/math.pi)**len(roots)
            est=sum(c*cmath.exp(1j*n*yy[j]) for n,c in coeff.items())
            worst=max(worst,abs(value-est))
        # Moving the marks to grid points destroys the strict lower bound.
        if gaps:
            assert math.prod(math.sin(yy[gaps[0]]-yy[i]) for i in gaps)==0
            reject+=1
        count+=1
    assert worst<1e-14 and count==3**9-1 and reject>0
    print(count,"signed grids, skipped nodes and sign-polynomial bounds")
    print(reject,"controls with grid-aligned roots fail strict positivity as expected")
    print("largest sine-product Fourier reconstruction error",format(worst,'.4g'))
if __name__=="__main__":
    check_grid()
    check_gram()
    high_grid()
    localized()
    alternating()
