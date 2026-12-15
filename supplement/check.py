"""Contour identities in the residue supplement at a finite height.
This checks exact identities at a convenient small rectangle, not asymptotic bounds.
Python 3 and mpmath. No sampling series or Riemann--Siegel approximation is used.
"""
import mpmath as mp
if not __debug__: raise RuntimeError("Enable assertions")
mp.mp.dps=28
pi=mp.pi
t=mp.mpf(1000)
def V(z):
    return ((mp.loggamma(mp.mpf('.25')+z*0.5j)-mp.loggamma(mp.mpf('.25')-z*0.5j))/(2j)
            -z*mp.log(pi)/2)
theta=pi/10-mp.siegeltheta(t)
def node(j):
    return mp.findroot(lambda x:mp.siegeltheta(t+x)+theta-j*pi,j)
left,right=node(-.5),node(.5)
u=node(0)
assert left<u<0<right and right-left<2
a=mp.exp(-1j*theta)*mp.zeta(mp.mpc(.5,t+u))
assert abs(a.imag)<mp.mpf('1e-22')
def F(x):
    v=V(t+x)
    return mp.exp(1j*v)*mp.zeta(mp.mpc(.5,t)+1j*x)/mp.sin(v+theta)
def W(x):
    return mp.exp(2*(1-mp.cosh(pi*x))-x*x)*mp.sinc(x)**2
def terms(x):
    y=W(x)*F(x)
    return [y,y*mp.sin(x-mp.mpf('.08')),y/x]
# Integrate the four sides separately, without using reflection for the top.
corners=[left-.5j,right-.5j,right+.5j,left+.5j]
res=W(u)*a/mp.siegeltheta(t+u,derivative=1)
exact=[res,res*mp.sin(u-mp.mpf('.08')),res/u+F(0)]
points,weights=mp.gauss_quadrature(72,'legendre')
vals=[mp.mpc(0)]*3
for b,c in zip(corners,corners[1:]+corners[:1]):
    for x,w in zip(points,weights):
        coeff=(c-b)*w/(4j*pi)
        vals=[z+coeff*v for z,v in zip(vals,terms((b+c+(c-b)*x)/2))]
err=max(abs(v-e) for v,e in zip(vals,exact))
control=abs(vals[2]-res/u)
print('Three independent contour integrals with one exact Gram node')
print('Largest absolute discrepancy',mp.nstr(err,6))
print('Omitting the central residue gives discrepancy',mp.nstr(control,6))
assert err<mp.mpf('1e-10') and control>mp.mpf('.01')
