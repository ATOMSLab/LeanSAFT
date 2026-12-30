"""Independent high-precision checks for the two selected isotherms.
Differentiate the scalar Helmholtz function directly, including contact.
"""
import mpmath as mp
from bifurcation import EOS, E, F, MASK, PARAM, table

M = mp.mpf
mp.mp.dps = 86


def prepare(name, T, diameter=None, *, printed_a10=False):
    m,s,e,r = map(lambda x: M(str(x)), PARAM[name][:4])
    u,C = e/T,r/(r-6)*(r/6)**(6/(r-6))
    alpha = C*(M(1)/3-1/(r-3))
    def polynomial(p,t):
        return mp.polyval(list(reversed(p)),t)
    def constants(seq):
        return [M(str(v)) for v in seq]
    def fit(row):
        return polynomial(row[:4],alpha)/polynomial([1]+row[4:],alpha)
    f1,f2,f3,f4,f5,f6 = [fit(constants(row)) for row in F]
    d = diameter if diameter is not None else s*mp.quad(lambda y: 1-mp.exp(-C*u*(y**(-r)-y**(-6))),[0,M(".8"),M(".95"),1])
    scale = mp.pi*m*d**3*M("6.02214076e-7")/6
    x = s/d
    def radial(l):
        I = mp.quad(lambda t:t**(2-l),[1,x])
        J = mp.quad(lambda t:t**(2-l)*(t-1),[1,x])
        b = [polynomial(constants(row),1/l) for row in E]
        # Return the two unweighted terms for the printed A.10 control.
        def separate(z):
            y = z*polynomial(b,z)
            return (-(1-y/2)/(l-3)/(1-y)**3,
                    ((1-z/2)*I-M("4.5")*z*(z+1)*J)/(1-z)**3)
        def comp(z):
            S,B = separate(z)
            return x**l*(S+B)
        return comp, separate
    (A,sa),(Q,sr),(AA,_),(AQ,_),(QQ,_) = map(radial,[M(6),r,M(12),6+r,2*r])
    B1 = lambda z: A(z)-Q(z)
    B2 = lambda z: AA(z)-2*AQ(z)+QQ(z)
    K = lambda z: (1-z)**4/(1+4*z+4*z*z-4*z**3+z**4)

    def energy(z,b):
        w = z*x**3
        if printed_a10:
            # Alsaifi et al., Appendix A.10. Only change additive a1.
            S_a,B_a = sa(z)
            S_r,B_r = sr(z)
            d1 = 12*z*C*u*(x**6*S_a + B_a - x**r*S_r + B_r)
        else:
            d1 = 12*z*C*u*B1(z)
        d2 = 6*z*C**2*u**2*K(z)*B2(z)*(1+f1*w+f2*w**5+f3*w**8)
        d3 = -w*f4*mp.exp(w*(w*f6+f5))*u**3
        ar = m*((4*z-3*z*z)/(1-z)**2+b[1]*d1+b[2]*d2+b[3]*d3)
        if m==1 or not b[0]:
            return ar
        assert z<1
        gamma = 10*(1-mp.tanh(10*(M(".57")-alpha)))*w*mp.expm1(u)*mp.exp(-M("6.7")*w-8*w*w)
        g1 = C*(3*mp.diff(lambda t:t*B1(t),z)-6*A(z)+r*Q(z))
        g2 = C*C*(M("1.5")*mp.diff(lambda t:t*K(t)*B2(t),z)
                  -K(z)*(r*QQ(z)-(r+6)*AQ(z)+6*AA(z)))
        h = 1-z
        L = (-mp.log(h)+(42*z-39*z*z+9*z**3-2*z**4)/(6*h**3)
             +x*(z**4+6*z*z-12*z)/(2*h**3)-3*x*x*z*z/(8*h*h)
             +x**3*(-z**4+3*z*z+3*z)/(6*h**3))
        return ar+(1-m)*(L+(u*g1+u*u*g2*(1+gamma))*mp.exp(-L))

    def residual(z,mode):
        return z/scale*M("8.31446261815324")*T*(1+z*mp.diff(lambda y: energy(y,MASK[mode]),z))-101325
    return d,residual


def main():
    rows = []
    for name,T in [("methane",120),("n-octane",100),("methane",20)]:
        d,pressure = prepare(name,T)
        a = EOS(name,T)
        assert abs(d-a.d)<M("1e-13")
        for mode,v,sign,_ in a.scan(n=4800):
            if name=="n-octane" and v>=1:
                continue
            if T==20 and v>.3:
                continue
            z = M(str(v))
            width = M("1e-9")
            p,q = pressure(z-width,mode),pressure(z+width,mode)
            assert p*sign<0<q*sign, (name,T,mode,v,p,q)
            rows.append([name,T,mode,mp.nstr(d,18),mp.nstr(z-width,17),mp.nstr(z+width,17),
                         mp.nstr(p,10),mp.nstr(q,10)])
    table("pressure_signs.csv","fluid T_K mask BH_A eta_lo eta_hi residual_lo_Pa residual_hi_Pa",rows)


if __name__=="__main__":
    main()
