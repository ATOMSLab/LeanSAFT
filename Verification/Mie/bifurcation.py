"""Isobaric pressure roots for the parameters of Alsaifi et al. (2019), Table 1.
The numerical continuation beyond unit packing is explicitly diagnostic.
"""
import csv
import gzip
import io
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import root

HERE = Path(__file__).resolve().parent
R, NA, P = 8.31446261815324, 6.02214076e-7, 101325.
# m, sigma(A), epsilon/kB(K), r, experimental Tc(K), Vc(m3/mol)
PARAM = {"methane": (1.,3.7412,153.36,12.65,190.6,98.60e-6),
         "n-octane": (2.6253,4.4696,369.18,17.378,568.9,492e-6)}
MASK = {"full": (1,1,1,1), "no_chain": (0,1,1,1), "no_disp": (1,0,0,0),
        "no_D1": (1,0,1,1), "no_D2": (1,1,0,1), "no_D3": (1,1,1,0),
        "HS": (0,0,0,0)}
E = np.array([[.81096,1.7888,-37.578,92.284],[1.0205,-19.341,151.26,-463.50],
              [-1.9057,22.845,-228.14,973.92],[1.0885,-6.1962,106.98,-677.64]])
F = np.array([[7.5365557,-37.60463,71.745953,-46.83552,-2.467982,-.50272,8.0956883],
              [-359.44,1825.6,-3168.,1884.2,-.82376,-3.1935,3.709],
              [1550.9,-5070.1,6534.6,-3288.7,-2.7171,2.0883,0.],
              [-1.19932,9.063632,-17.9482,11.34027,20.52142,-56.6377,40.53683],
              [-1911.28,21390.175,-51320.7,37064.54,1103.742,-3264.61,2556.181],
              [9236.9,-129430.,357230.,-315530.,1390.2,-4518.2,4241.6]])

class EOS:
    def __init__(self, name, T):
        m,s,e,r,tc,vc = PARAM[name]
        a = 6.
        C = r/(r-a)*(r/a)**(a/(r-a))
        u = e/T
        self.d = s*quad(lambda y: -np.expm1(-C*u*(y**(-r)-y**(-a))),0.,1.,
                        epsabs=2e-14,epsrel=2e-14)[0]
        self.scale = np.pi/6*NA*m*self.d**3
        x = self.x = s/self.d
        self.T,self.m,self.u,self.r,self.C = T,m,u,r,C
        alpha = C*(1/3-1/(r-3))
        self.gamma = 10*np.expm1(u)*(1-np.tanh(10*(.57-alpha)))
        self.fit = (F[:,:4] @ (alpha**np.arange(4)))/(1+F[:,4:] @ (alpha**np.arange(1,4)))
        self.par = []
        self.poles = [1.]
        for l in [a,r,2*a,a+r,2*r]:
            b = E @ (l**(-np.arange(4,dtype=float)))
            for v in np.roots([*b[::-1],-1.]):
                if abs(v.imag)<1e-10 and v.real>0:
                    self.poles.append(v.real)
            I = -np.expm1((3-l)*np.log(x))/(l-3)
            J = -np.expm1((4-l)*np.log(x))/(l-4)-I
            self.par.append((l,b,I,J,x**l))
        self.poles = np.array(sorted(self.poles))

    def parts(self, eta):
        # Complex-step differentiation of each Helmholtz addend at fixed T.
        z = np.asarray(eta) + 1e-22j
        x,T,m,u,r,C = self.x,self.T,self.m,self.u,self.r,self.C
        h,w = 1-z,z*x**3
        def moment(l,b,I,J,power):
            p,q,t,v = b
            y = z*(p+z*(q+z*(t+z*v)))
            dy = p+z*(2*q+z*(3*t+z*4*v))
            S = -(1-y/2)/((l-3)*(1-y)**3)
            B = ((1-z/2)*I-4.5*z*(1+z)*J)/h**3
            dS = -(2.5-y)*dy/((l-3)*(1-y)**4)
            dB = ((2.5-z)*I-4.5*(1+4*z+z*z)*J)/h**4
            return power*(S+B), power*(dS+dB)
        (A,dA),(Q,dQ),(AA,dAA),(AQ,dAQ),(QQ,dQQ) = [moment(*v) for v in self.par]
        B1,dB1 = A-Q,dA-dQ
        B2,dB2 = AA-2*AQ+QQ,dAA-2*dAQ+dQQ
        den = 1+4*z+4*z*z-4*z**3+z**4
        k = h**4/den
        dk = -4*h**3*(2+5*z-z*z)/den**2
        hs = m*(4*z-3*z*z)/h**2
        f1,f2,f3,f4,f5,f6 = self.fit
        chi = w*f1+w**5*f2+w**8*f3
        d1 = m*12*z*C*u*B1
        d2 = m*6*z*C**2*u**2*k*B2*(1+chi)
        d3 = -m*w*f4*np.exp(w*(w*f6+f5))*u**3
        factor = np.ones_like(z.real)
        chain = z*0
        if m!=1:
            g1 = C*(3*(B1+z*dB1)-6*A+r*Q)
            g2 = C*C*(1.5*(k*B2+z*(dk*B2+k*dB2))-k*(r*QQ-(6+r)*AQ+6*AA))
            gamma = self.gamma*w*np.exp(-6.7*w-8*w*w)
            poly = (z*(42-39*z+9*z**2-2*z**3)/6+x*z*(z**3+6*z-12)/2
                    -3*x**2*z*z*h/8+x**3*z*(-z**3+3*z+3)/6)/h**3
            # For h<0 continue the pressure algebra using d log|h| and 1/g0=h exp(-poly).
            # This is outside the real log-contact domain.
            # Multiply P-Pext by a positive factor held constant during differentiation.
            # This avoids overflow in the inverse contact factor.
            offset = np.minimum(poly.real,0.)
            factor = np.exp(offset)
            chain = (1-m)*((-np.log(np.where(h.real>0,h,-h))+poly)*factor+
                           (u*g1+u**2*g2*(1+gamma))*h*np.exp(offset-poly))
        cRT = np.asarray(eta)*R*T/self.scale
        return np.array([cRT-P+cRT*eta*hs.imag/1e-22] +
                        [cRT*eta*v.imag/1e-22 for v in (chain,d1,d2,d3)]), factor

    def pressure(self,z,mask):
        v, factor = self.parts(z)
        b = np.asarray(mask).T
        return ((v[0]+np.sum(np.where(b[1:],v[2:],0.),axis=0))*np.where(b[0],factor,1.)
                + np.where(b[0],v[1],0.))

    def scan(self,n=1600,limit=6.0):
        poles = self.poles[self.poles<limit]
        edges = [1e-9,*poles,limit]
        points = [np.geomspace(1e-9,.1,240),np.linspace(.1,1.2,n),np.linspace(1.2,limit,n)]
        for v in poles:
            for sign in (-1,1):
                points.append(v+sign*np.geomspace(1e-6,.12,110))
        z = np.unique(np.concatenate(points))
        z = z[(z>=edges[0]) & (z<=limit)]
        idx = np.searchsorted(poles,z)
        with np.errstate(all="ignore"):
            values, factor = self.parts(z)
            names,ix = [],[]
            for key,mask in MASK.items():
                y = values[0]+sum(t for t,b in zip(values[2:],mask[1:]) if b)
                if mask[0]:
                    y = y*factor+values[1]
                good = (idx[:-1]==idx[1:]) & np.isfinite(y[:-1]) & np.isfinite(y[1:])
                hits = np.where(good & (np.signbit(y[:-1])!=np.signbit(y[1:])))[0]
                names.extend([key]*len(hits))
                ix.extend(hits)
            masks = np.array([MASK[t] for t in names])
            lo,hi = z[ix],z[np.array(ix)+1]
            yl,yh = self.pressure(lo,masks),self.pressure(hi,masks)
            up = yh>yl
            for _ in range(42):
                mid = (lo+hi)/2
                v = self.pressure(mid,masks)
                left = (v>0)==up
                lo,hi = np.where(left,lo,mid),np.where(left,mid,hi)
            roots = (lo+hi)/2
            res = self.pressure(roots,masks)
            delta = 1e-8*np.minimum(1.,roots)
            y0,y1 = self.pressure(roots-delta,masks), self.pressure(roots+delta,masks)
            # Conditioning diagnostic, expressed as an equivalent error in eta.
            err = np.abs(2*delta*res/(y1-y0))
            if not np.all((y0*y1<0)&(err<1e-9)):
                raise ArithmeticError((self.T,roots,err))
            return [(name,v,1 if pos else -1,b) for name,v,pos,b in zip(names,roots,up,err)]

def turns(name):
    # Starting pairs in kelvin and eta selected from the sampled plots.
    guesses = ([(27,.209),(47,.008),(177,.24),(112,1.0256),(142,1.029)] if name=="methane"
               else [(60,.523),(168,.19),(214,.017),(535,.19)])
    for T,z in guesses:
        def eq(x):
            t,y = x
            a = EOS(name,t)
            h = 1e-6*y
            v = a.pressure(np.array([y-h,y,y+h]),MASK["full"])
            return [v[1], (v[2]-v[0])*y/(2*h)]
        ans = root(eq,[T,z],tol=1e-10)
        t,y = ans.x
        a = EOS(name,t)
        assert ans.success and abs(t-T)<35 and abs(y-z)<.1, ans
        yield [name,t,t/PARAM[name][4],y,a.scale/y/PARAM[name][5]]

def table(file,header,rows):
    buf = io.StringIO(newline="")
    w = csv.writer(buf,lineterminator="\n")
    w.writerow(header.split())
    w.writerows(rows)
    data = buf.getvalue().encode("utf-8")
    (HERE/file).write_bytes(gzip.compress(data,mtime=0) if file.endswith(".gz") else data)

def sweep():
    folds = [p for name in PARAM for p in turns(name)]
    table("turns.csv","fluid T_K Tr eta Vr",folds)
    rows = []
    for name,(_,_,_,_,tc,vc) in PARAM.items():
        tt = [t for f,t,*_ in folds if f==name]
        temps = np.unique(np.r_[tc*np.linspace(.05,3,591),[100,120,150,400],([20] if name=='methane' else []),
                                [v+dt for v in tt for dt in [-.2,-.02,.02,.2]]])
        for T in temps:
            a = EOS(name,T)
            for k,v,s,err in a.scan():
                rows.append([name,k,round(T,8),round(T/tc,9),round(v,12),
                             round(a.scale/v/vc,11),round(v/a.scale,7),s,
                             "subpole" if v<1 else "extension",float("%.3g"%err)])
    table("isobars.csv.gz","fluid mask T_K Tr eta Vr mol_m3 slope_sign domain eta_error_est",rows)

if __name__ == "__main__":
    sweep()
