module

public import LeanSAFT.Pure.PCSAFT

/-!
# Pure SAFT-VR Mie

Lafitte et al. (2013) with a Barker–Henderson diameter. This version
uses the FeOS convention in saftvrmie.jl (four Halley steps, GL10 and
bonding radius relative to σ). The input exponents satisfy lr > la > 4.
The diameter is a quadrature approximation, not the exact integral.
-/

@[expose] public section

namespace LeanSAFT.Pure.Mie
open ScalarLike

variable {K : Type} [ScalarLike K]

def prefactor (lr la : K) := lr / (lr-la) * rpow (lr/la) (la/(lr-la))

/-- Gauss–Legendre quadrature on [-1,1]. -/
def rule : List (K × K) := [
    (-0.1488743389816312, 0.2955242247147529),
    (0.1488743389816312, 0.2955242247147529),
    (-0.4333953941292472, 0.2692667193099963),
    (0.4333953941292472, 0.2692667193099963),
    (-0.6794095682990244, 0.219086362515982),
    (0.6794095682990244, 0.219086362515982),
    (-0.8650633666889845, 0.1494513491505806),
    (0.8650633666889845, 0.1494513491505806),
    (-0.9739065285171717, 0.0666713443086881),
    (0.9739065285171717, 0.0666713443086881) ]

/-- Halley iteration for the lower quadrature boundary. -/
def lower (lr la b r : K) : Nat → K
  | 0 => r
  | n + 1 =>
    let ri := 1 / r
    let pr := rpow ri lr
    let pa := rpow ri la
    let dr := -lr * pr * ri
    let da := -la * pa * ri
    let f := -b * (pr-pa) - log (1 / (2^52))
    let df := -b * (dr-da)
    let ddf := -b * (dr * (-lr-1) - da * (-la-1)) * ri
    if f < 0 then r else
      lower lr la b (r - (f/df) / (1 - (f/df) / (df/ddf) / 2)) n

def diameter (σ ε lr la T : K) :=
  let b := prefactor lr la * ε / T
  let r0 := lower lr la b (exp (-(log (-(log (1 / (2^52))) / b)) / lr)) 4
  let width := (1-r0)/2
  σ * rule.foldl (fun acc nw =>
    let ri := 1 / (width * nw.1 + width + r0)
    acc + width * (1 - exp (-(rpow ri lr - rpow ri la) * b)) * nw.2) r0

def hsDen (z : K) := 4*(z+z^2-z^3) + z^4 + 1
def hsFactor (z : K) := (1-z)^4 / hsDen z
def hsSlope (z : K) := -4*(1-z)^3*(2+5*z-z^2) / (hsDen z)^2

def polynomial (x a b c d : K) := a + x * (b + x * (c + x*d))

/-- Integral x^λ (a₁ˢ + B) together with its packing derivative at fixed x, λ. -/
def integral (z x l : K) : K × K :=
  let p := polynomial (1/l)
  let c1 := p 0.81096 1.7888 (-37.578) 92.284
  let c2 := p 1.0205 (-19.341) 151.26 (-463.50)
  let c3 := p (-1.9057) 22.845 (-228.14) 973.92
  let c4 := p 1.0885 (-6.1962) 106.98 (-677.64)
  let e := z * polynomial z c1 c2 c3 c4
  let de := polynomial z c1 (2*c2) (3*c3) (4*c4)
  let i := -(rpow x (3-l) - 1) / (l-3)
  let j := -(rpow x (4-l) * (l-3) - rpow x (3-l) * (l-4) - 1) / ((l-3)*(l-4))
  let a := -(1 - e/2) / ((1-e)^3 * (l-3))
  let b := ((1-z/2)*i - z*(z+1)*4.5*j) / (1-z)^3
  let da := -(2.5-e)*de / ((l-3)*(1-e)^4)
  let db := ((2.5-z)*i - 4.5*(1+4*z+z^2)*j) / (1-z)^4
  (rpow x l * (a+b), rpow x l * (da+db))

def fit (x a b c d e f g : K) :=
  polynomial x a b c d / polynomial x 1 e f g

def dispersion (m u a C zBar khs pref b1 b2 : K) :=
  let f1 := fit a 7.5365557 (-37.60463) 71.745953 (-46.83552) (-2.467982) (-0.50272) 8.0956883
  let f2 := fit a (-359.44) 1825.6 (-3168.0) 1884.2 (-0.82376) (-3.1935) 3.709
  let f3 := fit a 1550.9 (-5070.1) 6534.6 (-3288.7) (-2.7171) 2.0883 0.0
  let f4 := fit a (-1.19932) 9.063632 (-17.9482) 11.34027 20.52142 (-56.6377) 40.53683
  let f5 := fit a (-1911.28) 21390.175 (-51320.7) 37064.54 1103.742 (-3264.61) 2556.181
  let f6 := fit a 9236.9 (-129430.0) 357230.0 (-315530.0) 1390.2 (-4518.2) 4241.6
  let chi := zBar*f1 + zBar^5*f2 + zBar^8*f3
  m * (pref*u*b1 + pref*u^2*C*khs*b2*(1+chi)/2 -
    zBar*f4*exp (zBar*(zBar*f6 + f5))*u^3)

/-- Log hard-sphere contact at the reduced distance x = σ/d. -/
def logContact (z x : K) :=
  let f := 1/(1-z)^3
  let k0 := -log (1-z) + z*(-39*z + 9*z^2 - 2*z^3 + 42)*f/6
  let k1 := z*f*(z^3 + 6*z - 12)/2
  let k2 := -3*z^2*(1-z)*f/8
  let k3 := z*(-z^3 + 3*z + 3)*f/6
  polynomial x k0 k1 k2 k3

/-- Site displacement is 0.4σ. Both arguments rc and d are lengths in Å. -/
def bondVolume (σ rc d : K) :=
  let rd := 0.4*σ
  d^2 * 4*pi / (72*rd^2) *
    (log ((rc + 2*rd)/d) * (6*rc^3 + 18*rc^2*rd - 24*rd^3) +
     (-d + rc + 2*rd) * (d^2 + d*rc + 22*rd^2 - 5*rc*rd - 7*d*rd - 8*rc^2))

/-- Residual at a supplied diameter, so diameter sensitivity can be tested
separately. Set εAB and radiusRatio to zero for a nonassociating fluid. -/
def atDiameter (m σ ε lr la εAB radiusRatio T c d : K) :=
  let C := prefactor lr la
  let a := C * (1/(la-3) - 1/(lr-3))
  let x := σ/d
  let u := ε/T
  let ρ := c * numberScale
  let z := PC.packing pi m ρ d
  let zb := PC.packing pi m ρ σ
  let khs := hsFactor z
  let dk := hsSlope z
  let aa := integral z x la
  let rr := integral z x lr
  let aa2 := integral z x (2*la)
  let ar := integral z x (la+lr)
  let rr2 := integral z x (2*lr)
  let b1 := aa.1 - rr.1
  let db1 := aa.2 - rr.2
  let b2 := aa2.1 - 2*ar.1 + rr2.1
  let db2 := aa2.2 - 2*ar.2 + rr2.2
  let disp := dispersion m u a C zb khs (ρ*m*d^3*2*pi*C) b1 b2
  let g1 := C*(3*(b1+z*db1) - (aa.1*la - rr.1*lr))
  let g2 := C^2 * (3/2*(khs*b2 + z*(dk*b2 + khs*db2)) -
    (rr2.1*lr - ar.1*(la+lr) + aa2.1*la)*khs)
  let f := exp (20*(0.57-a))
  let gamma := zb*(exp u-1)*10*(1-(f-1)/(f+1))*exp (-zb*6.7 - zb^2*8)
  let l := logContact z x
  let chain := (1-m) * (l + (u*g1 + u^2*g2*(1+gamma))/exp l)
  let k := if εAB == 0 then 0 else
    ρ * (exp (εAB/T)-1) * bondVolume σ (radiusRatio*σ) d * PC.contact z
  PC.spheres m z + chain + disp + association k

def alpha (m σ ε lr la εAB radiusRatio T c : K) :=
  atDiameter m σ ε lr la εAB radiusRatio T c (diameter σ ε lr la T)

end LeanSAFT.Pure.Mie
