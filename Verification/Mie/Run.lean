import Verification.Mie.Model

/-!
# Executable enclosure

The return type of Check.evaluate contains real functions and is
noncomputable. This implementation erases those indices. The equality
below checks all four interval outputs and every domain guard.
-/
namespace MieCheck

namespace Raw

local infixl:65 " +ᵥ₂ " => Raw.add
local infixl:65 " -ᵥ₂ " => Raw.sub
local infixl:70 " *ᵥ₂ " => Raw.mul
local infixl:70 " /ᵥ₂ " => Raw.div
local infixr:80 " ^ᵥ₂ " => Raw.pow
local prefix:75 " -ᵥ₂ " => Raw.neg


def packing (pi0 : Raw) (m : Raw) (den : Raw) (d : Raw) : Raw :=
  pi0 /ᵥ₂ (q 6) *ᵥ₂ den *ᵥ₂ m *ᵥ₂ d ^ᵥ₂ 3

def spheres (m : Raw) (y : Raw) : Raw :=
  m *ᵥ₂ (((q 4) *ᵥ₂ y -ᵥ₂ (q 3) *ᵥ₂ y ^ᵥ₂ 2) /ᵥ₂ ((q 1) -ᵥ₂ y) ^ᵥ₂ 2)

def contact (y : Raw) : Raw :=
  ((q 1) -ᵥ₂ y /ᵥ₂ (q 2)) /ᵥ₂ ((q 1) -ᵥ₂ y) ^ᵥ₂ 3

def association (k : Raw) : Raw :=
  let x := (q 2) /ᵥ₂ ((q 1) +ᵥ₂ Raw.sqrt ((q 1) +ᵥ₂ (q 4) *ᵥ₂ k))
  (q 2) *ᵥ₂ Raw.ln x -ᵥ₂ x +ᵥ₂ (q 1)

def prefactor (lr : Raw) (la : Raw) : Raw :=
  lr /ᵥ₂ (lr -ᵥ₂ la) *ᵥ₂ Raw.rp (lr /ᵥ₂ la) (la /ᵥ₂ (lr -ᵥ₂ la))

def hsDen (z : Raw) : Raw :=
  (q 4) *ᵥ₂ (z +ᵥ₂ z ^ᵥ₂ 2 -ᵥ₂ z ^ᵥ₂ 3) +ᵥ₂ z ^ᵥ₂ 4 +ᵥ₂ (q 1)

def hsFactor (z : Raw) : Raw :=
  ((q 1) -ᵥ₂ z) ^ᵥ₂ 4 /ᵥ₂ hsDen z

def hsSlope (z : Raw) : Raw :=
  -ᵥ₂ (q 4) *ᵥ₂ ((q 1) -ᵥ₂ z) ^ᵥ₂ 3 *ᵥ₂ ((q 2) +ᵥ₂ (q 5) *ᵥ₂ z -ᵥ₂ z ^ᵥ₂ 2) /ᵥ₂ (hsDen z) ^ᵥ₂ 2

def polynomial (x : Raw) (a : Raw) (b : Raw) (c : Raw) (d : Raw) : Raw :=
  a +ᵥ₂ x *ᵥ₂ (b +ᵥ₂ x *ᵥ₂ (c +ᵥ₂ x *ᵥ₂ d))

def integral (z : Raw) (x : Raw) (l : Raw) : Raw × Raw :=
  let p := polynomial ((q 1) /ᵥ₂ l)
  let c1 := p (q 0.81096) (q 1.7888) ( -ᵥ₂ (q 37.578)) (q 92.284)
  let c2 := p (q 1.0205) ( -ᵥ₂ (q 19.341)) (q 151.26) ( -ᵥ₂ (q 463.50))
  let c3 := p ( -ᵥ₂ (q 1.9057)) (q 22.845) ( -ᵥ₂ (q 228.14)) (q 973.92)
  let c4 := p (q 1.0885) ( -ᵥ₂ (q 6.1962)) (q 106.98) ( -ᵥ₂ (q 677.64))
  let e := z *ᵥ₂ polynomial z c1 c2 c3 c4
  let de := polynomial z c1 ((q 2) *ᵥ₂ c2) ((q 3) *ᵥ₂ c3) ((q 4) *ᵥ₂ c4)
  let i := -ᵥ₂ (Raw.rp x ((q 3) -ᵥ₂ l) -ᵥ₂ (q 1)) /ᵥ₂ (l -ᵥ₂ (q 3))
  let j := -ᵥ₂ (Raw.rp x ((q 4) -ᵥ₂ l) *ᵥ₂ (l -ᵥ₂ (q 3)) -ᵥ₂ Raw.rp x ((q 3) -ᵥ₂ l) *ᵥ₂ (l -ᵥ₂ (q 4)) -ᵥ₂ (q 1)) /ᵥ₂ ((l -ᵥ₂ (q 3)) *ᵥ₂ (l -ᵥ₂ (q 4)))
  let a := -ᵥ₂ ((q 1) -ᵥ₂ e /ᵥ₂ (q 2)) /ᵥ₂ (((q 1) -ᵥ₂ e) ^ᵥ₂ 3 *ᵥ₂ (l -ᵥ₂ (q 3)))
  let b := (((q 1) -ᵥ₂ z /ᵥ₂ (q 2)) *ᵥ₂ i -ᵥ₂ z *ᵥ₂ (z +ᵥ₂ (q 1)) *ᵥ₂ (q 4.5) *ᵥ₂ j) /ᵥ₂ ((q 1) -ᵥ₂ z) ^ᵥ₂ 3
  let da := -ᵥ₂ ((q 2.5) -ᵥ₂ e) *ᵥ₂ de /ᵥ₂ ((l -ᵥ₂ (q 3)) *ᵥ₂ ((q 1) -ᵥ₂ e) ^ᵥ₂ 4)
  let db := (((q 2.5) -ᵥ₂ z) *ᵥ₂ i -ᵥ₂ (q 4.5) *ᵥ₂ ((q 1) +ᵥ₂ (q 4) *ᵥ₂ z +ᵥ₂ z ^ᵥ₂ 2) *ᵥ₂ j) /ᵥ₂ ((q 1) -ᵥ₂ z) ^ᵥ₂ 4
  (Raw.rp x l *ᵥ₂ (a +ᵥ₂ b), Raw.rp x l *ᵥ₂ (da +ᵥ₂ db))

def fit (x : Raw) (a : Raw) (b : Raw) (c : Raw) (d : Raw) (e : Raw) (f : Raw) (g : Raw) : Raw :=
  polynomial x a b c d /ᵥ₂ polynomial x (q 1) e f g

def dispersion (m : Raw) (u : Raw) (a : Raw) (C : Raw) (zBar : Raw) (khs : Raw) (pref : Raw) (b1 : Raw) (b2 : Raw) : Raw :=
  let f1 := fit a (q 7.5365557) ( -ᵥ₂ (q 37.60463)) (q 71.745953) ( -ᵥ₂ (q 46.83552)) ( -ᵥ₂ (q 2.467982)) ( -ᵥ₂ (q 0.50272)) (q 8.0956883)
  let f2 := fit a ( -ᵥ₂ (q 359.44)) (q 1825.6) ( -ᵥ₂ (q 3168.0)) (q 1884.2) ( -ᵥ₂ (q 0.82376)) ( -ᵥ₂ (q 3.1935)) (q 3.709)
  let f3 := fit a (q 1550.9) ( -ᵥ₂ (q 5070.1)) (q 6534.6) ( -ᵥ₂ (q 3288.7)) ( -ᵥ₂ (q 2.7171)) (q 2.0883) (q 0.0)
  let f4 := fit a ( -ᵥ₂ (q 1.19932)) (q 9.063632) ( -ᵥ₂ (q 17.9482)) (q 11.34027) (q 20.52142) ( -ᵥ₂ (q 56.6377)) (q 40.53683)
  let f5 := fit a ( -ᵥ₂ (q 1911.28)) (q 21390.175) ( -ᵥ₂ (q 51320.7)) (q 37064.54) (q 1103.742) ( -ᵥ₂ (q 3264.61)) (q 2556.181)
  let f6 := fit a (q 9236.9) ( -ᵥ₂ (q 129430.0)) (q 357230.0) ( -ᵥ₂ (q 315530.0)) (q 1390.2) ( -ᵥ₂ (q 4518.2)) (q 4241.6)
  let chi := zBar *ᵥ₂ f1 +ᵥ₂ zBar ^ᵥ₂ 5 *ᵥ₂ f2 +ᵥ₂ zBar ^ᵥ₂ 8 *ᵥ₂ f3
  m *ᵥ₂ (pref *ᵥ₂ u *ᵥ₂ b1 +ᵥ₂ pref *ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ C *ᵥ₂ khs *ᵥ₂ b2 *ᵥ₂ ((q 1) +ᵥ₂ chi) /ᵥ₂ (q 2)  -ᵥ₂
    zBar *ᵥ₂ f4 *ᵥ₂ Raw.ex (zBar *ᵥ₂ (zBar *ᵥ₂ f6 +ᵥ₂ f5)) *ᵥ₂ u ^ᵥ₂ 3)

def logContact (z : Raw) (x : Raw) : Raw :=
  let f := (q 1) /ᵥ₂ ((q 1) -ᵥ₂ z) ^ᵥ₂ 3
  let k0 := -ᵥ₂ Raw.ln ((q 1) -ᵥ₂ z) +ᵥ₂ z *ᵥ₂ ( -ᵥ₂ (q 39) *ᵥ₂ z +ᵥ₂ (q 9) *ᵥ₂ z ^ᵥ₂ 2 -ᵥ₂ (q 2) *ᵥ₂ z ^ᵥ₂ 3 +ᵥ₂ (q 42)) *ᵥ₂ f /ᵥ₂ (q 6)
  let k1 := z *ᵥ₂ f *ᵥ₂ (z ^ᵥ₂ 3 +ᵥ₂ (q 6) *ᵥ₂ z -ᵥ₂ (q 12)) /ᵥ₂ (q 2)
  let k2 := -ᵥ₂ (q 3) *ᵥ₂ z ^ᵥ₂ 2 *ᵥ₂ ((q 1) -ᵥ₂ z) *ᵥ₂ f /ᵥ₂ (q 8)
  let k3 := z *ᵥ₂ ( -ᵥ₂ z ^ᵥ₂ 3 +ᵥ₂ (q 3) *ᵥ₂ z +ᵥ₂ (q 3)) *ᵥ₂ f /ᵥ₂ (q 6)
  polynomial x k0 k1 k2 k3

def bondVolume (σ : Raw) (rc : Raw) (d : Raw) : Raw :=
  let rd := (q 0.4) *ᵥ₂ σ
  d ^ᵥ₂ 2 *ᵥ₂ (q 4) *ᵥ₂ pi /ᵥ₂ ((q 72) *ᵥ₂ rd ^ᵥ₂ 2) *ᵥ₂
    (Raw.ln ((rc +ᵥ₂ (q 2) *ᵥ₂ rd) /ᵥ₂ d) *ᵥ₂ ((q 6) *ᵥ₂ rc ^ᵥ₂ 3 +ᵥ₂ (q 18) *ᵥ₂ rc ^ᵥ₂ 2 *ᵥ₂ rd -ᵥ₂ (q 24) *ᵥ₂ rd ^ᵥ₂ 3) +ᵥ₂
     ( -ᵥ₂ d +ᵥ₂ rc +ᵥ₂ (q 2) *ᵥ₂ rd) *ᵥ₂ (d ^ᵥ₂ 2 +ᵥ₂ d *ᵥ₂ rc +ᵥ₂ (q 22) *ᵥ₂ rd ^ᵥ₂ 2 -ᵥ₂ (q 5) *ᵥ₂ rc *ᵥ₂ rd -ᵥ₂ (q 7) *ᵥ₂ d *ᵥ₂ rd -ᵥ₂ (q 8) *ᵥ₂ rc ^ᵥ₂ 2))

/-- The density and diameter are the two active variables. -/
def evaluate (U : Domain) (m0 σ0 ε0 lr0 la0 eAB ratio T0 : ℚ) : Raw :=
  let m := q m0
  let σ := q σ0
  let ε := q ε0
  let lr := q lr0
  let la := q la0
  let εAB := q eAB
  let radiusRatio := q ratio
  let T := q T0
  let c := Raw.density U
  let d := Raw.diameter U
  let C := prefactor lr la
  let a := C *ᵥ₂ ((q 1) /ᵥ₂ (la -ᵥ₂ (q 3)) -ᵥ₂ (q 1) /ᵥ₂ (lr -ᵥ₂ (q 3)))
  let x := σ /ᵥ₂ d
  let u := ε /ᵥ₂ T
  let ρ := c *ᵥ₂ ((q 602214076) /ᵥ₂ (q 1000000000000000))
  let z := packing pi m ρ d
  let zb := packing pi m ρ σ
  let khs := hsFactor z
  let dk := hsSlope z
  let aa := integral z x la
  let rr := integral z x lr
  let aa2 := integral z x ((q 2) *ᵥ₂ la)
  let ar := integral z x (la +ᵥ₂ lr)
  let rr2 := integral z x ((q 2) *ᵥ₂ lr)
  let b1 := aa.1 -ᵥ₂ rr.1
  let db1 := aa.2 -ᵥ₂ rr.2
  let b2 := aa2.1 -ᵥ₂ (q 2) *ᵥ₂ ar.1 +ᵥ₂ rr2.1
  let db2 := aa2.2 -ᵥ₂ (q 2) *ᵥ₂ ar.2 +ᵥ₂ rr2.2
  let disp := dispersion m u a C zb khs (ρ *ᵥ₂ m *ᵥ₂ d ^ᵥ₂ 3 *ᵥ₂ (q 2) *ᵥ₂ pi *ᵥ₂ C) b1 b2
  let g1 := C *ᵥ₂ ((q 3) *ᵥ₂ (b1 +ᵥ₂ z *ᵥ₂ db1) -ᵥ₂ (aa.1 *ᵥ₂ la -ᵥ₂ rr.1 *ᵥ₂ lr))
  let g2 := C ^ᵥ₂ 2 *ᵥ₂ ((q 3) /ᵥ₂ (q 2) *ᵥ₂ (khs *ᵥ₂ b2 +ᵥ₂ z *ᵥ₂ (dk *ᵥ₂ b2 +ᵥ₂ khs *ᵥ₂ db2))  -ᵥ₂
    (rr2.1 *ᵥ₂ lr -ᵥ₂ ar.1 *ᵥ₂ (la +ᵥ₂ lr) +ᵥ₂ aa2.1 *ᵥ₂ la) *ᵥ₂ khs)
  let f := Raw.ex ((q 20) *ᵥ₂ ((q 0.57) -ᵥ₂ a))
  let gamma := zb *ᵥ₂ (Raw.ex u -ᵥ₂ (q 1)) *ᵥ₂ (q 10) *ᵥ₂ ((q 1) -ᵥ₂ (f -ᵥ₂ (q 1)) /ᵥ₂ (f +ᵥ₂ (q 1))) *ᵥ₂ Raw.ex ( -ᵥ₂ zb *ᵥ₂ (q 6.7) -ᵥ₂ zb ^ᵥ₂ 2 *ᵥ₂ (q 8))
  let l := logContact z x
  let chain := ((q 1) -ᵥ₂ m) *ᵥ₂ (l +ᵥ₂ (u *ᵥ₂ g1 +ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ g2 *ᵥ₂ ((q 1) +ᵥ₂ gamma)) /ᵥ₂ Raw.ex l)
  let k := Raw.choose eAB (q 0) (ρ *ᵥ₂ (Raw.ex (εAB /ᵥ₂ T) -ᵥ₂ (q 1)) *ᵥ₂ bondVolume σ (radiusRatio *ᵥ₂ σ) d *ᵥ₂ contact z)
  spheres m z +ᵥ₂ chain +ᵥ₂ disp +ᵥ₂ association k

end Raw

namespace V

variable {u : Domain} {f g : F}

@[simp] theorem read_add (x : V u f) (y : V u g) :
    (x.add y).read = x.read.add y.read := rfl
@[simp] theorem read_mul (x : V u f) (y : V u g) :
    (x.mul y).read = x.read.mul y.read := rfl
@[simp] theorem read_sub (x : V u f) (y : V u g) :
    (x.sub y).read = x.read.sub y.read := rfl
@[simp] theorem read_div (x : V u f) (y : V u g) :
    (x.div y).read = x.read.div y.read := rfl
@[simp] theorem read_rp (x : V u f) (y : V u g) :
    (x.rp y).read = x.read.rp y.read := rfl
@[simp] theorem read_neg (x : V u f) :
    (x.neg).read = x.read.neg := rfl
@[simp] theorem read_ex (x : V u f) :
    (x.ex).read = x.read.ex := rfl
@[simp] theorem read_ln (x : V u f) :
    (x.ln).read = x.read.ln := rfl
@[simp] theorem read_sqrt (x : V u f) :
    (x.sqrt).read = x.read.sqrt := rfl
@[simp] theorem read_choose (e : ℚ) (x : V u f) (y : V u g) :
    (choose e x y).read = Raw.choose e x.read y.read := rfl

@[simp] theorem read_pow (x : V u f) (n : ℕ) :
    (x.pow n).read = x.read.pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (x.pow n).read.mul x.read = _
    rw [ih, Raw.pow]

end V

@[simp] theorem read_packing {U : Domain} {f0 f1 f2 f3 : F} (pi0 : V U f0) (m : V U f1) (den : V U f2) (d : V U f3) :
    ((Check.packing pi0 m den d)).read =
      (Raw.packing pi0.read m.read den.read d.read) := by
  simp only [Check.packing, Raw.packing]
  simp
  rfl

@[simp] theorem read_spheres {U : Domain} {f0 f1 : F} (m : V U f0) (y : V U f1) :
    ((Check.spheres m y)).read =
      (Raw.spheres m.read y.read) := by
  simp only [Check.spheres, Raw.spheres]
  simp
  rfl

@[simp] theorem read_contact {U : Domain} {f0 : F} (y : V U f0) :
    ((Check.contact y)).read =
      (Raw.contact y.read) := by
  simp only [Check.contact, Raw.contact]
  simp
  rfl

@[simp] theorem read_association {U : Domain} {f0 : F} (k : V U f0) :
    ((Check.association k)).read =
      (Raw.association k.read) := by
  simp only [Check.association, Raw.association]
  simp
  rfl

@[simp] theorem read_prefactor {U : Domain} {f0 f1 : F} (lr : V U f0) (la : V U f1) :
    ((Check.prefactor lr la)).read =
      (Raw.prefactor lr.read la.read) := by
  simp only [Check.prefactor, Raw.prefactor]
  simp

@[simp] theorem read_hsDen {U : Domain} {f0 : F} (z : V U f0) :
    ((Check.hsDen z)).read =
      (Raw.hsDen z.read) := by
  simp only [Check.hsDen, Raw.hsDen]
  simp
  rfl

@[simp] theorem read_hsFactor {U : Domain} {f0 : F} (z : V U f0) :
    ((Check.hsFactor z)).read =
      (Raw.hsFactor z.read) := by
  simp only [Check.hsFactor, Raw.hsFactor]
  simp
  rfl

@[simp] theorem read_hsSlope {U : Domain} {f0 : F} (z : V U f0) :
    ((Check.hsSlope z)).read =
      (Raw.hsSlope z.read) := by
  simp only [Check.hsSlope, Raw.hsSlope]
  simp
  rfl

@[simp] theorem read_polynomial {U : Domain} {f0 f1 f2 f3 f4 : F} (x : V U f0) (a : V U f1) (b : V U f2) (c : V U f3) (d : V U f4) :
    ((Check.polynomial x a b c d)).read =
      (Raw.polynomial x.read a.read b.read c.read d.read) := by
  simp only [Check.polynomial, Raw.polynomial]
  simp

@[simp] theorem read_integral1 {U : Domain} {f0 f1 f2 : F} (z : V U f0) (x : V U f1) (l : V U f2) :
    ((Check.integral z x l).1).read =
      (Raw.integral z.read x.read l.read).1 := by
  simp only [Check.integral, Raw.integral]
  simp
  rfl

@[simp] theorem read_integral2 {U : Domain} {f0 f1 f2 : F} (z : V U f0) (x : V U f1) (l : V U f2) :
    ((Check.integral z x l).2).read =
      (Raw.integral z.read x.read l.read).2 := by
  simp only [Check.integral, Raw.integral]
  simp
  rfl

@[simp] theorem read_fit {U : Domain} {f0 f1 f2 f3 f4 f5 f6 f7 : F} (x : V U f0) (a : V U f1) (b : V U f2) (c : V U f3) (d : V U f4) (e : V U f5) (f : V U f6) (g : V U f7) :
    ((Check.fit x a b c d e f g)).read =
      (Raw.fit x.read a.read b.read c.read d.read e.read f.read g.read) := by
  simp only [Check.fit, Raw.fit]
  simp
  rfl

@[simp] theorem read_dispersion {U : Domain} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : F} (m : V U f0) (u : V U f1) (a : V U f2) (C : V U f3) (zBar : V U f4) (khs : V U f5) (pref : V U f6) (b1 : V U f7) (b2 : V U f8) :
    ((Check.dispersion m u a C zBar khs pref b1 b2)).read =
      (Raw.dispersion m.read u.read a.read C.read zBar.read khs.read pref.read b1.read b2.read) := by
  simp only [Check.dispersion, Raw.dispersion]
  simp
  rfl

@[simp] theorem read_logContact {U : Domain} {f0 f1 : F} (z : V U f0) (x : V U f1) :
    ((Check.logContact z x)).read =
      (Raw.logContact z.read x.read) := by
  simp only [Check.logContact, Raw.logContact]
  simp
  rfl

@[simp] theorem read_bondVolume {U : Domain} {f0 f1 f2 : F} (σ : V U f0) (rc : V U f1) (d : V U f2) :
    ((Check.bondVolume σ rc d)).read =
      (Raw.bondVolume σ.read rc.read d.read) := by
  simp only [Check.bondVolume, Raw.bondVolume]
  simp
  rfl

set_option maxHeartbeats 800000 in
theorem evaluation_eq (U : Domain) (m σ ε lr la eAB ratio T : ℚ) :
    (Check.evaluate U m σ ε lr la eAB ratio T).read =
      Raw.evaluate U m σ ε lr la eAB ratio T := by
  simp only [Check.evaluate, Raw.evaluate]
  simp
  rfl

end MieCheck
