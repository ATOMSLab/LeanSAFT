import Verification.Mie.IsobarDiameter
/-!
# Pressure near the contact singularity
Multiply the pressure residual by exp(L) BEFORE evaluating any bounds,
where L is the log of the hard-sphere contact. This factor is strictly
positive. Only an upper bound on it is needed at the bracket endpoints.
-/
namespace MieCheck.Isobar.Scaled
open LeanSAFT LeanSAFT.Pure Set
noncomputable section
open LeanSAFT.Pure.Mie
def parts (mask : Mask) (m σ ε lr la εAB radiusRatio T c d : ℝ) : ℝ × ℝ × ℝ :=
  let C := prefactor lr la
  let a := C * (1/(la-3) - 1/(lr-3))
  let x := σ/d
  let u := ε/T
  let ρ := c * numberScale
  let z := PC.packing Real.pi m ρ d
  let zb := PC.packing Real.pi m ρ σ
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
  let disp := disp mask m u a C zb khs (ρ*m*d^3*2*Real.pi*C) b1 b2
  let g1 := C*(3*(b1+z*db1) - (aa.1*la - rr.1*lr))
  let g2 := C^2 * (3/2*(khs*b2 + z*(dk*b2 + khs*db2)) -
    (rr2.1*lr - ar.1*(la+lr) + aa2.1*la)*khs)
  let f := Real.exp (20*(0.57-a))
  let gamma := zb*(Real.exp u-1)*10*(1-(f-1)/(f+1))*Real.exp (-zb*6.7 - zb^2*8)
  let l := logContact z x
  let n := u*g1 + u^2*g2*(1+gamma)
  let k := if εAB == 0 then 0 else
    ρ * (Real.exp (εAB/T)-1) * bondVolume σ (radiusRatio*σ) d * PC.contact z
  (PC.spheres m z + disp + association k,l,n)



end
noncomputable section
open Check
variable {U : Inputs}
private def k3 (U : Inputs) := V.literal U 3 (x := 3) (by norm_num)
private def k1 (U : Inputs) := V.literal U 1 (x := 1) (by norm_num)
private def k2 (U : Inputs) := V.literal U 2 (x := 2) (by norm_num)
private def k8 (U : Inputs) := V.literal U 8 (x := 8) (by norm_num)
private def k602214076 (U : Inputs) := V.literal U 602214076 (x := 602214076) (by norm_num)
private def k1000000000000000 (U : Inputs) := V.literal U 1000000000000000 (x := 1000000000000000) (by norm_num)
private def k20 (U : Inputs) := V.literal U 20 (x := 20) (by norm_num)
private def k0_57 (U : Inputs) := V.literal U 0.57 (x := 0.57) (by norm_num)
private def k10 (U : Inputs) := V.literal U 10 (x := 10) (by norm_num)
private def k6_7 (U : Inputs) := V.literal U 6.7 (x := 6.7) (by norm_num)
private def k0 (U : Inputs) := V.literal U 0 (x := 0) (by norm_num)
local infixl:65 " +ᵥ₁ " => V.add
local infixl:65 " -ᵥ₁ " => V.sub
local infixl:70 " *ᵥ₁ " => V.mul
local infixl:70 " /ᵥ₁ " => V.div
local infixr:80 " ^ᵥ₁ " => V.pow
local prefix:75 " -ᵥ₁ " => V.neg

def piecesV (mask : Mask) (U : Inputs) (m0 σ0 ε0 lr0 la0 eAB ratio T0 : ℚ) :
    V U (fun D R => (parts mask (m0:ℝ) σ0 ε0 lr0 la0 eAB ratio T0 R D).1) ×
    V U (fun D R => (parts mask (m0:ℝ) σ0 ε0 lr0 la0 eAB ratio T0 R D).2.1) ×
    V U (fun D R => (parts mask (m0:ℝ) σ0 ε0 lr0 la0 eAB ratio T0 R D).2.2) :=
  let m := V.q U m0
  let σ := V.q U σ0
  let ε := V.q U ε0
  let lr := V.q U lr0
  let la := V.q U la0
  let εAB := V.q U eAB
  let radiusRatio := V.q U ratio
  let T := V.q U T0
  let c := V.density U
  let d := V.diameter U
  let C := prefactor lr la
  let a := C *ᵥ₁ ((k1 U) /ᵥ₁ (la -ᵥ₁ (k3 U)) -ᵥ₁ (k1 U) /ᵥ₁ (lr -ᵥ₁ (k3 U)))
  let x := σ /ᵥ₁ d
  let u := ε /ᵥ₁ T
  let ρ := c *ᵥ₁ ((k602214076 U) /ᵥ₁ (k1000000000000000 U))
  let z := packing (V.pi U) m ρ d
  let zb := packing (V.pi U) m ρ σ
  let khs := hsFactor z
  let dk := hsSlope z
  let aa := integral z x la
  let rr := integral z x lr
  let aa2 := integral z x ((k2 U) *ᵥ₁ la)
  let ar := integral z x (la +ᵥ₁ lr)
  let rr2 := integral z x ((k2 U) *ᵥ₁ lr)
  let b1 := aa.1 -ᵥ₁ rr.1
  let db1 := aa.2 -ᵥ₁ rr.2
  let b2 := aa2.1 -ᵥ₁ (k2 U) *ᵥ₁ ar.1 +ᵥ₁ rr2.1
  let db2 := aa2.2 -ᵥ₁ (k2 U) *ᵥ₁ ar.2 +ᵥ₁ rr2.2
  let disp := maskedV mask m u a C zb khs (ρ *ᵥ₁ m *ᵥ₁ d ^ᵥ₁ 3 *ᵥ₁ (k2 U) *ᵥ₁ (V.pi U) *ᵥ₁ C) b1 b2
  let g1 := C *ᵥ₁ ((k3 U) *ᵥ₁ (b1 +ᵥ₁ z *ᵥ₁ db1) -ᵥ₁ (aa.1 *ᵥ₁ la -ᵥ₁ rr.1 *ᵥ₁ lr))
  let g2 := C ^ᵥ₁ 2 *ᵥ₁ ((k3 U) /ᵥ₁ (k2 U) *ᵥ₁ (khs *ᵥ₁ b2 +ᵥ₁ z *ᵥ₁ (dk *ᵥ₁ b2 +ᵥ₁ khs *ᵥ₁ db2))  -ᵥ₁
    (rr2.1 *ᵥ₁ lr -ᵥ₁ ar.1 *ᵥ₁ (la +ᵥ₁ lr) +ᵥ₁ aa2.1 *ᵥ₁ la) *ᵥ₁ khs)
  let f := V.ex ((k20 U) *ᵥ₁ ((k0_57 U) -ᵥ₁ a))
  let gamma := zb *ᵥ₁ (V.ex u -ᵥ₁ (k1 U)) *ᵥ₁ (k10 U) *ᵥ₁ ((k1 U) -ᵥ₁ (f -ᵥ₁ (k1 U)) /ᵥ₁ (f +ᵥ₁ (k1 U))) *ᵥ₁ V.ex ( -ᵥ₁ zb *ᵥ₁ (k6_7 U) -ᵥ₁ zb ^ᵥ₁ 2 *ᵥ₁ (k8 U))
  let l := logContact z x
  let n := (u *ᵥ₁ g1 +ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ g2 *ᵥ₁ ((k1 U) +ᵥ₁ gamma))
  let k := V.choose eAB (k0 U) (ρ *ᵥ₁ (V.ex (εAB /ᵥ₁ T) -ᵥ₁ (k1 U)) *ᵥ₁ bondVolume σ (radiusRatio *ᵥ₁ σ) d *ᵥ₁ contact z)
  (spheres m z +ᵥ₁ disp +ᵥ₁ association k,l,n)

end

section
open Raw
local infixl:65 " +ᵥ₂ " => Raw.add
local infixl:65 " -ᵥ₂ " => Raw.sub
local infixl:70 " *ᵥ₂ " => Raw.mul
local infixl:70 " /ᵥ₂ " => Raw.div
local infixr:80 " ^ᵥ₂ " => Raw.pow
local prefix:75 " -ᵥ₂ " => Raw.neg

def piecesRaw (mask : Mask) (U : Inputs) (m0 σ0 ε0 lr0 la0 eAB ratio T0 : ℚ) : Raw × Raw × Raw :=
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
  let disp := maskedRaw mask m u a C zb khs (ρ *ᵥ₂ m *ᵥ₂ d ^ᵥ₂ 3 *ᵥ₂ (q 2) *ᵥ₂ pi *ᵥ₂ C) b1 b2
  let g1 := C *ᵥ₂ ((q 3) *ᵥ₂ (b1 +ᵥ₂ z *ᵥ₂ db1) -ᵥ₂ (aa.1 *ᵥ₂ la -ᵥ₂ rr.1 *ᵥ₂ lr))
  let g2 := C ^ᵥ₂ 2 *ᵥ₂ ((q 3) /ᵥ₂ (q 2) *ᵥ₂ (khs *ᵥ₂ b2 +ᵥ₂ z *ᵥ₂ (dk *ᵥ₂ b2 +ᵥ₂ khs *ᵥ₂ db2))  -ᵥ₂
    (rr2.1 *ᵥ₂ lr -ᵥ₂ ar.1 *ᵥ₂ (la +ᵥ₂ lr) +ᵥ₂ aa2.1 *ᵥ₂ la) *ᵥ₂ khs)
  let f := Raw.ex ((q 20) *ᵥ₂ ((q 0.57) -ᵥ₂ a))
  let gamma := zb *ᵥ₂ (Raw.ex u -ᵥ₂ (q 1)) *ᵥ₂ (q 10) *ᵥ₂ ((q 1) -ᵥ₂ (f -ᵥ₂ (q 1)) /ᵥ₂ (f +ᵥ₂ (q 1))) *ᵥ₂ Raw.ex ( -ᵥ₂ zb *ᵥ₂ (q 6.7) -ᵥ₂ zb ^ᵥ₂ 2 *ᵥ₂ (q 8))
  let l := logContact z x
  let n := (u *ᵥ₂ g1 +ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ g2 *ᵥ₂ ((q 1) +ᵥ₂ gamma))
  let k := Raw.choose eAB (q 0) (ρ *ᵥ₂ (Raw.ex (εAB /ᵥ₂ T) -ᵥ₂ (q 1)) *ᵥ₂ bondVolume σ (radiusRatio *ᵥ₂ σ) d *ᵥ₂ contact z)
  (spheres m z +ᵥ₂ disp +ᵥ₂ association k,l,n)

end


set_option maxHeartbeats 1800000 in
theorem pieces_eq (mask : Mask) (u : Inputs) (m σ ε lr la eAB ratio T : ℚ) :
    let y := piecesV mask u m σ ε lr la eAB ratio T
    (y.1.read,y.2.1.read,y.2.2.read) = piecesRaw mask u m σ ε lr la eAB ratio T := by
  dsimp only [piecesV,piecesRaw,maskedV,maskedRaw]
  simp
  exact ⟨rfl,rfl,rfl⟩


structure Variant where
  fluid : Fluid
  mask : Mask

def Variant.test (f : Variant) : Trial :=
  ⟨f.fluid,{f.mask with chain := true},true⟩

def run (f : Variant) (x : I) :=
  piecesRaw f.mask ⟨x.var,J.const (I.pt f.fluid.bh.d₂)⟩ f.fluid.m f.fluid.bh.σ f.fluid.bh.e f.fluid.bh.p 6 f.fluid.energy f.fluid.radius f.fluid.bh.T

def valid (f : Variant) (x : I) :=
  let b := (run f x).1
  let l := (run f x).2.1
  let n := (run f x).2.2
  b.ok && l.ok && n.ok

def small : I := ⟨0,1/10^20⟩

def bound (f : Variant) (x : I) :=
  let b := (run f x).1
  let l := (run f x).2.1
  let n := (run f x).2.2
  let h := (small.mul l.b.v).add (n.b.v.sub (n.a.v.mul l.b.v))
  let v := (small.mul b.b.v).add (((I.pt 1).sub (I.pt f.fluid.m)).mul h)
  ((x.mul (I.pt f.fluid.rt)).mul (small.add (x.mul v))).sub (small.mul (I.pt 101325))

def negative (f : Variant) (x : I) := decide ((run f x).2.1.a.v.hi ≤ -60)

noncomputable section

def values (f : Variant) (d c : ℝ) :=
  parts f.mask f.fluid.m f.fluid.bh.σ f.fluid.bh.e f.fluid.bh.p (↑(6:ℚ)) f.fluid.energy f.fluid.radius f.fluid.bh.T c d

def B (f : Variant) (c : ℝ) := (values f f.fluid.bh.d₂ c).1
def L (f : Variant) (c : ℝ) := (values f f.fluid.bh.d₂ c).2.1
def N (f : Variant) (c : ℝ) := (values f f.fluid.bh.d₂ c).2.2

theorem residual_eq (f : Variant) :
    f.test.A f.fluid.bh.d₂ = fun c => B f c +
      (1-(f.fluid.m:ℝ))*(L f c + N f c / Real.exp (L f c)) := by
  funext c
  have reorder (a b g h : ℝ) : a + b + g + h = a + g + h + b := by ring
  unfold Variant.test Trial.A energy
  dsimp only
  exact reorder _ _ _ _

structure Info (x : I) (v : Raw) (h : ℝ → ℝ) : Prop where
  val : ∀ c, x.Mem c → v.a.v.Mem (h c)
  rate : ∀ c, x.Mem c → v.b.v.Mem (deriv h c)
  diff : ∀ c, x.Mem c → HasDerivAt h (deriv h c) c
  cont : ContinuousOn (deriv h) x.set

theorem info {x : I} {d : ℚ} {h : F}
    (v : V ⟨x.var,J.const (I.pt d)⟩ h) (ok : v.read.ok) :
    Info x v.read (h d) := by
  obtain ⟨g,hg⟩ := v.sound ok (fun _ => d) (fun c => c)
  have H (c : ℝ) (hc : x.Mem c) := hg c (J.fixed (I.mem_pt d)) (I.variable_ok hc)
  have eq : EqOn (deriv (h d)) g x.set := fun c hc => (H c hc).1.deriv
  refine ⟨fun c hc => (H c hc).2.1.1,?_,?_,?_⟩
  · intro c hc
    rw [eq hc]
    exact (H c hc).2.2.1
  · intro c hc
    rw [eq hc]
    exact (H c hc).1
  · apply ContinuousOn.congr (f:=g) _ eq
    intro c hc
    obtain ⟨_,_,dh⟩ := (H c hc).2.2.2
    exact dh.continuousAt.continuousWithinAt

variable {f : Variant} {x : I}

theorem infos (ok : valid f x) :
    Info x (run f x).1 (B f) ∧ Info x (run f x).2.1 (L f) ∧ Info x (run f x).2.2 (N f) := by
  let y := piecesV f.mask ⟨x.var,J.const (I.pt f.fluid.bh.d₂)⟩ f.fluid.m f.fluid.bh.σ f.fluid.bh.e f.fluid.bh.p 6
    f.fluid.energy f.fluid.radius f.fluid.bh.T
  have he : (y.1.read,y.2.1.read,y.2.2.read) = run f x := pieces_eq ..
  unfold valid at ok
  rw [← he] at ok ⊢
  simp only [Bool.and_eq_true] at ok
  exact ⟨info y.1 ok.1.1,info y.2.1 ok.1.2,info y.2.2 ok.2⟩

def Q (f : Variant) (c : ℝ) :=
  let e := Real.exp (L f c)
  let t := e * deriv (L f) c + (deriv (N f) c - N f c * deriv (L f) c)
  c * (f.fluid.rt:ℝ) * (e + c * (e * deriv (B f) c + (1-(f.fluid.m:ℝ)) * t)) - e * 101325

theorem scaled (ok : valid f x) {c : ℝ} (hc : x.Mem c) :
    Q f c = Real.exp (L f c) * (f.test.P f.fluid.bh.d₂ c - 101325) := by
  obtain ⟨b,l,n⟩ := infos ok
  have hl := l.diff c hc
  have he := (Real.exp_pos (L f c)).ne'
  have h := (b.diff c hc).fun_add ((hl.fun_add ((n.diff c hc).fun_div hl.exp he)).const_mul
    (1-(f.fluid.m:ℝ)))
  unfold Q Trial.P
  rw [residual_eq,h.deriv]
  dsimp only [Variant.test]
  field_simp

theorem continuous (ok : valid f x) : ContinuousOn (Q f) x.set := by
  obtain ⟨b,l,n⟩ := infos ok
  have hl : ContinuousOn (L f) x.set :=
    fun c hc => (l.diff c hc).continuousAt.continuousWithinAt
  have hn : ContinuousOn (N f) x.set :=
    fun c hc => (n.diff c hc).continuousAt.continuousWithinAt
  have hd := l.cont
  have he := n.cont
  have hr := b.cont
  have hx : ContinuousOn (fun c => Real.exp (L f c)) x.set :=
    Real.continuous_exp.comp_continuousOn hl
  have h := (hx.mul hd).add (he.sub (hn.mul hd))
  have hv := (hx.mul hr).add ((continuousOn_const (c := (1-(f.fluid.m:ℝ)))).mul h)
  exact ((continuousOn_id.mul (continuousOn_const (c := (f.fluid.rt:ℝ)))).mul
    (hx.add (continuousOn_id.mul hv))).sub (hx.mul (continuousOn_const (c := (101325:ℝ))))

theorem small_mem {y : ℝ} (h : y ≤ -60) : small.Mem (Real.exp y) := by
  have hv : (10:ℚ)^20 ≤ Tight.el 60 := by decide +kernel
  have hw : (10:ℝ)^20 ≤ Real.exp 60 := by
    have k := Tight.el_ok 60
    norm_num only [Rat.cast_ofNat] at k
    exact le_trans (by exact_mod_cast hv) k
  constructor
  · simpa [small] using (Real.exp_pos y).le
  · refine (Real.exp_le_exp.mpr h).trans ?_
    rw [Real.exp_neg]
    simpa [small,one_div] using one_div_le_one_div_of_le (by positivity) hw

theorem bound_ok (ok : valid f x) (hn : negative f x) {c : ℝ} (hc : x.Mem c) :
    (bound f x).Mem (Q f c) := by
  obtain ⟨b,l,n⟩ := infos ok
  have hh := of_decide_eq_true hn
  have e := small_mem ((l.val c hc).2.trans (by exact_mod_cast hh))
  have h := (e.mul (l.rate c hc)).add ((n.rate c hc).sub ((n.val c hc).mul (l.rate c hc)))
  have v := (e.mul (b.rate c hc)).add (((I.mem_pt 1).sub (I.mem_pt f.fluid.m)).mul h)
  have g := ((hc.mul (I.mem_pt f.fluid.rt)).mul (e.add (hc.mul v))).sub (e.mul (I.mem_pt 101325))
  simpa only [Rat.cast_one,Rat.cast_ofNat,bound,Q] using g
end

def accepts (f : Variant) (x : I) :=
  let a := I.pt x.lo
  let b := I.pt x.hi
  decide (0 < x.lo ∧ x.lo < x.hi) && valid f x &&
  valid f a && negative f a && valid f b && negative f b &&
  decide (((bound f a).hi < 0 ∧ 0 < (bound f b).lo) ∨
    ((bound f b).hi < 0 ∧ 0 < (bound f a).lo))

def Root (f : Variant) (x : I) : Prop :=
  ∃ c ∈ x.set, f.test.P f.fluid.bh.d₂ c = 101325

theorem root {f : Variant} {x : I} (ok : accepts f x) : Root f x := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hlt⟩,v⟩,va⟩,na⟩,vb⟩,nb⟩,h⟩ := ok
  have a := bound_ok va na (I.mem_pt x.lo)
  have b := bound_ok vb nb (I.mem_pt x.hi)
  have hl : (x.lo:ℝ) ≤ x.hi := by exact_mod_cast hlt.le
  have e : ∃ c ∈ x.set, Q f c = 0 := by
    rcases h with ⟨l,u⟩|⟨l,u⟩
    · have h₁ : Q f x.lo < 0 := a.2.trans_lt (by exact_mod_cast l)
      have h₂ : 0 < Q f x.hi := lt_of_lt_of_le (by exact_mod_cast u) b.1
      exact intermediate_value_Icc hl (continuous v) ⟨h₁.le,h₂.le⟩
    · have h₁ : Q f x.hi < 0 := b.2.trans_lt (by exact_mod_cast l)
      have h₂ : 0 < Q f x.lo := lt_of_lt_of_le (by exact_mod_cast u) a.1
      exact intermediate_value_Icc' hl (continuous v) ⟨h₁.le,h₂.le⟩
  obtain ⟨c,hc,he⟩ := e
  rw [scaled v hc] at he
  exact ⟨c,hc,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne')⟩


def a : I := ⟨13561.73,13561.731⟩
def b : I := ⟨13831.476,13831.477⟩

def persists (m : Mask) := Root ⟨octane,m⟩ a ∧ Root ⟨octane,m⟩ b

theorem original : persists full := ⟨root (by native_decide),root (by native_decide)⟩
theorem without_dispersion : persists noDisp := ⟨root (by native_decide),root (by native_decide)⟩
theorem without_first : persists noD1 := ⟨root (by native_decide),root (by native_decide)⟩
theorem without_second : persists noD2 := ⟨root (by native_decide),root (by native_decide)⟩
theorem without_third : persists noD3 := ⟨root (by native_decide),root (by native_decide)⟩

#print axioms scaled
#print axioms root
#print axioms original
#print axioms without_dispersion

def unlinked (f : Variant) (x : I) :=
  let v := (run f x).1.b.v
  (x.mul (I.pt f.fluid.rt)).mul ((I.pt 1).add (x.mul v))

def clear (f : Variant) (x : I) := valid f x && Trial.away (unlinked f x)

theorem excludes {f : Variant} {x : I} (ok : clear f x) :
    ∀ c ∈ x.set, (Trial.mk f.fluid {f.mask with chain := false} true).P f.fluid.bh.d₂ c ≠ 101325 := by
  simp only [clear,Bool.and_eq_true] at ok
  have h : (Trial.mk f.fluid {f.mask with chain := false} true).A f.fluid.bh.d₂ = B f := by
    funext c
    unfold Trial.A energy
    dsimp only
    rw [show ∀ z, keep false z = 0 from fun _ => rfl,add_zero]
    rfl
  intro c hc
  have hcx : x.Mem c := hc
  have g := (hcx.mul (I.mem_pt f.fluid.rt)).mul ((I.mem_pt 1).add (hcx.mul ((infos ok.1).1.rate c hc)))
  unfold Trial.P
  rw [h]
  exact Trial.apart (by simpa only [unlinked,Rat.cast_one] using g) ok.2


theorem without_chain :
    (∀ c ∈ a.set, (Trial.mk octane noChain true).P octane.bh.d₂ c ≠ 101325) ∧
    (∀ c ∈ b.set, (Trial.mk octane noChain true).P octane.bh.d₂ c ≠ 101325) :=
  ⟨excludes (f:=⟨octane,full⟩) (by native_decide),
   excludes (f:=⟨octane,full⟩) (by native_decide)⟩

#print axioms without_chain

/-- Six disjoint intervals, all below the packing pole. The first four
are from the direct checker. The last two use the scaled residual.
The statement is a lower bound, with no exhaustiveness claim. -/
def six : List I :=
  [⟨1590,1605⟩,⟨4740,4755⟩,⟨7390,7400⟩,⟨10910,10970⟩,a,b]

theorem at_least_six :
    six.length = 6 ∧ six.Pairwise (fun i j => i.hi < j.lo) ∧
    ∀ i ∈ six, ∃ c ∈ i.set,
      0 < Global.eta octane octane.bh.d₂ c ∧ Global.eta octane octane.bh.d₂ c < 1 ∧
      octane.P octane.bh.d₂ c = 101325 := by
  refine ⟨rfl,by native_decide,?_⟩
  have hd : (Examples.band octane).Mem octane.bh.d₂ := by
    norm_num [Examples.band,I.Mem]
  have hp : ∀ i ∈ six, Root ⟨octane,full⟩ i := by
    intro i hi
    simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact octane_present ⟨full,1590,1605,1⟩ (by simp [octaneBH]) _ hd
    · exact octane_present ⟨full,4740,4755,1⟩ (by simp [octaneBH]) _ hd
    · exact octane_present ⟨full,7390,7400,1⟩ (by simp [octaneBH]) _ hd
    · exact octane_present ⟨full,10910,10970,1⟩ (by simp [octaneBH,additionalOctane]) _ hd
    · exact original.1
    · exact original.2
  have bounds : six.all (fun i => decide (0 < (Global.packing octane i).lo ∧
      (Global.packing octane i).hi < 1)) := by native_decide
  intro i hi
  obtain ⟨c,hc,h⟩ := hp i hi
  have he := of_decide_eq_true (List.all_eq_true.mp bounds i hi)
  have hx := Global.packing_mem (x:=i) (c:=c) hd hc
  change (Trial.mk octane full true).P octane.bh.d₂ c = 101325 at h
  exact ⟨c,hc,I.pos hx he.1,hx.2.trans_lt (by exact_mod_cast he.2),h⟩

#print axioms at_least_six

end MieCheck.Isobar.Scaled
