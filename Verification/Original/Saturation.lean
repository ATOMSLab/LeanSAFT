import LeanSAFT.Pure.OriginalSAFT
import Verification.Mie.Saturation

/-!
# Two-branch coexistence for original SAFT

Use the interval arithmetic, differentiated expressions and branch theorem
from the Mie verification. Here the diameter is an explicit function of T.
The only independent variable for an isotherm is the molar density.
-/

namespace OriginalCheck
open LeanSAFT.Pure MieCheck Coexistence

structure Spec where
  rule : Original.DiameterRule
  m : ℚ
  σ : ℚ
  ε : ℚ
  εAB : ℚ
  κ : ℚ
  T : ℚ

namespace Spec
def rt (f : Spec) := (gasConstant : ℚ) * f.T
noncomputable def residual (f : Spec) (c : ℝ) :=
  Original.alpha f.rule (f.m:ℝ) f.σ f.ε f.εAB f.κ f.T c
noncomputable def P (f : Spec) (c : ℝ) :=
  c * (f.rt:ℝ) * (1 + c * deriv f.residual c)
noncomputable def A (f : Spec) (c : ℝ) := Real.log c + f.residual c

theorem pressure_eq (f : Spec) (c : ℝ) :
    f.P c = LeanSAFT.TH02.Formula.p gasConstant (f.T:ℝ) c (deriv f.residual c) := by
  have hr : ((gasConstant : ℚ) : ℝ) = gasConstant := by norm_num [gasConstant]
  simp only [P, rt, Rat.cast_mul, hr, LeanSAFT.TH02.Formula.p, LeanSAFT.TH02.Formula.z]
  ring

/-- A conservative check for the entire density range up to the liquid window. -/
def physical (f : Spec) (limit : ℚ) :=
  decide (1 ≤ f.m ∧ 0 < f.σ ∧ 0 < f.ε ∧ 0 ≤ f.εAB ∧ 0 ≤ f.κ ∧ 0 < f.T ∧
    PC.packing 4 f.m (limit * numberScale) f.σ < 1)

noncomputable def packing (f : Spec) (c : ℝ) :=
  PC.packing Real.pi (f.m:ℝ) (c * numberScale)
    (Original.diameter f.rule (f.m:ℝ) f.σ f.ε f.T)

theorem packing_ok {f : Spec} {limit : ℚ} (h : f.physical limit)
    {c : ℝ} (hc : 0 < c) (hle : c ≤ limit) :
    0 < f.packing c ∧ f.packing c < 1 := by
  obtain ⟨hm,hs,he,_,_,ht,cap⟩ := of_decide_eq_true h
  have m : 1 ≤ (f.m:ℝ) := by exact_mod_cast hm
  have s : 0 < (f.σ:ℝ) := by exact_mod_cast hs
  have a : 0 < (f.m:ℝ) := lt_of_lt_of_le zero_lt_one m
  have n : 0 < (numberScale:ℝ) := by norm_num [numberScale]
  obtain ⟨hd,hu⟩ := Original.diameter_bounds f.rule m s
    (show 0 < (f.ε:ℝ) by exact_mod_cast he) (show 0 < (f.T:ℝ) by exact_mod_cast ht)
  have cap' : PC.packing 4 (f.m:ℝ) ((limit:ℝ) * numberScale) f.σ < 1 := by
    unfold PC.packing numberScale at cap ⊢
    have bound := (Rat.cast_lt (K := ℝ)).mpr cap
    push_cast at bound
    exact bound
  unfold packing PC.packing
  refine ⟨by positivity,lt_of_le_of_lt ?_ cap'⟩
  unfold PC.packing
  have hl := hc.trans_le hle
  have hp := Real.pi_lt_four.le
  gcongr

local infixl:65 " +ᵥ₂ " => Raw.add
local infixl:65 " -ᵥ₂ " => Raw.sub
local infixl:70 " *ᵥ₂ " => Raw.mul
local infixl:70 " /ᵥ₂ " => Raw.div
local infixr:80 " ^ᵥ₂ " => Raw.pow
local prefix:75 " -ᵥ₂ " => Raw.neg

def jet (f : Spec) (U : Inputs) : Raw :=
  let m := Raw.q f.m
  let σ := Raw.q f.σ
  let ε := Raw.q f.ε
  let T := Raw.q f.T
  let t := T /ᵥ₂ ε
  let b := (Raw.q 0.0010477) +ᵥ₂ (Raw.q (Original.correction f.rule)) *ᵥ₂ (m -ᵥ₂ (Raw.q 1)) /ᵥ₂ m
  let d := σ *ᵥ₂ (((Raw.q 1) +ᵥ₂ (Raw.q 0.2977) *ᵥ₂ t) /ᵥ₂ ((Raw.q 1) +ᵥ₂ (Raw.q 0.33163) *ᵥ₂ t +ᵥ₂ b *ᵥ₂ t ^ᵥ₂ 2))
  let ρ := Raw.density U *ᵥ₂ ((Raw.q 602214076) /ᵥ₂ (Raw.q 1000000000000000))
  let η := Raw.packing Raw.pi m ρ d
  let r := (Raw.q 6) /ᵥ₂ Raw.sqrt (Raw.q 2) /ᵥ₂ Raw.pi *ᵥ₂ η
  let g := Raw.contact η
  let k := ρ *ᵥ₂ d ^ᵥ₂ 3 *ᵥ₂ g *ᵥ₂ Raw.q f.κ *ᵥ₂ (Raw.ex (Raw.q f.εAB /ᵥ₂ T) -ᵥ₂ (Raw.q 1))
  let a := r *ᵥ₂ Raw.polynomial r (-ᵥ₂ (Raw.q 8.5959)) (-ᵥ₂ (Raw.q 4.5424)) (-ᵥ₂ (Raw.q 2.1268)) (Raw.q 10.285)
  let j := r *ᵥ₂ Raw.polynomial r (-ᵥ₂ (Raw.q 1.9075)) (Raw.q 9.9724) (-ᵥ₂ (Raw.q 22.216)) (Raw.q 15.904)
  let u := ε /ᵥ₂ T
  Raw.spheres m η +ᵥ₂ m *ᵥ₂ (u *ᵥ₂ (a +ᵥ₂ u *ᵥ₂ j)) +ᵥ₂ ((Raw.q 1) -ᵥ₂ m) *ᵥ₂ Raw.ln g +ᵥ₂ Raw.association k

noncomputable section
local infixl:65 " +ᵥ₁ " => V.add
local infixl:65 " -ᵥ₁ " => V.sub
local infixl:70 " *ᵥ₁ " => V.mul
local infixl:70 " /ᵥ₁ " => V.div
local infixr:80 " ^ᵥ₁ " => V.pow
local prefix:75 " -ᵥ₁ " => V.neg

private def k0_0010477 (U : Inputs) := V.literal U 0.0010477 (x := 0.0010477) (by norm_num)
private def k1 (U : Inputs) := V.literal U 1 (x := 1) (by norm_num)
private def k0_2977 (U : Inputs) := V.literal U 0.2977 (x := 0.2977) (by norm_num)
private def k0_33163 (U : Inputs) := V.literal U 0.33163 (x := 0.33163) (by norm_num)
private def k602214076 (U : Inputs) := V.literal U 602214076 (x := 602214076) (by norm_num)
private def k1000000000000000 (U : Inputs) := V.literal U 1000000000000000 (x := 1000000000000000) (by norm_num)
private def k6 (U : Inputs) := V.literal U 6 (x := 6) (by norm_num)
private def k2 (U : Inputs) := V.literal U 2 (x := 2) (by norm_num)
private def k8_5959 (U : Inputs) := V.literal U 8.5959 (x := 8.5959) (by norm_num)
private def k4_5424 (U : Inputs) := V.literal U 4.5424 (x := 4.5424) (by norm_num)
private def k2_1268 (U : Inputs) := V.literal U 2.1268 (x := 2.1268) (by norm_num)
private def k10_285 (U : Inputs) := V.literal U 10.285 (x := 10.285) (by norm_num)
private def k1_9075 (U : Inputs) := V.literal U 1.9075 (x := 1.9075) (by norm_num)
private def k9_9724 (U : Inputs) := V.literal U 9.9724 (x := 9.9724) (by norm_num)
private def k22_216 (U : Inputs) := V.literal U 22.216 (x := 22.216) (by norm_num)
private def k15_904 (U : Inputs) := V.literal U 15.904 (x := 15.904) (by norm_num)

private def corr (U : Inputs) (r : Original.DiameterRule) :=
  V.literal U (Original.correction r) (x := Original.correction r)
    (by cases r <;> norm_num [Original.correction])

def checked (f : Spec) (U : Inputs) : V U (fun _ c => f.residual c) :=
  let m := V.q U f.m
  let σ := V.q U f.σ
  let ε := V.q U f.ε
  let T := V.q U f.T
  let t := T /ᵥ₁ ε
  let b := (k0_0010477 U) +ᵥ₁ (corr U f.rule) *ᵥ₁ (m -ᵥ₁ (k1 U)) /ᵥ₁ m
  let d := σ *ᵥ₁ (((k1 U) +ᵥ₁ (k0_2977 U) *ᵥ₁ t) /ᵥ₁ ((k1 U) +ᵥ₁ (k0_33163 U) *ᵥ₁ t +ᵥ₁ b *ᵥ₁ t ^ᵥ₁ 2))
  let ρ := V.density U *ᵥ₁ ((k602214076 U) /ᵥ₁ (k1000000000000000 U))
  let η := Check.packing (V.pi U) m ρ d
  let r := (k6 U) /ᵥ₁ V.sqrt (k2 U) /ᵥ₁ (V.pi U) *ᵥ₁ η
  let g := Check.contact η
  let k := ρ *ᵥ₁ d ^ᵥ₁ 3 *ᵥ₁ g *ᵥ₁ V.q U f.κ *ᵥ₁ (V.ex (V.q U f.εAB /ᵥ₁ T) -ᵥ₁ (k1 U))
  let a := r *ᵥ₁ Check.polynomial r (-ᵥ₁ (k8_5959 U)) (-ᵥ₁ (k4_5424 U)) (-ᵥ₁ (k2_1268 U)) (k10_285 U)
  let j := r *ᵥ₁ Check.polynomial r (-ᵥ₁ (k1_9075 U)) (k9_9724 U) (-ᵥ₁ (k22_216 U)) (k15_904 U)
  let u := ε /ᵥ₁ T
  Check.spheres m η +ᵥ₁ m *ᵥ₁ (u *ᵥ₁ (a +ᵥ₁ u *ᵥ₁ j)) +ᵥ₁ ((k1 U) -ᵥ₁ m) *ᵥ₁ V.ln g +ᵥ₁ Check.association k

theorem read_eq (f : Spec) (U : Inputs) : (f.checked U).read = f.jet U := by
  simp only [checked, jet]
  simp
  rfl
end

def input (x : I) : Inputs := ⟨x.var,J.const (I.pt 0)⟩

def pj (f : Spec) (u : Inputs) :=
  (u.c.mul (J.const (I.pt f.rt))).mul
    ((J.const (I.pt 1)).add (u.c.mul (f.jet u).b))

variable {f : Spec}
theorem along {x : I} (ok : (f.jet (input x)).ok) :
    Slope x (f.pj (input x)).t f.P ∧
    ∀ t, x.Mem t → (f.pj (input x)).v.Mem (f.P t) ∧
      (f.jet (input x)).a.v.Mem (f.residual t) ∧ DifferentiableAt ℝ f.residual t := by
  let U := input x
  have he := f.read_eq U
  rw [← he] at ok
  obtain ⟨g,hg⟩ := (f.checked U).sound ok (fun _ => 0) (fun t => t)
  let p := fun t => t * (f.rt:ℝ) * (1 + t * g t)
  have aux (t : ℝ) (ht : x.Mem t) :
      f.P t = p t ∧ (f.pj U).Tracks p t ∧
      (f.jet U).a.v.Mem (f.residual t) ∧ DifferentiableAt ℝ f.residual t := by
    have hc := I.variable_ok ht
    have hd : U.d.Tracks (fun _ => 0) t := J.fixed (by simpa using I.mem_pt 0)
    obtain ⟨h,a,b⟩ := hg t hd hc
    refine ⟨by unfold P; rw [h.deriv],?_,by rw [← he]; exact a.1,h.differentiableAt⟩
    unfold pj
    rw [← he]
    have one : (J.const (I.pt 1)).Tracks (fun _ => 1) t :=
      J.fixed (by simpa using I.mem_pt 1)
    exact (hc.mul (J.fixed (I.mem_pt _))).mul (one.add (hc.mul b))
  refine ⟨Slope.make (g := p) (fun t ht => ⟨(aux t ht).1,(aux t ht).2.1.2⟩),?_⟩
  intro t ht
  obtain ⟨e,a,b,h⟩ := aux t ht
  rw [e]
  exact ⟨a.1,b,h⟩

theorem potential_deriv {c : ℝ} (hc : 0 < c) (ht : 0 < (f.rt:ℝ))
    (ha : DifferentiableAt ℝ f.residual c) (q : ℝ) :
    HasDerivAt (potential f.rt f.A q) ((f.P c - q) / ((f.rt:ℝ) * c ^ 2)) c := by
  have h := ((Real.hasDerivAt_log hc.ne').fun_add ha.hasDerivAt).fun_add
    ((hasDerivAt_const c q).div ((hasDerivAt_id' c).const_mul (f.rt:ℝ)) (mul_pos ht hc).ne')
  convert h using 1 <;> first | rfl | (unfold P; field_simp; ring)
end Spec

structure Window where
  c : ℚ
  x : I

namespace Window
open Slope

def bounds (w : Window) (f : Spec) : Bounds :=
  let u := Spec.input (I.pt w.c)
  let z := Spec.input w.x
  ⟨(f.pj u).v,(f.jet u).a.v,(f.pj z).t,(f.jet u).ok && (f.jet z).ok⟩

variable {w : Window} {f : Spec}
structure Sound (w : Window) (f : Spec) (b : Bounds) : Prop where
  p : b.p.Mem (f.P w.c)
  r : b.r.Mem (f.residual w.c)
  slope : Slope w.x b.slope f.P
  diff : ∀ c, w.x.Mem c → DifferentiableAt ℝ f.residual c

theorem sound (ok : (w.bounds f).ok) : w.Sound f (w.bounds f) := by
  simp only [bounds,Bool.and_eq_true_iff] at ok
  have pt := (Spec.along (f := f) (x := I.pt w.c) ok.1).2 _ (I.mem_pt w.c)
  have dens := Spec.along (f := f) (x := w.x) ok.2
  exact ⟨pt.1,pt.2.1,dens.1,fun c hc => (dens.2 c hc).2.2⟩

def den (w : Window) (f : Spec) := (I.pt f.rt).mul (w.x.mul w.x)
def den0 (w : Window) (f : Spec) := (I.pt f.rt).mul (I.pt w.c)
def pred (w : Window) (b : Bounds) (x : I) := shift b.p b.slope x w.c
def gp (w : Window) (f : Spec) (b : Bounds) (q : ℚ) :=
  ((w.pred b w.x).sub (I.pt q)).mul (w.den f).inv
def gb (w : Window) (f : Spec) (b : Bounds) (q : ℚ) :=
  let a := ((I.pt w.c).ln.add b.r).add ((I.pt q).mul (w.den0 f).inv)
  shift a (w.gp f b q) w.x w.c

def valid (w : Window) (f : Spec) (b : Bounds) (p : I) :=
  b.ok && decide (0 < w.x.lo ∧ w.x.lo ≤ w.c ∧ w.c ≤ w.x.hi ∧
    0 < b.slope.lo ∧ b.slope.lo ≤ b.slope.hi) &&
  (w.pred b (I.pt w.x.lo)).lt (I.pt p.lo) &&
  (I.pt p.hi).lt (w.pred b (I.pt w.x.hi)) &&
  (I.pt w.c).lnOK && (w.den f).nz && (w.den0 f).nz

def ordered (w : Window) (f : Spec) (b : Bounds) (q : ℚ) :=
  decide ((w.gp f b q).lo ≤ (w.gp f b q).hi)

theorem certify {p : I} (ht : 0 < (f.rt:ℝ))
    (ok : w.valid f (w.bounds f) p) :
    ∃ h : Branch f.P p.lo p.hi w.x.lo w.x.hi,
      GibbsDerivativeOn f.rt f.P f.A w.x.lo w.x.hi ∧
      ∀ q : ℚ, p.Mem q → w.ordered f (w.bounds f) q →
        (w.gb f (w.bounds f) q).Mem (h.gibbs f.rt f.A q) := by
  let b := w.bounds f
  simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hb,hl,h1,h2,hm,hs⟩,lo⟩,hi⟩,hlog⟩,hn⟩,hn0⟩ := ok
  have H : w.Sound f b := sound hb
  have hc : w.x.Mem w.c := ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hle := hc.1.trans hc.2
  have en {a : ℝ} {z : I} (ha : w.x.Mem a) (hz : z.Mem a) :
      (w.pred b z).Mem (f.P a) := H.slope.move hc ha H.p hz hs
  have br : Branch f.P p.lo p.hi w.x.lo w.x.hi :=
    ⟨by exact_mod_cast hl,hle,H.slope.cont,H.slope.mono hm,
     I.sep (en ⟨le_rfl,hle⟩ (I.mem_pt _)) (I.mem_pt _) lo,
     I.sep (I.mem_pt _) (en ⟨hle,le_rfl⟩ (I.mem_pt _)) hi⟩
  have G : GibbsDerivativeOn f.rt f.P f.A w.x.lo w.x.hi :=
    fun q a ha => Spec.potential_deriv (I.pos ha hl) ht (H.diff a ha) q
  refine ⟨br,G,?_⟩
  intro q hq ho
  let g := potential f.rt f.A q
  have gs : Slope w.x (w.gp f b q) g := by
    apply Slope.make (g := g)
    intro a ha
    have den : (w.den f).Mem ((f.rt:ℝ)*a^2) := by
      rw [pow_two]
      exact (I.mem_pt _).mul (ha.mul ha)
    refine ⟨rfl,_,?_,G q a ha⟩
    rw [div_eq_mul_inv]
    exact ((en ha ha).sub (I.mem_pt q)).mul (den.inv hn).1
  have den0 : (w.den0 f).Mem ((f.rt:ℝ)*w.c) := (I.mem_pt _).mul (I.mem_pt _)
  have m := (((I.mem_pt w.c).ln hlog).1.add H.r).add
    ((I.mem_pt q).mul (den0.inv hn0).1)
  rw [← div_eq_mul_inv] at m
  have hr : w.x.Mem (br.density q) := (br.density_spec hq).1
  exact gs.move hc hr m hr (of_decide_eq_true ho)
end Window

structure Box where
  p : I
  v : Window
  l : Window

namespace Box
def check (s : Box) (f : Spec) :=
  let a := s.v.bounds f
  let b := s.l.bounds f
  f.physical s.l.x.hi && decide (0 < f.rt ∧ 0 < s.p.lo ∧ s.p.lo ≤ s.p.hi ∧ s.v.x.hi < s.l.x.lo) &&
    s.v.valid f a s.p && s.l.valid f b s.p &&
    s.v.ordered f a s.p.lo && s.v.ordered f a s.p.hi &&
    s.l.ordered f b s.p.lo && s.l.ordered f b s.p.hi &&
    (s.v.gb f a s.p.lo).lt (s.l.gb f b s.p.lo) &&
    (s.l.gb f b s.p.hi).lt (s.v.gb f a s.p.hi)

/-- Equal pressure and equal molar Gibbs energy in the stated windows. -/
def Coexists (s : Box) (f : Spec) (z : State) : Prop :=
  s.p.Mem z.p ∧ s.v.x.Mem z.v ∧ s.l.x.Mem z.l ∧
  f.P z.v = z.p ∧ f.P z.l = z.p ∧
  potential f.rt f.A z.p z.v = potential f.rt f.A z.p z.l

def StableBranches (s : Box) (f : Spec) : Prop :=
  0 < (s.p.lo:ℝ) ∧ 0 < (s.v.x.lo:ℝ) ∧ (s.v.x.hi:ℝ) < s.l.x.lo ∧
  StrictMonoOn f.P s.v.x.set ∧ StrictMonoOn f.P s.l.x.set ∧
  (∀ c, 0 < c → c ≤ (s.l.x.hi:ℝ) → 0 < f.packing c ∧ f.packing c < 1) ∧
  ∃! z, s.Coexists f z

theorem certified {s : Box} {f : Spec}
    (ok : s.check f) : s.StableBranches f := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpck,ht,hp,hord,hsep⟩,av⟩,al⟩,v0⟩,v1⟩,l0⟩,l1⟩,lo⟩,hi⟩ := ok
  have t : 0 < (f.rt:ℝ) := by exact_mod_cast ht
  have ord : (s.p.lo:ℝ) ≤ s.p.hi := by exact_mod_cast hord
  have sep : (s.v.x.hi:ℝ) < s.l.x.lo := by exact_mod_cast hsep
  obtain ⟨v,vg,vm⟩ := Window.certify t av
  obtain ⟨l,lg,lm⟩ := Window.certify t al
  have h0 : s.p.Mem s.p.lo := ⟨le_rfl,ord⟩
  have h1 : s.p.Mem s.p.hi := ⟨ord,le_rfl⟩
  obtain ⟨q,⟨hq,a,ha,b,hb,pa,pb,eq⟩,unique⟩ :=
    existsUnique_coexistence v l vg lg t ord sep
      (I.sep (vm _ h0 v0) (lm _ h0 l0) lo)
      (I.sep (lm _ h1 l1) (vm _ h1 v1) hi)
  refine ⟨by exact_mod_cast hp,v.density_pos,sep,v.strictMonoOn,l.strictMonoOn,
    fun _ hc hl => Spec.packing_ok hpck hc hl,⟨q,a,b⟩,⟨hq,ha,hb,pa,pb,eq⟩,?_⟩
  rintro ⟨r,x,y⟩ ⟨hr,hx,hy,px,py,hg⟩
  have ep : r = q := unique r ⟨hr,x,hx,y,hy,px,py,hg⟩
  have ex : x = a := v.strictMonoOn.injOn hx ha (px.trans (ep.trans pa.symm))
  have ey : y = b := l.strictMonoOn.injOn hy hb (py.trans (ep.trans pb.symm))
  rw [ep,ex,ey]
end Box

namespace Examples

-- Clapeyron 0.6.26 database/SAFT/ogSAFT, no refitting between rules.
def butane (rule : Original.DiameterRule) : Spec := ⟨rule,2.163,3.784,214,0,0,320⟩
def ethanol (rule : Original.DiameterRule) : Spec := ⟨rule,1.522,3.668,263.72,2616.52,0.012,310.5⟩

-- Pressure (Pa), vapor and liquid molar densities (mol/m³).
def butanePaper : Box :=
  ⟨⟨489739.22,489739.23⟩,⟨200.90284847,⟨200.90284,200.90286⟩⟩,
    ⟨10008.03295111,⟨10008.03294,10008.03296⟩⟩⟩

def ethanolPaper : Box :=
  ⟨⟨15373.21,15373.22⟩,⟨6.01638821,⟨6.01638,6.01640⟩⟩,
    ⟨18901.78786465,⟨18901.78785,18901.78788⟩⟩⟩

def butaneJulia : Box :=
  ⟨⟨461042.50,461042.52⟩,⟨189.13076387,⟨189.13075,189.13078⟩⟩,
    ⟨9421.60318397,⟨9421.60317,9421.60320⟩⟩⟩

def ethanolJulia : Box :=
  ⟨⟨14980.88,14980.89⟩,⟨5.86284859,⟨5.86284,5.86286⟩⟩,
    ⟨18419.40984396,⟨18419.40983,18419.40986⟩⟩⟩

theorem butane_chapman : butanePaper.StableBranches (butane .chapman1990) :=
  Box.certified (by native_decide)

theorem ethanol_chapman : ethanolPaper.StableBranches (ethanol .chapman1990) :=
  Box.certified (by native_decide)

theorem butane_clapeyron : butaneJulia.StableBranches (butane .clapeyron) :=
  Box.certified (by native_decide)

theorem ethanol_clapeyron : ethanolJulia.StableBranches (ethanol .clapeyron) :=
  Box.certified (by native_decide)

end Examples
end OriginalCheck
