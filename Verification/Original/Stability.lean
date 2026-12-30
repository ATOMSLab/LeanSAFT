import Verification.Original.Saturation
import Verification.Mie.Global
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite density cover for original SAFT

Specialize the Mie compact-minimum argument to a fixed isotherm. Outside
the two increasing branches every tile either excludes the target pressure
or puts the trial potential above a common separating value. No count of
the unstable roots is assumed. The open packing pole is handled separately.
-/
namespace OriginalCheck.Finite
open MieCheck Coexistence Set Topology
open MieCheck.Global (mid cover cover_ok strict)

def den (f : Spec) (x : I) := (I.pt f.rt).mul x
def value (f : Spec) (x p : I) :=
  (x.ln.add (f.jet (Spec.input x)).a.v).add (p.mul (den f x).inv)
def valid (f : Spec) (x : I) :=
  (f.jet (Spec.input x)).ok && x.lnOK && (den f x).nz

variable {f : Spec} {s : Box} {p c : ℝ} {x q : I} {g : ℚ} {up : Bool}

theorem value_mem (ok : valid f x) (hc : x.Mem c) (hp : q.Mem p) :
    (value f x q).Mem (potential f.rt f.A p c) := by
  simp only [valid,Bool.and_eq_true_iff] at ok
  have hm := ((Spec.along ok.1.1).2 c hc).2.1
  have hn := (I.mem_pt f.rt).mul hc
  unfold potential Spec.A
  rw [div_eq_mul_inv]
  exact ((hc.ln ok.1.2).1.add hm).add (hp.mul (hn.inv ok.2).1)

def high (f : Spec) (s : Box) (limit : ℚ) (w : Window) (b : Bounds) :=
  (I.pt w.c).lnOK && (w.den f).nz && (w.den0 f).nz &&
    w.ordered f b s.p.lo && (I.pt limit).lt (w.gb f b s.p.lo)

def wing (f : Spec) (s : Box) (limit : ℚ) (up : Bool) (x : I) :=
  let w : Window := ⟨mid x,x⟩
  let b := w.bounds f
  b.ok && decide (b.slope.lo ≤ b.slope.hi) &&
    ((if up then s.p.lt (w.pred b x) else (w.pred b x).lt s.p) || high f s limit w b)

def inc (f : Spec) (x : I) :=
  let u := Spec.input x
  (f.jet u).ok && decide (0 < (f.pj u).t.lo)

structure Scan where
  v : ℚ
  split : ℚ
  a : ℚ
  b : ℚ
  cap : ℚ
  limit : ℚ

def scan (f : Spec) (s : Box) (r : Scan) :=
  decide (0 < f.rt ∧ 0 < s.v.x.lo ∧ s.v.x.hi ≤ r.v ∧
    r.v ≤ r.split ∧ r.split ≤ r.a ∧ r.a ≤ s.l.x.lo ∧
    s.l.x.hi ≤ r.b ∧ r.b ≤ r.cap) &&
  valid f s.v.x && (value f s.v.x s.p).lt (I.pt r.limit) &&
  valid f (I.pt r.cap) && (I.pt r.limit).lt (value f (I.pt r.cap) s.p) &&
  cover (inc f) 15 ⟨0,r.v⟩ &&
  cover (wing f s r.limit true) 15 ⟨r.v,r.split⟩ &&
  cover (wing f s r.limit false) 15 ⟨r.split,r.a⟩ &&
  cover (inc f) 15 ⟨r.a,r.b⟩ &&
  cover (wing f s r.limit true) 15 ⟨r.b,r.cap⟩

/-- Pressure increases across a cover if it increases on each closed tile. -/
theorem inc_mono {n : ℕ} (ok : cover (inc f) n x) :
    StrictMonoOn f.P x.set := by
  have leaf (z : I) (h : inc f z) : StrictMonoOn f.P z.set := by
    simp only [inc,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact (Spec.along h.1).1.mono h.2
  induction n generalizing x with
  | zero => exact leaf x ok
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with h|⟨a,b⟩
    · exact leaf x h
    intro u hu v hv huv
    rcases le_or_gt v (mid x:ℝ) with l|l
    · exact ih a ⟨hu.1,huv.le.trans l⟩ ⟨hv.1,l⟩ huv
    rcases le_or_gt (mid x:ℝ) u with r|r
    · exact ih b ⟨r,hu.2⟩ ⟨l.le,hv.2⟩ huv
    exact (ih a ⟨hu.1,r.le⟩ ⟨hu.1.trans r.le,le_rfl⟩ r).trans
      (ih b ⟨le_rfl,l.le.trans hv.2⟩ ⟨l.le,hv.2⟩ l)

def Outside (f : Spec) (p : ℝ) (g : ℚ) (c : ℝ) : Prop :=
  DifferentiableAt ℝ f.residual c ∧
  (f.P c ≠ p ∨ (g:ℝ) < potential f.rt f.A p c)

theorem wing_ok (hp : s.p.Mem p) (rt : 0 < (f.rt:ℝ))
    (ok : wing f s g up x) (hc : x.Mem c) (hx : 0 < (x.lo:ℝ)) :
    Outside f p g c := by
  let w : Window := ⟨mid x,x⟩
  let b := w.bounds f
  simp only [wing,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hb,hs⟩,test⟩ := ok
  have H : w.Sound f b := Window.sound hb
  have hm : x.Mem (mid x) := by
    simp only [I.Mem,mid,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
    constructor <;> linarith only [hc.1,hc.2]
  have pr (z : ℝ) (hz : x.Mem z) : (w.pred b x).Mem (f.P z) :=
    H.slope.move hm hz H.p hz hs
  refine ⟨H.diff c hc,?_⟩
  rcases test with sign | high
  · left
    cases up
    · exact (strict (pr c hc) hp sign).ne
    · exact (strict hp (pr c hc) sign).ne'
  right
  simp only [OriginalCheck.Finite.high,Bool.and_eq_true_iff] at high
  obtain ⟨⟨⟨⟨hl,hn⟩,hn0⟩,ho⟩,hg⟩ := high
  let q := s.p.lo
  have gs : Slope x (w.gp f b q) (potential f.rt f.A q) := by
    apply Slope.make (g := potential f.rt f.A q)
    intro z hz
    have den : (w.den f).Mem ((f.rt:ℝ)*z^2) := by
      rw [pow_two]
      exact (I.mem_pt _).mul (hz.mul hz)
    refine ⟨rfl,_,?_,Spec.potential_deriv (hx.trans_le hz.1) rt (H.diff z hz) q⟩
    rw [div_eq_mul_inv]
    exact ((pr z hz).sub (I.mem_pt q)).mul (den.inv hn).1
  have dn : (w.den0 f).Mem ((f.rt:ℝ)*w.c) := (I.mem_pt _).mul (I.mem_pt _)
  have m := (((I.mem_pt w.c).ln hl).1.add H.r).add ((I.mem_pt q).mul (dn.inv hn0).1)
  rw [← div_eq_mul_inv] at m
  have h : (w.gb f b q).Mem (potential f.rt f.A q c) :=
    gs.move hm hc m hc (of_decide_eq_true ho)
  exact (strict (I.mem_pt g) h hg).trans_le
    (add_le_add le_rfl (div_le_div_of_nonneg_right hp.1 (mul_pos rt (hx.trans_le hc.1)).le))

theorem wings {n : ℕ} (hp : s.p.Mem p) (rt : 0 < (f.rt:ℝ))
    (ok : cover (wing f s g up) n x) (hx : 0 < (x.lo:ℝ)) :
    ∀ c, x.Mem c → Outside f p g c := by
  induction n generalizing x with
  | zero => exact fun _ hc => wing_ok hp rt ok hc hx
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with h|⟨a,b⟩
    · exact fun _ hc => wing_ok hp rt h hc hx
    intro z hz
    rcases le_total z (mid x:ℝ) with l|r
    · exact ih a hx z ⟨hz.1,l⟩
    have hm : 0 < (mid x:ℝ) := by
      simp only [mid,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
      linarith only [hx,hz.1,hz.2]
    exact ih b hm z ⟨r,hz.2⟩

def Restricted (f : Spec) (z : State) (cap : ℚ) : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ cap →
    potential f.rt f.A z.p z.v ≤ potential f.rt f.A z.p c ∧
    potential f.rt f.A z.p z.l ≤ potential f.rt f.A z.p c

theorem smooth {f : Spec} {x : I} {n : ℕ}
    (ok : cover (inc f) n x) : ∀ c, x.Mem c → DifferentiableAt ℝ f.residual c := by
  refine cover_ok (P := fun c => DifferentiableAt ℝ f.residual c) ?_ ok
  intro a ha c hc
  exact ((Spec.along (Bool.and_eq_true_iff.mp ha).1).2 c hc).2.2

set_option maxHeartbeats 800000 in
theorem restricted {f : Spec} {s : Box} {z : State} {r : Scan}
    (ok : scan f s r) (hz : s.Coexists f z) :
    Restricted f z r.cap := by
  simp only [scan,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hv,h1,h2,h3,h4,h5,h6⟩,vv⟩,vu⟩,vc⟩,cl⟩,i⟩,j⟩,k⟩,m⟩,n⟩ := ok
  let G := potential f.rt f.A z.p
  have rt : 0 < (f.rt:ℝ) := by exact_mod_cast ht
  have vp := I.pos hz.2.1 hv
  have v : z.v ≤ (r.v:ℝ) := hz.2.1.2.trans (by exact_mod_cast h1)
  have vs : (r.v:ℝ) ≤ r.split := by exact_mod_cast h2
  have sa : (r.split:ℝ) ≤ r.a := by exact_mod_cast h3
  have al : (r.a:ℝ) ≤ z.l := le_trans (by exact_mod_cast h4) hz.2.2.1.1
  have lb : z.l ≤ (r.b:ℝ) := hz.2.2.1.2.trans (by exact_mod_cast h5)
  have bc : (r.b:ℝ) ≤ r.cap := by exact_mod_cast h6
  have pv := vp.trans_le v
  have ps := pv.trans_le vs
  have pb := (((ps.trans_le sa).trans_le al).trans_le lb)
  have gj := wings hz.1 rt j pv
  have gk := wings hz.1 rt k ps
  have gn := wings hz.1 rt n pb
  have tiny : G z.v < r.limit := strict (value_mem vv hz.2.1 hz.1) (I.mem_pt _) vu
  have top : (r.limit:ℝ) < G r.cap :=
    strict (I.mem_pt _) (value_mem vc (I.mem_pt _) hz.1) cl
  have cases' (u : ℝ) (pu : 0 < u) (cu : u ≤ r.cap) :
      DifferentiableAt ℝ f.residual u ∧ (f.P u = z.p → G z.v ≤ G u) := by
    have out (h : Outside f z.p r.limit u) :
        DifferentiableAt ℝ f.residual u ∧ (f.P u = z.p → G z.v ≤ G u) :=
      ⟨h.1,fun e => (tiny.trans (h.2.resolve_left (not_not.mpr e))).le⟩
    rcases le_total u (r.v:ℝ) with a|a
    · have p0 : ((0:ℚ):ℝ) ≤ u := by simpa using pu.le
      have pv0 : ((0:ℚ):ℝ) ≤ z.v := by simpa using vp.le
      refine ⟨smooth i u ⟨p0,a⟩,fun e => ?_⟩
      have eq : u = z.v := (inc_mono i).injOn ⟨p0,a⟩ ⟨pv0,v⟩ (e.trans hz.2.2.2.1.symm)
      exact (congrArg G eq.symm).le
    rcases le_total u (r.split:ℝ) with b|b
    · exact out (gj u ⟨a,b⟩)
    rcases le_total u (r.a:ℝ) with c|c
    · exact out (gk u ⟨b,c⟩)
    rcases le_total u (r.b:ℝ) with e|e
    · refine ⟨smooth m u ⟨c,e⟩,fun h => ?_⟩
      have eq : u = z.l := (inc_mono m).injOn ⟨c,e⟩ ⟨al,lb⟩ (h.trans hz.2.2.2.2.1.symm)
      exact (hz.2.2.2.2.2.trans (congrArg G eq.symm)).le
    exact out (gn u ⟨e,cu⟩)
  have dg (u : ℝ) (hu : 0 < u) (hc : u ≤ r.cap) :
      HasDerivAt G ((f.P u - z.p) / ((f.rt:ℝ)*u^2)) u :=
    Spec.potential_deriv hu rt (cases' u hu hc).1 z.p
  have vmax := v.trans (vs.trans (sa.trans (al.trans (lb.trans bc))))
  intro c pos bound
  let a := min c z.v
  have pa : 0 < a := lt_min pos vp
  have av : a ≤ z.v := min_le_right ..
  have ac : a ≤ c := min_le_left ..
  have leftMin : G z.v ≤ G a := by
    have ct : ContinuousOn G (Icc a z.v) :=
      fun u hu => (dg u (pa.trans_le hu.1) (hu.2.trans vmax)).continuousAt.continuousWithinAt
    have anti : AntitoneOn G (Icc a z.v) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ct
      · intro u hu
        rw [interior_Icc] at hu
        exact (dg u (pa.trans hu.1) (hu.2.le.trans vmax)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h := pa.trans hu.1
        rw [(dg u h (hu.2.le.trans vmax)).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        rw [← hz.2.2.2.1]
        exact sub_nonpos.mpr ((inc_mono i) ⟨by simpa using h.le,hu.2.le.trans v⟩
          ⟨by simpa using vp.le,v⟩ hu.2).le
    exact anti ⟨le_rfl,av⟩ ⟨av,le_rfl⟩ av
  have ct : ContinuousOn G (Icc a (r.cap:ℝ)) :=
    fun u hu => (dg u (pa.trans_le hu.1) hu.2).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨c,ac,bound⟩ ct
  have best : G z.v ≤ G u := by
    rcases hu.1.eq_or_lt with e|e
    · exact leftMin.trans_eq (congrArg G e)
    rcases hu.2.eq_or_lt with b|b
    · exact (tiny.trans top).le.trans_eq (congrArg G b.symm)
    have hloc : IsLocalMin G u := hm.isLocalMin (Icc_mem_nhds e b)
    have root := hloc.hasDerivAt_eq_zero (dg u (pa.trans e) hu.2)
    exact (cases' u (pa.trans e) hu.2).2
      (sub_eq_zero.mp ((div_eq_zero_iff.mp root).resolve_right (by have := pa.trans e; positivity)))
  have b := best.trans (hm (show c ∈ Icc a (r.cap:ℝ) from ⟨ac,bound⟩))
  exact ⟨b,hz.2.2.2.2.2.symm.le.trans b⟩
end OriginalCheck.Finite

/-!
# Open packing endpoint for original SAFT

For η ≥ 6/7 put w = 1/(1−η). The hard-sphere term contributes at least
m w². Both dispersion polynomials admit simple bounds at r ≥ 1.
Logarithmic bounds on the contact and the reciprocal free-site fraction
control the chain and association terms without a cutoff below η = 1.
-/
namespace OriginalCheck.Tail
open LeanSAFT.Pure

theorem log_bound {w : ℝ} (hw : 0 < w) : Real.log w ≤ 1 + w/4 := by
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have b := Real.log_le_sub_one_of_pos (show 0 < w / 2^2 by positivity)
  rw [Real.log_div hw.ne' (by norm_num), Real.log_pow] at b
  norm_num at b
  linarith

theorem site_bound {w k : ℝ} (hw : 7 ≤ w) (hk : 0 ≤ k) (hu : k ≤ 500*w^3) :
    -24 - 3*w/2 ≤ association k := by
  let X := siteFraction Real.sqrt k
  obtain ⟨hx,h1,he⟩ := siteFraction_spec hk
  change X + k*X^2 = 1 at he
  change 0 < X at hx
  change X ≤ 1 at h1
  have hw0 : 0 < w := by linarith
  have h3 := one_le_pow₀ (show 1 ≤ w by linarith) (n := 3)
  have ha : 1 ≤ (1+k)*X := by
    nlinarith [mul_le_mul_of_nonneg_left (show X^2 ≤ X by nlinarith) hk]
  have hb : 1/X ≤ (8*w)^3 := by
    apply (div_le_iff₀ hx).mpr
    exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have hc := Real.log_le_log (by positivity) hb
  rw [one_div,Real.log_inv,Real.log_pow, Real.log_mul (by norm_num) hw0.ne'] at hc
  norm_num at hc
  change -24 - 3*w/2 ≤ 2*Real.log X-X+1
  linarith [log_bound hw0, log_bound (show (0:ℝ) < 8 by norm_num)]

theorem disp_bound {r u : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) (ht : u ≤ 1) :
    -6 ≤ Original.dispersion r u := by
  have h := sub_nonneg.mpr hr
  have a : -6 ≤ r * (-8.5959 + r * (-4.5424 + r * (-2.1268 + r * 10.285))) := by
    generalize he : r - 1 = x at h
    rw [show r = 1+x by linarith]
    ring_nf
    linarith [pow_nonneg h 2, pow_nonneg h 3, pow_nonneg h 4]
  have b : 0 ≤ r * (-1.9075 + r * (9.9724 + r * (-22.216 + r * 15.904))) := by
    generalize he : r - 1 = x at h
    rw [show r = 1+x by linarith]
    ring_nf
    linarith [pow_nonneg h 2, pow_nonneg h 3, pow_nonneg h 4]
  unfold Original.dispersion
  apply le_trans (b := u * (-6)) (by linarith)
  exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg a (mul_nonneg hu b)) hu

theorem pole {m y u B : ℝ} (hm : 3/2 ≤ m) (hm' : m ≤ 3)
    (hy : 6/7 ≤ y) (hy' : y < 1) (hu : 0 ≤ u) (ht : u ≤ 1)
    (hb : 0 ≤ B) (hb' : B ≤ 500) :
    10 ≤ PC.spheres m y + m * Original.dispersion (6 / Real.sqrt 2 / Real.pi * y) u +
      (1-m)*Real.log (PC.contact y) + association (B * PC.contact y) := by
  let w := 1/(1-y)
  have h : 0 < 1-y := by linarith
  have hw : 7 ≤ w := (le_div_iff₀ h).mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hg : 0 < PC.contact y := div_pos (by linarith) (pow_pos h 3)
  have hg' : PC.contact y ≤ w^3 := by
    unfold w PC.contact
    rw [div_pow,one_pow]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlog := Real.log_le_log hg hg'
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have ch : -6 - 3*w/2 ≤ (1-m)*Real.log (PC.contact y) := by
    have l : Real.log (PC.contact y) ≤ 3*(1+w/4) := by linarith [log_bound hw0]
    nlinarith [mul_le_mul_of_nonpos_left l (show 1-m ≤ 0 by linarith),
      mul_le_mul_of_nonneg_right hm' hw0.le]
  have hs : m*w^2 ≤ PC.spheres m y := by
    unfold PC.spheres w
    rw [div_pow,one_pow]
    exact mul_le_mul le_rfl (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
      (by positivity) (by linarith)
  have ha := site_bound hw (mul_nonneg hb hg.le)
    (mul_le_mul hb' hg' hg.le (by norm_num))
  have hr : 1 ≤ 6 / Real.sqrt 2 / Real.pi * y := by
    have sq : Real.sqrt 2 ≤ 3/2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have pp : Real.pi ≤ 16/5 := Real.pi_lt_d2.le.trans (by norm_num)
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos,div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
    nlinarith [mul_le_mul pp sq (Real.sqrt_nonneg _) (by norm_num)]
  have hd := mul_le_mul_of_nonneg_left (disp_bound hr hu ht) (show 0 ≤ m by linarith)
  have aux := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ w^2 - 6 by nlinarith)
  nlinarith only [hs,ha,ch,hd,aux,sq_nonneg (w-7),hw]

end OriginalCheck.Tail

/-!
# Global minimizers of the original-SAFT isotherms

The admissible set is every positive density with η < 1. No assumption
about a density cutoff, number of roots or convergence of a solver.
-/
namespace OriginalCheck
open LeanSAFT.Pure MieCheck Coexistence

/-- Sufficient hypotheses for joining a finite certificate to the open pole. -/
structure Join (f : Spec) (r : Finite.Scan) : Prop where
  m : 3/2 ≤ (f.m:ℝ)
  upper : (f.m:ℝ) ≤ 3
  σ : 0 < (f.σ:ℝ)
  ε : 0 < (f.ε:ℝ)
  t : (f.ε:ℝ) ≤ f.T
  e0 : 0 ≤ (f.εAB:ℝ)
  e1 : (f.εAB:ℝ) ≤ 9 * f.T
  k0 : 0 ≤ (f.κ:ℝ)
  k1 : (f.κ:ℝ) ≤ 0.012
  cap : 1 ≤ (r.cap:ℝ)
  limit : (r.limit:ℝ) ≤ 10
  packed : 6/7 ≤ f.packing r.cap

theorem bond_bound {q m κ x : ℝ} (hq : 0 ≤ q) (hm : 3/2 ≤ m)
    (hy : Real.pi / 6 * q * m < 1)
    (hk : 0 ≤ κ) (hk' : κ ≤ 0.012) (hx : 0 ≤ x) (hx' : x ≤ 9) :
    0 ≤ q * κ * (Real.exp x - 1) ∧ q * κ * (Real.exp x - 1) ≤ 500 := by
  have hq' : q ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (show 1/2 ≤ Real.pi / 6 by linarith [Real.pi_gt_three]) hq
    nlinarith [mul_le_mul h hm (by positivity) (by positivity)]
  have l := Real.one_le_exp_iff.mpr hx
  have u : Real.exp x ≤ 3^9 := by
    apply (Real.exp_le_exp.mpr hx').trans
    rw [show (9:ℝ) = (9:ℕ)* (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr l), ?_⟩
  have b := mul_le_mul hq' hk' hk (by norm_num)
  exact (mul_le_mul b (show Real.exp x - 1 ≤ 3^9 - 1 by linarith only [u]) (sub_nonneg.mpr l) (by norm_num)).trans
    (by norm_num)

theorem above {f : Spec} {r : Finite.Scan} (h : Join f r) {c p : ℝ}
    (hc : (r.cap:ℝ) ≤ c) (hy : f.packing c < 1)
    (hp : 0 < p) (hrt : 0 < (f.rt:ℝ)) :
    (r.limit:ℝ) ≤ potential f.rt f.A p c := by
  let d := Original.diameter f.rule (f.m:ℝ) f.σ f.ε f.T
  let q := c * (numberScale:ℝ) * d^3
  let B := q * f.κ * (Real.exp (f.εAB / (f.T:ℝ)) - 1)
  have ht := h.ε.trans_le h.t
  have hm : 1 ≤ (f.m:ℝ) := by linarith [h.m]
  have hd : 0 < d := (Original.diameter_bounds f.rule hm h.σ h.ε ht).1
  have hm0 : 0 < (f.m:ℝ) := by linarith
  have h1 := h.cap.trans hc
  have h0 : 0 < c := zero_lt_one.trans_le h1
  have hn : 0 < (numberScale:ℝ) := by norm_num [numberScale]
  have low : 6/7 ≤ f.packing c := by
    apply h.packed.trans
    unfold Spec.packing PC.packing
    dsimp [d] at hd
    gcongr
  have eq : Real.pi / 6 * q * f.m = f.packing c := by
    unfold Spec.packing PC.packing q d
    ring
  have b : 0 ≤ B ∧ B ≤ 500 := bond_bound (by unfold q; positivity)
    h.m (eq.trans_lt hy) h.k0 h.k1 (div_nonneg h.e0 ht.le) ((div_le_iff₀ ht).mpr h.e1)
  have a := Tail.pole h.m h.upper low hy (div_pos h.ε ht).le
    ((div_le_one ht).mpr h.t) b.1 b.2
  have res : 10 ≤ f.residual c := by
    have bk : B * PC.contact (f.packing c) =
        q * PC.contact (f.packing c) * f.κ * (Real.exp (f.εAB / (f.T:ℝ)) - 1) := by
      unfold B
      ring
    rw [bk] at a
    exact a
  exact h.limit.trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (Real.log_nonneg h1) res) (div_pos hp (mul_pos hrt h0)).le)

def Minimizes (f : Spec) (z : State) : Prop :=
  ∀ c : ℝ, 0 < c → f.packing c < 1 →
    potential f.rt f.A z.p z.v ≤ potential f.rt f.A z.p c ∧
    potential f.rt f.A z.p z.l ≤ potential f.rt f.A z.p c

def Global (f : Spec) (s : Box) : Prop :=
  s.StableBranches f ∧ ∀ z, s.Coexists f z → Minimizes f z

theorem combine {f : Spec} {r : Finite.Scan} {s : Box} (sat : s.StableBranches f)
    (ok : Finite.scan f s r) (h : Join f r) : Global f s := by
  refine ⟨sat, ?_⟩
  intro z hz c hc hy
  rcases le_total c (r.cap:ℝ) with l|l
  · exact Finite.restricted ok hz c hc l
  simp only [Finite.scan,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,_⟩,vv⟩,vu⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  have b := MieCheck.Global.strict (Finite.value_mem vv hz.2.1 hz.1) (I.mem_pt _) vu
  have g := b.le.trans (above h l hy (sat.1.trans_le hz.1.1) (by exact_mod_cast ht))
  exact ⟨g,hz.2.2.2.2.2.symm.le.trans g⟩

end OriginalCheck

namespace OriginalCheck.Examples
open OriginalCheck.Finite LeanSAFT.Pure

def bPaper : Scan := ⟨400,2400,9600,10500,27580,6.25⟩
def bJulia : Scan := ⟨400,2400,9000,9900,25965,6.25⟩
def ePaper : Scan := ⟨20,1300,18100,19500,40850,2.85⟩
def eJulia : Scan := ⟨20,1300,17800,19100,39810,2.85⟩

private theorem cap_ok {f : Spec} {r : Finite.Scan}
    (h : 6/7 ≤ PC.packing (3.14:ℝ) f.m ((r.cap:ℝ)*numberScale)
      (Original.diameter f.rule f.m f.σ f.ε f.T))
    (hm : 1 ≤ (f.m:ℝ)) (hs : 0 < (f.σ:ℝ)) (he : 0 < (f.ε:ℝ))
    (ht : 0 < (f.T:ℝ)) (hc : 0 < (r.cap:ℝ)) : 6/7 ≤ f.packing r.cap := by
  have hd := (Original.diameter_bounds f.rule hm hs he ht).1
  have hn : 0 < (numberScale:ℝ) := by norm_num [numberScale]
  have m0 : 0 < (f.m:ℝ) := by linarith
  apply h.trans
  unfold Spec.packing PC.packing
  gcongr
  exact Real.pi_gt_d2.le

theorem butane_chapman_global : Global (butane .chapman1990) butanePaper := by
  apply combine (r := bPaper) butane_chapman (by native_decide)
  constructor
  all_goals try apply cap_ok
  all_goals norm_num [butane,bPaper,PC.packing,numberScale,Original.diameter,Original.correction]

theorem butane_clapeyron_global : Global (butane .clapeyron) butaneJulia := by
  apply combine (r := bJulia) butane_clapeyron (by native_decide)
  constructor
  all_goals try apply cap_ok
  all_goals norm_num [butane,bJulia,PC.packing,numberScale,Original.diameter,Original.correction]

theorem ethanol_chapman_global : Global (ethanol .chapman1990) ethanolPaper := by
  apply combine (r := ePaper) ethanol_chapman (by native_decide)
  constructor
  all_goals try apply cap_ok
  all_goals norm_num [ethanol,ePaper,PC.packing,numberScale,Original.diameter,Original.correction]

theorem ethanol_clapeyron_global : Global (ethanol .clapeyron) ethanolJulia := by
  apply combine (r := eJulia) ethanol_clapeyron (by native_decide)
  constructor
  all_goals try apply cap_ok
  all_goals norm_num [ethanol,eJulia,PC.packing,numberScale,Original.diameter,Original.correction]

end OriginalCheck.Examples
