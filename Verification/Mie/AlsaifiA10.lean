import Verification.Mie.PackingRoots

/-!
# The literal Eq. A.10 control

Alsaifi et al., DOI 10.1021/acs.iecr.8b04656, Appendix A, p. K.
Change only the additive first-order dispersion in A.9. The contact
function in A.5 is kept fixed, as are the diameter, units, fluid
parameters and all other terms. Compare Six.six_exact_densities.
-/
namespace MieCheck.A10
open LeanSAFT LeanSAFT.Pure Set Filter Topology Isobar Examples Six

noncomputable section
open LeanSAFT.Pure.Mie

def corr (z x l : ℝ) : ℝ :=
  let i := -(x^(3-l) - 1) / (l-3)
  let j := -(x^(4-l) * (l-3) - x^(3-l) * (l-4) - 1) / ((l-3)*(l-4))
  let b := ((1-z/2)*i - z*(z+1)*4.5*j)
  b

def delta (m x u a r z : ℝ) : ℝ :=
  let C := prefactor r a
  m*12*z*C*u*((1-x^a)*corr z x a+(1+x^r)*corr z x r)

/-- Eqs. A.13 and A.14 in units of ε. The effective packing polynomial
is the one used by the original Mie model. -/
def bTerm (z x l : ℝ) := 12*z*(corr z x l/(1-z)^3)
def sTerm (z l : ℝ) :=
  let y := 1/l
  let c1 := polynomial y 0.81096 1.7888 (-37.578) 92.284
  let c2 := polynomial y 1.0205 (-19.341) 151.26 (-463.50)
  let c3 := polynomial y (-1.9057) 22.845 (-228.14) 973.92
  let c4 := polynomial y 1.0885 (-6.1962) 106.98 (-677.64)
  let e := z * polynomial z c1 c2 c3 c4
  12*z*(-(1 - e/2) / ((1-e)^3 * (l-3)))

/-- The two B terms are unweighted and both have a plus sign. -/
def printed (z x a r : ℝ) :=
  prefactor r a * (x^a*sTerm z a + bTerm z x a - x^r*sTerm z r + bTerm z x r)

def original (z x a r : ℝ) :=
  12*z*prefactor r a*((Mie.integral z x a).1-(Mie.integral z x r).1)

theorem splitMoment (z x l : ℝ) :
    12*z*(Mie.integral z x l).1 = x^l*(sTerm z l+bTerm z x l) := by
  have aux (v t h b : ℝ) : t*(v*(h+b)) = v*(t*h+t*b) := by ring
  exact aux _ _ _ _

theorem difference (m x u a r z : ℝ) :
    m*u*(printed z x a r - original z x a r) = delta m x u a r z / (1-z)^3 := by
  have old : original z x a r =
      prefactor r a * (x^a*(sTerm z a+bTerm z x a)-x^r*(sTerm z r+bTerm z x r)) := by
    rw [← splitMoment,← splitMoment]
    unfold original
    ring
  rw [old]
  unfold printed bTerm delta
  dsimp only
  ring

def D (d z : ℝ) := delta octane.m ((octane.bh.σ:ℝ)/d)
    ((octane.bh.e:ℝ)/octane.bh.T) ((6:ℚ):ℝ) octane.bh.p z

/-- Substitute A.10 in the energy before taking any pressure derivative. -/
def energy (d c : ℝ) :=
  let x := (octane.bh.σ:ℝ)/d
  let u := (octane.bh.e:ℝ)/octane.bh.T
  let z := c*k octane d
  octane.residual d c + (octane.m:ℝ)*u*
    (printed z x ((6:ℚ):ℝ) octane.bh.p - original z x ((6:ℚ):ℝ) octane.bh.p)

def pressure (d c : ℝ) := c * (octane.rt:ℝ) * (1+c*deriv (energy d) c)

def shifted (d : ℝ) (b p e : ℝ → ℝ) (z : ℝ) :=
  aFun d b p z + z*z*(3*D d z + (1-z)*e z)
def F₁ (d : ℝ) := shifted d (deriv (B octane d)) (deriv (P octane d)) (deriv (D d))
def F₂ (d : ℝ) := gFun d (deriv (P octane d)) (deriv (N octane d))

theorem rebuild {d c : ℝ} (hd : (band octane).Mem d) (hz : c*k octane d < 1) :
    energy d c = reconstruct octane.m (fun t => B octane d t+D d t)
      (P octane d) (N octane d) (c*k octane d) + association (0:ℝ) := by
  have hk := k_pos hd
  have h := Six.residual octane rfl (I.pos hd (by decide +kernel)) hk hz
  rw [mul_div_cancel_right₀ _ hk.ne'] at h
  unfold energy
  dsimp only
  rw [difference,h]
  unfold reconstruct
  dsimp only
  rw [add_div]
  unfold D
  ring

private theorem algebra (m z b p n db dp dn e de k T : ℝ) (hz : z < 1)
    (hk : 0 < k) (ht : 0 < T) :
    W z p * (A m (k*(101325/T)) z b p db dp + z*z*(3*e+(1-z)*de)) +
      G m z p n dp dn =
    W z p * (1-z)^4 * k / T *
      (z/k*T*(1+z/k*(rate m z (b+e) p n (db+de) dp dn*k))-101325) := by
  have hs := sub_pos.mpr hz
  have hw : 0 < W z p := by unfold W; positivity
  unfold A G rate
  dsimp only
  field_simp
  ring

theorem criterionA {d z : ℝ} (hd : (band octane).Mem d) (hz : z < 1)
    (hb : DifferentiableAt ℝ (B octane d) z) (hp : DifferentiableAt ℝ (P octane d) z)
    (hn : DifferentiableAt ℝ (N octane d) z) (he : DifferentiableAt ℝ (D d) z) :
    W z (P octane d z)*F₁ d z + F₂ d z = 0 ↔ pressure d (z/k octane d) = 101325 := by
  have hk := k_pos hd
  have ht : 0 < (octane.rt:ℝ) := by exact_mod_cast (show 0 < octane.rt by decide +kernel)
  let c := z/k octane d
  have h0 : c*k octane d = z := div_mul_cancel₀ _ hk.ne'
  have h1 := (hasDerivAt_id' c).mul_const (k octane d)
  rw [one_mul] at h1
  have h2 := deriv_reconstruct (octane.m:ℝ) hz
    (hb.hasDerivAt.fun_add he.hasDerivAt) hp.hasDerivAt hn.hasDerivAt
  have h3 := (h2.comp_of_eq c h1 h0.symm).add_const (association (0:ℝ))
  have dr := h3.congr_of_eventuallyEq (f₁:=energy d) (by
    filter_upwards [h1.continuousAt.eventually (gt_mem_nhds (h0.trans_lt hz))] with y hy
    exact rebuild hd hy)
  unfold pressure F₁ F₂ shifted aFun gFun goal
  rw [dr.deriv,algebra _ _ _ _ _ _ _ _ _ _ _ _ hz hk ht]
  have hw : 0 < W z (P octane d z) := by unfold W; have := sub_pos.mpr hz; positivity
  rw [mul_eq_zero, or_iff_right (by have := sub_pos.mpr hz; positivity),sub_eq_zero]

end

noncomputable section
namespace Exact
open Check
variable {U : Inputs}
local infixl:65 " +ᵥ₁ " => V.add
local infixl:65 " -ᵥ₁ " => V.sub
local infixl:70 " *ᵥ₁ " => V.mul
local infixl:70 " /ᵥ₁ " => V.div
local infixr:80 " ^ᵥ₁ " => V.pow
local prefix:75 " -ᵥ₁ " => V.neg
private def k3 (U : Inputs) := V.literal U 3 (x := 3) (by norm_num)
private def k1 (U : Inputs) := V.literal U 1 (x := 1) (by norm_num)
private def k4 (U : Inputs) := V.literal U 4 (x := 4) (by norm_num)
private def k2 (U : Inputs) := V.literal U 2 (x := 2) (by norm_num)
private def k4_5 (U : Inputs) := V.literal U 4.5 (x := 4.5) (by norm_num)
private def k12 (U : Inputs) := V.literal U 12 (x := 12) (by norm_num)

def corr {v0 v1 v2 : F} (z : V U v0) (x : V U v1) (l : V U v2) :
    V U (fun d t => corr (v0 d t) (v1 d t) (v2 d t)) :=
  let i := -ᵥ₁ (V.rp x ((k3 U) -ᵥ₁ l) -ᵥ₁ (k1 U)) /ᵥ₁ (l -ᵥ₁ (k3 U))
  let j := -ᵥ₁ (V.rp x ((k4 U) -ᵥ₁ l) *ᵥ₁ (l -ᵥ₁ (k3 U)) -ᵥ₁ V.rp x ((k3 U) -ᵥ₁ l) *ᵥ₁ (l -ᵥ₁ (k4 U)) -ᵥ₁ (k1 U)) /ᵥ₁ ((l -ᵥ₁ (k3 U)) *ᵥ₁ (l -ᵥ₁ (k4 U)))
  let b := (((k1 U) -ᵥ₁ z /ᵥ₁ (k2 U)) *ᵥ₁ i -ᵥ₁ z *ᵥ₁ (z +ᵥ₁ (k1 U)) *ᵥ₁ (k4_5 U) *ᵥ₁ j)
  b

def delta {v0 v1 v2 v3 v4 v5 : F} (m : V U v0) (x : V U v1) (u : V U v2) (a : V U v3) (r : V U v4) (z : V U v5) :
    V U (fun d t => delta (v0 d t) (v1 d t) (v2 d t) (v3 d t) (v4 d t) (v5 d t)) :=
  let C := prefactor r a
  m *ᵥ₁ (k12 U) *ᵥ₁ z *ᵥ₁ C *ᵥ₁ u *ᵥ₁ (((k1 U) -ᵥ₁ V.rp x a) *ᵥ₁ corr z x a +ᵥ₁ ((k1 U) +ᵥ₁ V.rp x r) *ᵥ₁ corr z x r)

end Exact
end

section
namespace Num
open Raw
local infixl:65 " +ᵥ₂ " => Raw.add
local infixl:65 " -ᵥ₂ " => Raw.sub
local infixl:70 " *ᵥ₂ " => Raw.mul
local infixl:70 " /ᵥ₂ " => Raw.div
local infixr:80 " ^ᵥ₂ " => Raw.pow
local prefix:75 " -ᵥ₂ " => Raw.neg

@[inline] def corr (z : Raw) (x : Raw) (l : Raw) :
    Raw :=
  let i := -ᵥ₂ (Raw.rp x ((q 3) -ᵥ₂ l) -ᵥ₂ (q 1)) /ᵥ₂ (l -ᵥ₂ (q 3))
  let j := -ᵥ₂ (Raw.rp x ((q 4) -ᵥ₂ l) *ᵥ₂ (l -ᵥ₂ (q 3)) -ᵥ₂ Raw.rp x ((q 3) -ᵥ₂ l) *ᵥ₂ (l -ᵥ₂ (q 4)) -ᵥ₂ (q 1)) /ᵥ₂ ((l -ᵥ₂ (q 3)) *ᵥ₂ (l -ᵥ₂ (q 4)))
  let b := (((q 1) -ᵥ₂ z /ᵥ₂ (q 2)) *ᵥ₂ i -ᵥ₂ z *ᵥ₂ (z +ᵥ₂ (q 1)) *ᵥ₂ (q 4.5) *ᵥ₂ j)
  b

@[inline] def delta (m : Raw) (x : Raw) (u : Raw) (a : Raw) (r : Raw) (z : Raw) :
    Raw :=
  let C := prefactor r a
  m *ᵥ₂ (q 12) *ᵥ₂ z *ᵥ₂ C *ᵥ₂ u *ᵥ₂ (((q 1) -ᵥ₂ Raw.rp x a) *ᵥ₂ corr z x a +ᵥ₂ ((q 1) +ᵥ₂ Raw.rp x r) *ᵥ₂ corr z x r)

end Num
end

variable {d z : ℝ} {x : I}

theorem read_delta {U : Inputs} {m x u a r z : F}
    (M : V U m) (X : V U x) (H : V U u) (A : V U a) (R : V U r) (Z : V U z) :
    (Exact.delta M X H A R Z).read = Num.delta M.read X.read H.read A.read R.read Z.read := by
  dsimp only [Exact.delta, Num.delta, Exact.corr, Num.corr]
  simp
  rfl

def extra (x : I) :=
  Num.delta (Raw.q octane.m) ((Raw.q octane.bh.σ).div (Raw.fixed (band octane)))
    ((Raw.q octane.bh.e).div (Raw.q octane.bh.T)) (Raw.q 6) (Raw.q octane.bh.p)
    (Raw.density (input x))

theorem extra_ok (hd : (band octane).Mem d) (h : (extra x).ok) :
    Valid x (extra x) (D d) := by
  let u := input x
  let y := Exact.delta (V.q u octane.m) ((V.q u octane.bh.σ).div (V.diameter u))
    ((V.q u octane.bh.e).div (V.q u octane.bh.T)) (V.q u 6) (V.q u octane.bh.p)
    (V.density u)
  have he : y.read = extra x := read_delta ..
  rw [← he] at h ⊢
  exact valid y h hd

local infixl:65 " +₁ " => J.add
local infixl:70 " *₁ " => J.mul

/-- Retain the verified contact and add only the derivative of the change
in the first perturbation term to the regular pressure coefficient. -/
def box (x : I) : Data :=
  let w := Six.data x
  let e := extra x
  let a := w.f +₁ x.var *₁ x.var *₁ (cj 3 *₁ e.a +₁ w.s *₁ e.b)
  {w with f := a, ok := w.ok && e.ok}

def Facts (d : ℝ) (x : I) : Prop :=
  ∃ a g : ℝ → ℝ, ∀ z, x.Mem z →
    F₁ d z = a z ∧ F₂ d z = g z ∧
    (box x).f.Tracks a z ∧ (box x).g.Tracks g z ∧
    (box x).p.Tracks (P octane d) z ∧ (box x).s.Tracks (fun t => 1-t) z ∧
    (z < 1 → (W z (P octane d z)*F₁ d z + F₂ d z = 0 ↔ pressure d (z/k octane d) = 101325))

set_option maxHeartbeats 1000000 in
theorem facts (hd : (band octane).Mem d) (ok : (box x).ok) : Facts d x := by
  change ((Six.data x).ok && (extra x).ok) = true at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨b,p,n,h⟩ := data_ok hd ok.1
  obtain ⟨e,he⟩ := extra_ok hd ok.2
  refine ⟨shifted d b p e,gFun d p n,?_⟩
  intro z hz
  obtain ⟨db,dp,dn,ha,hg,hp,hs⟩ := h z hz
  obtain ⟨de,hv,ht⟩ := he z hz
  have three : (cj 3).Tracks (fun _ => 3) z := J.fixed (by simpa using I.mem_pt 3)
  have t := I.variable_ok hz
  refine ⟨?_,?_,ha.add ((t.mul t).mul ((three.mul hv).add (hs.mul ht))),hg,hp,hs,
    fun h₁ => criterionA hd h₁ db.differentiableAt dp.differentiableAt dn.differentiableAt
      de.differentiableAt⟩
  · unfold F₁ shifted aFun
    rw [db.deriv,dp.deriv,de.deriv]
  · unfold F₂ gFun
    rw [dp.deriv,dn.deriv]

/-- Near the seventh root, compare p with s³ log(-G/(s³ A)).
In the last interval use exp(u) ≥ u+1, so no log at the pole is needed. -/
def logBox (w : Data) : J × Bool :=
  let t := w.s *₁ w.s *₁ w.s
  let v := t *₁ w.f
  let r := w.g.neg *₁ v.inv
  (js w.p (t *₁ r.ln), w.ok && v.v.nz && r.v.lnOK && r.v.nz)

def evaluate (logMode : Bool) (w : Data) := if logMode then logBox w else w.eval

def finish (x : I) :=
  let w := box x
  w.ok && decide (0 < w.f.v.lo ∧ 0 < ((w.p *₁ w.f +₁ w.g).v.lo))

def noZero (x : I) :=
  let d := box x
  uniform d || (d.eval.2 && (d.eval.1.v.nz ||
    (let m := (box (I.pt (Global.mid x))).eval
     m.2 && decide (x.lo ≤ x.hi ∧ d.eval.1.t.lo ≤ d.eval.1.t.hi) &&
       (Slope.shift m.1.v d.eval.1.t x (Global.mid x)).nz)))

def stepTest (logMode up : Bool) (x : I) :=
  let e := evaluate logMode (box x)
  e.2 && (if up then decide (0 < e.1.t.lo) else decide (e.1.t.hi < 0))

def isolate (logMode up : Bool) (x : I) :=
  let e := evaluate logMode (box x)
  let a := evaluate logMode (box (I.pt x.lo))
  let b := evaluate logMode (box (I.pt x.hi))
  e.2 && Global.cover (stepTest logMode up) 5 x && a.2 && b.2 && decide (x.lo < x.hi ∧
    ((a.1.v.hi < 0 ∧ 0 < b.1.v.lo) ∨ (b.1.v.hi < 0 ∧ 0 < a.1.v.lo)))

noncomputable def test (mode : Bool) (z p a g : ℝ) :=
  let t := (1-z)*(1-z)*(1-z)
  if mode then p - t*Real.log (-g*(t*a)⁻¹) else W z p*a+g

noncomputable def value (mode : Bool) (d z : ℝ) :=
  test mode z (P octane d z) (F₁ d z) (F₂ d z)

theorem log_iff (p a g : ℝ) (hz : z < 1)
    (hne : (1-z)*(1-z)*(1-z)*a ≠ 0)
    (hp : 0 < -g*((1-z)*(1-z)*(1-z)*a)⁻¹) :
    test true z p a g = 0 ↔ W z p*a+g = 0 := by
  let t := (1-z)*(1-z)*(1-z)
  have ht : 0 < t := by unfold t; have := sub_pos.mpr hz; positivity
  change p - t*Real.log (-g*(t*a)⁻¹) = 0 ↔ t*Real.exp (p/t)*a+g = 0
  rw [sub_eq_zero,mul_comm t (Real.log _),← div_eq_iff ht.ne',
    ← Real.exp_eq_exp,Real.exp_log hp,← div_eq_mul_inv,eq_div_iff hne]
  change Real.exp (p/t)*(t*a) = -g ↔ t*Real.exp (p/t)*a+g = 0
  constructor <;> intro h <;> linarith

variable {mode : Bool}

theorem eval_valid {w : Data} (ok : (evaluate mode w).2) : w.ok := by
  cases mode <;> simp only [evaluate,logBox,Data.eval,Bool.and_eq_true,ite_true,
    Bool.false_eq_true,ite_false] at ok <;> tauto

theorem test_ok {w : Data} {a g p : ℝ → ℝ} (ok : (evaluate mode w).2)
    (ha : w.f.Tracks a z) (hg : w.g.Tracks g z) (hp : w.p.Tracks p z)
    (hs : w.s.Tracks (fun t => 1-t) z) :
    (evaluate mode w).1.Tracks (fun t => test mode t (p t) (a t) (g t)) z ∧
    (z < 1 → (test mode z (p z) (a z) (g z) = 0 ↔ W z (p z)*a z+g z = 0)) := by
  cases mode with
  | false => exact ⟨Six.eval_tracks ok ha hg hp hs,fun _ => Iff.rfl⟩
  | true =>
    simp only [evaluate,ite_true,logBox,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨_,hv⟩,hl⟩,hn⟩ := ok
    have ht := (hs.mul hs).mul hs
    have v := ht.mul ha
    have r := hg.neg.mul (v.inv hv)
    exact ⟨subJ hp (ht.mul (r.ln hl hn)),fun hz =>
      log_iff _ _ _ hz (v.1.inv hv).2 (r.1.ln hl).2⟩

theorem path (hd : (band octane).Mem d) (ok : (evaluate mode (box x)).2) :
    Slope x (evaluate mode (box x)).1.t (value mode d) ∧
    ∀ z, x.Mem z → (evaluate mode (box x)).1.v.Mem (value mode d z) ∧
      (z < 1 → (value mode d z = 0 ↔ pressure d (z/k octane d) = 101325)) := by
  obtain ⟨a,g,h⟩ := facts hd (eval_valid ok)
  let v := fun t => test mode t (P octane d t) (a t) (g t)
  have H (z : ℝ) (hz : x.Mem z) : value mode d z = v z ∧
      (evaluate mode (box x)).1.Tracks v z ∧
      (z < 1 → (value mode d z = 0 ↔ pressure d (z/k octane d) = 101325)) := by
    obtain ⟨ea,eg,ha,hg,hp,hs,eq⟩ := h z hz
    obtain ⟨tr,et⟩ := test_ok ok ha hg hp hs
    refine ⟨by unfold value; rw [ea,eg],tr,?_⟩
    intro lt
    rw [← eq lt,value,ea,eg]
    exact et lt
  refine ⟨Slope.make (g:=v) (fun t ht => ⟨(H t ht).1,(H t ht).2.1.2⟩),?_⟩
  intro t ht
  exact ⟨by rw [(H t ht).1]; exact (H t ht).2.1.1,(H t ht).2.2⟩

theorem tail_positive (p a g : ℝ) (hz : z < 1) (ha : 0 < a)
    (h : 0 < p*a+g) : 0 < W z p*a+g := by
  let t := (1-z)*(1-z)*(1-z)
  have ht : 0 < t := by unfold t; have := sub_pos.mpr hz; positivity
  have hw : p ≤ W z p := by
    change p ≤ t*Real.exp (p/t)
    rw [mul_comm,← div_le_iff₀ ht]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  exact h.trans_le (add_le_add_left (mul_le_mul_of_nonneg_right hw ha.le) _)

theorem finish_ok (hd : (band octane).Mem d) (ok : finish x)
    (hx : x.Mem z) (hz : z < 1) : pressure d (z/k octane d) ≠ 101325 := by
  simp only [finish,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,g,h⟩ := facts hd ok.1
  obtain ⟨ea,eg,ha,hg,hp,_,eq⟩ := h z hx
  rw [ne_eq,← eq hz,ea,eg]
  exact (tail_positive _ _ _ hz (I.pos ha.1 ok.2.1) (I.pos ((hp.mul ha).add hg).1 ok.2.2)).ne'

theorem noZero_ok (hd : (band octane).Mem d) (ok : noZero x)
    (hx : x.Mem z) (hz : z < 1) : pressure d (z/k octane d) ≠ 101325 := by
  simp only [noZero,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with h | ⟨e,m⟩
  · simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,g,q⟩ := facts hd h.1
    obtain ⟨ea,eg,ha,hg,_,_,eq⟩ := q z hx
    have hW : 0 < W z (P octane d z) := by unfold W; have := sub_pos.mpr hz; positivity
    rw [ne_eq,← eq hz,ea,eg]
    rcases h.2 with ⟨u,v⟩|⟨u,v⟩
    · exact (add_neg (mul_neg_of_pos_of_neg hW (ha.1.2.trans_lt (by exact_mod_cast u)))
        (hg.1.2.trans_lt (by exact_mod_cast v))).ne
    exact (add_pos (mul_pos hW (I.pos ha.1 u)) (I.pos hg.1 v)).ne'
  obtain ⟨s,h⟩ := path (mode:=false) (x:=x) hd e
  rw [ne_eq,← (h z hx).2 hz]
  rcases m with h₁|⟨⟨h₂,ord,ord'⟩,h₃⟩
  · exact ((h z hx).1.inv h₁).2
  have ha : x.Mem (Global.mid x) := by
    constructor
    · exact_mod_cast (show x.lo ≤ Global.mid x by unfold Global.mid; linarith)
    · exact_mod_cast (show Global.mid x ≤ x.hi by unfold Global.mid; linarith)
  have hm := ((path (mode:=false) (x:=I.pt (Global.mid x)) hd h₂).2 _ (I.mem_pt (Global.mid x))).1
  exact ((s.move ha hx hm hx ord').inv h₃).2

def cells (d : ℝ) (x : I) :=
  {z : ℝ | z ∈ Ioc (x.lo:ℝ) (x.hi:ℝ) ∧ z < 1 ∧ pressure d (z/k octane d) = 101325}

def Tally (d : ℝ) (x : I) (n : ℕ) :=
  (cells d x).Finite ∧ (cells d x).ncard = n

theorem empty_ok (hd : (band octane).Mem d) {depth : ℕ} {check : I → Bool}
    (correct : ∀ {u : ℝ} {w : I}, (band octane).Mem d → check w → w.Mem u → u < 1 →
      pressure d (u / k octane d) ≠ 101325)
    (ok : Global.cover check depth x) : Tally d x 0 := by
  have he : cells d x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz,lt,e⟩
    exact Global.cover_ok (P:=fun u => u < 1 → pressure d (u/k octane d) ≠ 101325)
      (fun _ h _ hu => correct hd h hu) ok z ⟨hz.1.le,hz.2⟩ lt e
  simp [Tally,he]

noncomputable def direct (mode up : Bool) (d t : ℝ) := if up then value mode d t else -value mode d t

theorem step_ok {up : Bool} (hd : (band octane).Mem d) (h : stepTest mode up x) :
    StrictMonoOn (direct mode up d) x.set := by
  simp only [stepTest,Bool.and_eq_true] at h
  have hs := (path hd h.1).1
  cases up with
  | true => exact hs.mono (of_decide_eq_true h.2)
  | false =>
    have hn : (evaluate mode (box x)).1.t.hi < 0 := of_decide_eq_true h.2
    intro a ha b hb lt
    obtain ⟨v,hv,e⟩ := hs.sec a b ha hb lt.ne
    have hv' : v < 0 := hv.2.trans_lt (by exact_mod_cast hn)
    exact neg_lt_neg (sub_neg.mp (e.trans_lt (mul_neg_of_neg_of_pos hv' (sub_pos.mpr lt))))

open Global (mid left right cover)

theorem strict_on {up : Bool} {n : ℕ} (hd : (band octane).Mem d)
    (h : cover (stepTest mode up) n x) : StrictMonoOn (direct mode up d) x.set := by
  induction n generalizing x with
  | zero => exact step_ok hd h
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨a,b⟩
    · exact step_ok hd h
    exact glue (ih a) (ih b)

theorem isolate_ok {up : Bool} (hd : (band octane).Mem d) (ok : isolate mode up x) (top : x.hi < 1) :
    Tally d x 1 := by
  simp only [isolate,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,hr⟩,ha⟩,hb⟩,lt,ends⟩ := ok
  have hs := (path hd h).1
  have hl := ((path hd ha).2 _ (I.mem_pt x.lo)).1
  have hu := ((path hd hb).2 _ (I.mem_pt x.hi)).1
  have hle : (x.lo:ℝ) ≤ x.hi := by exact_mod_cast lt.le
  have aux : ∃ c ∈ Icc (x.lo:ℝ) (x.hi:ℝ), value mode d c = 0 ∧ value mode d x.lo ≠ 0 := by
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · have h₁ : value mode d x.lo < 0 := hl.2.trans_lt (by exact_mod_cast a)
      have h₂ : 0 < value mode d x.hi := I.pos hu b
      obtain ⟨c,hc,e⟩ := intermediate_value_Icc hle hs.cont ⟨h₁.le,h₂.le⟩
      exact ⟨c,hc,e,h₁.ne⟩
    · have h₁ : value mode d x.hi < 0 := hu.2.trans_lt (by exact_mod_cast a)
      have h₂ : 0 < value mode d x.lo := I.pos hl b
      obtain ⟨c,hc,e⟩ := intermediate_value_Icc' hle hs.cont ⟨h₁.le,h₂.le⟩
      exact ⟨c,hc,e,h₂.ne'⟩
  obtain ⟨c,hc,e,ne⟩ := aux
  have hpath := (path hd h).2
  have he : cells d x = {c} := by
    ext y
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hy,lt',ey⟩
      have h' : x.Mem y := ⟨hy.1.le,hy.2⟩
      have y0 := ((hpath y h').2 lt').mpr ey
      apply (strict_on hd hr).injOn h' hc
      simp only [direct,y0,e]
    · intro hyc
      subst y
      have l : c < 1 := hc.2.trans_lt (by exact_mod_cast top)
      exact ⟨⟨lt_of_le_of_ne hc.1 (fun eq => ne (eq.symm ▸ e)),hc.2⟩,l,
        ((hpath c hc).2 l).mp e⟩
  simp [Tally,he]

theorem appendTally {l m h : ℚ} {a b : ℕ} (lo : l ≤ m) (hi : m ≤ h)
    (ha : Tally d ⟨l,m⟩ a) (hb : Tally d ⟨m,h⟩ b) : Tally d ⟨l,h⟩ (a+b) := by
  have e : cells d ⟨l,h⟩ = cells d ⟨l,m⟩ ∪ cells d ⟨m,h⟩ := by
    have l' : (l:ℝ) ≤ m := by exact_mod_cast lo
    have h' : (m:ℝ) ≤ h := by exact_mod_cast hi
    ext z
    simp only [cells,mem_ofPred_eq,mem_union,mem_Ioc]
    constructor
    · rintro ⟨⟨a,b⟩,p⟩
      rcases le_or_gt z (m:ℝ) with t|t
      · exact Or.inl ⟨⟨a,t⟩,p⟩
      · exact Or.inr ⟨⟨t,b⟩,p⟩
    · rintro (⟨⟨a,b⟩,p⟩|⟨⟨a,b⟩,p⟩)
      · exact ⟨⟨a,b.trans h'⟩,p⟩
      · exact ⟨⟨l'.trans_lt a,b⟩,p⟩
  have dis : Disjoint (cells d ⟨l,m⟩) (cells d ⟨m,h⟩) :=
    disjoint_left.mpr fun _ p q => (not_lt_of_ge p.1.2) q.1.1
  unfold Tally
  rw [e,ncard_union_eq dis ha.1 hb.1,ha.2,hb.2]
  exact ⟨ha.1.union hb.1,rfl⟩

#print axioms empty_ok
#print axioms isolate_ok

theorem gap1 (hd : (band octane).Mem d) : Tally d ⟨0,0.1143⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root1 (hd : (band octane).Mem d) : Tally d ⟨0.1143,0.1151⟩ 1 :=
  isolate_ok (mode:=false) (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap2 (hd : (band octane).Mem d) : Tally d ⟨0.1151,0.3691⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root2 (hd : (band octane).Mem d) : Tally d ⟨0.3691,0.3708⟩ 1 :=
  isolate_ok (mode:=false) (up:=false) hd (by native_decide) (by decide +kernel)

theorem gap3 (hd : (band octane).Mem d) : Tally d ⟨0.3708,0.4588⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root3 (hd : (band octane).Mem d) : Tally d ⟨0.4588,0.4602⟩ 1 :=
  isolate_ok (mode:=false) (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap4 (hd : (band octane).Mem d) : Tally d ⟨0.4602,0.8035⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root4 (hd : (band octane).Mem d) : Tally d ⟨0.8035,0.8043⟩ 1 :=
  isolate_ok (mode:=false) (up:=false) hd (by native_decide) (by decide +kernel)

theorem gap5 (hd : (band octane).Mem d) : Tally d ⟨0.8043,0.9788⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root5 (hd : (band octane).Mem d) : Tally d ⟨0.9788,0.9812⟩ 1 :=
  isolate_ok (mode:=false) (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap6 (hd : (band octane).Mem d) : Tally d ⟨0.9812,0.999479⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root6 (hd : (band octane).Mem d) : Tally d ⟨0.999479,0.999481⟩ 1 :=
  isolate_ok (mode:=false) (up:=false) hd (by native_decide) (by decide +kernel)

theorem gap7 (hd : (band octane).Mem d) : Tally d ⟨0.999481,0.99965⟩ 0 :=
  empty_ok (depth:=16) (check:=noZero) hd noZero_ok (by native_decide)

theorem root7 (hd : (band octane).Mem d) : Tally d ⟨0.99965,0.99966⟩ 1 :=
  isolate_ok (mode:=true) (up:=true) hd (by native_decide) (by decide +kernel)

theorem gap8 (hd : (band octane).Mem d) : Tally d ⟨0.99966,1⟩ 0 :=
  empty_ok (depth:=16) (check:=finish) hd finish_ok (by native_decide)

theorem total (hd : (band octane).Mem d) : Tally d ⟨0,1⟩ 7 := by
  have c1 := appendTally (by decide +kernel) (by decide +kernel) (gap1 hd) (root1 hd)
  have c2 := appendTally (by decide +kernel) (by decide +kernel) c1 (gap2 hd)
  have c3 := appendTally (by decide +kernel) (by decide +kernel) c2 (root2 hd)
  have c4 := appendTally (by decide +kernel) (by decide +kernel) c3 (gap3 hd)
  have c5 := appendTally (by decide +kernel) (by decide +kernel) c4 (root3 hd)
  have c6 := appendTally (by decide +kernel) (by decide +kernel) c5 (gap4 hd)
  have c7 := appendTally (by decide +kernel) (by decide +kernel) c6 (root4 hd)
  have c8 := appendTally (by decide +kernel) (by decide +kernel) c7 (gap5 hd)
  have c9 := appendTally (by decide +kernel) (by decide +kernel) c8 (root5 hd)
  have c10 := appendTally (by decide +kernel) (by decide +kernel) c9 (gap6 hd)
  have c11 := appendTally (by decide +kernel) (by decide +kernel) c10 (root6 hd)
  have c12 := appendTally (by decide +kernel) (by decide +kernel) c11 (gap7 hd)
  have c13 := appendTally (by decide +kernel) (by decide +kernel) c12 (root7 hd)
  have c14 := appendTally (by decide +kernel) (by decide +kernel) c13 (gap8 hd)
  exact c14

/-- The packing fractions solving the printed A.10 variant, with d held fixed
across the isotherm. There is no continuation across the pole. -/
def answers (d : ℝ) : Set ℝ :=
  {z | z ∈ Ioo (0:ℝ) 1 ∧ pressure d (z / k octane d) = 101325}

theorem seven_in_band (hd : (band octane).Mem d) :
    (answers d).Finite ∧ (answers d).ncard = 7 := by
  have h : answers d = cells d ⟨0,1⟩ := by
    ext z
    simp only [answers,cells,mem_ofPred_eq,mem_Ioo,mem_Ioc,Rat.cast_zero,Rat.cast_one]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,b.le⟩,b,c⟩,fun ⟨⟨a,_⟩,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩
  rw [h]
  exact total hd

/-- In particular, the exact Barker–Henderson integral, including its lower tail. -/
theorem seven_exact :
    (answers octane.bh.exactD).Finite ∧ (answers octane.bh.exactD).ncard = 7 :=
  seven_in_band octane_BH

/-- Equivalent formulation in mol/m³ using the original packing map. -/
def densitiesA (d : ℝ) : Set ℝ :=
  {c | Global.eta octane d c ∈ Ioo (0:ℝ) 1 ∧ pressure d c = 101325}

theorem seven_densities (hd : (band octane).Mem d) :
    (densitiesA d).Finite ∧ (densitiesA d).ncard = 7 := by
  have hk := (k_pos hd).ne'
  have scale (c : ℝ) : Global.eta octane d c = c * k octane d := by
    unfold Global.eta k Edge.scale PC.packing numberScale
    push_cast
    ring
  have eq : densitiesA d = (fun z => z / k octane d) '' answers d := by
    ext c
    constructor
    · rintro ⟨h,e⟩
      rw [scale] at h
      exact ⟨c*k octane d,⟨h,by rwa [mul_div_cancel_right₀ _ hk]⟩,mul_div_cancel_right₀ _ hk⟩
    · rintro ⟨z,⟨h,e⟩,rfl⟩
      exact ⟨by rwa [scale,div_mul_cancel₀ _ hk],e⟩
  have hinj : Function.Injective (fun z => z / k octane d) := by
    intro x y h
    simpa only [div_mul_cancel₀ _ hk] using congrArg (· * k octane d) h
  rw [eq,Set.ncard_image_of_injective _ hinj]
  exact ⟨(seven_in_band hd).1.image _,(seven_in_band hd).2⟩

theorem seven_exact_densities :
    (densitiesA octane.bh.exactD).Finite ∧ (densitiesA octane.bh.exactD).ncard = 7 :=
  seven_densities octane_BH

/-- Compare both equations at the very same diameter. -/
theorem compare_counts (hd : (band octane).Mem d) :
    (Six.densities d).ncard = 6 ∧ (densitiesA d).ncard = 7 :=
  ⟨(Six.six_densities hd).2,(seven_densities hd).2⟩

theorem compare_exact :
    (Six.densities octane.bh.exactD).ncard = 6 ∧
    (densitiesA octane.bh.exactD).ncard = 7 :=
  compare_counts octane_BH

#print axioms compare_exact
#print axioms seven_in_band
#print axioms seven_exact
#print axioms seven_exact_densities

end MieCheck.A10
