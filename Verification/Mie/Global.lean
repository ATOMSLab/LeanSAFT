import Verification.Mie.Refined
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace MieCheck.Global
open Examples Coexistence

def input (f : Fluid) (x : I) : Inputs := ⟨x.var,J.const (band f)⟩
def den (f : Fluid) (x : I) := (I.pt f.rt).mul x
def value (f : Fluid) (x p : I) :=
  (x.ln.add (f.jet (input f x)).a.v).add (p.mul (den f x).inv)
def valid (f : Fluid) (x : I) :=
  (f.jet (input f x)).ok && x.lnOK && (den f x).nz
def mid (x : I) := (x.lo+x.hi)/2
def left (x : I) : I := ⟨x.lo,mid x⟩
def right (x : I) : I := ⟨mid x,x.hi⟩
end MieCheck.Global

namespace MieCheck.Global
open Examples Coexistence Set

/-- Adaptive interval cover. A depth limit without a successful test is failure. -/
def cover (test : I → Bool) : ℕ → I → Bool
  | 0, x => test x
  | n+1, x => test x || (cover test n (left x) && cover test n (right x))

theorem cover_ok {test : I → Bool} {n : ℕ} {x : I} {P : ℝ → Prop}
    (h : ∀ w, test w = true → ∀ c, w.Mem c → P c)
    (ok : cover test n x) : ∀ c, x.Mem c → P c := by
  induction n generalizing x with
  | zero => exact h x ok
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with a|⟨b,e⟩
    · exact h x a
    intro c hc
    rcases le_total c (mid x:ℝ) with l|r
    · exact ih b c ⟨hc.1,l⟩
    exact ih e c ⟨r,hc.2⟩

variable {f : Fluid} {d c p : ℝ} {x q : I}
theorem path (h : (f.jet (input f x)).ok) (hd : (band f).Mem d) :
    Slope x (f.pj (input f x)).t (f.P d) ∧
    Slope x (f.jet (input f x)).a.t (f.residual d) ∧
    ∀ c, x.Mem c → (f.pj (input f x)).v.Mem (f.P d c) ∧
      (f.jet (input f x)).a.v.Mem (f.residual d c) ∧
      DifferentiableAt ℝ (f.residual d) c :=
  Fluid.along h (x := x) (D := fun _ => d) (C := fun a => a)
    (fun _ ha => ⟨J.fixed hd,I.variable_ok ha⟩)

theorem value_mem (ok : valid f x) (hd : (band f).Mem d) (hc : x.Mem c) (hp : q.Mem p) :
    (value f x q).Mem (potential f.rt (f.A d) p c) := by
  simp only [valid,Bool.and_eq_true_iff] at ok
  have hm := ((path ok.1.1 hd).2.2 c hc).2.1
  have hn := (I.mem_pt f.rt).mul hc
  unfold potential Fluid.A
  rw [div_eq_mul_inv]
  exact ((hc.ln ok.1.2).1.add hm).add (hp.mul (hn.inv ok.2).1)

noncomputable def eta (f : Fluid) (d c : ℝ) : ℝ :=
  Real.pi * ((602214076 / 1000000000000000 : ℚ) : ℝ) * f.m * c * d^3 / 6

def packing (f : Fluid) (x : I) :=
  let a := band f
  (((((I.pi.mul (I.pt (602214076/1000000000000000))).mul (I.pt f.m)).mul x).mul
    ((a.mul a).mul a)).mul (I.pt (1/6)))

theorem packing_mem (hd : (band f).Mem d) (hc : x.Mem c) :
    (packing f x).Mem (eta f d c) := by
  have h := ((((I.mem_pi.mul (I.mem_pt (602214076/1000000000000000))).mul
    (I.mem_pt f.m)).mul hc).mul ((hd.mul hd).mul hd)).mul (I.mem_pt (1/6))
  simpa only [eta,packing,pow_succ,pow_zero,one_mul,div_eq_mul_inv,Rat.cast_div,
    Rat.cast_mul,Rat.cast_inv,Rat.cast_one,Rat.cast_ofNat] using h
end MieCheck.Global

namespace MieCheck.Global
open Examples Coexistence Set Topology
structure Well where
  x : I
  t : ℚ
def clear (f : Fluid) (x : I) := (f.jet (input f x)).ok
def lowerCheck (f : Fluid) (s : Proposal) (w : Well) :=
  let x := w.x
  let t := I.pt w.t
  let a := I.pt x.lo
  let b := I.pt x.hi
  let y := value f t s.p
  decide (0 < f.rt ∧ s.l.x.hi < x.lo ∧ 0 < x.lo ∧ x.lo ≤ w.t ∧ w.t ≤ x.hi ∧
    0 < (packing f x).lo ∧ (packing f x).hi < 1) &&
    valid f t && valid f a && valid f b && valid f s.v.x &&
    y.lt (value f a s.p) && y.lt (value f b s.p) &&
    y.lt (value f s.v.x s.p) && cover (clear f) 14 x

theorem strict {a b : I} {u v : ℝ} (hu : a.Mem u) (hv : b.Mem v) (h : a.lt b) :
    u < v := hu.2.trans_lt ((show (a.hi:ℝ) < b.lo by exact_mod_cast
      (of_decide_eq_true h : a.hi < b.lo)).trans_le hv.1)

def LowerRoot (f : Fluid) (d : ℝ) (z : State) (w : Well) : Prop :=
  ∃ c, w.x.Mem c ∧ z.l < c ∧ 0 < c ∧ 0 < eta f d c ∧ eta f d c < 1 ∧
    f.P d c = z.p ∧ IsLocalMin (potential f.rt (f.A d) z.p) c ∧
    potential f.rt (f.A d) z.p c < potential f.rt (f.A d) z.p z.v ∧
    potential f.rt (f.A d) z.p c < potential f.rt (f.A d) z.p z.l

theorem lower {f : Fluid} {s : Proposal} {d : ℝ} {z : State} {w : Well}
    (ok : lowerCheck f s w) (hd : (band f).Mem d) (hz : s.Coexists f d z) :
    LowerRoot f d z w := by
  simp only [lowerCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hsep,hx,hl,hr,h0,h1⟩,vt⟩,va⟩,vb⟩,vv⟩,la⟩,lb⟩,lv⟩,cv⟩ := ok
  let g := potential f.rt (f.A d) z.p
  have rt : 0 < (f.rt:ℝ) := by exact_mod_cast ht
  have reg : ∀ c, w.x.Mem c → DifferentiableAt ℝ (f.residual d) c :=
    cover_ok (test := clear f) (fun x h c hc => ((path h hd).2.2 c hc).2.2) cv
  have dg (c : ℝ) (h : w.x.Mem c) :
      HasDerivAt g ((f.P d c - z.p) / ((f.rt:ℝ)*c^2)) c :=
    Fluid.potential_deriv (I.pos h hx) rt (reg c h) z.p
  have ct : ContinuousOn g w.x.set :=
    fun c hc => (dg c hc).continuousAt.continuousWithinAt
  have tm : w.x.Mem w.t := ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,tm⟩ ct
  have test := value_mem vt hd (I.mem_pt _) hz.1
  have best : g c ≤ g w.t := hmin tm
  have bot : g c < g w.x.lo := best.trans_lt (strict test (value_mem va hd (I.mem_pt _) hz.1) la)
  have top : g c < g w.x.hi := best.trans_lt (strict test (value_mem vb hd (I.mem_pt _) hz.1) lb)
  have loss : g c < g z.v := best.trans_lt (strict test (value_mem vv hd hz.2.1 hz.1) lv)
  have hloc : IsLocalMin g c := hmin.isLocalMin
    (Icc_mem_nhds (lt_of_le_of_ne hc.1 (fun e => bot.ne (congrArg g e.symm)))
      (lt_of_le_of_ne hc.2 (fun e => top.ne (congrArg g e))))
  have pos := I.pos hc hx
  have root := hloc.hasDerivAt_eq_zero (dg c hc)
  have hp := packing_mem hd hc
  refine ⟨c,hc,hz.2.2.1.2.trans_lt (lt_of_lt_of_le (by exact_mod_cast hsep) hc.1),
    pos,I.pos hp h0,hp.2.trans_lt (by exact_mod_cast h1),?_,hloc,loss,?_⟩
  · exact sub_eq_zero.mp ((div_eq_zero_iff.mp root).resolve_right (by positivity))
  · rw [← hz.2.2.2.2.2]
    exact loss
end MieCheck.Global

namespace MieCheck.Global
open Examples
def butaneWell : Well := ⟨⟨25300,25424⟩,25390⟩
def ethanolWell : Well := ⟨⟨38000,38800⟩,38600⟩
theorem butane_checked : lowerCheck n_butane butaneSat butaneWell := by native_decide
theorem ethanol_checked : lowerCheck ethanol ethanolSat ethanolWell := by native_decide
end MieCheck.Global
