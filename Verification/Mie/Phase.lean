import Verification.Mie.Slope

/-! One density window covers the entire pressure range for every
diameter in D. Center first in diameter and then in density. -/
namespace MieCheck
open Coexistence
structure Phase where
  c : ℚ
  x : I

structure Bounds where
  p : I
  r : I
  slope : I
  ok : Bool

namespace I
def lt (a b : I) := decide (a.hi < b.lo)
theorem sep {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) (h : a.lt b) :
    x ≤ y := hx.2.trans ((show (a.hi:ℝ) ≤ b.lo by exact_mod_cast
      (of_decide_eq_true h : a.hi < b.lo).le).trans hy.1)
end I

namespace Phase
open Slope
def bounds (w : Phase) (f : Fluid) (D : I) : Bounds :=
  let d := f.bh.d₂
  let u : Inputs := ⟨J.const (I.pt w.c), (I.pt d).var⟩
  let v : Inputs := ⟨J.const (I.pt w.c), D.var⟩
  let z : Inputs := ⟨w.x.var,J.const D⟩
  let ds := (f.pj v).t
  let dr := (f.jet v).a.t
  ⟨shift (f.pj u).v ds D d,shift (f.jet u).a.v dr D d,(f.pj z).t,
    (f.jet u).ok && (f.jet v).ok && (f.jet z).ok &&
    decide (D.lo ≤ d ∧ d ≤ D.hi ∧ ds.lo ≤ ds.hi ∧ dr.lo ≤ dr.hi)⟩

variable {w : Phase} {f : Fluid} {D : I} {d : ℝ}
structure Sound (w : Phase) (f : Fluid) (d : ℝ) (b : Bounds) : Prop where
  p : b.p.Mem (f.P d w.c)
  r : b.r.Mem (f.residual d w.c)
  slope : Slope w.x b.slope (f.P d)
  diff : ∀ c, w.x.Mem c → DifferentiableAt ℝ (f.residual d) c

theorem sound (ok : (w.bounds f D).ok) (hd : D.Mem d) :
    w.Sound f d (w.bounds f D) := by
  let y := f.bh.d₂
  let u : Inputs := ⟨J.const (I.pt w.c), (I.pt y).var⟩
  let v : Inputs := ⟨J.const (I.pt w.c), D.var⟩
  let z : Inputs := ⟨w.x.var,J.const D⟩
  simp only [bounds,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hu,hv⟩,hz⟩,l,h,s,t⟩ := ok
  have hy : D.Mem y := ⟨by exact_mod_cast l, by exact_mod_cast h⟩
  have pt := (Fluid.along (u := u) hu (x := I.pt y)
    (D := fun a => a) (C := fun _ => w.c)
    (fun _ ha => ⟨I.variable_ok ha,J.fixed (I.mem_pt w.c)⟩)).2.2 _ (I.mem_pt y)
  have path := Fluid.along (u := v) hv (x := D)
    (D := fun a => a) (C := fun _ => w.c)
    (fun _ ha => ⟨I.variable_ok ha,J.fixed (I.mem_pt w.c)⟩)
  have dens := Fluid.along (u := z) hz (x := w.x)
    (D := fun _ => d) (C := fun a => a)
    (fun _ ha => ⟨J.fixed hd,I.variable_ok ha⟩)
  exact ⟨path.1.move hy hd pt.1 hd s,path.2.1.move hy hd pt.2.1 hd t,
    dens.1,fun c hc => (dens.2.2 c hc).2.2⟩

def den (w : Phase) (f : Fluid) := (I.pt f.rt).mul (w.x.mul w.x)
def den0 (w : Phase) (f : Fluid) := (I.pt f.rt).mul (I.pt w.c)
def pred (w : Phase) (b : Bounds) (x : I) := shift b.p b.slope x w.c
def gp (w : Phase) (f : Fluid) (b : Bounds) (q : ℚ) :=
  ((w.pred b w.x).sub (I.pt q)).mul (w.den f).inv
def gb (w : Phase) (f : Fluid) (b : Bounds) (q : ℚ) :=
  let a := ((I.pt w.c).ln.add b.r).add ((I.pt q).mul (w.den0 f).inv)
  shift a (w.gp f b q) w.x w.c

def valid (w : Phase) (f : Fluid) (b : Bounds) (p : I) :=
  b.ok && decide (0 < w.x.lo ∧ w.x.lo ≤ w.c ∧ w.c ≤ w.x.hi ∧
    0 < b.slope.lo ∧ b.slope.lo ≤ b.slope.hi) &&
  (w.pred b (I.pt w.x.lo)).lt (I.pt p.lo) &&
  (I.pt p.hi).lt (w.pred b (I.pt w.x.hi)) &&
  (I.pt w.c).lnOK && (w.den f).nz && (w.den0 f).nz

def ordered (w : Phase) (f : Fluid) (b : Bounds) (q : ℚ) :=
  decide ((w.gp f b q).lo ≤ (w.gp f b q).hi)

theorem certify {p : I} (ht : 0 < (f.rt:ℝ)) (hd : D.Mem d)
    (ok : w.valid f (w.bounds f D) p) :
    ∃ h : Branch (f.P d) p.lo p.hi w.x.lo w.x.hi,
      GibbsDerivativeOn f.rt (f.P d) (f.A d) w.x.lo w.x.hi ∧
      ∀ q : ℚ, p.Mem q → w.ordered f (w.bounds f D) q →
        (w.gb f (w.bounds f D) q).Mem (h.gibbs f.rt (f.A d) q) := by
  let b := w.bounds f D
  simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hb,hl,h1,h2,hm,hs⟩,lo⟩,hi⟩,hlog⟩,hn⟩,hn0⟩ := ok
  have H : w.Sound f d b := sound hb hd
  have hc : w.x.Mem w.c := ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hle := hc.1.trans hc.2
  have en {a : ℝ} {z : I} (ha : w.x.Mem a) (hz : z.Mem a) :
      (w.pred b z).Mem (f.P d a) := H.slope.move hc ha H.p hz hs
  have br : Branch (f.P d) p.lo p.hi w.x.lo w.x.hi :=
    ⟨by exact_mod_cast hl,hle,H.slope.cont,H.slope.mono hm,
     I.sep (en ⟨le_rfl,hle⟩ (I.mem_pt _)) (I.mem_pt _) lo,
     I.sep (I.mem_pt _) (en ⟨hle,le_rfl⟩ (I.mem_pt _)) hi⟩
  have G : GibbsDerivativeOn f.rt (f.P d) (f.A d) w.x.lo w.x.hi :=
    fun q a ha => Fluid.potential_deriv (I.pos ha hl) ht (H.diff a ha) q
  refine ⟨br,G,?_⟩
  intro q hq ho
  let g := potential f.rt (f.A d) q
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
end Phase
end MieCheck
