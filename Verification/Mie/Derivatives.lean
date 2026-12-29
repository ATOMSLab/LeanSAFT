import Verification.Mie.Interval

/-!
# Validated mixed derivatives

The inner pair tracks a user-specified path (vary diameter or density).
The outer pair always differentiates in density. The indices of V contain the original real formula and are erased at runtime.
-/
namespace MieCheck

open Filter Topology

structure J where
  v : I
  t : I
  deriving Repr

namespace J
def const (a : I) : J := ⟨a, I.pt 0⟩
def add (a b : J) : J := ⟨a.v.add b.v, a.t.add b.t⟩
def neg (a : J) : J := ⟨a.v.neg, a.t.neg⟩
def mul (a b : J) : J := ⟨a.v.mul b.v, (a.t.mul b.v).add (a.v.mul b.t)⟩
def inv (a : J) : J := ⟨a.v.inv, (a.t.neg.mul a.v.inv).mul a.v.inv⟩
def ex (a : J) : J := ⟨a.v.ex, a.v.ex.mul a.t⟩
def ln (a : J) : J := ⟨a.v.ln, a.t.mul a.v.inv⟩

def Tracks (a : J) (f : ℝ → ℝ) (d : ℝ) : Prop :=
  a.v.Mem (f d) ∧ ∃ s, a.t.Mem s ∧ HasDerivAt f s d

variable {a b : J} {f g : ℝ → ℝ} {d : ℝ}

theorem fixed {i : I} {x : ℝ} (h : i.Mem x) : (const i).Tracks (fun _ => x) d :=
  ⟨h,0,by simpa [const] using I.mem_pt 0,hasDerivAt_const d x⟩

theorem Tracks.add (hf : a.Tracks f d) (hg : b.Tracks g d) :
    (a.add b).Tracks (fun z => f z + g z) d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  obtain ⟨k,s,hs,ds⟩ := hg
  exact ⟨h.add k,_,hr.add hs,dr.fun_add ds⟩

theorem Tracks.neg (hf : a.Tracks f d) :
    a.neg.Tracks (fun z => -f z) d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  exact ⟨h.neg,_,hr.neg,dr.fun_neg⟩

theorem Tracks.mul (hf : a.Tracks f d) (hg : b.Tracks g d) :
    (a.mul b).Tracks (fun z => f z * g z) d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  obtain ⟨k,s,hs,ds⟩ := hg
  exact ⟨h.mul k,_,(hr.mul k).add (h.mul hs),dr.mul ds⟩

theorem Tracks.inv (hf : a.Tracks f d) (ok : a.v.nz) :
    a.inv.Tracks (fun z => (f z)⁻¹) d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  obtain ⟨hi,hn⟩ := h.inv ok
  refine ⟨hi,_,(hr.neg.mul hi).mul hi,?_⟩
  simpa only [div_eq_mul_inv,pow_two,mul_inv,mul_assoc,Pi.inv_def] using dr.inv hn

theorem Tracks.ex (hf : a.Tracks f d) (ok : a.v.exOK) :
    a.ex.Tracks (fun z => Real.exp (f z)) d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  exact ⟨h.ex ok,_,(h.ex ok).mul hr,dr.exp⟩

theorem Tracks.ln (hf : a.Tracks f d) (ok : a.v.lnOK) (hn : a.v.nz) :
    a.ln.Tracks (fun z => Real.log (f z)) d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  obtain ⟨hv,hp⟩ := h.ln ok
  exact ⟨hv,_,hr.mul (h.inv hn).1,by simpa only [div_eq_mul_inv] using dr.log hp.ne'⟩

theorem Tracks.congr (hf : a.Tracks f d) (eq : g =ᶠ[𝓝 d] f) : a.Tracks g d := by
  obtain ⟨h,r,hr,dr⟩ := hf
  exact ⟨by rw [eq.eq_of_nhds]; exact h,r,hr,dr.congr_of_eventuallyEq eq⟩

end J

abbrev F := ℝ → ℝ → ℝ
structure Domain where
  c : ℚ
  d : I

structure Inputs where
  c : J
  d : J

def Domain.inputs (u : Domain) : Inputs := ⟨J.const (I.pt u.c),⟨u.d,I.pt 1⟩⟩

structure Raw where
  a : J
  b : J
  ok : Bool
  deriving Repr

namespace Raw

def fixed (i : I) : Raw := ⟨J.const i,J.const (I.pt 0),true⟩
def q (r : ℚ) := fixed (I.pt r)
def pi := fixed I.pi
def density (u : Inputs) : Raw := ⟨u.c,J.const (I.pt 1),true⟩
def diameter (u : Inputs) : Raw := ⟨u.d,J.const (I.pt 0),true⟩
def add (x y : Raw) : Raw := ⟨x.a.add y.a,x.b.add y.b,x.ok && y.ok⟩
def neg (x : Raw) : Raw := ⟨x.a.neg,x.b.neg,x.ok⟩
def mul (x y : Raw) : Raw :=
  ⟨x.a.mul y.a,(x.b.mul y.a).add (x.a.mul y.b),x.ok && y.ok⟩
def inv (x : Raw) : Raw :=
  ⟨x.a.inv,(x.b.neg.mul x.a.inv).mul x.a.inv,x.ok && x.a.v.nz⟩
def ex (x : Raw) : Raw := ⟨x.a.ex,x.a.ex.mul x.b,x.ok && x.a.v.exOK⟩
def ln (x : Raw) : Raw := ⟨x.a.ln,x.b.mul x.a.inv,x.ok && x.a.v.lnOK && x.a.v.nz⟩
def sub (x y : Raw) := x.add y.neg
def div (x y : Raw) := x.mul y.inv
def pow (x : Raw) : Nat → Raw
  | 0 => q 1
  | n+1 => (x.pow n).mul x
def rp (x y : Raw) : Raw :=
  let z := (x.ln.mul y).ex
  ⟨z.a,z.b,z.ok && x.ok && x.a.v.lnOK⟩
def sqrt (x : Raw) := x.rp (q (1/2))
def choose (e : ℚ) (x y : Raw) := if _h : e = 0 then x else y

end Raw

/-- The same evaluation works along any pair of tracked input paths. -/
structure V (u : Inputs) (f : F) where
  read : Raw
  sound : read.ok = true → ∀ D C : ℝ → ℝ, ∃ g : ℝ → ℝ, ∀ t, u.d.Tracks D t → u.c.Tracks C t →
    HasDerivAt (f (D t)) (g t) (C t) ∧
    read.a.Tracks (fun z => f (D z) (C z)) t ∧ read.b.Tracks g t

noncomputable section
namespace V
variable {u : Inputs} {f g : F}

def fixed (u : Inputs) (i : I) {x : ℝ} (h : i.Mem x) : V u (fun _ _ => x) :=
  ⟨Raw.fixed i,fun _ _ _ => ⟨fun _ => 0,fun _ _ _ =>
    ⟨hasDerivAt_const _ _, J.fixed h, J.fixed (by simpa using I.mem_pt 0)⟩⟩⟩

def q (u : Inputs) (r : ℚ) := fixed u (I.pt r) (I.mem_pt r)
def pi (u : Inputs) := fixed u I.pi I.mem_pi

def density (u : Inputs) : V u (fun _ c => c) :=
  ⟨Raw.density u,fun _ _ _ => ⟨fun _ => 1,fun _ _ hc =>
    ⟨hasDerivAt_id' _,hc,J.fixed (by simpa using I.mem_pt 1)⟩⟩⟩

def diameter (u : Inputs) : V u (fun d _ => d) :=
  ⟨Raw.diameter u,fun _ _ _ => ⟨fun _ => 0,fun _ hd _ =>
    ⟨hasDerivAt_const _ _,hd,J.fixed (by simpa using I.mem_pt 0)⟩⟩⟩

def add (x : V u f) (y : V u g) : V u (fun d c => f d c + g d c) :=
  ⟨x.read.add y.read,by
    intro h D C
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,hr⟩ := x.sound hx D C
    obtain ⟨s,hs⟩ := y.sound hy D C
    refine ⟨fun t => r t + s t,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    obtain ⟨l,m,n⟩ := hs d hd hc
    exact ⟨a.fun_add l,b.add m,c.add n⟩⟩

def neg (x : V u f) : V u (fun d c => -f d c) :=
  ⟨x.read.neg,by
    intro h D C
    obtain ⟨r,hr⟩ := x.sound h D C
    refine ⟨fun t => -r t,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    exact ⟨a.fun_neg,b.neg,c.neg⟩⟩

def mul (x : V u f) (y : V u g) : V u (fun d c => f d c * g d c) :=
  ⟨x.read.mul y.read,by
    intro h D C
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,hr⟩ := x.sound hx D C
    obtain ⟨s,hs⟩ := y.sound hy D C
    refine ⟨fun t => r t * g (D t) (C t) + f (D t) (C t) * s t,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    obtain ⟨l,m,n⟩ := hs d hd hc
    exact ⟨a.mul l,b.mul m,(c.mul m).add (b.mul n)⟩⟩

def inv (x : V u f) : V u (fun d c => (f d c)⁻¹) :=
  ⟨x.read.inv,by
    intro h D C
    obtain ⟨hx,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,hr⟩ := x.sound hx D C
    refine ⟨fun t => -r t * (f (D t) (C t))⁻¹ * (f (D t) (C t))⁻¹,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    have hi := b.inv hn
    refine ⟨?_,hi,(c.neg.mul hi).mul hi⟩
    simpa only [div_eq_mul_inv,pow_two,mul_inv,mul_assoc,Pi.inv_def] using
      a.inv (b.1.inv hn).2⟩

def ex (x : V u f) : V u (fun d c => Real.exp (f d c)) :=
  ⟨x.read.ex,by
    intro h D C
    obtain ⟨hx,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,hr⟩ := x.sound hx D C
    refine ⟨fun t => Real.exp (f (D t) (C t))*r t,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    exact ⟨a.exp,b.ex hn,(b.ex hn).mul c⟩⟩

def ln (x : V u f) : V u (fun d c => Real.log (f d c)) :=
  ⟨x.read.ln,by
    intro h D C
    obtain ⟨h1,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hx,ho⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨r,hr⟩ := x.sound hx D C
    refine ⟨fun t => r t*(f (D t) (C t))⁻¹,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    exact ⟨by simpa only [div_eq_mul_inv] using a.log (b.1.inv hn).2,
      b.ln ho hn,c.mul (b.inv hn)⟩⟩

def cast {f g : F} (x : V u f) (h : f = g) : V u g :=
  ⟨x.read,by cases h; exact x.sound⟩

def sub (x : V u f) (y : V u g) : V u (fun d c => f d c - g d c) :=
  (x.add y.neg).cast (by funext d c; simp only [sub_eq_add_neg])

def div (x : V u f) (y : V u g) : V u (fun d c => f d c / g d c) :=
  (x.mul y.inv).cast (by funext d c; simp only [div_eq_mul_inv])

def pow (x : V u f) : (n : ℕ) → V u (fun d c => f d c ^ n)
  | 0 => (q u 1).cast (by funext d c; simp)
  | n+1 => ((x.pow n).mul x).cast (by funext d c; simp only [pow_succ])

def rp (x : V u f) (y : V u g) : V u (fun d c => f d c ^ g d c) :=
  let z := (x.ln.mul y).ex
  ⟨x.read.rp y.read,by
    intro h D C
    obtain ⟨h1,ho⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hz,hx⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨r,hr⟩ := z.sound hz D C
    obtain ⟨s,hs⟩ := x.sound hx D C
    refine ⟨r,fun d hd hc => ?_⟩
    obtain ⟨a,b,c⟩ := hr d hd hc
    obtain ⟨l,m,_⟩ := hs d hd hc
    have hp := (m.1.ln ho).2
    refine ⟨a.congr_of_eventuallyEq ?_,b.congr ?_,c⟩
    · filter_upwards [l.continuousAt.eventually (lt_mem_nhds hp)] with v hv
      exact Real.rpow_def_of_pos hv _
    · obtain ⟨_,_,h'⟩ := m.2
      filter_upwards [h'.continuousAt.eventually (lt_mem_nhds hp)] with v hv
      exact Real.rpow_def_of_pos hv _⟩

def sqrt (x : V u f) : V u (fun d c => Real.sqrt (f d c)) :=
  (x.rp (q u (1/2))).cast (by funext d c; simp [Real.sqrt_eq_rpow])

end V
end
end MieCheck
