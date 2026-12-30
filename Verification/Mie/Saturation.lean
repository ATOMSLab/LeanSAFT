import Verification.Mie.Phase
namespace MieCheck
open Coexistence

structure Proposal where
  p : I
  v : Phase
  l : Phase

namespace Proposal
def check (s : Proposal) (f : Fluid) (D : I) :=
  let a := s.v.bounds f D
  let b := s.l.bounds f D
  decide (0 < f.rt ∧ 0 < s.p.lo ∧ s.p.lo ≤ s.p.hi ∧ s.v.x.hi < s.l.x.lo) &&
    s.v.valid f a s.p && s.l.valid f b s.p &&
    s.v.ordered f a s.p.lo && s.v.ordered f a s.p.hi &&
    s.l.ordered f b s.p.lo && s.l.ordered f b s.p.hi &&
    (s.v.gb f a s.p.lo).lt (s.l.gb f b s.p.lo) &&
    (s.l.gb f b s.p.hi).lt (s.v.gb f a s.p.hi)
end Proposal

namespace Examples
def band (f : Fluid) : I := ⟨f.bh.d₂ - 1/1000000, f.bh.d₂ + 1/1000000⟩

def butaneSat : Proposal :=
  ⟨⟨458336,458338.2⟩,⟨190.39919546,⟨190.39865,190.39975⟩⟩,
    ⟨9412.92740621,⟨9412.921,9412.934⟩⟩⟩

def ethanolSat : Proposal :=
  ⟨⟨15532.72,15533.01⟩,⟨6.08787346,⟨6.08781,6.08794⟩⟩,
    ⟨16802.5900531,⟨16802.57,16802.61⟩⟩⟩
end Examples
end MieCheck

namespace MieCheck
open Coexistence
structure State where
  p : ℝ
  v : ℝ
  l : ℝ

namespace Proposal

/-- Equal pressure and equal molar Gibbs energy in the stated windows. -/
def Coexists (s : Proposal) (f : Fluid) (d : ℝ) (z : State) : Prop :=
  s.p.Mem z.p ∧ s.v.x.Mem z.v ∧ s.l.x.Mem z.l ∧
  f.P d z.v = z.p ∧ f.P d z.l = z.p ∧
  potential f.rt (f.A d) z.p z.v = potential f.rt (f.A d) z.p z.l

def StableBranches (s : Proposal) (f : Fluid) (d : ℝ) : Prop :=
  0 < (s.p.lo:ℝ) ∧ 0 < (s.v.x.lo:ℝ) ∧ (s.v.x.hi:ℝ) < s.l.x.lo ∧
  StrictMonoOn (f.P d) s.v.x.set ∧ StrictMonoOn (f.P d) s.l.x.set ∧
  ∃! z, s.Coexists f d z

theorem certified {s : Proposal} {f : Fluid} {D : I}
    (ok : s.check f D) {d : ℝ} (hd : D.Mem d) : s.StableBranches f d := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hp,hord,hsep⟩,av⟩,al⟩,v0⟩,v1⟩,l0⟩,l1⟩,lo⟩,hi⟩ := ok
  have t : 0 < (f.rt:ℝ) := by exact_mod_cast ht
  have ord : (s.p.lo:ℝ) ≤ s.p.hi := by exact_mod_cast hord
  have sep : (s.v.x.hi:ℝ) < s.l.x.lo := by exact_mod_cast hsep
  obtain ⟨v,vg,vm⟩ := Phase.certify t hd av
  obtain ⟨l,lg,lm⟩ := Phase.certify t hd al
  have h0 : s.p.Mem s.p.lo := ⟨le_rfl,ord⟩
  have h1 : s.p.Mem s.p.hi := ⟨ord,le_rfl⟩
  obtain ⟨q,⟨hq,a,ha,b,hb,pa,pb,eq⟩,unique⟩ :=
    existsUnique_coexistence v l vg lg t ord sep
      (I.sep (vm _ h0 v0) (lm _ h0 l0) lo)
      (I.sep (lm _ h1 l1) (vm _ h1 v1) hi)
  refine ⟨by exact_mod_cast hp,v.density_pos,sep,v.strictMonoOn,l.strictMonoOn,
    ⟨q,a,b⟩,⟨hq,ha,hb,pa,pb,eq⟩,?_⟩
  rintro ⟨r,x,y⟩ ⟨hr,hx,hy,px,py,hg⟩
  have ep : r = q := unique r ⟨hr,x,hx,y,hy,px,py,hg⟩
  have ex : x = a := v.strictMonoOn.injOn hx ha (px.trans (ep.trans pa.symm))
  have ey : y = b := l.strictMonoOn.injOn hy hb (py.trans (ep.trans pb.symm))
  rw [ep,ex,ey]
end Proposal

def I.width (x : I) := x.hi - x.lo
theorem I.distance {x : I} {a b : ℝ} (ha : x.Mem a) (hb : x.Mem b) :
    |a-b| ≤ (x.width:ℝ) := by
  rw [I.width,Rat.cast_sub,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

namespace Examples

def Result (s : Proposal) (f : Fluid) : Prop :=
  (∀ d, (band f).Mem d → s.StableBranches f d) ∧
  s.StableBranches f f.bh.exactD ∧
  ∀ d, d = f.bh.gl f.bh.r₂ ∨ d = (f.bh.d₂:ℝ) →
    s.StableBranches f d ∧
    ∀ a b, s.Coexists f f.bh.exactD a → s.Coexists f d b →
      |a.p-b.p| ≤ (s.p.width:ℝ) ∧ |a.v-b.v| ≤ (s.v.x.width:ℝ) ∧
      |a.l-b.l| ≤ (s.l.x.width:ℝ)

theorem finish {s : Proposal} {f : Fluid}
    (h : Tight.Certified f.bh) (gl : (band f).Mem (f.bh.gl f.bh.r₂))
    (ok : s.check f (band f)) : Result s f := by
  have main := h _ (Or.inr (Or.inr (Or.inr rfl)))
  rw [abs_le] at main
  have exactIn : (band f).Mem f.bh.exactD := by
    norm_num [I.Mem,band]
    constructor <;> linarith
  have recorded : (band f).Mem f.bh.d₂ := by
    norm_num [I.Mem,band]
  refine ⟨fun _ hd => Proposal.certified ok hd,Proposal.certified ok exactIn,?_⟩
  intro d hd
  have hm : (band f).Mem d := by rcases hd with rfl|rfl <;> assumption
  refine ⟨Proposal.certified ok hm,?_⟩
  intro a b ha hb
  exact ⟨I.distance ha.1 hb.1,I.distance ha.2.1 hb.2.1,I.distance ha.2.2.1 hb.2.2.1⟩

end Examples
end MieCheck

namespace MieCheck.Examples
open Tight

/-- Check the real ten-point rule directly against the recorded diameter.
Two separate errors relative to the integral would give twice the radius. -/
def glTest (c : Case) :=
  decide (6 < c.p ∧ 0 < c.r₂ ∧ c.r₂ < 1) &&
    close (ruleBox c.σ c.p (energyBox c.p c.e c.T) c.r₂) c.d₂ (1/1000000)

theorem gl_ok {f : Fluid} (ok : glTest f.bh) :
    (band f).Mem (f.bh.gl f.bh.r₂) := by
  simp only [glTest,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,h₀,h₁⟩,h⟩ := ok
  have e := energy_ok f.bh.e f.bh.T (p := f.bh.p) (by exact_mod_cast hp)
  have hb := close_ok (quadrature_ok (r := f.bh.r₂) f.bh.σ
    (by exact_mod_cast h₀) (by exact_mod_cast h₁) e) h
  have hc : |f.bh.gl f.bh.r₂ - (f.bh.d₂:ℝ)| ≤ ((1/1000000:ℚ):ℝ) := hb
  rw [abs_le] at hc
  norm_num [I.Mem,band] at hc ⊢
  constructor <;> linarith

theorem butane_saturation : Result butaneSat MieCheck.Examples.n_butane :=
  finish Tight.n_butane_tight (gl_ok (by native_decide)) (by native_decide)

theorem ethanol_saturation : Result ethanolSat MieCheck.Examples.ethanol :=
  finish Tight.ethanol_tight (gl_ok (by native_decide)) (by native_decide)

end MieCheck.Examples
