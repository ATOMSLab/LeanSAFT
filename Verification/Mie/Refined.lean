import Verification.Mie.Saturation

/-! Separate quadrature and integral enclosures for the same isotherm.
The quadrature boxes are nested in the original branch windows. -/
namespace MieCheck

def I.error (x y : I) := max (x.hi-y.lo) (y.hi-x.lo)

theorem I.compare {x y : I} {a b : ℝ} (ha : x.Mem a) (hb : y.Mem b) :
    |a-b| ≤ ((x.error y):ℝ) := by
  have h₁ : x.hi - y.lo ≤ x.error y := le_max_left _ _
  have h₂ : y.hi - x.lo ≤ x.error y := le_max_right _ _
  have l : (x.hi:ℝ) - y.lo ≤ x.error y := by exact_mod_cast h₁
  have r : (y.hi:ℝ) - x.lo ≤ x.error y := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,l,r]

def I.inside (y x : I) := decide (x.lo ≤ y.lo ∧ y.hi ≤ x.hi)

theorem I.include_mem {x y : I} {a : ℝ} (ok : y.inside x) (ha : y.Mem a) : x.Mem a := by
  simp only [inside,decide_eq_true_eq] at ok
  exact ⟨le_trans (by exact_mod_cast ok.1 : (x.lo:ℝ) ≤ y.lo) ha.1,
    le_trans ha.2 (by exact_mod_cast ok.2 : (y.hi:ℝ) ≤ x.hi)⟩

namespace Examples
/-- The two quadrature outputs can be enclosed much more tightly than
the unknown integral. Check this smaller window separately. -/
def near (f : Fluid) : I := ⟨f.bh.d₂ - 2/10^9, f.bh.d₂ + 2/10^9⟩

def butaneGL : Proposal :=
  ⟨⟨458337.059,458337.066⟩,⟨190.39919546,⟨190.399193,190.399198⟩⟩,
    ⟨9412.92740621,⟨9412.92738,9412.92743⟩⟩⟩

def ethanolGL : Proposal :=
  ⟨⟨15532.8666,15532.8677⟩,⟨6.08787346,⟨6.0878732,6.0878737⟩⟩,
    ⟨16802.5900531,⟨16802.58998,16802.59012⟩⟩⟩

def Refined (s q : Proposal) (f : Fluid) : Prop :=
  Result s f ∧
  ∀ d, d = f.bh.gl f.bh.r₂ ∨ d = (f.bh.d₂:ℝ) →
    q.StableBranches f d ∧
    ∀ a b, s.Coexists f f.bh.exactD a → s.Coexists f d b →
      q.Coexists f d b ∧
      |a.p-b.p| ≤ ((s.p.error q.p):ℝ) ∧
      |a.v-b.v| ≤ ((s.v.x.error q.v.x):ℝ) ∧
      |a.l-b.l| ≤ ((s.l.x.error q.l.x):ℝ)

open Tight in
def tighter (s q : Proposal) (f : Fluid) :=
  let c := f.bh
  decide (6 < c.p ∧ 0 < c.r₂ ∧ c.r₂ < 1) &&
    close (ruleBox c.σ c.p (energyBox c.p c.e c.T) c.r₂) c.d₂ (2/10^9) &&
    q.p.inside s.p && q.v.x.inside s.v.x && q.l.x.inside s.l.x &&
    q.check f (near f)

open Tight in
theorem refine_error {s q : Proposal} {f : Fluid} (h : Result s f) (ok : tighter s q f) :
    Refined s q f := by
  simp only [tighter,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hp,h₀,h₁⟩,hr⟩,ip⟩,iv⟩,il⟩,hc⟩ := ok
  have e := energy_ok f.bh.e f.bh.T (p := f.bh.p) (by exact_mod_cast hp)
  have hb := close_ok (quadrature_ok (r := f.bh.r₂) f.bh.σ
    (by exact_mod_cast h₀) (by exact_mod_cast h₁) e) hr
  have ha : |f.bh.gl f.bh.r₂ - (f.bh.d₂:ℝ)| ≤ ((2/10^9:ℚ):ℝ) := hb
  rw [abs_le] at ha
  refine ⟨h,?_⟩
  intro d hd
  have hm : (near f).Mem d := by
    rcases hd with rfl|rfl
    · norm_num [I.Mem,near] at ha ⊢
      constructor <;> linarith
    · norm_num [I.Mem,near]
  have small := Proposal.certified hc hm
  refine ⟨small,?_⟩
  intro a b hA hB
  obtain ⟨z,hz,_⟩ := small.2.2.2.2.2
  have hz' : s.Coexists f d z := ⟨I.include_mem ip hz.1,I.include_mem iv hz.2.1,
    I.include_mem il hz.2.2.1,hz.2.2.2⟩
  have eq := (h.2.2 d hd).1.2.2.2.2.2.unique hB hz'
  subst b
  exact ⟨hz,I.compare hA.1 hz.1,I.compare hA.2.1 hz.2.1,I.compare hA.2.2.1 hz.2.2.1⟩

theorem butane_error : Refined butaneSat butaneGL n_butane :=
  refine_error butane_saturation (by native_decide)

theorem ethanol_error : Refined ethanolSat ethanolGL ethanol :=
  refine_error ethanol_saturation (by native_decide)
end Examples
end MieCheck
