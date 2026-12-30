import Verification.Mie.Isobar

/-! Additional checks with the full diameter enclosure. These existence
checks allow the root to move as the diameter changes. -/
namespace MieCheck.Isobar
open Examples Set
namespace Trial

def crosses (s : Trial) (x : I) :=
  let a := I.pt x.lo
  let b := I.pt x.hi
  (s.jet x).ok && decide (x.lo < x.hi) && (s.jet a).ok && (s.jet b).ok &&
    decide (((s.pj a).v.hi < 101325 ∧ 101325 < (s.pj b).v.lo) ∨
      ((s.pj b).v.hi < 101325 ∧ 101325 < (s.pj a).v.lo))

theorem crosses_ok {s : Trial} {x : I} {d : ℝ}
    (hd : s.diam.Mem d) (ok : s.crosses x) : ∃ c ∈ x.set, s.P d c = 101325 := by
  simp only [crosses,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,lt⟩,ha⟩,hb⟩,ends⟩ := ok
  have hs := (along h hd).1
  have hl := (along ha hd).2 _ (I.mem_pt x.lo)
  have hu := (along hb hd).2 _ (I.mem_pt x.hi)
  have hle : (x.lo:ℝ) ≤ x.hi := by exact_mod_cast lt.le
  rcases ends with ⟨a,b⟩|⟨a,b⟩
  · have h₁ : s.P d x.lo < 101325 := hl.2.trans_lt (by exact_mod_cast a)
    have h₂ : 101325 < s.P d x.hi := lt_of_lt_of_le (by exact_mod_cast b) hu.1
    exact intermediate_value_Icc hle hs.cont ⟨h₁.le,h₂.le⟩
  · have h₁ : s.P d x.hi < 101325 := hu.2.trans_lt (by exact_mod_cast a)
    have h₂ : 101325 < s.P d x.lo := lt_of_lt_of_le (by exact_mod_cast b) hl.1
    exact intermediate_value_Icc' hle hs.cont ⟨h₁.le,h₂.le⟩
end Trial

def across (f : Fluid) (tests : List Test) := tests.all fun t =>
  (Trial.mk f (effective f t.b) false).crosses ⟨t.lo,t.hi⟩

def Present (f : Fluid) (tests : List Test) : Prop :=
  ∀ t ∈ tests, ∀ d, (band f).Mem d →
    ∃ c ∈ (I.mk t.lo t.hi).set, (Trial.mk f t.b false).P d c = 101325

theorem present {f : Fluid} {tests : List Test} (ok : across f tests) : Present f tests := by
  intro t ht d hd
  have h := List.all_eq_true.mp ok t ht
  rw [same f t.b false]
  exact Trial.crosses_ok hd h

def methaneNine : List Test :=
  [⟨full,100,110,1⟩,⟨full,4870,4885,1⟩,⟨full,25320,25360,1⟩,
   ⟨full,61600,61700,1⟩,⟨full,65940,65955,1⟩,⟨full,66290,66340,1⟩,
   ⟨full,66410,66480,1⟩,⟨full,66610,66680,1⟩,
   ⟨full,67310,67340,1⟩]
def additionalOctane : List Test :=
  [⟨full,10910,10970,1⟩,⟨noChain,7235,7255,1⟩,⟨noChain,13565,13600,1⟩,
   ⟨noD1,10560,10610,1⟩,⟨noDisp,10480,10525,1⟩,⟨noD2,10890,10970,1⟩,
   ⟨noD3,10910,10970,1⟩,⟨noD2,1580,1590,1⟩,⟨noD3,1565,1580,1⟩,
   ⟨noD2,7230,7250,1⟩,⟨noD3,7390,7400,1⟩]

def octaneBH : List Test :=
  [⟨full,1590,1605,1⟩,⟨full,4740,4755,1⟩,⟨full,7390,7400,1⟩,
   ⟨noD2,4833,4846,1⟩,⟨noD3,4700,4713,1⟩] ++ additionalOctane

def methaneBH : List Test :=
  [⟨full,61300,62000,1⟩,⟨noD2,61300,62000,1⟩,⟨noD3,61300,62000,1⟩] ++ methaneNine

def absentOctane : List Test :=
  [⟨noChain,4700,4850,0⟩,⟨noDisp,4700,4850,0⟩,⟨noD1,4700,4850,0⟩]
def absentMethane : List Test :=
  [⟨noDisp,61300,62000,0⟩,⟨noD1,61300,62000,0⟩]

theorem octane_present : Present octane octaneBH := present (by native_decide)
theorem methane_present : Present methane methaneBH := present (by native_decide)
theorem octane_absent : Verified octane false absentOctane := verify (by native_decide)
theorem methane_absent : Verified methane false absentMethane := verify (by native_decide)

#print axioms octane_present
#print axioms methane_present
#print axioms octane_absent
#print axioms methane_absent
end MieCheck.Isobar
