import Verification.Mie.Global

/-!
# Small hard-sphere contact throughout both high-density wells

This uses the same diameter bands, density intervals, and interval
evaluator as the lower-root theorem. No approximate root is an input.
-/
namespace MieCheck.Global
open Examples LeanSAFT.Pure

def contactBox (f : Fluid) (x : I) :=
  Raw.logContact (Raw.fixed (packing f x))
    ((Raw.fixed (I.pt f.bh.σ)).div (Raw.fixed (band f)))

def below (f : Fluid) (b : ℚ) (x : I) :=
  (contactBox f x).ok && decide ((contactBox f x).a.v.hi < b)

theorem below_ok {f : Fluid} {x : I} {d c : ℝ} {b : ℚ}
    (ok : below f b x) (hd : (band f).Mem d) (hc : x.Mem c) :
    Mie.logContact (eta f d c) ((f.bh.σ:ℝ)/d) < (b:ℝ) := by
  let U : Inputs := ⟨J.const (I.pt 0), J.const (I.pt 0)⟩
  let v := Check.logContact (V.fixed U _ (packing_mem hd hc))
    ((V.q U f.bh.σ).div (V.fixed U _ hd))
  have he : v.read = contactBox f x := by
    unfold v contactBox
    rw [read_logContact]
    rfl
  simp only [below,Bool.and_eq_true_iff,decide_eq_true_eq,← he] at ok
  obtain ⟨_,h⟩ := v.sound ok.1 (fun _ => (↑(0 : ℚ) : ℝ)) (fun _ => (↑(0 : ℚ) : ℝ))
  have hm := (h 0 (J.fixed (I.mem_pt 0)) (J.fixed (I.mem_pt 0))).2.1.1
  exact hm.2.trans_lt (by exact_mod_cast ok.2)

theorem butane_contact {d c : ℝ} (hd : (band n_butane).Mem d) (hc : butaneWell.x.Mem c) :
    Mie.logContact (eta n_butane d c) ((n_butane.bh.σ:ℝ)/d) < -60 := by
  have ok : cover (below n_butane (-60)) 15 butaneWell.x := by native_decide
  simpa using cover_ok (P := fun y => Mie.logContact (eta n_butane d y)
    ((n_butane.bh.σ:ℝ)/d) < ((-60:ℚ):ℝ)) (fun _ h _ hy => below_ok h hd hy) ok c hc

theorem ethanol_contact {d c : ℝ} (hd : (band ethanol).Mem d) (hc : ethanolWell.x.Mem c) :
    Mie.logContact (eta ethanol d c) ((ethanol.bh.σ:ℝ)/d) < -10 := by
  have ok : cover (below ethanol (-10)) 15 ethanolWell.x := by native_decide
  simpa using cover_ok (P := fun y => Mie.logContact (eta ethanol d y)
    ((ethanol.bh.σ:ℝ)/d) < ((-10:ℚ):ℝ)) (fun _ h _ hy => below_ok h hd hy) ok c hc

#print axioms butane_contact
#print axioms ethanol_contact
end MieCheck.Global
