import Execution.Density
import LeanSAFT.Pure.VRMie

/-! Independent binary64 calculation using the model in LeanSAFT, with a
unit density seed. Retain bits so pressure comparisons do not lose digits. -/
namespace MieCheck.Numerics
open LeanSAFT.Pure LeanSAFT.Execution

def run (name : String) (m σ ε lr εAB radius T c : Float) : IO Unit := do
  let d := Mie.diameter σ ε lr 6 T
  let a := Mie.alpha (Tangent.const m) (Tangent.const σ) (Tangent.const ε)
    (Tangent.const lr) 6 (Tangent.const εAB) (Tangent.const radius)
    (Tangent.const T) ⟨c,1⟩
  IO.println s!"FLOAT,{name},{c.toUInt64},{d.toBits},{(a.pressure T c).toBits}"

#eval do
  run "methane" 1 3.7412 153.36 12.65 0 0 150 655
  run "methane" 1 3.7412 153.36 12.65 0 0 150 26194
  run "propane" 1.6845 3.9056 239.89 13.006 0 0 300 346
  run "propane" 1.6845 3.9056 239.89 13.006 0 0 300 13852
  run "n_butane" 1.8514 4.0887 273.64 13.65 0 0 320 273
  run "n_butane" 1.8514 4.0887 273.64 13.65 0 0 320 10909
  run "ethanol" 1.96 3.4914 168.15 7.6134 2833.7 0.34558 310.5 448
  run "ethanol" 1.96 3.4914 168.15 7.6134 2833.7 0.34558 310.5 17917
  run "decane" 2.9976 4.589 400.79 18.885 0 0 400 116
  run "decane" 2.9976 4.589 400.79 18.885 0 0 400 4652

end MieCheck.Numerics
