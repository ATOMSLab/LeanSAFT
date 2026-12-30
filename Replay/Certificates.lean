import Proof
namespace Certified
/- The real-analysis soundness implication is kernel checked. Only the closed
Boolean computations use the native evaluator. Audit both layers separately. -/
open Butane in
theorem butane_checked : passes butane t v l p v0 l0 v1 l1 = true := by native_decide

open Butane in
theorem butane_saturation : Result butane t v l p := sound butane_checked

open Ethanol in
theorem ethanol_checked : passes ethanol t v l p v0 l0 v1 l1 = true := by native_decide

open Ethanol in
theorem ethanol_saturation : Result ethanol t v l p := sound ethanol_checked

#print axioms Certified.sound
#print axioms Certified.butane_saturation
#print axioms Certified.ethanol_saturation
end Certified
