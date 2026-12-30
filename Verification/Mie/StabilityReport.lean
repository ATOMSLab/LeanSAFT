import Verification.Mie.Stability
namespace MieCheck.Global
open Examples
def row (name : String) (r : Scan) (w : Well) : String :=
  s!"STABILITY,{name},{r.cap},{w.x.lo},{w.x.hi},{w.t}"

#eval IO.println (row "n-butane" butaneRange butaneWell)
#eval IO.println (row "ethanol" ethanolRange ethanolWell)
#print axioms lower
#print axioms restricted
#print axioms combine
#print axioms butane_verdict
#print axioms ethanol_verdict
end MieCheck.Global
