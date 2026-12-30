import Verification.Mie.Cases
namespace MieCheck.Examples

def formatBox (i : I) : String :=
  s!"{⌊i.lo * 1000000⌋},{⌈i.hi * 1000000⌉}"

/-- Integer endpoints rounded outwards in micro-Pa or micro-Pa/Å. -/
def report (p : String × Fluid × ℚ) : String :=
  let (name,f,c) := p
  let point := f.nearRecorded c
  let u := f.window c
  let ok := (f.result point).ok && (f.result u).ok
  s!"MIE,{name},{c},{ok},{formatBox (f.pressureBox point)},{formatBox (f.sensitivity point)},{formatBox (f.sensitivity u)}"

#eval states.forM (fun s => IO.println (report s))

#print axioms Fluid.validated
#print axioms Fluid.from_helmholtz
#print axioms Fluid.pressure_ok
#print axioms Fluid.pressure_hasDerivAt
#print axioms Fluid.pressure_error
#print axioms Fluid.certify
#print axioms methane_low
#print axioms methane_dense
#print axioms propane_low
#print axioms propane_dense
#print axioms n_butane_low
#print axioms n_butane_dense
#print axioms ethanol_low
#print axioms ethanol_dense
#print axioms decane_low
#print axioms decane_dense

end MieCheck.Examples
