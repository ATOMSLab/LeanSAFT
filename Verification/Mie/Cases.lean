import Verification.Mie.Pressure

/-!
# Five fluids and two molar densities per isotherm

The constants L bound |∂p/∂d| in Pa/Å over a closed ±2 µÅ interval.
The final pressure error is bounded by L × 10⁻⁶ Pa, using the certified
diameter error at the recorded integration boundary.
-/
namespace MieCheck.Examples

def methane : Fluid := ⟨Tight.methane, 1, 0, 0⟩

theorem methane_low : methane.Certified 655 27200 :=
  Fluid.certify Tight.methane_tight (by native_decide)

theorem methane_dense : methane.Certified 26194 352000000 :=
  Fluid.certify Tight.methane_tight (by native_decide)

def propane : Fluid := ⟨Tight.propane, 1.6845, 0, 0⟩

theorem propane_low : propane.Certified 346 35300 :=
  Fluid.certify Tight.propane_tight (by native_decide)

theorem propane_dense : propane.Certified 13852 573000000 :=
  Fluid.certify Tight.propane_tight (by native_decide)

def n_butane : Fluid := ⟨Tight.n_butane, 1.8514, 0, 0⟩

theorem n_butane_low : n_butane.Certified 273 28600 :=
  Fluid.certify Tight.n_butane_tight (by native_decide)

theorem n_butane_dense : n_butane.Certified 10909 462000000 :=
  Fluid.certify Tight.n_butane_tight (by native_decide)

def ethanol : Fluid := ⟨Tight.ethanol, 1.96, 2833.7, 0.34558⟩

theorem ethanol_low : ethanol.Certified 448 803000 :=
  Fluid.certify Tight.ethanol_tight (by native_decide)

theorem ethanol_dense : ethanol.Certified 17917 1218000000 :=
  Fluid.certify Tight.ethanol_tight (by native_decide)

def decane : Fluid := ⟨Tight.decane, 2.9976, 0, 0⟩

theorem decane_low : decane.Certified 116 7600 :=
  Fluid.certify Tight.decane_tight (by native_decide)

theorem decane_dense : decane.Certified 4652 195000000 :=
  Fluid.certify Tight.decane_tight (by native_decide)

def states : List (String × Fluid × ℚ) := [
  ("methane", methane, 655),
  ("methane", methane, 26194),
  ("propane", propane, 346),
  ("propane", propane, 13852),
  ("n_butane", n_butane, 273),
  ("n_butane", n_butane, 10909),
  ("ethanol", ethanol, 448),
  ("ethanol", ethanol, 17917),
  ("decane", decane, 116),
  ("decane", decane, 4652) ]

end MieCheck.Examples
