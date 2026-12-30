module

import Execution.Density
import LeanSAFT.Pure.OriginalSAFT
import LeanSAFT.Pure.SoftSAFT
import LeanSAFT.Pure.VRMie
import Input.propane_softsaft_model_selector_input
meta import Execution.Density
meta import LeanSAFT.Pure.OriginalSAFT
meta import LeanSAFT.Pure.SoftSAFT
meta import LeanSAFT.Pure.VRMie
meta import Input.propane_softsaft_model_selector_input

/-!
# Pure-fluid regression checks

Julia reference values are fixed data. Differentiation happens in Lean
on the same equations as the real interpretation. The dense test points
include negative pressures and carry no stability or coexistence claim.
-/

namespace LeanSAFT.Execution.PureTests

open LeanSAFT.Pure

structure Example where
  name : String
  T : Float
  c : Float
  residual : Tangent → Tangent → Tangent
  expectedAlpha : Float
  expectedPressure : Float

def cases : List Example := [
  ⟨"soft/propane", 300.0, 5.0, Soft.alpha 2.002 4.019 246.03 0 0,
    -0.0032677331972980634, 12430.954303562268⟩,
  ⟨"soft/propane", 300.0, 1000.0, Soft.alpha 2.002 4.019 246.03 0 0,
    -0.6134749492041451, 1.054197028869169e6⟩,
  ⟨"soft/n-butane", 320.0, 5.0, Soft.alpha 2.134 3.871 237.7 0 0,
    -0.0026850068970451163, 13267.432288163145⟩,
  ⟨"soft/n-butane", 320.0, 10200.0, Soft.alpha 2.134 3.871 237.7 0 0,
    -3.1573839518075304, 3.1003213332478844e7⟩,
  ⟨"soft/n-pentane", 360.0, 5.0, Soft.alpha 2.497 3.901 246.6 0 0,
    -0.0031615789877847246, 14918.732493658339⟩,
  ⟨"soft/n-pentane", 360.0, 8800.0, Soft.alpha 2.497 3.901 246.6 0 0,
    -3.0725599901758915, 6.152024155779538e7⟩,
  ⟨"soft/ethanol", 310.5, 5.0, Soft.alpha 1.74 3.635 234.8 3387 2641,
    -0.02524025926506091, 12589.413628606862⟩,
  ⟨"soft/ethanol", 310.5, 16940.722639184314, Soft.alpha 1.74 3.635 234.8 3387 2641,
    -6.973424617189973, 5.616557361468271e6⟩,
  ⟨"pc/methane", 150.0, 5.0, PC.alpha 1 3.7039 150.03 0 0,
    -0.0009088707203688436, 6230.180116213673⟩,
  ⟨"pc/methane", 150.0, 24500.0, PC.alpha 1 3.7039 150.03 0 0,
    -2.550957380733019, 2.066817522014518e7⟩,
  ⟨"pc/ethane", 240.0, 5.0, PC.alpha 1.6069 3.5206 191.42 0 0,
    -0.0013811906270075284, 9963.576873656291⟩,
  ⟨"pc/ethane", 240.0, 17000.0, PC.alpha 1.6069 3.5206 191.42 0 0,
    -2.70023717699178, 2.4171628359565247e7⟩,
  ⟨"pc/propane", 290.0, 5.0, PC.alpha 2.002 3.6184 208.11 0 0,
    -0.0019674599371155557, 12032.25712233843⟩,
  ⟨"pc/propane", 290.0, 13000.0, PC.alpha 2.002 3.6184 208.11 0 0,
    -2.791566035478482, 4.243586489049912e7⟩,
  ⟨"pc/butane", 320.0, 5.0, PC.alpha 2.3316 3.7086 222.88 0 0,
    -0.002777156822716823, 13266.208405148029⟩,
  ⟨"pc/butane", 320.0, 10200.0, PC.alpha 2.3316 3.7086 222.88 0 0,
    -3.1605725036370735, 2.7489977147079885e7⟩,
  ⟨"pc/pentane", 360.0, 5.0, PC.alpha 2.6896 3.7729 231.2 0 0,
    -0.003443879415612314, 14914.517056291575⟩,
  ⟨"pc/pentane", 360.0, 8800.0, PC.alpha 2.6896 3.7729 231.2 0 0,
    -3.088258374107827, 5.822051236950345e7⟩,
  ⟨"pc/hexane", 390.0, 5.0, PC.alpha 3.0576 3.7983 236.77 0 0,
    -0.004208323236262446, 16145.017536900476⟩,
  ⟨"pc/hexane", 390.0, 7600.0, PC.alpha 3.0576 3.7983 236.77 0 0,
    -3.1516817340875107, 6.181439330517626e7⟩,
  ⟨"pc/ethanol", 310.5, 5.0, PC.alpha 2.3827 3.1771 198.24 2653.4 0.032384,
    -0.017399155983941046, 12686.728631190226⟩,
  ⟨"pc/ethanol", 310.5, 16700.0, PC.alpha 2.3827 3.1771 198.24 2653.4 0.032384,
    -6.940910249610535, 277806.7676078594⟩,
  ⟨"mie/methane", 150.0, 5.0, Mie.alpha 1 3.7412 153.36 12.65 6 0 0,
    -0.0007831830960243685, 6230.963540632669⟩,
  ⟨"mie/methane", 150.0, 24500.0, Mie.alpha 1 3.7412 153.36 12.65 6 0 0,
    -2.5146387778916153, 2.5207833245945215e7⟩,
  ⟨"mie/propane", 300.0, 5.0, Mie.alpha 1.6845 3.9056 239.89 13.006 6 0 0,
    -0.0016438663277419927, 12451.18853071487⟩,
  ⟨"mie/propane", 300.0, 12000.0, Mie.alpha 1.6845 3.9056 239.89 13.006 6 0 0,
    -2.555798385226659, 1.815357757073081e7⟩,
  ⟨"mie/n-butane", 320.0, 5.0, Mie.alpha 1.8514 4.0887 273.64 13.65 6 0 0,
    -0.0024540594630409075, 13270.482037585603⟩,
  ⟨"mie/n-butane", 320.0, 9500.0, Mie.alpha 1.8514 4.0887 273.64 13.65 6 0 0,
    -3.117308724476831, 2.8075181355958604e6⟩,
  ⟨"mie/ethanol", 310.5, 5.0, Mie.alpha 1.96 3.4914 168.15 7.6134 6 2833.7 0.34558,
    -0.009693725856535934, 12783.862358271983⟩,
  ⟨"mie/ethanol", 310.5, 16000.0, Mie.alpha 1.96 3.4914 168.15 7.6134 6 2833.7 0.34558,
    -6.87702787151372, -3.3439423564540684e7⟩,
  ⟨"mie/decane", 400.0, 5.0, Mie.alpha 2.9976 4.589 400.79 18.885 6 0 0,
    -0.009276786382445685, 16474.382404917822⟩,
  ⟨"mie/decane", 400.0, 4400.0, Mie.alpha 2.9976 4.589 400.79 18.885 6 0 0,
    -5.350378542081722, -9.117222257692013e6⟩ ]

def actual (r : Example) : Float × Float :=
  let a := r.residual (Tangent.const r.T) ⟨r.c,1⟩
  (a.v, a.pressure r.T r.c)

def agrees (r : Example) : Bool :=
  let (a, p) := actual r
  (a - r.expectedAlpha).abs < 1e-9 && (p - r.expectedPressure).abs < 0.01

#guard cases.length == 32
#guard cases.all agrees

-- Two diameter conventions at the same parameters. See Reference/original.csv.
def originalCases : List Example := [
  ⟨"original/clapeyron/butane", 320.0, 5.0, Original.alpha .clapeyron 2.163 3.784 214 0 0,
    -0.0022446559637009002, 13273.284633334462⟩,
  ⟨"original/clapeyron/butane", 320.0, 9500.0, Original.alpha .clapeyron 2.163 3.784 214 0 0,
    -3.1027052191768947, 2.215213830675848e6⟩,
  ⟨"original/chapman1990/butane", 320.0, 5.0, Original.alpha .chapman1990 2.163 3.784 214 0 0,
    -0.002113150775543716, 13275.033449336795⟩,
  ⟨"original/chapman1990/butane", 320.0, 9500.0, Original.alpha .chapman1990 2.163 3.784 214 0 0,
    -3.033808332623857, -8.63433399172082e6⟩,
  ⟨"original/clapeyron/ethanol", 310.5, 5.0, Original.alpha .clapeyron 1.522 3.668 263.72 2616.52 0.012,
    -0.008797000240572788, 12795.32382222597⟩,
  ⟨"original/clapeyron/ethanol", 310.5, 9500.0, Original.alpha .clapeyron 1.522 3.668 263.72 2616.52 0.012,
    -4.90774562741671, -5.795060868579562e7⟩,
  ⟨"original/chapman1990/ethanol", 310.5, 5.0, Original.alpha .chapman1990 1.522 3.668 263.72 2616.52 0.012,
    -0.00857379781922992, 12798.171390864773⟩,
  ⟨"original/chapman1990/ethanol", 310.5, 9500.0, Original.alpha .chapman1990 1.522 3.668 263.72 2616.52 0.012,
    -4.821498760480611, -5.664105655433776e7⟩ ]

#guard originalCases.length == 8
#guard originalCases.all agrees

-- Exercise the existing checked input and the analytic derivative independently of AD.
#guard
  let input := Input.propaneSoftsaftModelSelectorInput Float
  match input.T_K, input.rho_mol_m3, input.model.components, input.X with
  | [t], [c], [f], [[x]] =>
    let p := Soft.pressure f.m f.sigmaA f.epsilonK 0 0 t c
    x == 1 && (p - 1054197.028869169).abs < 0.01
  | _, _, _, _ => false

#guard (Soft.pressure 1.74 3.635 234.8 3387 2641 310.5 (16940.722639184314 : Float)
  - 5616557.361468271).abs < 0.01

end LeanSAFT.Execution.PureTests
