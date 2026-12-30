import Verification.Mie.Global

/-!
# One-atmosphere pressure tests with selected Helmholtz summands deleted

Alsaifi et al. (2019), Table 1 and Figs. 3–4. Lafitte et al. (2013),
Eqs. 28–34. A mask deletes additive terms only, never the moments
inside the contact correction. The segment count is fixed.
-/
namespace MieCheck.Isobar
open LeanSAFT LeanSAFT.Pure Set Global

structure Mask where
  chain : Bool
  d1 : Bool
  d2 : Bool
  d3 : Bool
  deriving Repr

def full : Mask := ⟨true,true,true,true⟩
def noChain : Mask := {full with chain := false}
def noDisp : Mask := ⟨true,false,false,false⟩
def noD1 : Mask := {full with d1 := false}
def noD2 : Mask := {full with d2 := false}
def noD3 : Mask := {full with d3 := false}
def hard : Mask := {noDisp with chain := false}

noncomputable section
open LeanSAFT.Pure.Mie
def keep (flag : Bool) (x : ℝ) := if flag then x else 0

def disp (b : Mask) (m u a C zBar khs pref b1 b2 : ℝ) :=
  let f1 := fit a 7.5365557 (-37.60463) 71.745953 (-46.83552) (-2.467982) (-0.50272) 8.0956883
  let f2 := fit a (-359.44) 1825.6 (-3168.0) 1884.2 (-0.82376) (-3.1935) 3.709
  let f3 := fit a 1550.9 (-5070.1) 6534.6 (-3288.7) (-2.7171) 2.0883 0.0
  let f4 := fit a (-1.19932) 9.063632 (-17.9482) 11.34027 20.52142 (-56.6377) 40.53683
  let f5 := fit a (-1911.28) 21390.175 (-51320.7) 37064.54 1103.742 (-3264.61) 2556.181
  let f6 := fit a 9236.9 (-129430.0) 357230.0 (-315530.0) 1390.2 (-4518.2) 4241.6
  let chi := zBar*f1 + zBar^5*f2 + zBar^8*f3
  m * (keep b.d1 (pref*u*b1) + keep b.d2 (pref*u^2*C*khs*b2*(1+chi)/2) -
    keep b.d3 (zBar*f4*Real.exp (zBar*(zBar*f6 + f5))*u^3))

def energy (b : Mask) (m σ ε lr la εAB radiusRatio T c d : ℝ) :=
  let C := prefactor lr la
  let a := C * (1/(la-3) - 1/(lr-3))
  let x := σ/d
  let u := ε/T
  let ρ := c * numberScale
  let z := PC.packing Real.pi m ρ d
  let zb := PC.packing Real.pi m ρ σ
  let khs := hsFactor z
  let dk := hsSlope z
  let aa := integral z x la
  let rr := integral z x lr
  let aa2 := integral z x (2*la)
  let ar := integral z x (la+lr)
  let rr2 := integral z x (2*lr)
  let b1 := aa.1 - rr.1
  let db1 := aa.2 - rr.2
  let b2 := aa2.1 - 2*ar.1 + rr2.1
  let db2 := aa2.2 - 2*ar.2 + rr2.2
  let disp := disp b m u a C zb khs (ρ*m*d^3*2*Real.pi*C) b1 b2
  let g1 := C*(3*(b1+z*db1) - (aa.1*la - rr.1*lr))
  let g2 := C^2 * (3/2*(khs*b2 + z*(dk*b2 + khs*db2)) -
    (rr2.1*lr - ar.1*(la+lr) + aa2.1*la)*khs)
  let f := Real.exp (20*(0.57-a))
  let gamma := zb*(Real.exp u-1)*10*(1-(f-1)/(f+1))*Real.exp (-zb*6.7 - zb^2*8)
  let l := logContact z x
  let chain := (1-m) * (l + (u*g1 + u^2*g2*(1+gamma))/Real.exp l)
  let k := if εAB == 0 then 0 else
    ρ * (Real.exp (εAB/T)-1) * bondVolume σ (radiusRatio*σ) d * PC.contact z
  PC.spheres m z + keep b.chain chain + disp + association k


theorem full_eq (m σ ε r a e v T c d : ℝ) :
    energy full m σ ε r a e v T c d = Mie.atDiameter m σ ε r a e v T c d := rfl

def selectV {U : Inputs} {f : F} (flag : Bool) (x : V U f) :
    V U (fun d c => keep flag (f d c)) :=
  ⟨(if flag then x.read else Raw.q 0),by
    cases flag
    · exact (V.literal U 0 (x := 0) (by norm_num)).sound
    · exact x.sound⟩

end

def selectRaw (flag : Bool) (x : Raw) := if flag then x else Raw.q 0

@[simp] theorem read_select {U : Inputs} {f : F} (flag : Bool) (x : V U f) :
    (selectV flag x).read = selectRaw flag x.read := by cases flag <;> rfl


noncomputable section
open Check
variable {U : Inputs}
private def k3 (U : Inputs) := V.literal U 3 (x := 3) (by norm_num)
private def k1 (U : Inputs) := V.literal U 1 (x := 1) (by norm_num)
private def k2 (U : Inputs) := V.literal U 2 (x := 2) (by norm_num)
private def k7_5365557 (U : Inputs) := V.literal U 7.5365557 (x := 7.5365557) (by norm_num)
private def k37_60463 (U : Inputs) := V.literal U 37.60463 (x := 37.60463) (by norm_num)
private def k71_745953 (U : Inputs) := V.literal U 71.745953 (x := 71.745953) (by norm_num)
private def k46_83552 (U : Inputs) := V.literal U 46.83552 (x := 46.83552) (by norm_num)
private def k2_467982 (U : Inputs) := V.literal U 2.467982 (x := 2.467982) (by norm_num)
private def k0_50272 (U : Inputs) := V.literal U 0.50272 (x := 0.50272) (by norm_num)
private def k8_0956883 (U : Inputs) := V.literal U 8.0956883 (x := 8.0956883) (by norm_num)
private def k359_44 (U : Inputs) := V.literal U 359.44 (x := 359.44) (by norm_num)
private def k1825_6 (U : Inputs) := V.literal U 1825.6 (x := 1825.6) (by norm_num)
private def k3168_0 (U : Inputs) := V.literal U 3168.0 (x := 3168.0) (by norm_num)
private def k1884_2 (U : Inputs) := V.literal U 1884.2 (x := 1884.2) (by norm_num)
private def k0_82376 (U : Inputs) := V.literal U 0.82376 (x := 0.82376) (by norm_num)
private def k3_1935 (U : Inputs) := V.literal U 3.1935 (x := 3.1935) (by norm_num)
private def k3_709 (U : Inputs) := V.literal U 3.709 (x := 3.709) (by norm_num)
private def k1550_9 (U : Inputs) := V.literal U 1550.9 (x := 1550.9) (by norm_num)
private def k5070_1 (U : Inputs) := V.literal U 5070.1 (x := 5070.1) (by norm_num)
private def k6534_6 (U : Inputs) := V.literal U 6534.6 (x := 6534.6) (by norm_num)
private def k3288_7 (U : Inputs) := V.literal U 3288.7 (x := 3288.7) (by norm_num)
private def k2_7171 (U : Inputs) := V.literal U 2.7171 (x := 2.7171) (by norm_num)
private def k2_0883 (U : Inputs) := V.literal U 2.0883 (x := 2.0883) (by norm_num)
private def k0_0 (U : Inputs) := V.literal U 0.0 (x := 0.0) (by norm_num)
private def k1_19932 (U : Inputs) := V.literal U 1.19932 (x := 1.19932) (by norm_num)
private def k9_063632 (U : Inputs) := V.literal U 9.063632 (x := 9.063632) (by norm_num)
private def k17_9482 (U : Inputs) := V.literal U 17.9482 (x := 17.9482) (by norm_num)
private def k11_34027 (U : Inputs) := V.literal U 11.34027 (x := 11.34027) (by norm_num)
private def k20_52142 (U : Inputs) := V.literal U 20.52142 (x := 20.52142) (by norm_num)
private def k56_6377 (U : Inputs) := V.literal U 56.6377 (x := 56.6377) (by norm_num)
private def k40_53683 (U : Inputs) := V.literal U 40.53683 (x := 40.53683) (by norm_num)
private def k1911_28 (U : Inputs) := V.literal U 1911.28 (x := 1911.28) (by norm_num)
private def k21390_175 (U : Inputs) := V.literal U 21390.175 (x := 21390.175) (by norm_num)
private def k51320_7 (U : Inputs) := V.literal U 51320.7 (x := 51320.7) (by norm_num)
private def k37064_54 (U : Inputs) := V.literal U 37064.54 (x := 37064.54) (by norm_num)
private def k1103_742 (U : Inputs) := V.literal U 1103.742 (x := 1103.742) (by norm_num)
private def k3264_61 (U : Inputs) := V.literal U 3264.61 (x := 3264.61) (by norm_num)
private def k2556_181 (U : Inputs) := V.literal U 2556.181 (x := 2556.181) (by norm_num)
private def k9236_9 (U : Inputs) := V.literal U 9236.9 (x := 9236.9) (by norm_num)
private def k129430_0 (U : Inputs) := V.literal U 129430.0 (x := 129430.0) (by norm_num)
private def k357230_0 (U : Inputs) := V.literal U 357230.0 (x := 357230.0) (by norm_num)
private def k315530_0 (U : Inputs) := V.literal U 315530.0 (x := 315530.0) (by norm_num)
private def k1390_2 (U : Inputs) := V.literal U 1390.2 (x := 1390.2) (by norm_num)
private def k4518_2 (U : Inputs) := V.literal U 4518.2 (x := 4518.2) (by norm_num)
private def k4241_6 (U : Inputs) := V.literal U 4241.6 (x := 4241.6) (by norm_num)
private def k8 (U : Inputs) := V.literal U 8 (x := 8) (by norm_num)
private def k602214076 (U : Inputs) := V.literal U 602214076 (x := 602214076) (by norm_num)
private def k1000000000000000 (U : Inputs) := V.literal U 1000000000000000 (x := 1000000000000000) (by norm_num)
private def k20 (U : Inputs) := V.literal U 20 (x := 20) (by norm_num)
private def k0_57 (U : Inputs) := V.literal U 0.57 (x := 0.57) (by norm_num)
private def k10 (U : Inputs) := V.literal U 10 (x := 10) (by norm_num)
private def k6_7 (U : Inputs) := V.literal U 6.7 (x := 6.7) (by norm_num)
private def k0 (U : Inputs) := V.literal U 0 (x := 0) (by norm_num)
local infixl:65 " +ᵥ₁ " => V.add
local infixl:65 " -ᵥ₁ " => V.sub
local infixl:70 " *ᵥ₁ " => V.mul
local infixl:70 " /ᵥ₁ " => V.div
local infixr:80 " ^ᵥ₁ " => V.pow
local prefix:75 " -ᵥ₁ " => V.neg

def maskedV (b : Mask) {f0 f1 f2 f3 f4 f5 f6 f7 f8 : F} (m : V U f0) (u : V U f1) (a : V U f2) (C : V U f3) (zBar : V U f4) (khs : V U f5) (pref : V U f6) (b1 : V U f7) (b2 : V U f8) :
    V U (fun D R => disp b (f0 D R) (f1 D R) (f2 D R) (f3 D R) (f4 D R) (f5 D R) (f6 D R) (f7 D R) (f8 D R)) :=
  let f1 := fit a (k7_5365557 U) ( -ᵥ₁ (k37_60463 U)) (k71_745953 U) ( -ᵥ₁ (k46_83552 U)) ( -ᵥ₁ (k2_467982 U)) ( -ᵥ₁ (k0_50272 U)) (k8_0956883 U)
  let f2 := fit a ( -ᵥ₁ (k359_44 U)) (k1825_6 U) ( -ᵥ₁ (k3168_0 U)) (k1884_2 U) ( -ᵥ₁ (k0_82376 U)) ( -ᵥ₁ (k3_1935 U)) (k3_709 U)
  let f3 := fit a (k1550_9 U) ( -ᵥ₁ (k5070_1 U)) (k6534_6 U) ( -ᵥ₁ (k3288_7 U)) ( -ᵥ₁ (k2_7171 U)) (k2_0883 U) (k0_0 U)
  let f4 := fit a ( -ᵥ₁ (k1_19932 U)) (k9_063632 U) ( -ᵥ₁ (k17_9482 U)) (k11_34027 U) (k20_52142 U) ( -ᵥ₁ (k56_6377 U)) (k40_53683 U)
  let f5 := fit a ( -ᵥ₁ (k1911_28 U)) (k21390_175 U) ( -ᵥ₁ (k51320_7 U)) (k37064_54 U) (k1103_742 U) ( -ᵥ₁ (k3264_61 U)) (k2556_181 U)
  let f6 := fit a (k9236_9 U) ( -ᵥ₁ (k129430_0 U)) (k357230_0 U) ( -ᵥ₁ (k315530_0 U)) (k1390_2 U) ( -ᵥ₁ (k4518_2 U)) (k4241_6 U)
  let chi := zBar *ᵥ₁ f1 +ᵥ₁ zBar ^ᵥ₁ 5 *ᵥ₁ f2 +ᵥ₁ zBar ^ᵥ₁ 8 *ᵥ₁ f3
  m *ᵥ₁ (selectV b.d1 (pref *ᵥ₁ u *ᵥ₁ b1) +ᵥ₁ selectV b.d2 (pref *ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ C *ᵥ₁ khs *ᵥ₁ b2 *ᵥ₁ ((k1 U) +ᵥ₁ chi) /ᵥ₁ (k2 U)) -ᵥ₁
    selectV b.d3 (zBar *ᵥ₁ f4 *ᵥ₁ V.ex (zBar *ᵥ₁ (zBar *ᵥ₁ f6 +ᵥ₁ f5)) *ᵥ₁ u ^ᵥ₁ 3))

def runV (b : Mask) (U : Inputs) (m0 σ0 ε0 lr0 la0 eAB ratio T0 : ℚ) :
    V U (fun D R => energy b (m0:ℝ) σ0 ε0 lr0 la0 eAB ratio T0 R D) :=
  let m := V.q U m0
  let σ := V.q U σ0
  let ε := V.q U ε0
  let lr := V.q U lr0
  let la := V.q U la0
  let εAB := V.q U eAB
  let radiusRatio := V.q U ratio
  let T := V.q U T0
  let c := V.density U
  let d := V.diameter U
  let C := prefactor lr la
  let a := C *ᵥ₁ ((k1 U) /ᵥ₁ (la -ᵥ₁ (k3 U)) -ᵥ₁ (k1 U) /ᵥ₁ (lr -ᵥ₁ (k3 U)))
  let x := σ /ᵥ₁ d
  let u := ε /ᵥ₁ T
  let ρ := c *ᵥ₁ ((k602214076 U) /ᵥ₁ (k1000000000000000 U))
  let z := packing (V.pi U) m ρ d
  let zb := packing (V.pi U) m ρ σ
  let khs := hsFactor z
  let dk := hsSlope z
  let aa := integral z x la
  let rr := integral z x lr
  let aa2 := integral z x ((k2 U) *ᵥ₁ la)
  let ar := integral z x (la +ᵥ₁ lr)
  let rr2 := integral z x ((k2 U) *ᵥ₁ lr)
  let b1 := aa.1 -ᵥ₁ rr.1
  let db1 := aa.2 -ᵥ₁ rr.2
  let b2 := aa2.1 -ᵥ₁ (k2 U) *ᵥ₁ ar.1 +ᵥ₁ rr2.1
  let db2 := aa2.2 -ᵥ₁ (k2 U) *ᵥ₁ ar.2 +ᵥ₁ rr2.2
  let disp := maskedV b m u a C zb khs (ρ *ᵥ₁ m *ᵥ₁ d ^ᵥ₁ 3 *ᵥ₁ (k2 U) *ᵥ₁ (V.pi U) *ᵥ₁ C) b1 b2
  let g1 := C *ᵥ₁ ((k3 U) *ᵥ₁ (b1 +ᵥ₁ z *ᵥ₁ db1) -ᵥ₁ (aa.1 *ᵥ₁ la -ᵥ₁ rr.1 *ᵥ₁ lr))
  let g2 := C ^ᵥ₁ 2 *ᵥ₁ ((k3 U) /ᵥ₁ (k2 U) *ᵥ₁ (khs *ᵥ₁ b2 +ᵥ₁ z *ᵥ₁ (dk *ᵥ₁ b2 +ᵥ₁ khs *ᵥ₁ db2))  -ᵥ₁
    (rr2.1 *ᵥ₁ lr -ᵥ₁ ar.1 *ᵥ₁ (la +ᵥ₁ lr) +ᵥ₁ aa2.1 *ᵥ₁ la) *ᵥ₁ khs)
  let f := V.ex ((k20 U) *ᵥ₁ ((k0_57 U) -ᵥ₁ a))
  let gamma := zb *ᵥ₁ (V.ex u -ᵥ₁ (k1 U)) *ᵥ₁ (k10 U) *ᵥ₁ ((k1 U) -ᵥ₁ (f -ᵥ₁ (k1 U)) /ᵥ₁ (f +ᵥ₁ (k1 U))) *ᵥ₁ V.ex ( -ᵥ₁ zb *ᵥ₁ (k6_7 U) -ᵥ₁ zb ^ᵥ₁ 2 *ᵥ₁ (k8 U))
  let l := logContact z x
  let chain := ((k1 U) -ᵥ₁ m) *ᵥ₁ (l +ᵥ₁ (u *ᵥ₁ g1 +ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ g2 *ᵥ₁ ((k1 U) +ᵥ₁ gamma)) /ᵥ₁ V.ex l)
  let k := V.choose eAB (k0 U) (ρ *ᵥ₁ (V.ex (εAB /ᵥ₁ T) -ᵥ₁ (k1 U)) *ᵥ₁ bondVolume σ (radiusRatio *ᵥ₁ σ) d *ᵥ₁ contact z)
  spheres m z +ᵥ₁ selectV b.chain chain +ᵥ₁ disp +ᵥ₁ association k

end

section
open Raw
local infixl:65 " +ᵥ₂ " => Raw.add
local infixl:65 " -ᵥ₂ " => Raw.sub
local infixl:70 " *ᵥ₂ " => Raw.mul
local infixl:70 " /ᵥ₂ " => Raw.div
local infixr:80 " ^ᵥ₂ " => Raw.pow
local prefix:75 " -ᵥ₂ " => Raw.neg

def maskedRaw (b : Mask) (m : Raw) (u : Raw) (a : Raw) (C : Raw) (zBar : Raw) (khs : Raw) (pref : Raw) (b1 : Raw) (b2 : Raw) : Raw :=
  let f1 := fit a (q 7.5365557) ( -ᵥ₂ (q 37.60463)) (q 71.745953) ( -ᵥ₂ (q 46.83552)) ( -ᵥ₂ (q 2.467982)) ( -ᵥ₂ (q 0.50272)) (q 8.0956883)
  let f2 := fit a ( -ᵥ₂ (q 359.44)) (q 1825.6) ( -ᵥ₂ (q 3168.0)) (q 1884.2) ( -ᵥ₂ (q 0.82376)) ( -ᵥ₂ (q 3.1935)) (q 3.709)
  let f3 := fit a (q 1550.9) ( -ᵥ₂ (q 5070.1)) (q 6534.6) ( -ᵥ₂ (q 3288.7)) ( -ᵥ₂ (q 2.7171)) (q 2.0883) (q 0.0)
  let f4 := fit a ( -ᵥ₂ (q 1.19932)) (q 9.063632) ( -ᵥ₂ (q 17.9482)) (q 11.34027) (q 20.52142) ( -ᵥ₂ (q 56.6377)) (q 40.53683)
  let f5 := fit a ( -ᵥ₂ (q 1911.28)) (q 21390.175) ( -ᵥ₂ (q 51320.7)) (q 37064.54) (q 1103.742) ( -ᵥ₂ (q 3264.61)) (q 2556.181)
  let f6 := fit a (q 9236.9) ( -ᵥ₂ (q 129430.0)) (q 357230.0) ( -ᵥ₂ (q 315530.0)) (q 1390.2) ( -ᵥ₂ (q 4518.2)) (q 4241.6)
  let chi := zBar *ᵥ₂ f1 +ᵥ₂ zBar ^ᵥ₂ 5 *ᵥ₂ f2 +ᵥ₂ zBar ^ᵥ₂ 8 *ᵥ₂ f3
  m *ᵥ₂ (selectRaw b.d1 (pref *ᵥ₂ u *ᵥ₂ b1) +ᵥ₂ selectRaw b.d2 (pref *ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ C *ᵥ₂ khs *ᵥ₂ b2 *ᵥ₂ ((q 1) +ᵥ₂ chi) /ᵥ₂ (q 2)) -ᵥ₂
    selectRaw b.d3 (zBar *ᵥ₂ f4 *ᵥ₂ Raw.ex (zBar *ᵥ₂ (zBar *ᵥ₂ f6 +ᵥ₂ f5)) *ᵥ₂ u ^ᵥ₂ 3))

def runRaw (b : Mask) (U : Inputs) (m0 σ0 ε0 lr0 la0 eAB ratio T0 : ℚ) : Raw :=
  let m := q m0
  let σ := q σ0
  let ε := q ε0
  let lr := q lr0
  let la := q la0
  let εAB := q eAB
  let radiusRatio := q ratio
  let T := q T0
  let c := Raw.density U
  let d := Raw.diameter U
  let C := prefactor lr la
  let a := C *ᵥ₂ ((q 1) /ᵥ₂ (la -ᵥ₂ (q 3)) -ᵥ₂ (q 1) /ᵥ₂ (lr -ᵥ₂ (q 3)))
  let x := σ /ᵥ₂ d
  let u := ε /ᵥ₂ T
  let ρ := c *ᵥ₂ ((q 602214076) /ᵥ₂ (q 1000000000000000))
  let z := packing pi m ρ d
  let zb := packing pi m ρ σ
  let khs := hsFactor z
  let dk := hsSlope z
  let aa := integral z x la
  let rr := integral z x lr
  let aa2 := integral z x ((q 2) *ᵥ₂ la)
  let ar := integral z x (la +ᵥ₂ lr)
  let rr2 := integral z x ((q 2) *ᵥ₂ lr)
  let b1 := aa.1 -ᵥ₂ rr.1
  let db1 := aa.2 -ᵥ₂ rr.2
  let b2 := aa2.1 -ᵥ₂ (q 2) *ᵥ₂ ar.1 +ᵥ₂ rr2.1
  let db2 := aa2.2 -ᵥ₂ (q 2) *ᵥ₂ ar.2 +ᵥ₂ rr2.2
  let disp := maskedRaw b m u a C zb khs (ρ *ᵥ₂ m *ᵥ₂ d ^ᵥ₂ 3 *ᵥ₂ (q 2) *ᵥ₂ pi *ᵥ₂ C) b1 b2
  let g1 := C *ᵥ₂ ((q 3) *ᵥ₂ (b1 +ᵥ₂ z *ᵥ₂ db1) -ᵥ₂ (aa.1 *ᵥ₂ la -ᵥ₂ rr.1 *ᵥ₂ lr))
  let g2 := C ^ᵥ₂ 2 *ᵥ₂ ((q 3) /ᵥ₂ (q 2) *ᵥ₂ (khs *ᵥ₂ b2 +ᵥ₂ z *ᵥ₂ (dk *ᵥ₂ b2 +ᵥ₂ khs *ᵥ₂ db2))  -ᵥ₂
    (rr2.1 *ᵥ₂ lr -ᵥ₂ ar.1 *ᵥ₂ (la +ᵥ₂ lr) +ᵥ₂ aa2.1 *ᵥ₂ la) *ᵥ₂ khs)
  let f := Raw.ex ((q 20) *ᵥ₂ ((q 0.57) -ᵥ₂ a))
  let gamma := zb *ᵥ₂ (Raw.ex u -ᵥ₂ (q 1)) *ᵥ₂ (q 10) *ᵥ₂ ((q 1) -ᵥ₂ (f -ᵥ₂ (q 1)) /ᵥ₂ (f +ᵥ₂ (q 1))) *ᵥ₂ Raw.ex ( -ᵥ₂ zb *ᵥ₂ (q 6.7) -ᵥ₂ zb ^ᵥ₂ 2 *ᵥ₂ (q 8))
  let l := logContact z x
  let chain := ((q 1) -ᵥ₂ m) *ᵥ₂ (l +ᵥ₂ (u *ᵥ₂ g1 +ᵥ₂ u ^ᵥ₂ 2 *ᵥ₂ g2 *ᵥ₂ ((q 1) +ᵥ₂ gamma)) /ᵥ₂ Raw.ex l)
  let k := Raw.choose eAB (q 0) (ρ *ᵥ₂ (Raw.ex (εAB /ᵥ₂ T) -ᵥ₂ (q 1)) *ᵥ₂ bondVolume σ (radiusRatio *ᵥ₂ σ) d *ᵥ₂ contact z)
  spheres m z +ᵥ₂ selectRaw b.chain chain +ᵥ₂ disp +ᵥ₂ association k

end

set_option maxHeartbeats 1400000 in
theorem run_eq (b : Mask) (u : Inputs) (m σ ε lr la eAB ratio T : ℚ) :
    (runV b u m σ ε lr la eAB ratio T).read =
      runRaw b u m σ ε lr la eAB ratio T := by
  simp only [runV,runRaw,maskedV,maskedRaw]
  simp
  rfl


open Examples

structure Trial where
  f : Fluid
  b : Mask
  fixed : Bool := false

namespace Trial
def diam (s : Trial) := if s.fixed then I.pt s.f.bh.d₂ else band s.f
def args (s : Trial) (x : I) : Inputs := ⟨x.var,J.const s.diam⟩

def jet (s : Trial) (x : I) :=
  let f := s.f
  runRaw s.b (s.args x) f.m f.bh.σ f.bh.e f.bh.p 6 f.energy f.radius f.bh.T

def pj (s : Trial) (x : I) :=
  (x.var.mul (J.const (I.pt s.f.rt))).mul
    ((J.const (I.pt 1)).add (x.var.mul (s.jet x).b))

noncomputable def A (s : Trial) (d c : ℝ) :=
  let f := s.f
  energy s.b f.m f.bh.σ f.bh.e f.bh.p (↑(6:ℚ)) f.energy f.radius f.bh.T c d

noncomputable def P (s : Trial) (d c : ℝ) :=
  c * (s.f.rt:ℝ) * (1 + c * deriv (s.A d) c)

theorem unchanged (f : Fluid) : (Trial.mk f full false).P = f.P := by
  funext d c
  unfold P Fluid.P A Fluid.residual
  simp only [full_eq]

theorem along {s : Trial} {x : I} {d : ℝ}
    (ok : (s.jet x).ok) (hd : s.diam.Mem d) :
    Slope x (s.pj x).t (s.P d) ∧
    ∀ c, x.Mem c → (s.pj x).v.Mem (s.P d c) := by
  let f := s.f
  let u := s.args x
  let y := runV s.b u f.m f.bh.σ f.bh.e f.bh.p 6 f.energy f.radius f.bh.T
  have he : y.read = s.jet x := run_eq ..
  rw [← he] at ok
  obtain ⟨g,hg⟩ := y.sound ok (fun _ => d) (fun c => c)
  let p := fun c : ℝ => c * (s.f.rt:ℝ) * (1 + c * g c)
  have aux (t : ℝ) (ht : x.Mem t) :
      s.P d t = p t ∧ (s.pj x).Tracks p t := by
    have hc := I.variable_ok ht
    obtain ⟨h,_,b⟩ := hg t (J.fixed hd) hc
    change HasDerivAt (s.A d) (g t) t at h
    refine ⟨by unfold P; rw [h.deriv],?_⟩
    unfold pj
    rw [← he]
    have one : (J.const (I.pt 1)).Tracks (fun _ => 1) t :=
      J.fixed (by simpa using I.mem_pt 1)
    exact (hc.mul (J.fixed (I.mem_pt _))).mul (one.add (hc.mul b))
  refine ⟨Slope.make (g := p) (fun t ht => ⟨(aux t ht).1,(aux t ht).2.2⟩),?_⟩
  intro t ht
  rw [(aux t ht).1]
  exact (aux t ht).2.1

def away (a : I) := decide (a.hi < 101325 ∨ 101325 < a.lo)

def clearBox (s : Trial) (x : I) :=
  let t := (s.pj x).t
  let a := I.pt (mid x)
  (s.jet x).ok && (away (s.pj x).v ||
    ((s.jet a).ok && decide (x.lo ≤ x.hi ∧ t.lo ≤ t.hi) &&
    away (Slope.shift (s.pj a).v t x (mid x))))

def oneBox (s : Trial) (x : I) :=
  let t := (s.pj x).t
  let a := I.pt x.lo
  let b := I.pt x.hi
  (s.jet x).ok && decide (x.lo < x.hi ∧ (0 < t.lo ∨ t.hi < 0)) &&
    (s.jet a).ok && (s.jet b).ok &&
    decide (((s.pj a).v.hi < 101325 ∧ 101325 < (s.pj b).v.lo) ∨
      ((s.pj b).v.hi < 101325 ∧ 101325 < (s.pj a).v.lo))

def count (s : Trial) : ℕ → I → Option ℕ
  | n,x =>
    if s.clearBox x then some 0 else if s.oneBox x then some 1 else
    match n with
    | 0 => none
    | k+1 => do
      let a ← count s k (left x)
      let b ← count s k (right x)
      return a+b
end Trial

/-- Only the four molecular parameters, T and the band centre enter
the isobar calculation. The remaining quadrature fields are unused. -/
def methane : Fluid := ⟨{Tight.methane with T := 120,d₂ := 3.659570455071},1,0,0⟩
def octane : Fluid :=
  ⟨⟨4.4696,17.378,369.18,100,0.9072,12,0,0,0,4.436007988880⟩,2.6253,0,0⟩


namespace Trial

noncomputable def roots (s : Trial) (d : ℝ) (x : I) :=
  {c : ℝ | c ∈ Ioc (x.lo:ℝ) (x.hi:ℝ) ∧ s.P d c = 101325}

def Exact (s : Trial) (d : ℝ) (x : I) (n : ℕ) :=
  (s.roots d x).Finite ∧ (s.roots d x).ncard = n

variable {s : Trial} {d : ℝ} {x : I}

theorem apart {a : I} {y : ℝ} (h : a.Mem y) (ok : away a) : y ≠ 101325 := by
  simp only [away,decide_eq_true_eq] at ok
  rcases ok with l|r
  · exact (h.2.trans_lt (show (a.hi:ℝ) < 101325 by exact_mod_cast l)).ne
  · exact ((show (101325:ℝ) < a.lo by exact_mod_cast r).trans_le h.1).ne'

theorem clear_ok (hd : s.diam.Mem d) (ok : s.clearBox x) :
    s.Exact d x 0 := by
  simp only [clearBox,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hs,hp⟩ := along ok.1 hd
  have he : s.roots d x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro c ⟨hc,hc'⟩
    have h : x.Mem c := ⟨hc.1.le,hc.2⟩
    rcases ok.2 with h₁|⟨⟨ha,hx,ht⟩,hb⟩
    · exact apart (hp c h) h₁ hc'
    have hm : x.Mem (mid x) := by
      have hle : (x.lo:ℝ) ≤ x.hi := by exact_mod_cast hx
      unfold I.Mem mid
      push_cast
      constructor <;> linarith
    have hv := (along ha hd).2 _ (I.mem_pt (mid x))
    exact apart (hs.move hm h hv h ht) hb hc'
  simp [Exact,he]

theorem one_ok (hd : s.diam.Mem d) (ok : s.oneBox x) :
    s.Exact d x 1 := by
  simp only [oneBox,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,lt,hr⟩,ha⟩,hb⟩,ends⟩ := ok
  have hs := (along h hd).1
  have hl := (along ha hd).2 _ (I.mem_pt x.lo)
  have hu := (along hb hd).2 _ (I.mem_pt x.hi)
  have hle : (x.lo:ℝ) ≤ x.hi := by exact_mod_cast lt.le
  have aux : ∃ c ∈ Icc (x.lo:ℝ) (x.hi:ℝ), s.P d c = 101325 ∧ s.P d x.lo ≠ 101325 := by
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · have h₁ : s.P d x.lo < 101325 := hl.2.trans_lt (by exact_mod_cast a)
      have h₂ : 101325 < s.P d x.hi := lt_of_lt_of_le (by exact_mod_cast b) hu.1
      obtain ⟨c,hc,e⟩ := intermediate_value_Icc hle hs.cont ⟨h₁.le,h₂.le⟩
      exact ⟨c,hc,e,h₁.ne⟩
    · have h₁ : s.P d x.hi < 101325 := hu.2.trans_lt (by exact_mod_cast a)
      have h₂ : 101325 < s.P d x.lo := lt_of_lt_of_le (by exact_mod_cast b) hl.1
      obtain ⟨c,hc,e⟩ := intermediate_value_Icc' hle hs.cont ⟨h₁.le,h₂.le⟩
      exact ⟨c,hc,e,h₂.ne'⟩
  obtain ⟨c,hc,e,ne⟩ := aux
  have he : s.roots d x = {c} := by
    ext y
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hy,ey⟩
      by_contra hn
      obtain ⟨v,hv,eq⟩ := hs.sec y c ⟨hy.1.le,hy.2⟩ hc hn
      have nz : v ≠ 0 := by
        rcases hr with t|t
        · exact (I.pos hv t).ne'
        · exact (hv.2.trans_lt (show (((s.pj x).t.hi):ℝ) < 0 by exact_mod_cast t)).ne
      rw [e,ey,sub_self] at eq
      exact (mul_ne_zero nz (sub_ne_zero.mpr (Ne.symm hn))) eq.symm
    · rintro rfl
      exact ⟨⟨lt_of_le_of_ne hc.1 (fun eq => ne (eq.symm ▸ e)),hc.2⟩,e⟩
  simp [Exact,he]

theorem join {a b : ℕ} (ha : s.Exact d (left x) a) (hb : s.Exact d (right x) b)
    (ord : x.lo ≤ x.hi) : s.Exact d x (a+b) := by
  have lo : (x.lo:ℝ) ≤ mid x := by exact_mod_cast (show x.lo ≤ mid x by unfold mid; linarith)
  have hi : (mid x:ℝ) ≤ x.hi := by exact_mod_cast (show mid x ≤ x.hi by unfold mid; linarith)
  have eq : s.roots d x = s.roots d (left x) ∪ s.roots d (right x) := by
    ext c
    simp only [roots,mem_ofPred_eq,mem_union,left,right,mem_Ioc]
    constructor
    · rintro ⟨⟨l,h⟩,e⟩
      rcases le_or_gt c (mid x:ℝ) with u|u
      · exact Or.inl ⟨⟨l,u⟩,e⟩
      · exact Or.inr ⟨⟨u,h⟩,e⟩
    · rintro (⟨⟨l,h⟩,e⟩|⟨⟨l,h⟩,e⟩)
      · exact ⟨⟨l,h.trans hi⟩,e⟩
      · exact ⟨⟨lo.trans_lt l,h⟩,e⟩
  have dis : Disjoint (s.roots d (left x)) (s.roots d (right x)) :=
    disjoint_left.mpr fun _ l r => (not_lt_of_ge l.1.2) r.1.1
  unfold Exact
  rw [eq,ncard_union_eq dis ha.1 hb.1,ha.2,hb.2]
  exact ⟨ha.1.union hb.1,rfl⟩

theorem count_ok {n k : ℕ} (hd : s.diam.Mem d) (ord : x.lo ≤ x.hi)
    (ok : s.count k x = some n) : s.Exact d x n := by
  induction k generalizing x n with
  | zero =>
    rw [count] at ok
    split at ok
    · cases ok; exact clear_ok hd ‹_›
    · split at ok
      · cases ok; exact one_ok hd ‹_›
      · contradiction
  | succ k ih =>
    rw [count] at ok
    split at ok
    · cases ok; exact clear_ok hd ‹_›
    · split at ok
      · cases ok; exact one_ok hd ‹_›
      · cases hl : s.count k (left x) with
        | none => simp [hl] at ok
        | some a =>
          cases hr : s.count k (right x) with
          | none => simp [hl,hr] at ok
          | some b =>
            simp [hl,hr] at ok
            subst n
            exact join (ih (by simp [left,mid]; linarith) hl)
              (ih (by simp [right,mid]; linarith) hr) ord
end Trial


def bhOk (f : Fluid) (a : ℚ) :=
  let c := f.bh
  let q := Tight.integralBox c.σ c.p (Tight.energyBox c.p c.e c.T) a 12
  q.ok && decide (6 < c.p ∧ 0 < c.e ∧ 0 < c.T ∧ 0 < a ∧ a < 1 ∧
    (band f).lo ≤ q.lo ∧ q.hi ≤ (band f).hi)

theorem bh_sound {f : Fluid} {a : ℚ} (ok : bhOk f a) :
    (band f).Mem f.bh.exactD := by
  simp only [bhOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hq,hp,he,ht,ha,hb,hl,hu⟩ := ok
  have hp' : 6 < (f.bh.p:ℝ) := by exact_mod_cast hp
  have he' : 0 < (f.bh.e:ℝ) := by exact_mod_cast he
  have ht' : 0 < (f.bh.T:ℝ) := by exact_mod_cast ht
  have h := Tight.integral_ok f.bh.σ hp' (Tight.energy_ok f.bh.e f.bh.T hp')
    (div_pos (mul_pos (Mie.normalization_pos (by norm_num) hp') he') ht')
    (l:=a) (by exact_mod_cast ha) (by exact_mod_cast hb.le) 12 hq
  exact ⟨le_trans (by exact_mod_cast hl) h.1,h.2.trans (by exact_mod_cast hu)⟩

theorem methane_BH : (band methane).Mem methane.bh.exactD :=
  bh_sound (a:=0.8296) (by native_decide)

theorem octane_BH : (band octane).Mem octane.bh.exactD :=
  bh_sound (a:=0.9071) (by native_decide)

/-- For m=1 the entire contact term is identically zero. Eliminating it
first avoids asking for log(1-η) on the other side of the packing pole. -/
theorem monomer_eq {f : Fluid} (h : f.m = 1) (b : Mask) (fixed : Bool) :
    (Trial.mk f b fixed).P = (Trial.mk f {b with chain := false} fixed).P := by
  have he : (Trial.mk f b fixed).A = (Trial.mk f {b with chain := false} fixed).A := by
    funext d c
    simp [Trial.A,energy,disp,h,keep]
  unfold Trial.P
  rw [he]


/-- For a monomer pre-eliminate connectivity so its log is never required.
All other masks are evaluated literally. -/
def effective (f : Fluid) (b : Mask) := if f.m = 1 then {b with chain := false} else b

theorem same (f : Fluid) (b : Mask) (fixed : Bool) :
    (Trial.mk f b fixed).P = (Trial.mk f (effective f b) fixed).P := by
  unfold effective
  split
  · exact monomer_eq ‹_› b fixed
  · rfl

structure Test where
  b : Mask
  lo : ℚ
  hi : ℚ
  n : ℕ
  deriving Repr

def check (f : Fluid) (fixed : Bool) (t : Test) :=
  decide (0 < t.lo ∧ t.lo < t.hi) &&
    (Trial.mk f (effective f t.b) fixed).count 15 ⟨t.lo,t.hi⟩ == some t.n

/-- Half-open density windows in mol/m³. 'fixed' uses the decimal
diameter exactly. Otherwise the entire BH enclosure is covered. -/
def Verified (f : Fluid) (fixed : Bool) (tests : List Test) : Prop :=
  ∀ t ∈ tests, ∀ d, (Trial.mk f t.b fixed).diam.Mem d →
    (Trial.mk f t.b fixed).Exact d ⟨t.lo,t.hi⟩ t.n

theorem verify {f : Fluid} {fixed : Bool} {tests : List Test}
    (ok : tests.all (check f fixed)) : Verified f fixed tests := by
  intro t ht d hd
  have h := List.all_eq_true.mp ok t ht
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have e := Trial.count_ok (s:=⟨f,effective f t.b,fixed⟩) (x:=⟨t.lo,t.hi⟩)
    (d:=d) hd h.1.2.le h.2
  unfold Trial.Exact Trial.roots at e ⊢
  rw [same f t.b fixed]
  exact e

def row (l h : ℚ) (allTerms chainOff dispersionOff firstOff secondOff thirdOff hs : ℕ) :=
  [Test.mk full l h allTerms,⟨noChain,l,h,chainOff⟩,⟨noDisp,l,h,dispersionOff⟩,
   ⟨noD1,l,h,firstOff⟩,⟨noD2,l,h,secondOff⟩,⟨noD3,l,h,thirdOff⟩,⟨hard,l,h,hs⟩]

/-- Ten disjoint windows suggested by the numerical scan. The last six
are formal continuation tests above unit packing. -/
def ten : List Test :=
  [⟨full,103.75,104.25,1⟩,⟨full,4878.17,4878.67,1⟩,⟨full,25341.06,25341.56,1⟩,
   ⟨full,61656.6,61657.1,1⟩,⟨full,65946.49,65946.99,1⟩,⟨full,66312.02,66312.52,1⟩,
   ⟨full,66444.86,66445.36,1⟩,⟨full,66644.67,66645.17,1⟩,
   ⟨full,67323.18,67323.68,1⟩,⟨full,146728.76,146729.26,1⟩]

def cold : Fluid := ⟨{Tight.methane with T := 20,d₂ := 3.723214165311},1,0,0⟩

/-- The same windows for each deletion. -/
def methaneTests : List Test :=
  row 61655 61659 1 1 0 0 1 1 0 ++
  row 66310 66315 1 1 0 0 0 1 0 ++
  row 66444 66455 1 1 0 0 1 1 0 ++
  row 66643 66647 1 1 0 0 0 1 0 ++
  [⟨noD1,66342,66344,1⟩]

def octaneTests : List Test :=
  row 1596 1597 1 0 0 0 0 0 0 ++
  row 4746 4747 1 0 0 0 0 0 0 ++
  row 7395 7397 1 0 0 0 0 1 0 ++
  row 10939.24 10939.27 1 0 0 0 0 1 0 ++
  [⟨noChain,7243,7245,1⟩,⟨noChain,13583,13584,1⟩,
   ⟨noDisp,1447,1449,1⟩,⟨noDisp,10501.60,10501.63,1⟩,
   ⟨noD1,1489,1491,1⟩,⟨noD1,10585.50,10585.53,1⟩,
   ⟨noD2,1583,1585,1⟩,⟨noD2,4839,4840,1⟩,⟨noD2,7239,7241,1⟩,
   ⟨noD2,10927.79,10927.82,1⟩,⟨noD3,1571,1572,1⟩,⟨noD3,4706,4707,1⟩]

def coldTests : List Test :=
  [⟨full,10192,10195,1⟩,⟨full,16532,16535,1⟩,⟨noD3,10192,10195,0⟩,
   ⟨noD3,16532,16535,0⟩,⟨noD2,10160,10164,1⟩,⟨noD2,17025,17029,1⟩]

#print axioms Trial.count_ok
#print axioms verify


theorem methane_ten : Verified methane true ten := verify (by native_decide)
theorem methane_deletions : Verified methane true methaneTests := verify (by native_decide)
theorem octane_deletions : Verified octane true octaneTests := verify (by native_decide)
theorem cold_deletions : Verified cold true coldTests := verify (by native_decide)

#print axioms methane_ten
#print axioms methane_deletions
#print axioms octane_deletions
#print axioms cold_deletions


end MieCheck.Isobar
