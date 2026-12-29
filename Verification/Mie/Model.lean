import Verification.Mie.Derivatives

/-!
# Interval evaluation of the pure Mie model

Each return type is indexed by the original real definition. Lean checks
the match to the scalar EOS by definitional equality at every block.
-/
noncomputable section
namespace MieCheck
open LeanSAFT.Pure

namespace V
variable {U : Domain} {f g : F}

def literal (U : Domain) (n : ℚ) {x : ℝ} (h : (n:ℝ) = x) : V U (fun _ _ => x) :=
  fixed U (I.pt n) (by rw [← h]; exact I.mem_pt n)

def choose (e : ℚ) (x : V U f) (y : V U g) :
    V U (fun d c => if (e:ℝ) == 0 then f d c else g d c) :=
  ⟨Raw.choose e x.read y.read,by
    by_cases h : e = 0
    · simpa [Raw.choose,h] using x.sound
    · simpa [Raw.choose,h] using y.sound⟩
end V

local infixl:65 " +ᵥ₁ " => V.add
local infixl:65 " -ᵥ₁ " => V.sub
local infixl:70 " *ᵥ₁ " => V.mul
local infixl:70 " /ᵥ₁ " => V.div
local infixr:80 " ^ᵥ₁ " => V.pow
local prefix:75 " -ᵥ₁ " => V.neg


namespace Check

variable {U : Domain}

private def k6 (U : Domain) := V.literal U 6 (x := 6) (by norm_num)
private def k4 (U : Domain) := V.literal U 4 (x := 4) (by norm_num)
private def k3 (U : Domain) := V.literal U 3 (x := 3) (by norm_num)
private def k1 (U : Domain) := V.literal U 1 (x := 1) (by norm_num)
private def k2 (U : Domain) := V.literal U 2 (x := 2) (by norm_num)
private def k5 (U : Domain) := V.literal U 5 (x := 5) (by norm_num)
private def k0_81096 (U : Domain) := V.literal U 0.81096 (x := 0.81096) (by norm_num)
private def k1_7888 (U : Domain) := V.literal U 1.7888 (x := 1.7888) (by norm_num)
private def k37_578 (U : Domain) := V.literal U 37.578 (x := 37.578) (by norm_num)
private def k92_284 (U : Domain) := V.literal U 92.284 (x := 92.284) (by norm_num)
private def k1_0205 (U : Domain) := V.literal U 1.0205 (x := 1.0205) (by norm_num)
private def k19_341 (U : Domain) := V.literal U 19.341 (x := 19.341) (by norm_num)
private def k151_26 (U : Domain) := V.literal U 151.26 (x := 151.26) (by norm_num)
private def k463_50 (U : Domain) := V.literal U 463.50 (x := 463.50) (by norm_num)
private def k1_9057 (U : Domain) := V.literal U 1.9057 (x := 1.9057) (by norm_num)
private def k22_845 (U : Domain) := V.literal U 22.845 (x := 22.845) (by norm_num)
private def k228_14 (U : Domain) := V.literal U 228.14 (x := 228.14) (by norm_num)
private def k973_92 (U : Domain) := V.literal U 973.92 (x := 973.92) (by norm_num)
private def k1_0885 (U : Domain) := V.literal U 1.0885 (x := 1.0885) (by norm_num)
private def k6_1962 (U : Domain) := V.literal U 6.1962 (x := 6.1962) (by norm_num)
private def k106_98 (U : Domain) := V.literal U 106.98 (x := 106.98) (by norm_num)
private def k677_64 (U : Domain) := V.literal U 677.64 (x := 677.64) (by norm_num)
private def k4_5 (U : Domain) := V.literal U 4.5 (x := 4.5) (by norm_num)
private def k2_5 (U : Domain) := V.literal U 2.5 (x := 2.5) (by norm_num)
private def k7_5365557 (U : Domain) := V.literal U 7.5365557 (x := 7.5365557) (by norm_num)
private def k37_60463 (U : Domain) := V.literal U 37.60463 (x := 37.60463) (by norm_num)
private def k71_745953 (U : Domain) := V.literal U 71.745953 (x := 71.745953) (by norm_num)
private def k46_83552 (U : Domain) := V.literal U 46.83552 (x := 46.83552) (by norm_num)
private def k2_467982 (U : Domain) := V.literal U 2.467982 (x := 2.467982) (by norm_num)
private def k0_50272 (U : Domain) := V.literal U 0.50272 (x := 0.50272) (by norm_num)
private def k8_0956883 (U : Domain) := V.literal U 8.0956883 (x := 8.0956883) (by norm_num)
private def k359_44 (U : Domain) := V.literal U 359.44 (x := 359.44) (by norm_num)
private def k1825_6 (U : Domain) := V.literal U 1825.6 (x := 1825.6) (by norm_num)
private def k3168_0 (U : Domain) := V.literal U 3168.0 (x := 3168.0) (by norm_num)
private def k1884_2 (U : Domain) := V.literal U 1884.2 (x := 1884.2) (by norm_num)
private def k0_82376 (U : Domain) := V.literal U 0.82376 (x := 0.82376) (by norm_num)
private def k3_1935 (U : Domain) := V.literal U 3.1935 (x := 3.1935) (by norm_num)
private def k3_709 (U : Domain) := V.literal U 3.709 (x := 3.709) (by norm_num)
private def k1550_9 (U : Domain) := V.literal U 1550.9 (x := 1550.9) (by norm_num)
private def k5070_1 (U : Domain) := V.literal U 5070.1 (x := 5070.1) (by norm_num)
private def k6534_6 (U : Domain) := V.literal U 6534.6 (x := 6534.6) (by norm_num)
private def k3288_7 (U : Domain) := V.literal U 3288.7 (x := 3288.7) (by norm_num)
private def k2_7171 (U : Domain) := V.literal U 2.7171 (x := 2.7171) (by norm_num)
private def k2_0883 (U : Domain) := V.literal U 2.0883 (x := 2.0883) (by norm_num)
private def k0_0 (U : Domain) := V.literal U 0.0 (x := 0.0) (by norm_num)
private def k1_19932 (U : Domain) := V.literal U 1.19932 (x := 1.19932) (by norm_num)
private def k9_063632 (U : Domain) := V.literal U 9.063632 (x := 9.063632) (by norm_num)
private def k17_9482 (U : Domain) := V.literal U 17.9482 (x := 17.9482) (by norm_num)
private def k11_34027 (U : Domain) := V.literal U 11.34027 (x := 11.34027) (by norm_num)
private def k20_52142 (U : Domain) := V.literal U 20.52142 (x := 20.52142) (by norm_num)
private def k56_6377 (U : Domain) := V.literal U 56.6377 (x := 56.6377) (by norm_num)
private def k40_53683 (U : Domain) := V.literal U 40.53683 (x := 40.53683) (by norm_num)
private def k1911_28 (U : Domain) := V.literal U 1911.28 (x := 1911.28) (by norm_num)
private def k21390_175 (U : Domain) := V.literal U 21390.175 (x := 21390.175) (by norm_num)
private def k51320_7 (U : Domain) := V.literal U 51320.7 (x := 51320.7) (by norm_num)
private def k37064_54 (U : Domain) := V.literal U 37064.54 (x := 37064.54) (by norm_num)
private def k1103_742 (U : Domain) := V.literal U 1103.742 (x := 1103.742) (by norm_num)
private def k3264_61 (U : Domain) := V.literal U 3264.61 (x := 3264.61) (by norm_num)
private def k2556_181 (U : Domain) := V.literal U 2556.181 (x := 2556.181) (by norm_num)
private def k9236_9 (U : Domain) := V.literal U 9236.9 (x := 9236.9) (by norm_num)
private def k129430_0 (U : Domain) := V.literal U 129430.0 (x := 129430.0) (by norm_num)
private def k357230_0 (U : Domain) := V.literal U 357230.0 (x := 357230.0) (by norm_num)
private def k315530_0 (U : Domain) := V.literal U 315530.0 (x := 315530.0) (by norm_num)
private def k1390_2 (U : Domain) := V.literal U 1390.2 (x := 1390.2) (by norm_num)
private def k4518_2 (U : Domain) := V.literal U 4518.2 (x := 4518.2) (by norm_num)
private def k4241_6 (U : Domain) := V.literal U 4241.6 (x := 4241.6) (by norm_num)
private def k39 (U : Domain) := V.literal U 39 (x := 39) (by norm_num)
private def k9 (U : Domain) := V.literal U 9 (x := 9) (by norm_num)
private def k42 (U : Domain) := V.literal U 42 (x := 42) (by norm_num)
private def k12 (U : Domain) := V.literal U 12 (x := 12) (by norm_num)
private def k8 (U : Domain) := V.literal U 8 (x := 8) (by norm_num)
private def k0_4 (U : Domain) := V.literal U 0.4 (x := 0.4) (by norm_num)
private def k72 (U : Domain) := V.literal U 72 (x := 72) (by norm_num)
private def k18 (U : Domain) := V.literal U 18 (x := 18) (by norm_num)
private def k24 (U : Domain) := V.literal U 24 (x := 24) (by norm_num)
private def k22 (U : Domain) := V.literal U 22 (x := 22) (by norm_num)
private def k7 (U : Domain) := V.literal U 7 (x := 7) (by norm_num)
private def k602214076 (U : Domain) := V.literal U 602214076 (x := 602214076) (by norm_num)
private def k1000000000000000 (U : Domain) := V.literal U 1000000000000000 (x := 1000000000000000) (by norm_num)
private def k20 (U : Domain) := V.literal U 20 (x := 20) (by norm_num)
private def k0_57 (U : Domain) := V.literal U 0.57 (x := 0.57) (by norm_num)
private def k10 (U : Domain) := V.literal U 10 (x := 10) (by norm_num)
private def k6_7 (U : Domain) := V.literal U 6.7 (x := 6.7) (by norm_num)
private def k0 (U : Domain) := V.literal U 0 (x := 0) (by norm_num)

def packing {f0 f1 f2 f3 : F} (pi0 : V U f0) (m : V U f1) (den : V U f2) (d : V U f3) :
    V U (fun D R => PC.packing (f0 D R) (f1 D R) (f2 D R) (f3 D R)) :=
  pi0 /ᵥ₁ (k6 U) *ᵥ₁ den *ᵥ₁ m *ᵥ₁ d ^ᵥ₁ 3

def spheres {f0 f1 : F} (m : V U f0) (y : V U f1) :
    V U (fun D R => PC.spheres (f0 D R) (f1 D R)) :=
  m *ᵥ₁ (((k4 U) *ᵥ₁ y -ᵥ₁ (k3 U) *ᵥ₁ y ^ᵥ₁ 2) /ᵥ₁ ((k1 U) -ᵥ₁ y) ^ᵥ₁ 2)

def contact {f0 : F} (y : V U f0) :
    V U (fun D R => PC.contact (f0 D R)) :=
  ((k1 U) -ᵥ₁ y /ᵥ₁ (k2 U)) /ᵥ₁ ((k1 U) -ᵥ₁ y) ^ᵥ₁ 3

def association {f0 : F} (k : V U f0) :
    V U (fun D R => LeanSAFT.Pure.association (f0 D R)) :=
  let x := (k2 U) /ᵥ₁ ((k1 U) +ᵥ₁ V.sqrt ((k1 U) +ᵥ₁ (k4 U) *ᵥ₁ k))
  (k2 U) *ᵥ₁ V.ln x -ᵥ₁ x +ᵥ₁ (k1 U)

def prefactor {f0 f1 : F} (lr : V U f0) (la : V U f1) :
    V U (fun D R => Mie.prefactor (f0 D R) (f1 D R)) :=
  lr /ᵥ₁ (lr -ᵥ₁ la) *ᵥ₁ V.rp (lr /ᵥ₁ la) (la /ᵥ₁ (lr -ᵥ₁ la))

def hsDen {f0 : F} (z : V U f0) :
    V U (fun D R => Mie.hsDen (f0 D R)) :=
  (k4 U) *ᵥ₁ (z +ᵥ₁ z ^ᵥ₁ 2 -ᵥ₁ z ^ᵥ₁ 3) +ᵥ₁ z ^ᵥ₁ 4 +ᵥ₁ (k1 U)

def hsFactor {f0 : F} (z : V U f0) :
    V U (fun D R => Mie.hsFactor (f0 D R)) :=
  ((k1 U) -ᵥ₁ z) ^ᵥ₁ 4 /ᵥ₁ hsDen z

def hsSlope {f0 : F} (z : V U f0) :
    V U (fun D R => Mie.hsSlope (f0 D R)) :=
  -ᵥ₁ (k4 U) *ᵥ₁ ((k1 U) -ᵥ₁ z) ^ᵥ₁ 3 *ᵥ₁ ((k2 U) +ᵥ₁ (k5 U) *ᵥ₁ z -ᵥ₁ z ^ᵥ₁ 2) /ᵥ₁ (hsDen z) ^ᵥ₁ 2

def polynomial {f0 f1 f2 f3 f4 : F} (x : V U f0) (a : V U f1) (b : V U f2) (c : V U f3) (d : V U f4) :
    V U (fun D R => Mie.polynomial (f0 D R) (f1 D R) (f2 D R) (f3 D R) (f4 D R)) :=
  a +ᵥ₁ x *ᵥ₁ (b +ᵥ₁ x *ᵥ₁ (c +ᵥ₁ x *ᵥ₁ d))

def integral {f0 f1 f2 : F} (z : V U f0) (x : V U f1) (l : V U f2) :
    V U (fun D R => (Mie.integral (f0 D R) (f1 D R) (f2 D R)).1) ×
      V U (fun D R => (Mie.integral (f0 D R) (f1 D R) (f2 D R)).2) :=
  let p := fun {a b c d : F} (A : V U a) (B : V U b) (C : V U c) (D : V U d) => polynomial ((k1 U) /ᵥ₁ l) A B C D
  let c1 := p (k0_81096 U) (k1_7888 U) ( -ᵥ₁ (k37_578 U)) (k92_284 U)
  let c2 := p (k1_0205 U) ( -ᵥ₁ (k19_341 U)) (k151_26 U) ( -ᵥ₁ (k463_50 U))
  let c3 := p ( -ᵥ₁ (k1_9057 U)) (k22_845 U) ( -ᵥ₁ (k228_14 U)) (k973_92 U)
  let c4 := p (k1_0885 U) ( -ᵥ₁ (k6_1962 U)) (k106_98 U) ( -ᵥ₁ (k677_64 U))
  let e := z *ᵥ₁ polynomial z c1 c2 c3 c4
  let de := polynomial z c1 ((k2 U) *ᵥ₁ c2) ((k3 U) *ᵥ₁ c3) ((k4 U) *ᵥ₁ c4)
  let i := -ᵥ₁ (V.rp x ((k3 U) -ᵥ₁ l) -ᵥ₁ (k1 U)) /ᵥ₁ (l -ᵥ₁ (k3 U))
  let j := -ᵥ₁ (V.rp x ((k4 U) -ᵥ₁ l) *ᵥ₁ (l -ᵥ₁ (k3 U)) -ᵥ₁ V.rp x ((k3 U) -ᵥ₁ l) *ᵥ₁ (l -ᵥ₁ (k4 U)) -ᵥ₁ (k1 U)) /ᵥ₁ ((l -ᵥ₁ (k3 U)) *ᵥ₁ (l -ᵥ₁ (k4 U)))
  let a := -ᵥ₁ ((k1 U) -ᵥ₁ e /ᵥ₁ (k2 U)) /ᵥ₁ (((k1 U) -ᵥ₁ e) ^ᵥ₁ 3 *ᵥ₁ (l -ᵥ₁ (k3 U)))
  let b := (((k1 U) -ᵥ₁ z /ᵥ₁ (k2 U)) *ᵥ₁ i -ᵥ₁ z *ᵥ₁ (z +ᵥ₁ (k1 U)) *ᵥ₁ (k4_5 U) *ᵥ₁ j) /ᵥ₁ ((k1 U) -ᵥ₁ z) ^ᵥ₁ 3
  let da := -ᵥ₁ ((k2_5 U) -ᵥ₁ e) *ᵥ₁ de /ᵥ₁ ((l -ᵥ₁ (k3 U)) *ᵥ₁ ((k1 U) -ᵥ₁ e) ^ᵥ₁ 4)
  let db := (((k2_5 U) -ᵥ₁ z) *ᵥ₁ i -ᵥ₁ (k4_5 U) *ᵥ₁ ((k1 U) +ᵥ₁ (k4 U) *ᵥ₁ z +ᵥ₁ z ^ᵥ₁ 2) *ᵥ₁ j) /ᵥ₁ ((k1 U) -ᵥ₁ z) ^ᵥ₁ 4
  (V.rp x l *ᵥ₁ (a +ᵥ₁ b), V.rp x l *ᵥ₁ (da +ᵥ₁ db))

def fit {f0 f1 f2 f3 f4 f5 f6 f7 : F} (x : V U f0) (a : V U f1) (b : V U f2) (c : V U f3) (d : V U f4) (e : V U f5) (f : V U f6) (g : V U f7) :
    V U (fun D R => Mie.fit (f0 D R) (f1 D R) (f2 D R) (f3 D R) (f4 D R) (f5 D R) (f6 D R) (f7 D R)) :=
  polynomial x a b c d /ᵥ₁ polynomial x (k1 U) e f g

def dispersion {f0 f1 f2 f3 f4 f5 f6 f7 f8 : F} (m : V U f0) (u : V U f1) (a : V U f2) (C : V U f3) (zBar : V U f4) (khs : V U f5) (pref : V U f6) (b1 : V U f7) (b2 : V U f8) :
    V U (fun D R => Mie.dispersion (f0 D R) (f1 D R) (f2 D R) (f3 D R) (f4 D R) (f5 D R) (f6 D R) (f7 D R) (f8 D R)) :=
  let f1 := fit a (k7_5365557 U) ( -ᵥ₁ (k37_60463 U)) (k71_745953 U) ( -ᵥ₁ (k46_83552 U)) ( -ᵥ₁ (k2_467982 U)) ( -ᵥ₁ (k0_50272 U)) (k8_0956883 U)
  let f2 := fit a ( -ᵥ₁ (k359_44 U)) (k1825_6 U) ( -ᵥ₁ (k3168_0 U)) (k1884_2 U) ( -ᵥ₁ (k0_82376 U)) ( -ᵥ₁ (k3_1935 U)) (k3_709 U)
  let f3 := fit a (k1550_9 U) ( -ᵥ₁ (k5070_1 U)) (k6534_6 U) ( -ᵥ₁ (k3288_7 U)) ( -ᵥ₁ (k2_7171 U)) (k2_0883 U) (k0_0 U)
  let f4 := fit a ( -ᵥ₁ (k1_19932 U)) (k9_063632 U) ( -ᵥ₁ (k17_9482 U)) (k11_34027 U) (k20_52142 U) ( -ᵥ₁ (k56_6377 U)) (k40_53683 U)
  let f5 := fit a ( -ᵥ₁ (k1911_28 U)) (k21390_175 U) ( -ᵥ₁ (k51320_7 U)) (k37064_54 U) (k1103_742 U) ( -ᵥ₁ (k3264_61 U)) (k2556_181 U)
  let f6 := fit a (k9236_9 U) ( -ᵥ₁ (k129430_0 U)) (k357230_0 U) ( -ᵥ₁ (k315530_0 U)) (k1390_2 U) ( -ᵥ₁ (k4518_2 U)) (k4241_6 U)
  let chi := zBar *ᵥ₁ f1 +ᵥ₁ zBar ^ᵥ₁ 5 *ᵥ₁ f2 +ᵥ₁ zBar ^ᵥ₁ 8 *ᵥ₁ f3
  m *ᵥ₁ (pref *ᵥ₁ u *ᵥ₁ b1 +ᵥ₁ pref *ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ C *ᵥ₁ khs *ᵥ₁ b2 *ᵥ₁ ((k1 U) +ᵥ₁ chi) /ᵥ₁ (k2 U)  -ᵥ₁
    zBar *ᵥ₁ f4 *ᵥ₁ V.ex (zBar *ᵥ₁ (zBar *ᵥ₁ f6 +ᵥ₁ f5)) *ᵥ₁ u ^ᵥ₁ 3)

def logContact {f0 f1 : F} (z : V U f0) (x : V U f1) :
    V U (fun D R => Mie.logContact (f0 D R) (f1 D R)) :=
  let f := (k1 U) /ᵥ₁ ((k1 U) -ᵥ₁ z) ^ᵥ₁ 3
  let polyK0 := -ᵥ₁ V.ln ((k1 U) -ᵥ₁ z) +ᵥ₁ z *ᵥ₁ ( -ᵥ₁ (k39 U) *ᵥ₁ z +ᵥ₁ (k9 U) *ᵥ₁ z ^ᵥ₁ 2 -ᵥ₁ (k2 U) *ᵥ₁ z ^ᵥ₁ 3 +ᵥ₁ (k42 U)) *ᵥ₁ f /ᵥ₁ (k6 U)
  let polyK1 := z *ᵥ₁ f *ᵥ₁ (z ^ᵥ₁ 3 +ᵥ₁ (k6 U) *ᵥ₁ z -ᵥ₁ (k12 U)) /ᵥ₁ (k2 U)
  let polyK2 := -ᵥ₁ (k3 U) *ᵥ₁ z ^ᵥ₁ 2 *ᵥ₁ ((k1 U) -ᵥ₁ z) *ᵥ₁ f /ᵥ₁ (k8 U)
  let polyK3 := z *ᵥ₁ ( -ᵥ₁ z ^ᵥ₁ 3 +ᵥ₁ (k3 U) *ᵥ₁ z +ᵥ₁ (k3 U)) *ᵥ₁ f /ᵥ₁ (k6 U)
  polynomial x polyK0 polyK1 polyK2 polyK3

def bondVolume {f0 f1 f2 : F} (σ : V U f0) (rc : V U f1) (d : V U f2) :
    V U (fun D R => Mie.bondVolume (f0 D R) (f1 D R) (f2 D R)) :=
  let rd := (k0_4 U) *ᵥ₁ σ
  d ^ᵥ₁ 2 *ᵥ₁ (k4 U) *ᵥ₁ (V.pi U) /ᵥ₁ ((k72 U) *ᵥ₁ rd ^ᵥ₁ 2) *ᵥ₁
    (V.ln ((rc +ᵥ₁ (k2 U) *ᵥ₁ rd) /ᵥ₁ d) *ᵥ₁ ((k6 U) *ᵥ₁ rc ^ᵥ₁ 3 +ᵥ₁ (k18 U) *ᵥ₁ rc ^ᵥ₁ 2 *ᵥ₁ rd -ᵥ₁ (k24 U) *ᵥ₁ rd ^ᵥ₁ 3) +ᵥ₁
     ( -ᵥ₁ d +ᵥ₁ rc +ᵥ₁ (k2 U) *ᵥ₁ rd) *ᵥ₁ (d ^ᵥ₁ 2 +ᵥ₁ d *ᵥ₁ rc +ᵥ₁ (k22 U) *ᵥ₁ rd ^ᵥ₁ 2 -ᵥ₁ (k5 U) *ᵥ₁ rc *ᵥ₁ rd -ᵥ₁ (k7 U) *ᵥ₁ d *ᵥ₁ rd -ᵥ₁ (k8 U) *ᵥ₁ rc ^ᵥ₁ 2))

/-- The density and diameter are the two active variables. -/
def evaluate (U : Domain) (m0 σ0 ε0 lr0 la0 eAB ratio T0 : ℚ) :
    V U (fun D R => Mie.atDiameter (m0:ℝ) σ0 ε0 lr0 la0 eAB ratio T0 R D) :=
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
  let disp := dispersion m u a C zb khs (ρ *ᵥ₁ m *ᵥ₁ d ^ᵥ₁ 3 *ᵥ₁ (k2 U) *ᵥ₁ (V.pi U) *ᵥ₁ C) b1 b2
  let g1 := C *ᵥ₁ ((k3 U) *ᵥ₁ (b1 +ᵥ₁ z *ᵥ₁ db1) -ᵥ₁ (aa.1 *ᵥ₁ la -ᵥ₁ rr.1 *ᵥ₁ lr))
  let g2 := C ^ᵥ₁ 2 *ᵥ₁ ((k3 U) /ᵥ₁ (k2 U) *ᵥ₁ (khs *ᵥ₁ b2 +ᵥ₁ z *ᵥ₁ (dk *ᵥ₁ b2 +ᵥ₁ khs *ᵥ₁ db2))  -ᵥ₁
    (rr2.1 *ᵥ₁ lr -ᵥ₁ ar.1 *ᵥ₁ (la +ᵥ₁ lr) +ᵥ₁ aa2.1 *ᵥ₁ la) *ᵥ₁ khs)
  let f := V.ex ((k20 U) *ᵥ₁ ((k0_57 U) -ᵥ₁ a))
  let gamma := zb *ᵥ₁ (V.ex u -ᵥ₁ (k1 U)) *ᵥ₁ (k10 U) *ᵥ₁ ((k1 U) -ᵥ₁ (f -ᵥ₁ (k1 U)) /ᵥ₁ (f +ᵥ₁ (k1 U))) *ᵥ₁ V.ex ( -ᵥ₁ zb *ᵥ₁ (k6_7 U) -ᵥ₁ zb ^ᵥ₁ 2 *ᵥ₁ (k8 U))
  let l := logContact z x
  let chain := ((k1 U) -ᵥ₁ m) *ᵥ₁ (l +ᵥ₁ (u *ᵥ₁ g1 +ᵥ₁ u ^ᵥ₁ 2 *ᵥ₁ g2 *ᵥ₁ ((k1 U) +ᵥ₁ gamma)) /ᵥ₁ V.ex l)
  let k := V.choose eAB (k0 U) (ρ *ᵥ₁ (V.ex (εAB /ᵥ₁ T) -ᵥ₁ (k1 U)) *ᵥ₁ bondVolume σ (radiusRatio *ᵥ₁ σ) d *ᵥ₁ contact z)
  spheres m z +ᵥ₁ chain +ᵥ₁ disp +ᵥ₁ association k

end Check
end MieCheck
end
