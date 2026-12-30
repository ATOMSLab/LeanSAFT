import Top
namespace Certified
open LeanSAFT

section
variable (a b : E) (z : ℝ)
theorem va : (a+b).val z = a.val z + b.val z := rfl
theorem vm : (a*b).val z = a.val z * b.val z := rfl
theorem vn : (-a).val z = -a.val z := rfl
theorem vs : (a-b).val z = a.val z - b.val z := by rw [sub_eq_add_neg]; rfl
theorem vd : (a/b).val z = a.val z / b.val z := by rw [div_eq_mul_inv]; rfl
theorem vp (n : Nat) : (a^n).val z = a.val z ^ n := by
  induction n with
  | zero => exact Rat.cast_one.trans (pow_zero _).symm
  | succ n ih =>
    cases n with
    | zero => exact (pow_one _).symm
    | succ n =>
      change a.val z * (a^(n+1:Nat)).val z = _
      rw [ih,pow_succ' _ (n+1)]
theorem vq (q : ℚ) : (E.q q).val z = (q:ℝ) := rfl
theorem vl (n : Nat) : (E.ln n a).val z = Real.log (a.val z) := rfl
theorem vr : (E.root a).val z = Real.sqrt (a.val z) := rfl
theorem v1 : (1:E).val z = 1 := by change ((1:ℚ):ℝ) = _; norm_num
theorem v2 : (2:E).val z = 2 := by change ((2:ℚ):ℝ) = _; norm_num
theorem v3 : (3:E).val z = 3 := by change ((3:ℚ):ℝ) = _; norm_num
theorem v4 : (4:E).val z = 4 := by change ((4:ℚ):ℝ) = _; norm_num
theorem v8 : (8:E).val z = 8 := by change ((8:ℚ):ℝ) = _; norm_num
theorem v12 : (12:E).val z = 12 := by change ((12:ℚ):ℝ) = _; norm_num
theorem v20 : (20:E).val z = 20 := by change ((20:ℚ):ℝ) = _; norm_num
theorem v27 : (27:E).val z = 27 := by change ((27:ℚ):ℝ) = _; norm_num
theorem vpoly (ls : List E) (h : ∀ b ∈ ls, ∀ x, b.val z = b.val x) :
    (PC.poly a ls).val z = (PC.poly E.x ls).val (a.val z) := by
  induction ls with
  | nil => rfl
  | cons b bs ih =>
    simp only [PC.poly,va,vm]
    rw [h b (by simp) (a.val z), ih (fun u hu => h u (by simp [hu]))]
    rfl
theorem vpolyQ (ls : List ℚ) :
    (PC.poly a (ls.map E.q)).val z = (PC.poly E.x (ls.map E.q)).val (a.val z) := by
  apply vpoly
  intro b hb x
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  rfl
theorem vg : (PC.contact a).val z = PC.contact (a.val z) := by
  simp only [PC.contact,vd,vs,vp,v1,v2]
theorem vh : (PC.hard (E.ln 1) b a).val z = PC.hard Real.log (b.val z) (a.val z) := by
  simp only [PC.hard,PC.spheres,PC.chain,va,vm,vs,vd,vp,v1,v3,v4,vl,vg]
theorem vc : (PC.correction b a).val z = PC.correction (b.val z) (a.val z) := by
  simp only [PC.correction,PC.denom,PC.corrA,PC.corrB,va,vm,vs,vd,vp,v1,v2,v8,v12,v20,v27]
end

theorem linearEta (m s e T dh : ℚ) (z : ℝ) :
    (eta m s e T dh).val z = (eta m s e T dh).val 1 * z := by
  unfold eta PC.packing denE PC.diameter
  simp only [vd,vp,vs,E.val]
  ring

def assE (k : ℚ) (K : E) : E :=
  let X : E := 2 / (1 + E.root (1 + 4*K))
  if k = 0 then 0 else 2 * E.ln 2 X - X + 1

theorem decompose (m s e T eb k dh kh : ℚ) (z : ℝ) :
    let y := eta m s e T dh
    (fluid m s e T eb k dh kh).val z =
    Real.log z + (PC.hard Real.log (m:ℝ) (y.val z) +
    -((pref m s e T).val z * (2*(PC.poly E.x (ip m)).val (y.val z) +
      (m:ℝ)*PC.correction (m:ℝ) (y.val z)*((e:ℝ)/T)*(PC.poly E.x (jp m)).val (y.val z))) +
    (assE k (strength s eb T k kh * PC.contact y)).val z) := by
  intro y
  change Real.log z + ((PC.hard (E.ln 1) (.q m) y).val z +
    -( (pref m s e T).val z * (2 * PC.poly y (ip m) +
     E.q m * PC.correction (E.q m) y * (E.q e/E.q T) * PC.poly y (jp m)).val z) +
     (assE k (strength s eb T k kh * PC.contact y)).val z) = _
  simp only [vh,vc,va,vm,v2,vd,vq,ip,jp]
  rw [vpolyQ y z (PC.coeffI m), vpolyQ y z (PC.coeffJ m)]
end Certified
