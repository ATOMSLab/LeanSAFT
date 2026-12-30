import Fast
namespace Certified
open LeanSAFT.Coexistence
def full (r : E) : E := E.add (.ln 0 .x) r

theorem pressure_eq (r : E) (t : ℚ) {z : ℝ} (hz : 0 < z) :
    (pressure (full r) t).val z = (reducedP r t).val z := by
  change (t:ℝ)*(z*z)*(((1:ℚ):ℝ)*z⁻¹ + r.D.val z) =
    (t:ℝ)*z*(((1:ℚ):ℝ)+z*r.D.val z)
  rw [Rat.cast_one]
  field_simp

theorem gRate {r : E} {t d : ℚ} (ht : 0 < (t:ℝ))
    (ok : splitCheck (ready r) 15 0 d = true)
    (q z : ℝ) (hz : 0 < z) (hd : z ≤ d) :
    HasDerivAt (potential t (full r).val q)
      (((pressure (full r) t).val z - q)/((t:ℝ)*z^2)) z := by
  obtain ⟨i,hi,hb⟩ := split_ok ok (x := z) ⟨by simpa using hz.le,hd⟩
  rw [ready_eq] at hb
  have ha := ((hasDerivAt_id' z).log hz.ne').fun_add (E.rate hi r hb)
  have hq := (hasDerivAt_const z q).fun_div ((hasDerivAt_id' z).const_mul (t:ℝ))
    (mul_pos ht hz).ne'
  rw [pressure_eq r t hz]
  have he : ((reducedP r t).val z - q)/((t:ℝ)*z^2) =
      1/z + r.D.val z + (0*((t:ℝ)*z) - q*((t:ℝ)*1))/((t:ℝ)*z)^2 := by
    change ((t:ℝ)*z*(((1:ℚ):ℝ)+z*r.D.val z)-q)/_ = _
    rw [Rat.cast_one]
    field_simp
    ring
  rw [he]
  exact ha.fun_add hq

theorem sideMin {P A : ℝ → ℝ} {t q pl ph a b l h x c : ℝ}
    (B : Branch P pl ph a b) (ht : 0 < t) (hq : q ∈ Set.Icc pl ph)
    (hx : x ∈ Set.Icc a b) (px : P x = q)
    (ha : l ≤ a) (hb : b ≤ h)
    (left : ∀ z, 0 < z → l ≤ z → z ≤ a → P z < pl)
    (right : ∀ z, 0 < z → b ≤ z → z ≤ h → ph < P z)
    (rate : ∀ z, 0 < z → z ≤ h → HasDerivAt (potential t A q) ((P z-q)/(t*z^2)) z)
    (hc : 0 < c) (hl : l ≤ c) (hh : c ≤ h) :
    potential t A q x ≤ potential t A q c := by
  have hx0 := B.density_pos.trans_le hx.1
  have hxmin := lt_min hc hx0
  have hxmax := max_le hh (hx.2.trans hb)
  have hd (z : ℝ) (hz : z ∈ Set.Icc (min c x) (max c x)) :=
    rate z (hxmin.trans_le hz.1) (hz.2.trans hxmax)
  have hm : min c x ≤ max c x := (min_le_left _ _).trans (le_max_left _ _)
  have hL : Set.Ioo (min c x) x ⊆ Set.Icc (min c x) (max c x) :=
    fun _ hz => ⟨hz.1.le,hz.2.le.trans (le_max_right _ _)⟩
  have hR : Set.Ioo x (max c x) ⊆ Set.Icc (min c x) (max c x) :=
    fun _ hz => ⟨(min_le_right _ _).trans hz.1.le,hz.2.le⟩
  have hmin : IsMinOn (potential t A q) (Set.Icc (min c x) (max c x)) x := by
    refine isMinOn_Icc_of_deriv
      (hd _ ⟨le_rfl,hm⟩).continuousAt (hd _ ⟨min_le_right _ _,le_max_right _ _⟩).continuousAt
      (hd _ ⟨hm,le_rfl⟩).continuousAt
      (fun z hz => (hd z (hL hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z (hR hz)).differentiableAt.differentiableWithinAt) ?_ ?_
    · intro z hz
      rw [(hd z (hL hz)).deriv]
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by positivity)
      rcases le_total z a with hza | haz
      · exact (left z (hxmin.trans hz.1) ((le_min hl (ha.trans hx.1)).trans hz.1.le) hza).le.trans hq.1
      · exact (B.strictMonoOn.monotoneOn ⟨haz,hz.2.le.trans hx.2⟩ hx hz.2.le).trans px.le
    · intro z hz
      rw [(hd z (hR hz)).deriv]
      refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
      rcases le_total z b with hzb | hbz
      · exact px.ge.trans (B.strictMonoOn.monotoneOn hx ⟨hx.1.trans hz.1.le,hzb⟩ hz.1.le)
      · exact hq.2.trans (right z (hx0.trans hz.1) hbz (hz.2.le.trans hxmax)).le
  exact hmin ⟨min_le_left _ _,le_max_left _ _⟩

theorem boxG (w : Witness) (a : E) (t q : ℚ) {c : ℝ} (hc : c ∈ w.w.set) :
    potential t a.val q c ∈ w.gbox a t q := by
  have hi : c ∈ w.w.box := span_ok hc
  unfold potential
  rw [div_eq_mul_inv]
  exact Inclusion.IntervalDyadicReal.add_mem (E.enclosed hi w.hints a)
    (Inclusion.IntervalDyadicReal.mul_mem (qmem q)
      (LeanSAFT.PressureInterval.positiveReciprocal_mem
        (Inclusion.IntervalDyadicReal.mul_mem (qmem t) hi)))

end Certified
