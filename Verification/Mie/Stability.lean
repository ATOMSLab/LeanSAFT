import Verification.Mie.Scan

/-!
# Global Gibbs comparison on the scan and counterexample at higher density

For a trial density the potential is the Helmholtz energy plus the imposed
pressure times volume. A better trial on the compact scan would imply a
better stationary point or a better endpoint. We check the endpoints and
exclude the stationary points. On the extended domain a different compact
interval yields a strict counterexample. See `Verdict` below.
-/

namespace MieCheck.Global
open Examples Set Coexistence Topology

variable {f : Fluid} {s : Proposal} {d p c : ℝ} {x : I} {g : ℚ} {up : Bool}

/-- Pressure increases across a cover if it increases on each closed tile. -/
theorem inc_mono {n : ℕ} (hd : (band f).Mem d) (ok : cover (inc f) n x) :
    StrictMonoOn (f.P d) x.set := by
  have leaf (z : I) (h : inc f z) : StrictMonoOn (f.P d) z.set := by
    simp only [inc,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact (path h.1 hd).1.mono h.2
  induction n generalizing x with
  | zero => exact leaf x ok
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with h|⟨a,b⟩
    · exact leaf x h
    intro u hu v hv huv
    rcases le_or_gt v (mid x:ℝ) with l|l
    · exact ih a ⟨hu.1,huv.le.trans l⟩ ⟨hv.1,l⟩ huv
    rcases le_or_gt (mid x:ℝ) u with r|r
    · exact ih b ⟨r,hu.2⟩ ⟨l.le,hv.2⟩ huv
    exact (ih a ⟨hu.1,r.le⟩ ⟨hu.1.trans r.le,le_rfl⟩ r).trans
      (ih b ⟨le_rfl,l.le.trans hv.2⟩ ⟨l.le,hv.2⟩ l)

def Outside (f : Fluid) (d p : ℝ) (g : ℚ) (c : ℝ) : Prop :=
  DifferentiableAt ℝ (f.residual d) c ∧
  (f.P d c ≠ p ∨ (g:ℝ) < potential f.rt (f.A d) p c)

theorem wing_ok (hd : (band f).Mem d) (hp : s.p.Mem p) (rt : 0 < (f.rt:ℝ))
    (ok : wing f s g up x) (hc : x.Mem c) (hx : 0 < (x.lo:ℝ)) :
    Outside f d p g c := by
  let w : Phase := ⟨mid x,x⟩
  let b := w.bounds f (band f)
  simp only [wing,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hb,hs⟩,test⟩ := ok
  have H : w.Sound f d b := Phase.sound hb hd
  have hm : x.Mem (mid x) := by
    simp only [I.Mem,mid,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
    constructor <;> linarith only [hc.1,hc.2]
  have pr (z : ℝ) (hz : x.Mem z) : (w.pred b x).Mem (f.P d z) :=
    H.slope.move hm hz H.p hz hs
  refine ⟨H.diff c hc,?_⟩
  rcases test with sign | high
  · left
    cases up
    · exact (strict (pr c hc) hp sign).ne
    · exact (strict hp (pr c hc) sign).ne'
  right
  simp only [Global.high,Bool.and_eq_true_iff] at high
  obtain ⟨⟨⟨⟨hl,hn⟩,hn0⟩,ho⟩,hg⟩ := high
  let q := s.p.lo
  have gs : Slope x (w.gp f b q) (potential f.rt (f.A d) q) := by
    apply Slope.make (g := potential f.rt (f.A d) q)
    intro z hz
    have den : (w.den f).Mem ((f.rt:ℝ)*z^2) := by
      rw [pow_two]
      exact (I.mem_pt _).mul (hz.mul hz)
    refine ⟨rfl,_,?_,Fluid.potential_deriv (hx.trans_le hz.1) rt (H.diff z hz) q⟩
    rw [div_eq_mul_inv]
    exact ((pr z hz).sub (I.mem_pt q)).mul (den.inv hn).1
  have dn : (w.den0 f).Mem ((f.rt:ℝ)*w.c) := (I.mem_pt _).mul (I.mem_pt _)
  have m := (((I.mem_pt w.c).ln hl).1.add H.r).add ((I.mem_pt q).mul (dn.inv hn0).1)
  rw [← div_eq_mul_inv] at m
  have h : (w.gb f b q).Mem (potential f.rt (f.A d) q c) :=
    gs.move hm hc m hc (of_decide_eq_true ho)
  exact (strict (I.mem_pt g) h hg).trans_le
    (add_le_add le_rfl (div_le_div_of_nonneg_right hp.1 (mul_pos rt (hx.trans_le hc.1)).le))

theorem wings {n : ℕ} (hd : (band f).Mem d) (hp : s.p.Mem p) (rt : 0 < (f.rt:ℝ))
    (ok : cover (wing f s g up) n x) (hx : 0 < (x.lo:ℝ)) :
    ∀ c, x.Mem c → Outside f d p g c := by
  induction n generalizing x with
  | zero => exact fun _ hc => wing_ok hd hp rt ok hc hx
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with h|⟨a,b⟩
    · exact fun _ hc => wing_ok hd hp rt h hc hx
    intro z hz
    rcases le_total z (mid x:ℝ) with l|r
    · exact ih a hx z ⟨hz.1,l⟩
    have hm : 0 < (mid x:ℝ) := by
      simp only [mid,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
      linarith only [hx,hz.1,hz.2]
    exact ih b hm z ⟨r,hz.2⟩
end MieCheck.Global

namespace MieCheck.Global
open Examples Coexistence Set Topology

def Restricted (f : Fluid) (d : ℝ) (z : State) (cap : ℚ) : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ cap →
    potential f.rt (f.A d) z.p z.v ≤ potential f.rt (f.A d) z.p c ∧
    potential f.rt (f.A d) z.p z.l ≤ potential f.rt (f.A d) z.p c

theorem smooth {f : Fluid} {d : ℝ} {x : I} {n : ℕ} (hd : (band f).Mem d)
    (ok : cover (inc f) n x) : ∀ c, x.Mem c → DifferentiableAt ℝ (f.residual d) c := by
  refine cover_ok (P := fun c => DifferentiableAt ℝ (f.residual d) c) ?_ ok
  intro a ha c hc
  exact ((path (Bool.and_eq_true_iff.mp ha).1 hd).2.2 c hc).2.2

set_option maxHeartbeats 800000 in
theorem restricted {f : Fluid} {s : Proposal} {d : ℝ} {z : State} {r : Scan}
    (ok : scan f s r) (hd : (band f).Mem d) (hz : s.Coexists f d z) :
    Restricted f d z r.cap := by
  simp only [scan,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hv,h1,h2,h3,h4,h5,h6⟩,vv⟩,vu⟩,vc⟩,cl⟩,i⟩,j⟩,k⟩,m⟩,n⟩ := ok
  let G := potential f.rt (f.A d) z.p
  have rt : 0 < (f.rt:ℝ) := by exact_mod_cast ht
  have vp := I.pos hz.2.1 hv
  have v : z.v ≤ (r.v:ℝ) := hz.2.1.2.trans (by exact_mod_cast h1)
  have vs : (r.v:ℝ) ≤ r.split := by exact_mod_cast h2
  have sa : (r.split:ℝ) ≤ r.a := by exact_mod_cast h3
  have al : (r.a:ℝ) ≤ z.l := le_trans (by exact_mod_cast h4) hz.2.2.1.1
  have lb : z.l ≤ (r.b:ℝ) := hz.2.2.1.2.trans (by exact_mod_cast h5)
  have bc : (r.b:ℝ) ≤ r.cap := by exact_mod_cast h6
  have pv := vp.trans_le v
  have ps := pv.trans_le vs
  have pb := (((ps.trans_le sa).trans_le al).trans_le lb)
  have gj := wings hd hz.1 rt j pv
  have gk := wings hd hz.1 rt k ps
  have gn := wings hd hz.1 rt n pb
  have tiny : G z.v < r.limit := strict (value_mem vv hd hz.2.1 hz.1) (I.mem_pt _) vu
  have top : (r.limit:ℝ) < G r.cap :=
    strict (I.mem_pt _) (value_mem vc hd (I.mem_pt _) hz.1) cl
  have cases' (u : ℝ) (pu : 0 < u) (cu : u ≤ r.cap) :
      DifferentiableAt ℝ (f.residual d) u ∧ (f.P d u = z.p → G z.v ≤ G u) := by
    have out (h : Outside f d z.p r.limit u) :
        DifferentiableAt ℝ (f.residual d) u ∧ (f.P d u = z.p → G z.v ≤ G u) :=
      ⟨h.1,fun e => (tiny.trans (h.2.resolve_left (not_not.mpr e))).le⟩
    rcases le_total u (r.v:ℝ) with a|a
    · have p0 : ((0:ℚ):ℝ) ≤ u := by simpa using pu.le
      have pv0 : ((0:ℚ):ℝ) ≤ z.v := by simpa using vp.le
      refine ⟨smooth hd i u ⟨p0,a⟩,fun e => ?_⟩
      have eq : u = z.v := (inc_mono hd i).injOn ⟨p0,a⟩ ⟨pv0,v⟩ (e.trans hz.2.2.2.1.symm)
      exact (congrArg G eq.symm).le
    rcases le_total u (r.split:ℝ) with b|b
    · exact out (gj u ⟨a,b⟩)
    rcases le_total u (r.a:ℝ) with c|c
    · exact out (gk u ⟨b,c⟩)
    rcases le_total u (r.b:ℝ) with e|e
    · refine ⟨smooth hd m u ⟨c,e⟩,fun h => ?_⟩
      have eq : u = z.l := (inc_mono hd m).injOn ⟨c,e⟩ ⟨al,lb⟩ (h.trans hz.2.2.2.2.1.symm)
      exact (hz.2.2.2.2.2.trans (congrArg G eq.symm)).le
    exact out (gn u ⟨e,cu⟩)
  have dg (u : ℝ) (hu : 0 < u) (hc : u ≤ r.cap) :
      HasDerivAt G ((f.P d u - z.p) / ((f.rt:ℝ)*u^2)) u :=
    Fluid.potential_deriv hu rt (cases' u hu hc).1 z.p
  have vmax := v.trans (vs.trans (sa.trans (al.trans (lb.trans bc))))
  intro c pos bound
  let a := min c z.v
  have pa : 0 < a := lt_min pos vp
  have av : a ≤ z.v := min_le_right ..
  have ac : a ≤ c := min_le_left ..
  have leftMin : G z.v ≤ G a := by
    have ct : ContinuousOn G (Icc a z.v) :=
      fun u hu => (dg u (pa.trans_le hu.1) (hu.2.trans vmax)).continuousAt.continuousWithinAt
    have anti : AntitoneOn G (Icc a z.v) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ct
      · intro u hu
        rw [interior_Icc] at hu
        exact (dg u (pa.trans hu.1) (hu.2.le.trans vmax)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h := pa.trans hu.1
        rw [(dg u h (hu.2.le.trans vmax)).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        rw [← hz.2.2.2.1]
        exact sub_nonpos.mpr ((inc_mono hd i) ⟨by simpa using h.le,hu.2.le.trans v⟩
          ⟨by simpa using vp.le,v⟩ hu.2).le
    exact anti ⟨le_rfl,av⟩ ⟨av,le_rfl⟩ av
  have ct : ContinuousOn G (Icc a (r.cap:ℝ)) :=
    fun u hu => (dg u (pa.trans_le hu.1) hu.2).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨c,ac,bound⟩ ct
  have best : G z.v ≤ G u := by
    rcases hu.1.eq_or_lt with e|e
    · exact leftMin.trans_eq (congrArg G e)
    rcases hu.2.eq_or_lt with b|b
    · exact (tiny.trans top).le.trans_eq (congrArg G b.symm)
    have hloc : IsLocalMin G u := hm.isLocalMin (Icc_mem_nhds e b)
    have root := hloc.hasDerivAt_eq_zero (dg u (pa.trans e) hu.2)
    exact (cases' u (pa.trans e) hu.2).2
      (sub_eq_zero.mp ((div_eq_zero_iff.mp root).resolve_right (by have := pa.trans e; positivity)))
  have b := best.trans (hm (show c ∈ Icc a (r.cap:ℝ) from ⟨ac,bound⟩))
  exact ⟨b,hz.2.2.2.2.2.symm.le.trans b⟩
end MieCheck.Global

namespace MieCheck.Global
open Examples Coexistence


def geometry (f : Fluid) (s : Proposal) (r : Scan) :=
  let x := packing f ⟨s.v.x.lo,s.l.x.hi⟩
  decide (0 < r.cap ∧ 0 < x.lo ∧ x.hi < 1/2 ∧
    1/2 < (packing f (I.pt r.cap)).lo)

def HalfPacking (f : Fluid) (d : ℝ) (z : State) : Prop :=
  (0 < eta f d z.v ∧ eta f d z.v < 1/2) ∧
  (0 < eta f d z.l ∧ eta f d z.l < 1/2) ∧
  ∀ c : ℝ, 0 < c → eta f d c ≤ 1/2 →
    potential f.rt (f.A d) z.p z.v ≤ potential f.rt (f.A d) z.p c ∧
    potential f.rt (f.A d) z.p z.l ≤ potential f.rt (f.A d) z.p c

theorem half {f : Fluid} {s : Proposal} {d : ℝ} {r : Scan} {z : State}
    (hd : (band f).Mem d) (hz : s.Coexists f d z) (lt : z.v < z.l)
    (ok : geometry f s r) (h : Restricted f d z r.cap) : HalfPacking f d z := by
  simp only [geometry,decide_eq_true_eq] at ok
  obtain ⟨pos,lo,hi,top⟩ := ok
  have phase (u : ℝ) (hu : z.v ≤ u) (hl : u ≤ z.l) :
      0 < eta f d u ∧ eta f d u < 1/2 := by
    have hm := packing_mem (x := ⟨s.v.x.lo,s.l.x.hi⟩) hd
      (c := u) ⟨hz.2.1.1.trans hu,hl.trans hz.2.2.1.2⟩
    have hh : ((packing f ⟨s.v.x.lo,s.l.x.hi⟩).hi:ℝ) < ((1/2:ℚ):ℝ) := by exact_mod_cast hi
    norm_num at hh
    exact ⟨I.pos hm lo,hm.2.trans_lt hh⟩
  refine ⟨phase _ le_rfl lt.le,phase _ lt.le le_rfl,?_⟩
  intro c hc he
  apply h c hc
  have hb := packing_mem hd (I.mem_pt r.cap)
  have ht : ((1/2:ℚ):ℝ) < ((packing f (I.pt r.cap)).lo:ℝ) := by exact_mod_cast top
  norm_num at ht
  have e : 1/2 < eta f d r.cap := lt_of_lt_of_le ht hb.1
  have a : 0 < (r.cap:ℝ) := by exact_mod_cast pos
  have eq : eta f d r.cap * c = eta f d c * r.cap := by unfold eta; ring
  have h₁ := mul_lt_mul_of_pos_right e hc
  have h₂ := mul_le_mul_of_nonneg_right he a.le
  linarith only [h₁,h₂,eq]

/-- At a fixed allowed diameter, the previously certified phases minimize
the potential on the specified scan. On the larger mathematical domain
a different pressure root has strictly lower potential. -/
def Verdict (f : Fluid) (s q : Proposal) (r : Scan) (w : Well) : Prop :=
  Refined s q f ∧
  ∀ d : ℝ, (band f).Mem d ∨ d = f.bh.exactD ∨ d = f.bh.gl f.bh.r₂ ∨ d = f.bh.d₂ →
    s.StableBranches f d ∧
    ∀ z, s.Coexists f d z →
      0 < z.v ∧ z.v < z.l ∧ z.l ≤ r.cap ∧
      Restricted f d z r.cap ∧ HalfPacking f d z ∧ LowerRoot f d z w

theorem combine {f : Fluid} {s q : Proposal} {r : Scan} {w : Well}
    (refined : Refined s q f) (bh : Tight.Certified f.bh)
    (rule : glTest f.bh) (hg : geometry f s r) (hs : scan f s r) (hw : lowerCheck f s w) :
    Verdict f s q r w := by
  refine ⟨refined,?_⟩
  intro d hd
  have inBand : (band f).Mem d := by
    rcases hd with h|rfl|rfl|rfl
    · exact h
    · have h := bh _ (Or.inr (Or.inr (Or.inr rfl)))
      rw [abs_le] at h
      norm_num [I.Mem,band]
      constructor <;> linarith
    · exact gl_ok rule
    · norm_num [I.Mem,band]
  have H := refined.1.1 d inBand
  refine ⟨H,?_⟩
  intro z hz
  have lo := restricted hs inBand hz
  simp only [scan,Bool.and_eq_true_iff,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_,_,_,_,_,lb,bc⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
  have sep := hz.2.1.2.trans_lt (H.2.2.1.trans_le hz.2.2.1.1)
  exact ⟨H.2.1.trans_le hz.2.1.1,sep,
    hz.2.2.1.2.trans (by exact_mod_cast lb.trans bc),lo,half inBand hz sep hg lo,lower hw inBand hz⟩

theorem butane_verdict : Verdict n_butane butaneSat butaneGL butaneRange butaneWell :=
  combine butane_error Tight.n_butane_tight (by native_decide) (by native_decide) butane_scan butane_checked

theorem ethanol_verdict : Verdict ethanol ethanolSat ethanolGL ethanolRange ethanolWell :=
  combine ethanol_error Tight.ethanol_tight (by native_decide) (by native_decide) ethanol_scan ethanol_checked
end MieCheck.Global
