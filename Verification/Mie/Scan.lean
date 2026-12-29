import Verification.Mie.Global

namespace MieCheck.Global
open Examples Coexistence
def high (f : Fluid) (s : Proposal) (limit : ℚ) (w : Phase) (b : Bounds) :=
  (I.pt w.c).lnOK && (w.den f).nz && (w.den0 f).nz &&
    w.ordered f b s.p.lo && (I.pt limit).lt (w.gb f b s.p.lo)

def wing (f : Fluid) (s : Proposal) (limit : ℚ) (up : Bool) (x : I) :=
  let w : Phase := ⟨mid x,x⟩
  let b := w.bounds f (band f)
  b.ok && decide (b.slope.lo ≤ b.slope.hi) &&
    ((if up then s.p.lt (w.pred b x) else (w.pred b x).lt s.p) || high f s limit w b)

def inc (f : Fluid) (x : I) :=
  let u := input f x
  (f.jet u).ok && decide (0 < (f.pj u).t.lo)
end MieCheck.Global

namespace MieCheck.Global
open Examples
structure Scan where
  v : ℚ
  split : ℚ
  a : ℚ
  b : ℚ
  cap : ℚ
  limit : ℚ

def scan (f : Fluid) (s : Proposal) (r : Scan) :=
  decide (0 < f.rt ∧ 0 < s.v.x.lo ∧ s.v.x.hi ≤ r.v ∧
    r.v ≤ r.split ∧ r.split ≤ r.a ∧ r.a ≤ s.l.x.lo ∧
    s.l.x.hi ≤ r.b ∧ r.b ≤ r.cap) &&
  valid f s.v.x && (value f s.v.x s.p).lt (I.pt r.limit) &&
  valid f (I.pt r.cap) && (I.pt r.limit).lt (value f (I.pt r.cap) s.p) &&
  cover (inc f) 15 ⟨0,r.v⟩ &&
  cover (wing f s r.limit true) 15 ⟨r.v,r.split⟩ &&
  cover (wing f s r.limit false) 15 ⟨r.split,r.a⟩ &&
  cover (inc f) 15 ⟨r.a,r.b⟩ &&
  cover (wing f s r.limit true) 15 ⟨r.b,r.cap⟩

def butaneRange : Scan := ⟨400,2600,9000,10000,14000,6.1⟩
def ethanolRange : Scan := ⟨15,1400,16300,17400,22500,2.8⟩
end MieCheck.Global

namespace MieCheck.Global
open Examples

theorem butane_scan : scan n_butane butaneSat butaneRange := by native_decide
theorem ethanol_scan : scan ethanol ethanolSat ethanolRange := by native_decide
end MieCheck.Global
