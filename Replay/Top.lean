import Fast
namespace Certified
open LeanSAFT
def denE := E.x * E.q (602214076/1000000000000000)
def eta (m s eps T dh : ℚ) : E :=
  PC.packing E.pi (.q m) denE (PC.diameter (fun _ => E.ex (-(3*eps/T)) dh) (.q s) (.q eps) (.q T))
def pref (m s eps T : ℚ) : E :=
  E.pi * denE * E.q m * E.q m * E.q s ^ (3:Nat) * (E.q eps/E.q T)
def strength (s eb T kap kh : ℚ) : E :=
  denE * E.q (kap*s^3) * (E.ex (eb/T) kh - 1)
def ip (m : ℚ) := (PC.coeffI m).map E.q
def jp (m : ℚ) := (PC.coeffJ m).map E.q

def topCheck (m s e T eb k dh kh d : ℚ) :=
  let a := eta m s e T dh
  let B := pref m s e T
  let K := strength s eb T k kh
  [decide (2 ≤ m ∧ m ≤ 3 ∧ 0 < e ∧ 0 < T ∧ 1 ≤ d),
   below (Q (19/20)) (a.box (Q d) E.noneH),
   below (a.box (Q d) E.noneH) (Q 1),
   below (Q 1) (a.box (Q 45000) E.noneH),
   checkSign B 0 false d 45000, checkSign B 18 true d 45000,
   checkSign (PC.poly E.x (ip m)) 12 true (19/20) 1,
   checkSign (PC.poly E.x (jp m)) 0 true (19/20) 1,
   decide (k = 0) || (checkSign K 0 false d 45000 && checkSign K 150 true d 45000)].all id

theorem butane_top : topCheck 2.3316 3.7086 222.88 320 0 0 0.12374899484883 1 26600 = true := by
  native_decide
theorem ethanol_top : topCheck 2.3827 3.1771 198.24 310.5 2653.4 0.032384 0.14728845753419 5143.924860585666 41700 = true := by
  native_decide
end Certified
