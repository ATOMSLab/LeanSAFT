import Fast
namespace Certified
@[noinline] def onPlan (f : Plan) (b : I) (low : Bool) (i : I) : Bool :=
  if low then below (f.run i) b else below b (f.run i)

@[noinline] def scanPlan (f : Plan) (b : I) (low : Bool) (l h : ℚ) : Bool :=
  splitCheck (onPlan f b low) 42 l h

def scan (a : E) (q : ℚ) (low : Bool) (l h : ℚ) :=
  scanPlan (plan a) (Q q) low l h

theorem scan_eq (a : E) (q : ℚ) (low : Bool) (l h : ℚ) :
    scan a q low l h = checkSign a q low l h := by
  cases low <;> rfl
end Certified
