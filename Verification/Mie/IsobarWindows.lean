import Verification.Mie.Isobar

/-! Wider windows for separating displaced pressure roots from disappearing
ones. Each row is checked over the entire indicated density interval. -/
namespace MieCheck.Isobar
open Examples

def octaneMiddle := row 4700 4850 1 0 0 0 1 1 0
def methaneCluster := row 66250 66700 3 3 0 1 1 3 0
def methaneDense := row 61600 61700 1 1 0 0 1 1 0

theorem octane_middle : Verified octane true octaneMiddle := verify (by native_decide)
theorem methane_dense : Verified methane true methaneDense := verify (by native_decide)
theorem methane_cluster : Verified methane true methaneCluster := verify (by native_decide)

#print axioms octane_middle
#print axioms methane_dense
#print axioms methane_cluster

end MieCheck.Isobar
