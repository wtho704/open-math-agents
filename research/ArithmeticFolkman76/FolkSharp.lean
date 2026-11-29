import FolkSmall
import FolkChargeGrowth
import FolkHigh20End
import FolkHigh20Inputs
import FolkHigh21End
import FolkHigh21Inputs

/-! Sharp two-color coefficient in the reviewed first-obstruction estimate. -/
namespace FolkGeometry
open ArithmeticFolkman Erdos142

theorem forbid20 (b : ℕ → Bool) (free : FourFree b 76) (left : 20 ≤ tally b 0 38) (right : 19 ≤ tally b 38 38) : False := by
  apply FolkResolution.High20.refute _ (FolkResolution.High20.makeModel free ?_)
  intro t ht
  simp only [FolkResolution.High20.req,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact decide_eq_true left
  · exact decide_eq_true right

theorem forbid21 (b : ℕ → Bool) (free : FourFree b 76) (left : 21 ≤ tally b 0 38) (right : 18 ≤ tally b 38 38) : False := by
  apply FolkResolution.High21.refute _ (FolkResolution.High21.makeModel free ?_)
  intro t ht
  simp only [FolkResolution.High21.req,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact decide_eq_true left
  · exact decide_eq_true right

theorem interval76 : r 4 76 ≤ 38 := max_from_window (whole_bound width38 forbid20 forbid21)

theorem sharp_two_color (K : ℕ) : charge 2 K ↔ 8≤K := sharp_of_extremal_bound interval76 K

end FolkGeometry
#print axioms FolkGeometry.interval76
#print axioms FolkGeometry.sharp_two_color
