import GridStages6x6Part15
import GridStages7x7Part24

namespace GridProfile
open OMA.S_oeis_a395110

theorem square_rect_count (n : ℕ) : count {0,1,2} n=Nat.card {f : Field // rectvalid n n f} := by
  have eq : (fun f : Field => valid n f)=rectvalid n n := by
    funext f; apply propext; constructor
    · exact rect_of_valid
    · intro v; refine ⟨v.1,?_⟩
      intro i j il ih jl jh
      obtain ⟨l,u⟩ := v.2 i j ⟨il,ih,jl,jh⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; omega
  change Nat.card (Subtype (fun f : Field => valid n f))=_
  rw [eq]

theorem square_count_through_seven (n : ℕ) (small : n ≤ 7) : count {0,1,2} n=2^(n/2) := by
  by_cases high : n ≤ 5
  · exact square_count_through_five n high
  rw [square_rect_count]
  rcases (show n=6 ∨ n=7 by omega) with rfl|rfl
  · exact GridStages6x6.exact_count
  · exact GridStages7x7.exact_count

end GridProfile
#print axioms GridProfile.square_count_through_seven
