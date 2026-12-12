import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2.H2 := by
  intro M q f
  let S := Icc 1 M
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun c => (S.filter fun x => f x = c).card)
    ⟨f 1, mem_univ _⟩
  refine ⟨c, ?_⟩
  calc
    M = ∑ b : Fin q, (S.filter fun x => f x = b).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [S]
    _ ≤ ∑ _b : Fin q, (S.filter fun x => f x = c).card := sum_le_sum hc
    _ = _ := by simp [S]
