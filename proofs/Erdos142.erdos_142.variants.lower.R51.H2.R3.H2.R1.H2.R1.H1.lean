import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1_H2_R1.H1 := by
  intro N A
  let S (d : ℕ) := A.filter fun a => a + d ∈ A ∧ a + 2*d ∈ A
  let f (x : ℕ × ℕ) := x.2 - x.1
  have hc (d : ℕ) : (S d).card ≤ ((A ×ˢ A).filter fun x => f x = d).card := by
    let g (a : ℕ) := (a, a + d)
    have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
    rw [← card_image_of_injective (S d) hg]
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, by simp [f,g]⟩
  have hs : ∑ d ∈ Icc 1 N, (S d).card ≤ A.card ^ 2 := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, ((A ×ˢ A).filter fun x => f x = d).card := sum_le_sum fun d _ => hc d
      _ = _ := sum_card_fiberwise_eq_card_filter (A ×ˢ A) (Icc 1 N) f
      _ ≤ (A ×ˢ A).card := card_le_card (filter_subset _ _)
      _ = _ := by rw [card_product, sq]
  have hs' : ∑ d ∈ Icc 1 N, ((S d).card : ℝ) ≤ (A.card : ℝ)^2 := by exact_mod_cast hs
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ((S d).card : ℝ) * A.card := by
      apply sum_le_sum
      intro d _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ A))
        (by positivity)
    _ = _ := (sum_mul _ _ _).symm
    _ ≤ (A.card : ℝ)^2 * A.card := by gcongr
    _ = _ := by ring
