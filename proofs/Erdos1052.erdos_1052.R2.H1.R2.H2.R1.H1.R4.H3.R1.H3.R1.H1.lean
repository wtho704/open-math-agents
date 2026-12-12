import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1.H1 := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let S := (range p).filter fun r => p ∣ 1 + r ^ 2
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  have hs (x : ℕ) (hx : x ∈ S) : (x : ZMod p) ^ 2 = -1 := by
    rw [← add_eq_zero_iff_eq_neg, add_comm]
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hx).2
  have hi : Set.InjOn (fun x : ℕ => (x : ZMod p)) (↑S : Set ℕ) := by
    intro x hx y hy hxy
    exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp hxy).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  have hu : S.image (fun x : ℕ => (x : ZMod p)) ⊆ {(a : ZMod p), -(a : ZMod p)} := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp
      ((hs x hx).trans (hs a ha).symm)
  rw [← card_image_of_injOn hi]
  exact (card_le_card hu).trans (card_le_two)
