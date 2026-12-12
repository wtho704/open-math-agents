import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

-- Below the new cutoff the only possible first prime is 1229.
-- Moving its pair to the prefix leaves the concatenated list unchanged.
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2.H1 := by
  intro h xs ys ⟨hxs, hys, hlen⟩
  rcases ys with _ | ⟨⟨p, e⟩, ys⟩
  · simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hp0, hp2, hp, ho, he, ht⟩ := hys
  by_cases hlarge : 1231 ≤ p
  · exact h.2 xs ((p,e) :: ys) ⟨hxs, ⟨hlarge, hp2, hp, ho, he, ht⟩, hlen⟩
  have hsmall : p = 1229 := by
    have lo : 1225 ≤ p := hp0
    have hi : p ≤ 1230 := by omega
    change Nat.Prime p at hp
    clear * - hp lo hi
    interval_cases p <;> first | rfl | norm_num at hp
  subst p
  have hmove := List.rel_append hxs
    (show List.Forall₂ _ [(1229,1,false)] [(1229,e)] from
      .cons ⟨hp, rfl, he, by simp⟩ .nil)
  have hclose := h.1 (xs ++ [(1229,e)]) ys ⟨hmove, ht, by simpa using hlen⟩
  rw [List.append_assoc] at hclose
  exact hclose
