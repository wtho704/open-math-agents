import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro T w hi hn
  let A := T.powerset.filter fun U => Disjoint U (U.image w)
  have h0 : ∅ ∈ A := by simp [A]
  obtain ⟨U, hu, hm⟩ := exists_max_image A Finset.card ⟨_,h0⟩
  obtain ⟨hut, hd⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hut
  refine ⟨U, hs, hd, ?_⟩
  let V := T.filter fun p => w p ∈ U
  have hv : V.card ≤ U.card := by
    have him : V.image w ⊆ U := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hx).2
    have hin : Set.InjOn w (↑V) := hi.mono (show (↑V : Set ℕ) ⊆ ↑T from fun _ hx =>
      (mem_filter.mp hx).1)
    exact (card_image_of_injOn hin).symm.le.trans (card_le_card him)
  have ht : T ⊆ U ∪ U.image w ∪ V := by
    intro p hp
    by_contra h
    simp only [mem_union, V, mem_filter, hp, true_and, not_or] at h
    have ha : insert p U ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hs), ?_⟩
      rw [image_insert]
      refine disjoint_left.mpr fun x hx hx' => ?_
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hx' with he | he
        · exact hn _ hp he.symm
        · exact h.1.2 he
      · rcases mem_insert.mp hx' with rfl | h'
        · exact h.2 hx
        · exact disjoint_left.mp hd hx h'
    have hh := hm _ ha
    rw [card_insert_of_notMem h.1.1] at hh
    omega
  have h1 := (card_le_card ht).trans (card_union_le _ _)
  have h2 := card_union_le U (U.image w)
  have h3 : (U.image w).card ≤ U.card := card_image_le
  omega
