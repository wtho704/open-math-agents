import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A maximal set disjoint from its image covers the domain together with
its image and its preimage inside the domain. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro T w hinj hfix
  let A := T.powerset.filter fun U => Disjoint U (U.image w)
  have ha : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨U,hu,hmax⟩ := Finset.exists_max_image A Finset.card ha
  obtain ⟨hut,hdis⟩ := Finset.mem_filter.mp hu
  have hsub := Finset.mem_powerset.mp hut
  let V := T.filter fun p => w p ∈ U
  have hv : V.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn w
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    · exact fun a ha b hb hab =>
        hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hcover : T ⊆ (U ∪ U.image w) ∪ V := by
    intro p hp
    by_contra hx
    have hpu : p ∉ U := fun h => hx (by simp [h])
    have hpi : p ∉ U.image w := fun h => hx (by simp [h])
    have hpw : w p ∉ U := fun h => hx (by simp [V,hp,h])
    have hi : insert p U ∈ A := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hsub),?_⟩
      rw [Finset.image_insert,Finset.disjoint_insert_right,Finset.disjoint_insert_left]
      exact ⟨by simp [hpw,hfix p hp],hpi,hdis⟩
    have hbad := hmax _ hi
    rw [Finset.card_insert_of_notMem hpu] at hbad
    omega
  refine ⟨U,hsub,hdis,?_⟩
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (U ∪ U.image w) V
  have h3 := Finset.card_union_le U (U.image w)
  have h4 : (U.image w).card ≤ U.card := Finset.card_image_le
  omega
