import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Split the set into two parts. In a product of
primes each divisor is already the product of a subset. -/

private lemma extract_subset_product (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (d : ℕ) (hd : d ∣ ∏ q ∈ S, q) :
    ∃ U ⊆ S, (∏ p ∈ U, p) = d := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact ⟨∅,Finset.empty_subset _,by rw [Finset.prod_empty, Nat.eq_one_of_dvd_one hd]⟩
  | @insert p S hnot ih =>
    have hp' : ∀ q ∈ S, Nat.Prime q := fun q hq => hp _ (Finset.mem_insert_of_mem hq)
    have hpr := hp p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hnot] at hd
    by_cases h : p ∣ d
    · obtain ⟨t,rfl⟩ := h
      obtain ⟨U,hU,hprod⟩ := ih hp' t ((Nat.mul_dvd_mul_iff_left hpr.pos).mp hd)
      refine ⟨insert p U,Finset.insert_subset_insert p hU,?_⟩
      rw [Finset.prod_insert (fun hmem => hnot (hU hmem)), hprod]
    · have hc := (hpr.coprime_iff_not_dvd.mpr h).symm
      obtain ⟨U,hU,hprod⟩ := ih hp' d (hc.dvd_of_dvd_mul_left hd)
      exact ⟨U,hU.trans (Finset.subset_insert _ _),hprod⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro U z hp hd
  obtain ⟨V,hV,he⟩ := extract_subset_product U hp z hd
  exact ⟨V,U \ V,Finset.disjoint_sdiff,(Finset.union_sdiff_of_subset hV).symm,he.symm⟩
