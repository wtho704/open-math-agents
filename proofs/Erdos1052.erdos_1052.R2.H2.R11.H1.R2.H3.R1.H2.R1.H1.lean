import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Strip powers of two and three by coprimality. In a product of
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R1.H1 := by
  intro c a T hmin hp hd
  have h2 : ¬ 2 ∣ c := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h
    omega
  have h3 : ¬ 3 ∣ c := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h
    omega
  have hc2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left a
  have hc3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 9
  have hc : Nat.Coprime c (2^a * 19683) := (hc2.mul_left hc3).symm
  exact extract_subset_product T hp c (hc.dvd_of_dvd_mul_left hd)
