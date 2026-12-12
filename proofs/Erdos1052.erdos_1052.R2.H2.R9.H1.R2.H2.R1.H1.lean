import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A bound on the number of divisors also bounds every prime exponent. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1.H1 := by
  intro P D
  have hm : 0 < ∏ p ∈ P.erase 0, p^D := Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hp).1) _
  apply (∏ p ∈ P.erase 0, p^D).divisors.finite_toSet.subset
  rintro b ⟨hb,hP,hD⟩
  refine Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩
  have hsub : b.primeFactors ⊆ P.erase 0 := fun p hp =>
    Finset.mem_erase.mpr ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero,hP hp⟩
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun p => p^D) hsub)
  have he : ∏ p ∈ b.primeFactors, p ^ b.factorization p = b := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hb.ne'
  refine dvd_trans (dvd_of_eq he.symm) (Finset.prod_dvd_prod_of_dvd _ _ ?_)
  intro p hp
  apply Nat.pow_dvd_pow
  have h := (Finset.card_le_card (Nat.divisors_subset_of_dvd hb.ne'
    (Nat.ordProj_dvd b p))).trans hD
  rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp),
    Finset.card_map,Finset.card_range] at h
  omega
