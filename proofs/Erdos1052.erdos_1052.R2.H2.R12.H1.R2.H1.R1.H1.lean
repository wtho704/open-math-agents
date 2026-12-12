import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1.H1 := by
  intro c a S hc hS hdiv
  let T := S.filter fun p => 3 ∣ 1+p
  have hpow : 3 ^ T.card ∣ (2 * (2^a*c)) * ∏ p ∈ S, p := by
    apply dvd_trans _ hdiv
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T S (fun p => 1+p)
      (Finset.filter_subset _ _))
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hp3 : Nat.Prime 3 := by norm_num
  have hne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hprod : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hone : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply hne]
    have hsum : ∑ p ∈ S, p.factorization 3 = ∑ p ∈ S, if p = 3 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases he : p = 3
      · subst p
        simp [hp3.factorization_self]
      · rw [if_neg he]
        exact Nat.factorization_eq_zero_of_not_dvd
          (fun h => he ((Nat.prime_dvd_prime_iff_eq hp3 (hS p hp)).mp h).symm)
    rw [hsum]
    by_cases h : 3 ∈ S <;> simp [h]
  have hle := (hp3.pow_dvd_iff_le_factorization (by positivity :
    (2 * (2^a*c)) * (∏ p ∈ S, p) ≠ 0)).mp hpow
  have h2 : ¬ 3 ∣ 2^a := fun h => (by decide : ¬ 3 ∣ 2) (hp3.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul (by positivity) hprod,
      Nat.factorization_mul (by decide) (by positivity),
      Nat.factorization_mul (by positivity) hc.ne'] at hle
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at hle
  exact hle.trans (Nat.add_le_add_left hone _)
