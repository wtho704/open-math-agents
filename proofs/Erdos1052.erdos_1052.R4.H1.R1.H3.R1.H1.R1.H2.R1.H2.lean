import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_Erdos1052_erdos_1052_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n hn p hp h2 hfac a ha b hb hpa hpb
  have hprime := (Nat.mem_primeFactors.mp hp).1
  by_contra hne
  have hsub : ({a,b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb
  have hd : p^2 ∣ 2*n := by
    rw [← balance_eq hn, pow_two]
    apply dvd_trans (mul_dvd_mul hpa hpb)
    simpa [hne] using Finset.prod_dvd_prod_of_subset _ _
      (fun q => 1 + q ^ n.factorization q) hsub
  have hnd : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
  have hl := (hprime.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, hfac] at hl
  omega
