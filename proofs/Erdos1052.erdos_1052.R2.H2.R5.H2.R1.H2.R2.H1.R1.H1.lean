import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Count the shifted primes divisible by three. Each prime occurs at
most once in the product without shifts. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2_H1_R1.H1 := by
  intro a d m S _ hd hp he
  let T := S.filter fun p => 3 ∣ 1+p
  have hp3 : Nat.Prime 3 := by decide
  have hdiv : 3^T.card ∣ 2*4^m*d*∏ p ∈ S,p := by
    rw [← he,← Finset.prod_const]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => 3) (fun p => 1+p)
      (fun p h => (Finset.mem_filter.mp h).2)) (Finset.prod_dvd_prod_of_subset T S _
        (Finset.filter_subset (fun p => 3 ∣ 1+p) S))
  have hprod : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p h => (hp p h).pos)
  have hle := (hp3.pow_dvd_iff_le_factorization
    (by positivity : 2*4^m*d*(∏ p ∈ S,p) ≠ 0)).mp hdiv
  have hn : ¬3 ∣ 2*4^m := by
    intro h
    rcases hp3.dvd_mul.mp h with h|h
    · exact (by decide : ¬3 ∣ 2) h
    · exact (by decide : ¬3 ∣ 4) (hp3.dvd_of_dvd_pow h)
  have hb : (∏ p ∈ S,p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod (fun p h => (hp p h).ne_zero),Finsupp.finsetSum_apply]
    by_cases h3 : 3 ∈ S
    · rw [Finset.sum_eq_single_of_mem 3 h3, hp3.factorization_self]
      intro p h heq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => heq ((Nat.prime_dvd_prime_iff_eq hp3 (hp p h)).mp hdiv).symm)
    · rw [Finset.sum_eq_zero (fun p h => Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => h3 (((Nat.prime_dvd_prime_iff_eq hp3 (hp p h)).mp hdiv).symm ▸ h)))]
      decide
  rw [Nat.factorization_mul (by positivity) hprod.ne',Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hd.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,zero_add] at hle
  exact hle.trans (Nat.add_le_add_left hb _)
