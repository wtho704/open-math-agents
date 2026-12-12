import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The prime power and the distinct prime factors contribute at most e+1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro q e a hq _ S hp he d hd hd2
  let T := S.filter fun r => d ∣ r+1
  have hq0 := hq.pos
  have hdiv : d^T.card ∣ 2*(2^a*q^e)*∏ p ∈ S,p := by
    apply dvd_trans _ he
    rw [← Finset.prod_const]
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => d) (fun p => 1+p)
      (fun p h => by rw [add_comm]; exact (Finset.mem_filter.mp h).2))
      (Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ _))
  have hprod : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p h => (hp p h).pos)
  have hle := (hd.pow_dvd_iff_le_factorization
    (by positivity : 2*(2^a*q^e)*(∏ p ∈ S,p) ≠ 0)).mp hdiv
  have h2 : ¬d ∣ 2 := fun h => hd2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h)
  have hn : ¬d ∣ 2*2^a := by
    intro h
    exact (hd.dvd_mul.mp h).elim h2 (fun h => h2 (hd.dvd_of_dvd_pow h))
  have hb : (∏ p ∈ S,p).factorization d ≤ 1 := by
    rw [Nat.factorization_prod (fun p h => (hp p h).ne_zero),Finsupp.finsetSum_apply]
    by_cases h3 : d ∈ S
    · rw [Finset.sum_eq_single_of_mem d h3, hd.factorization_self]
      intro p h heq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => heq ((Nat.prime_dvd_prime_iff_eq hd (hp p h)).mp hdiv).symm)
    · rw [Finset.sum_eq_zero (fun p h => Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => h3 (((Nat.prime_dvd_prime_iff_eq hd (hp p h)).mp hdiv).symm ▸ h)))]
      decide
  have hq' : (q^e).factorization d ≤ e := by
    by_cases h : d = q
    · subst d
      simp [Nat.factorization_pow,hq.factorization_self]
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun ht =>
        h ((Nat.prime_dvd_prime_iff_eq hd hq).mp (hd.dvd_of_dvd_pow ht)))]
      omega
  rw [← mul_assoc 2,Nat.factorization_mul (by positivity) hprod.ne',Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,zero_add] at hle
  exact hle.trans (Nat.add_le_add hq' hb)
