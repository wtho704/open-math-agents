import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Count the factors contributing a multiple of three. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro c hc _ a S
  dsimp only
  intro _ _ _ hp he _
  let T := S.filter (fun q => 3 ∣ 1+q)
  have h3 : Nat.Prime 3 := by decide
  have hc0 : c ≠ 0 := by obtain ⟨t,ht⟩ := hc; omega
  have hprod : 0 < ∏ p ∈ S,p := Finset.prod_pos (fun p h => (hp p h).1.pos)
  have hdiv : 3^T.card ∣ 2*(2^a*c)*∏ p ∈ S,p := by
    rw [← he, ← Finset.prod_const]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => 3) (fun q => 1+q)
      (fun p h => (Finset.mem_filter.mp h).2))
      (Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ _))
  have hle := (h3.pow_dvd_iff_le_factorization
    (by positivity : 2*(2^a*c)*(∏ p ∈ S,p) ≠ 0)).mp hdiv
  have hn : ¬3 ∣ 2*2^a := by
    intro h
    exact (h3.dvd_mul.mp h).elim (by decide : ¬3 ∣ 2) (fun ht =>
      (by decide : ¬3 ∣ 2) (h3.dvd_of_dvd_pow ht))
  have hb : (∏ p ∈ S,p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod (fun p h => (hp p h).1.ne_zero),Finsupp.finsetSum_apply]
    by_cases hm : 3 ∈ S
    · rw [Finset.sum_eq_single_of_mem 3 hm,h3.factorization_self]
      intro p h heq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => heq ((Nat.prime_dvd_prime_iff_eq h3 (hp p h).1).mp hdiv).symm)
    · rw [Finset.sum_eq_zero (fun p h => Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => hm (((Nat.prime_dvd_prime_iff_eq h3 (hp p h).1).mp hdiv).symm ▸ h)))]
      decide
  rw [← mul_assoc 2,Nat.factorization_mul (by positivity) hprod.ne',Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hc0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,zero_add] at hle
  exact hle.trans (Nat.add_le_add_left hb _)
