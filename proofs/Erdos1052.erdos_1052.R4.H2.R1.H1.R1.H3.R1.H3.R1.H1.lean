import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Count the factors contributing p to the unitary product. -/

open OMA.R_Erdos1052_erdos_1052_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro n p hn hp hp2 S hS hs
  have hd (q : ℕ) (hq : q ∈ S) : p ∣ 1 + q ^ n.factorization q := by
    obtain ⟨he,hdiv⟩ := hs q hq
    have hprime := Nat.prime_of_mem_primeFactors (hS hq)
    have hq2 : q ≠ 2 := by
      intro heq
      rw [heq] at hdiv
      have := Nat.le_of_dvd (by decide : 0 < (2^2+1)/2) hdiv
      omega
    have hodd := (hprime.odd_of_ne_two hq2).pow (n := 2)
    obtain ⟨t,ht⟩ := hodd
    have hx : p ∣ q^2+1 := dvd_trans hdiv (Nat.div_dvd_of_dvd (by omega : 2 ∣ q^2+1))
    have ho : Odd (n.factorization q / 2) := ⟨n.factorization q / 4,by omega⟩
    have h := ho.nat_add_dvd_pow_add_pow (q^2) 1
    rw [one_pow,← pow_mul,show 2*(n.factorization q/2) = n.factorization q by omega,
        add_comm (q ^ n.factorization q) 1] at h
    exact dvd_trans hx h
  have hpow : p^S.card ∣ 2*n := by
    rw [← balance_eq hn,← Finset.prod_const]
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => p)
      (fun q => 1 + q ^ n.factorization q) hd) (Finset.prod_dvd_prod_of_subset _ _ _ hS)
  have hc := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hpow
  have h2 : ¬ p ∣ 2 := fun h => hp2.not_ge (Nat.le_of_dvd (by decide) h)
  rwa [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
       Nat.factorization_eq_zero_of_not_dvd h2,zero_add] at hc
