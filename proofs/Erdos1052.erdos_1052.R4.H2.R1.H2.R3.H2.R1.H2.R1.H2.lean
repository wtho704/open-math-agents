import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_Erdos1052_erdos_1052_R4

private lemma four_dvd (q e : ℕ) (hq : q % 4 = 3) (he : Odd e) :
    4 ∣ 1 + q ^ e := by
  have hm : (q : ZMod 4) = -1 := by
    rw [← ZMod.natCast_mod q 4, hq]
    decide
  apply (ZMod.natCast_eq_zero_iff _ 4).mp
  push_cast
  rw [hm, he.neg_one_pow]
  exact add_neg_cancel _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro n hn
  rw [← balance_eq hn, pow_add, ← Finset.filter_ne']
  let test := fun q : ℕ => q % 4 = 3 ∧ Odd (n.factorization q)
  have h1 : 2 ^ (n.primeFactors.filter (fun q => q ≠ 2)).card =
      ∏ q ∈ n.primeFactors, if q ≠ 2 then (2 : ℕ) else 1 := by
    rw [← Finset.prod_filter, Finset.prod_const]
  have h2 : 2 ^ (n.primeFactors.filter test).card =
      ∏ q ∈ n.primeFactors, if test q then (2 : ℕ) else 1 := by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [h1,h2,← Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  by_cases h : test q
  · rw [if_pos h, if_pos (show q ≠ 2 by have := h.1; omega)]
    exact four_dvd q _ h.1 h.2
  rw [if_neg h, mul_one]
  split
  next hne =>
    have ho : Odd (q ^ n.factorization q) :=
      ((Nat.mem_primeFactors.mp hq).1.odd_of_ne_two hne).pow
    obtain ⟨k,hk⟩ := ho
    exact ⟨k+1, by omega⟩
  next => exact one_dvd _
