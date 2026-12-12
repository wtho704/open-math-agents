import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_Erdos1052_erdos_1052_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1.H2 := by
  intro n hn h3
  let m := n / 3 ^ n.factorization 3
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  let t := 3 ^ n.factorization 3
  have hp : Nat.Prime 3 := by decide
  have hm : 0 < m := Nat.ordCompl_pos 3 hn.2.ne'
  have htm : t * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hcop : t.Coprime m := (Nat.coprime_ordCompl hp hn.2.ne').pow_left _
  have hk := hp.factorization_pos_of_dvd hn.2.ne' h3
  have heq : (1+t) * s = 2 * (t*m) := by
    have h := usig_mul_of_coprime hcop
    rw [usig_eq_prod hm.ne', usig_prime_pow hp hk.ne'] at h
    have hs := usig_of_perfect hn
    rw [← htm] at hs
    exact h.symm.trans hs
  have hs : 0 < s := Finset.prod_pos fun p _ => by positivity
  have hlt : s < 2 * m := by
    by_contra! h
    linarith only [hs, heq, Nat.mul_le_mul_left t h]
  refine ⟨Nat.not_dvd_ordCompl hp hn.2.ne',hlt,?_⟩
  change s = t * (2*m-s)
  rw [Nat.mul_sub]
  exact (Nat.eq_sub_of_add_eq (by linarith only [heq]))
