import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1.H1 := by
  intro c a S hc hp hdiv
  let T := S.filter fun p => 3 ∣ 1 + p
  have hd : 3 ^ T.card ∣ (2 * (2^a * c)) * ∏ p ∈ S, p := by
    calc
      _ = ∏ _p ∈ T, 3 := (prod_const 3).symm
      _ ∣ ∏ p ∈ T, (1 + p) := prod_dvd_prod_of_dvd _ _ fun p h => (mem_filter.mp h).2
      _ ∣ ∏ p ∈ S, (1 + p) := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
      _ ∣ _ := hdiv
  have hn : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have hs : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply (g := fun p => p) (fun p h => (hp p h).ne_zero)]
    calc
      _ = ∑ p ∈ S, if p = 3 then 1 else 0 := by
        apply sum_congr rfl
        intro p h
        rw [(hp p h).factorization, Finsupp.single_apply]
      _ ≤ 1 := by simp; split <;> simp
  have hi := (Nat.prime_three.pow_dvd_iff_le_factorization
    (show (2 * (2^a*c)) * (∏ p ∈ S, p) ≠ 0 by positivity)).mp hd
  rw [Nat.factorization_mul (by positivity) hn,
    Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_mul (by positivity) hc.ne',
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization] at hi
  simp only [Finsupp.add_apply, Finsupp.single_apply, show ¬ (2 : ℕ) = 3 by decide,
    if_false, zero_add] at hi
  exact hi.trans (Nat.add_le_add_left hs _)
