import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro n hn P hP
  obtain ⟨A, hA, hsize⟩ := exists_subset_card_eq (Nat.div_le_self P.card 2)
  let B := P \ A
  have hB : B ⊆ P := sdiff_subset
  have hsize' : B.card + A.card = P.card := card_sdiff_add_card_eq_card hA
  have hdiv (S : Finset ℕ) (h : S ⊆ P) : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset S n.primeFactors (fun i => i) (h.trans hP)).trans
      (Nat.prod_primeFactors_dvd n)
  have hcard (S : Finset ℕ) (h : S ⊆ P) :
      (P ∩ (∏ p ∈ S, p).primeFactors).card = S.card := by
    rw [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hP (h hp))),
        inter_eq_right.mpr h]
  have hmul : (∏ p ∈ B, p) * (∏ p ∈ A, p) ≤ n := by
    rw [show B = P \ A from rfl, prod_sdiff hA]
    exact Nat.le_of_dvd hn (hdiv P (Subset.refl _))
  rcases le_total (∏ p ∈ A, p) (∏ p ∈ B, p) with h | h
  · refine ⟨_, hdiv A hA, (Nat.mul_le_mul_right _ h).trans hmul, ?_⟩
    rw [hcard A hA]
    omega
  · refine ⟨_, hdiv B hB, (Nat.mul_le_mul_left _ h).trans hmul, ?_⟩
    rw [hcard B hB]
    omega
