import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open Finset

private lemma subset_product (S : Finset ℕ) (z : ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p) (hz : z ∣ ∏ p ∈ S, p) :
    z.primeFactors ⊆ S ∧ (∏ p ∈ z.primeFactors, p) = z := by
  have hn : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hs p h).ne_zero
  have hsf : Squarefree (∏ p ∈ S, p) := by
    apply (Nat.squarefree_iff_factorization_le_one hn).mpr
    intro d
    rw [Nat.factorization_prod_apply (g := fun p => p) (fun p h => (hs p h).ne_zero)]
    calc
      _ = ∑ p ∈ S, if p = d then 1 else 0 := by
        apply sum_congr rfl
        intro p h
        rw [(hs p h).factorization, Finsupp.single_apply]
      _ ≤ 1 := by simp; split <;> simp
  have hsub := Nat.primeFactors_mono hz hn
  rw [Nat.primeFactors_prod hs] at hsub
  exact ⟨hsub, Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hz)⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S z hs hz
  obtain ⟨hsub, he⟩ := subset_product S z hs hz
  exact ⟨z.primeFactors, S \ z.primeFactors, Disjoint.symm sdiff_disjoint,
    (union_sdiff_of_subset hsub).symm, he.symm⟩
