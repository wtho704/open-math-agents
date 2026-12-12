import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Prime power components give the ordinary and unitary products. -/

open OMA.R_Erdos1052_erdos_1052_R2

private lemma components (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n ∧
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2*n := by
  obtain ⟨hpos,he⟩ := sum_udiv_of_isUnitaryPerfect hn
  refine ⟨(Nat.prod_primeFactors_pow_factorization hpos.ne').symm,?_⟩
  rw [sum_udiv_eq_prod hpos.ne'] at he
  exact (Finset.prod_congr rfl (fun _ _ => add_comm _ _)).trans he

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hn _
  obtain ⟨hp,hs⟩ := components n hn
  refine ⟨n.primeFactors.toList.map (fun p => p ^ n.factorization p),by simp,?_,?_⟩
  · rw [Finset.prod_map_toList, hp]
  · rw [List.map_map, Finset.prod_map_toList, Finset.prod_map_toList, hp]
    exact hs
