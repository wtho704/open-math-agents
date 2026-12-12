import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1.H3 := by
  intro k
  let T (j : ℕ) := {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = j}
  have hf : (⋃ j ∈ Finset.range (k + 1), T j).Finite :=
    (Finset.range (k + 1)).finite_toSet.biUnion
      (fun j _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors j)
  obtain ⟨B, hB⟩ := hf.bddAbove
  refine ⟨B, ?_⟩
  intro n hn hc
  exact hB (Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, Finset.mem_range.mpr (by omega), hn, rfl⟩)
