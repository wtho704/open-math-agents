import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro r
  obtain ⟨B, hB⟩ := (OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le r).bddAbove
  exact ⟨B, fun n hn hk => hB (show n ∈ {m : ℕ | Erdos1052.IsUnitaryPerfect m ∧
    m.primeFactors.card ≤ r} from ⟨hn, hk⟩)⟩
