import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R1
import Mathlib


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9cd5b9de3d4feb9654898ab7391c7ca3b24ff433/proofs/Erdos142.erdos_142.variants.lower.R7.H1.R1.H2.lean (via LTS Wiki)
/- The lemmas in namespace A below (interval covering submultiplicativity of r) follow the merged proof
file proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this repository.
-/

namespace A

open Erdos142 Finset

lemma hf0 (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  rintro t ht hAP
  have h : t = ∅ := by simpa using ht
  rw [h] at hAP
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact zero_le_one
  · exact absurd hAP (Set.not_isAPOfLength_empty (by exact_mod_cast hk))

lemma shift {M k : ℕ} {t : Set ℕ} (h : t.IsAPOfLength k) :
    ((fun x => M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, he⟩ := h
  refine ⟨M + a, d, ?_, ?_⟩
  · change ((fun x => M + x) '' t).encard = (k : ℕ∞)
    rw [Set.InjOn.encard_image (fun x _ y _ hxy => Nat.add_left_cancel hxy)]
    exact hc
  · rw [he]
    ext x
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, h2⟩
      exact ⟨i, hi, by rw [Nat.add_assoc]; exact h2⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by rw [Nat.add_assoc]⟩

lemma em {k : ℕ} (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := ⟨∅, empty_subset _, by simpa using hf0 k, rfl⟩
  have hb : BddAbove C := ⟨N, by rintro _ ⟨S, hS, -, rfl⟩; simpa using card_le_card hS⟩
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cr {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ⟨N, ?_⟩ ⟨S, hS, hf, rfl⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

lemma rm {k : ℕ} : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, zc⟩ := em M
  rw [zc]
  exact cr (hS.trans (Icc_subset_Icc_right hMN)) hf

end A

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R1.H2 := by
  intro k N hN
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  refine ⟨(Nat.log 2 N).succ, hn.le, ?_, A.rm hn.le⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hN.ne')
