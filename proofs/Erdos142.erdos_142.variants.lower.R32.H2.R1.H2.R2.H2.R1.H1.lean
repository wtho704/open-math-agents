import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1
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

end A

open Erdos142 Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1.H1 := by
  intro k N _ hN
  obtain ⟨S, hS, hf, hsize⟩ := A.em (k := k) (N ^ 2)
  refine ⟨S, hf, ?_, ?_⟩
  · let b (x : ℕ) := (x - 1) / N
    have hb (x : ℕ) (hx : x ∈ S) : b x ∈ range N := by
      have hh := mem_Icc.mp (hS hx)
      rw [sq] at hh
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mpr (by omega))
    have hi (i : ℕ) : S ∩ Icc (i*N+1) ((i+1)*N) = S.filter (fun x => b x = i) := by
      ext x
      simp only [mem_inter, mem_Icc, mem_filter]
      apply and_congr_right
      intro hx
      have hx1 := (mem_Icc.mp (hS hx)).1
      unfold b
      have hl : i ≤ (x - 1) / N ↔ i * N ≤ x - 1 := Nat.le_div_iff_mul_le hN
      have hu : (x - 1) / N < i + 1 ↔ x - 1 < (i + 1) * N :=
        Nat.div_lt_iff_lt_mul hN
      omega
    simp_rw [hi]
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hb, hsize]
  · intro i _
    let U := (Icc 1 N).filter (fun x => i*N + x ∈ S)
    have hU : U.card ≤ r k N := by
      apply A.cr (filter_subset _ _)
      intro t ht hAP
      exact hf _ (by rintro _ ⟨x, hx, rfl⟩; exact (mem_filter.mp (ht hx)).2) (A.shift hAP)
    refine le_trans ?_ hU
    refine card_le_card_of_injOn (fun x => x - i*N) ?_ ?_
    · intro x hx
      obtain ⟨hxs, hx'⟩ := mem_inter.mp hx
      have hh := mem_Icc.mp hx'
      rw [Nat.add_mul, one_mul] at hh
      change x - i*N ∈ U
      have hlt : i*N < x := hh.1
      have hle : x - i*N ≤ N := Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hh.2)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, hle⟩, ?_⟩
      rwa [Nat.add_sub_cancel' hlt.le]
    · intro x hx y hy he
      have hx1 := (mem_Icc.mp (mem_inter.mp hx).2).1
      have hy1 := (mem_Icc.mp (mem_inter.mp hy).2).1
      change x - i*N = y - i*N at he
      omega
