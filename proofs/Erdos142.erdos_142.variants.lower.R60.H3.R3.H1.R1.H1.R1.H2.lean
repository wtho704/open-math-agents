import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos142.erdos_142.variants.lower.R12.H2.R4.lean#L61-L128 (via LTS Wiki)
namespace LongerProgressions
open Erdos142
open scoped Classical Topology BigOperators
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim
end LongerProgressions
open Erdos142 Finset LongerProgressions
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R1.H2 := by
  intro k N hk A hA
  have no := (apFree_iff (A := (A : Set ℕ)) (k := k) (by omega)).mp hA
  let S := ((range N).product (range N)).filter
    (fun p => ∀ i ∈ range k, p.1 + i * p.2 ∈ A)
  have term (p : ℕ × ℕ) (hp : p ∈ S) (i : ℕ) (hi : i < k) :
      p.1 + i * p.2 ∈ A := (mem_filter.mp hp).2 i (mem_range.mpr hi)
  have zero (p : ℕ × ℕ) (hp : p ∈ S) : p.2 = 0 := by
    by_contra h
    exact no ⟨p.1, p.2, Nat.pos_of_ne_zero h, term p hp⟩
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    simpa using term p hp 0 (by omega)
  · intro p hp q hq he
    exact Prod.ext he ((zero p hp).trans (zero q hq).symm)
