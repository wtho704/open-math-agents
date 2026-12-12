import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1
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
open Erdos142 LongerProgressions
open Finset

private lemma dense_translate {p : ℕ} [NeZero p] (B : Finset (ZMod p)) (I : Finset ℕ) :
    ∃ A ⊆ I, I.card * B.card ≤ p * A.card ∧
      ∃ t : ZMod p, ∀ x ∈ A, t + (x : ZMod p) ∈ B := by
  classical
  let F (t : ZMod p) := I.filter fun (i : ℕ) => t + (i : ZMod p) ∈ B
  have one (i : ℕ) :
      ∑ t : ZMod p, (if t + (i : ZMod p) ∈ B then 1 else 0 : ℕ) = B.card := by
    calc
      _ = ∑ u : ZMod p, (if u ∈ B then 1 else 0 : ℕ) :=
        Equiv.sum_comp (Equiv.addRight (i : ZMod p)) (fun u => if u ∈ B then 1 else 0)
      _ = _ := by simp
  obtain ⟨t, _, ht⟩ := exists_max_image univ (fun t => (F t).card) ⟨0, mem_univ _⟩
  refine ⟨F t, filter_subset _ _, ?_, t, fun x hx => (mem_filter.mp hx).2⟩
  calc
    I.card * B.card = ∑ _i ∈ I, B.card := by simp
    _ = ∑ i ∈ I, ∑ u : ZMod p, (if u + ((i : ℕ) : ZMod p) ∈ B then 1 else 0 : ℕ) :=
      sum_congr rfl fun i _ => (one i).symm
    _ = ∑ u : ZMod p, (F u).card := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => by simp [F]
    _ ≤ ∑ _u : ZMod p, (F t).card := sum_le_sum ht
    _ = p * (F t).card := by simp [ZMod.card]

private lemma cast_step {p d : ℕ} [NeZero p] (hd : 0 < d) (hlt : d < p) :
    (d : ZMod p) ≠ 0 := by
  intro h
  have := ZMod.val_natCast_of_lt hlt
  rw [h, ZMod.val_zero] at this
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1.H2 := by
  intro k L p hk _hl hlp hp A hA
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B, hb, hsize, t, ht⟩ := dense_translate A (Icc 1 L)
  have hfree : (B : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega : 1 < k)).mpr
    rintro ⟨a, d, hd, h⟩
    have ha0 := (mem_Icc.mp (hb (h 0 (by omega)))).1
    have ha1 := (mem_Icc.mp (hb (h 1 (by omega)))).2
    apply hA
    refine ⟨t + a, d, cast_step hd (by omega), ?_⟩
    intro i hi
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc, nsmul_eq_mul] using ht _ (h i hi)
  have hm : B.card ≤ r k L := by
    let C := {m : ℕ | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 L,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
    have hC : BddAbove C := by
      refine ⟨L, ?_⟩
      rintro _ ⟨T, hT, -, rfl⟩
      simpa using card_le_card hT
    exact le_csSup hC (show B.card ∈ C from ⟨B, hb, hfree, rfl⟩)
  exact (show L * A.card ≤ p * B.card by simpa using hsize).trans
    (Nat.mul_le_mul_left p hm)
