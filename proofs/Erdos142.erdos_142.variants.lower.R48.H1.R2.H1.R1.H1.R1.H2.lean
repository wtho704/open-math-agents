import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1.H2 := by
  intro p n k hp hnp hk B hb
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A, ha, hsize, t, ht⟩ := dense_translate B (range n)
  rw [card_range] at hsize
  refine ⟨A, ha, hsize, ?_⟩
  intro a d hd h
  have ha0 : a ∈ A := by simpa using h ⟨0, by omega⟩
  have ha1 : a+d ∈ A := by simpa using h ⟨1, by omega⟩
  have h1 := mem_range.mp (ha ha1)
  have hd0 : (d : ZMod p) ≠ 0 := cast_step hd (by omega)
  have hxy : t + (a : ZMod p) ≠ t + ((a+d : ℕ) : ZMod p) := by
    rw [Nat.cast_add]
    intro he
    exact hd0 (add_left_cancel (show (a : ZMod p) + d = a + 0 by
      rw [add_zero, ← add_left_cancel he]))
  apply hb (t + a, t + ↑(a+d : ℕ)) (mem_offDiag.mpr ⟨ht _ ha0, ht _ ha1, hxy⟩)
  intro i
  have hh := ht _ (h i)
  rw [Nat.cast_add, Nat.cast_mul] at hh
  change t + (a : ZMod p) + i.val * (t + ↑(a+d : ℕ) - (t + a)) ∈ B
  rw [Nat.cast_add, ← add_assoc t, add_sub_cancel_left, add_assoc]
  exact hh
