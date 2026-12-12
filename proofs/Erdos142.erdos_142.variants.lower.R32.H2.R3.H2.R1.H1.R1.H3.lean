import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1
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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1.H3 := by
  intro q L m k hq _hL hl hk B hb
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨A, ha, hsize, t, ht⟩ := dense_translate B (range L)
  rw [card_range] at hsize
  refine ⟨A, ha, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hq.pos
    calc
      q * L ≤ m * B.card * L := Nat.mul_le_mul_right L hb
      _ = m * (L * B.card) := by ac_rfl
      _ ≤ m * (q * A.card) := Nat.mul_le_mul_left _ hsize
      _ = q * (m * A.card) := by ac_rfl
  · intro a d hd h
    have h1 := mem_range.mp (ha (h 1 (by omega)))
    refine ⟨t + a, d, cast_step hd (by omega), ?_⟩
    intro i hi
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using ht _ (h i hi)
