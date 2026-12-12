import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2
import Mathlib

open Finset

private lemma weighted_dyadic (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) (hm : Antitone d)
    (hs : Summable (fun m : ℕ ↦ (8 : ℝ) ^ m * d (2 ^ m))) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * d j) := by
  let f (j : ℕ) := ((j : ℝ) + 1) ^ 2 * d j
  let g (m : ℕ) := (8 : ℝ) ^ m * d (2 ^ m)
  have hf (j) : 0 ≤ f j := mul_nonneg (sq_nonneg _) (hd j)
  have hg (j) : 0 ≤ g j := mul_nonneg (by positivity) (hd _)
  have block (m : ℕ) : ∑ j ∈ Ico (2 ^ m) (2 ^ (m+1)), f j ≤ 4 * g m := by
    calc
      _ ≤ ∑ _j ∈ Ico (2 ^ m) (2 ^ (m+1)), ((2 : ℝ) ^ (m+1)) ^ 2 * d (2 ^ m) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hl, hu⟩ := mem_Ico.mp hj
        have hu' : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (m+1) := by exact_mod_cast hu
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu' 2) (hm hl) (hd _) (sq_nonneg _)
      _ = 4 * g m := by
        have hc : (2 : ℕ) ^ (m+1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
        rw [sum_const, Nat.card_Ico, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        unfold g
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul (2 : ℝ) 3 m, Nat.mul_comm 3 m, pow_mul (2 : ℝ) m 3]
        ring
  have bound_sum (m : ℕ) : ∑ j ∈ range (2 ^ m), f j ≤ f 0 + 4 * ∑ i ∈ range m, g i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : (2 : ℕ) ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      rw [← sum_range_add_sum_Ico f hle, sum_range_succ]
      linarith [block m]
  refine summable_of_sum_range_le (c := f 0 + 4 * ∑' m, g m) hf (fun n => ?_)
  have hsum : ∑ i ∈ range n, g i ≤ ∑' i, g i :=
    (show Summable g from hs).sum_le_tsum _ (fun i _ => hg i)
  calc
    _ ≤ ∑ j ∈ range (2 ^ n), f j := sum_le_sum_of_subset_of_nonneg
      (range_mono n.lt_two_pow_self.le) (fun j _ _ => hf j)
    _ ≤ _ := (bound_sum n).trans (by linarith)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2.H3 := by
  intro d hd hm hs
  apply weighted_dyadic d hd hm
  simpa only [pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num] using hs
