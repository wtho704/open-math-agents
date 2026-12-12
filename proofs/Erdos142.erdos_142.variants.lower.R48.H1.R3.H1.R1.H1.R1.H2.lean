import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R1.H2 := by
  intro m L δ hδ B hB h
  let S (i : ℕ) := B ∩ Finset.Ico (2 ^ m) (2 ^ (m + i))
  let T (t : ℕ) := B ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1))
  have hT (t : ℕ) (ht : t ∈ Finset.Ico m (m + L)) : ∑ n ∈ T t, (1 : ℝ) / n ≤ δ := by
    have hp : (0 : ℝ) < 2 ^ t := by positivity
    calc
      _ ≤ ∑ _n ∈ T t, (1 : ℝ) / (2 : ℝ) ^ t := by
        apply Finset.sum_le_sum
        intro n hn
        apply one_div_le_one_div_of_le hp
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_inter.mp hn).2).1
      _ = ((T t).card : ℝ) / 2 ^ t := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ := (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h t ht)
  have step (i : ℕ) (hi : i ≤ L) : ∑ n ∈ S i, (1 : ℝ) / n ≤ (i : ℝ) * δ := by
    induction i with
    | zero => simp [S]
    | succ i ih =>
      have hp : (2 : ℕ) ^ m ≤ 2 ^ (m + i) := Nat.pow_le_pow_right (by decide) (by omega)
      have heq : S (i+1) = S i ∪ T (m+i) := by
        have hstep : (2 : ℕ) ^ (m+i) ≤ 2 ^ (m+i+1) := by rw [pow_succ]; omega
        ext n
        simp only [S, T, Finset.mem_union, Finset.mem_inter, Finset.mem_Ico, ← Nat.add_assoc]
        grind
      have hd : Disjoint (S i) (T (m+i)) := by
        refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
        exact ((Finset.mem_Ico.mp (Finset.mem_inter.mp h1).2).2).not_ge
          (Finset.mem_Ico.mp (Finset.mem_inter.mp h2).2).1
      rw [heq, Finset.sum_union hd, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hT _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hall : S L = B := Finset.inter_eq_left.mpr hB
  simpa only [hall] using step L le_rfl
