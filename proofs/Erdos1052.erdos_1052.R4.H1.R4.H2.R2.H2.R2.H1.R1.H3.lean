import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

private def breaks (l : List ℕ) : ℕ :=
  ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length

-- Retain the current run separately, so adding a new head either extends
-- that run or charges its full length to one new break.
private lemma initial_run (P : ℕ → Prop) (A : ℕ)
    (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A)
    (xs : List ℕ) (x : ℕ) (h : ∀ p ∈ x :: xs, 0 < p ∧ P p) :
    ∃ b k : ℕ, x = 1 + 2 ^ k * b ∧ (∀ i < k+1, P (1 + 2 ^ i * b)) ∧
      xs.length ≤ breaks (x :: xs) * A + k := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨hx, hP⟩ := h x (by simp)
    refine ⟨x-1, 0, by simp; omega, ?_, by simp⟩
    intro i hi
    have he : x = 1 + 2 ^ i * (x-1) := by rw [show i = 0 by omega]; simp; omega
    rwa [← he]
  | cons y ys ih =>
    obtain ⟨hx, hP⟩ := h x (by simp)
    obtain ⟨b, k, hy, hr, hlen⟩ := ih y (fun p hp => h p (List.mem_cons_of_mem x hp))
    by_cases hxy : x + 1 = 2 * y
    · have he : x = 1 + 2 ^ (k+1) * b := by rw [pow_succ', mul_assoc]; omega
      have hb : breaks (x :: y :: ys) = breaks (y :: ys) := by
        simp [breaks, hxy]
      refine ⟨b, k+1, he, ?_, ?_⟩
      · intro i hi
        by_cases hi' : i = k+1
        · rwa [hi', ← he]
        · exact hr i (by omega)
      · rw [List.length_cons, hb]
        omega
    · have hb : breaks (x :: y :: ys) = breaks (y :: ys) + 1 := by
        simp [breaks, hxy]
      refine ⟨x-1, 0, by simp; omega, ?_, ?_⟩
      · intro i hi
        have he : x = 1 + 2 ^ i * (x-1) := by rw [show i = 0 by omega]; simp; omega
        rwa [← he]
      · have := hA b (k+1) hr
        rw [List.length_cons, hb, Nat.add_mul, one_mul]
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  intro P A hA l h
  cases l with
  | nil => simp
  | cons x xs =>
    obtain ⟨b, k, _, hr, hlen⟩ := initial_run P A hA xs x h
    have := hA b (k+1) hr
    change (x :: xs).length ≤ (breaks (x :: xs) + 1) * A
    rw [List.length_cons, Nat.add_mul, one_mul]
    omega
