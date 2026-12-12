import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R2.H1.lean (via LTS Wiki)
-- The fixed-length argument below is adapted from the indicated parallel proof.

open Finset

private lemma finite_shifted (a b r : ℕ) (ha : 0 < a)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) :
    {v : Fin r → ℕ | (∀ i, 0 < v i) ∧
      a * ∏ i, (v i + w i) = b * ∏ i, v i}.Finite := by
  classical
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hp, he⟩ := hx
  obtain ⟨_, hf⟩ := hy
  have h : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := h
  have hlt : ∏ i, ((y i + w i) * x i) < ∏ i, ((x i + w i) * y i) := by
    apply Finset.prod_lt_prod
    · intro i _
      exact Nat.mul_pos (by have := hw i; omega) (hp i)
    · intro i _
      simp only [add_mul, Nat.mul_comm (y i) (x i)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (w i) (hle i)) _
    · refine ⟨j, mem_univ _, ?_⟩
      simpa only [add_mul, Nat.mul_comm (y j) (x j), Nat.add_lt_add_iff_left] using Nat.mul_lt_mul_of_pos_left hj (hw j)
  have hc := Nat.mul_lt_mul_of_pos_left hlt ha
  rw [prod_mul_distrib, prod_mul_distrib, ← mul_assoc, ← mul_assoc, hf, he,
    mul_right_comm b] at hc
  exact (lt_irrefl _ hc)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H2_R1.H2 := by
  classical
  intro A B r hA _hB
  let w (m : ℕ) : Fin (m+1) → ℕ := Fin.cons 2 (fun _ => 1)
  have hw (m : ℕ) (i : Fin (m+1)) : 0 < w m i := by
    cases i using Fin.cases <;> simp [w]
  let V (m : ℕ) := (fun v : Fin (m + 1) → ℕ => ∏ i : Fin m, v i.succ) ''
    {v | (∀ i, 0 < v i) ∧ A * ∏ i, (v i + w m i) = B * ∏ i, v i}
  have hv : (⋃ m ∈ Set.Iic r, V m).Finite :=
    Set.Finite.biUnion (Set.finite_Iic r)
      fun m _ => (finite_shifted A B (m+1) hA (w m) (hw m)).image _
  obtain ⟨L, hL⟩ := hv.bddAbove
  refine ⟨L, ?_⟩
  intro T d hT hd hp heq q hq
  apply le_trans (b := ∏ p ∈ T, p)
  · exact Nat.le_of_dvd (prod_pos hp) (dvd_prod_of_mem (fun p => p) hq)
  apply hL
  let e := (Finset.equivFinOfCardEq (s := T) rfl).symm
  have reindex (f : ℕ → ℕ) : ∏ i, f (e i).val = ∏ p ∈ T, f p :=
    (e.prod_comp (fun p => f p.val)).trans (Finset.prod_coe_sort _ _)
  apply Set.mem_iUnion₂.mpr
  refine ⟨T.card, hT, Fin.cons d (fun i => (e i).val), ⟨?_, ?_⟩, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => simpa using hp (e i).val (e i).property
  · simp only [w, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [reindex (fun p => p + 1), reindex (fun p => p)]
    simpa only [add_comm 1, mul_comm, mul_left_comm, mul_assoc] using heq
  · simpa only [Fin.cons_succ] using reindex (fun p => p)
