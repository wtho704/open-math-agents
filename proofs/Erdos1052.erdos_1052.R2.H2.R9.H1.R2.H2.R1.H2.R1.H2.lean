import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R2.H1.lean (via LTS Wiki)
-- The fixed-length argument below is adapted from the indicated parallel proof.

open Finset

private lemma finite_ratios (a b r : ℕ) (ha : 0 < a) :
    {v : Fin r → ℕ | (∀ i, 0 < v i) ∧
      a * ∏ i, (v i + 1) = b * ∏ i, v i}.Finite := by
  classical
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hp, he⟩ := hx
  obtain ⟨_, hf⟩ := hy
  have h : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := h
  have hlt : ∏ i, ((y i + 1) * x i) < ∏ i, ((x i + 1) * y i) := by
    apply Finset.prod_lt_prod
    · intro i _
      exact Nat.mul_pos (by omega) (hp i)
    · intro i _
      simp only [add_mul, one_mul, Nat.mul_comm (y i) (x i)]
      exact Nat.add_le_add_left (hle i) _
    · refine ⟨j, mem_univ _, ?_⟩
      simpa only [add_mul, one_mul, Nat.mul_comm (y j) (x j), Nat.add_lt_add_iff_left] using hj
  have hc := Nat.mul_lt_mul_of_pos_left hlt ha
  rw [prod_mul_distrib, prod_mul_distrib, ← mul_assoc, ← mul_assoc, hf, he,
    mul_right_comm b] at hc
  exact (lt_irrefl _ hc)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro a b k ha _hb
  let S (r : ℕ) := (fun v : Fin (r + 1) → ℕ => v 0) ''
    {v | (∀ i, 0 < v i) ∧ a * ∏ i, (v i + 1) = b * ∏ i, v i}
  have h : (⋃ r ∈ Set.Iic k, S r).Finite :=
    Set.Finite.biUnion (Set.finite_Iic k) fun r _ => (finite_ratios a b (r+1) ha).image _
  obtain ⟨B, hB⟩ := h.bddAbove
  refine ⟨B, ?_⟩
  intro t P hk hp heq
  let x : ℕ := 2^t
  have hx : 0 < x := by unfold x; positivity
  apply (Nat.lt_pow_self (show 1 < 2 by decide) (n := t)).le.trans
  apply hB
  let e := (Finset.equivFinOfCardEq (s := P) rfl).symm
  have reindex (f : ℕ → ℕ) : ∏ i, f (e i).val = ∏ p ∈ P, f p :=
    (e.prod_comp (fun p => f p.val)).trans (Finset.prod_coe_sort _ _)
  apply Set.mem_iUnion₂.mpr
  refine ⟨P.card, hk, Fin.cons x (fun i => (e i).val), ⟨?_, ?_⟩, rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hp (e i).val (e i).property
  · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [reindex (fun p => p + 1), reindex (fun p => p)]
    simpa only [x, add_comm, mul_comm, mul_left_comm, mul_assoc] using heq
