import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R2.H1.lean (via LTS Wiki)
-- The fixed-length argument below is adapted from the indicated parallel proof.

open Finset

private lemma fixedTupleFinite (A B r : ℕ) (hA : 0 < A) :
    {a : Fin r → ℕ | (∀ i, 0 < a i) ∧
      A * (∏ i, (1 + a i)) = B * ∏ i, a i}.Finite := by
  classical
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hle
  obtain ⟨apos, aeq⟩ := ha
  obtain ⟨_, beq⟩ := hb
  have hex : ∃ i, a i < b i := by
    by_contra! h
    exact hab (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hex
  have hlt : ∏ i, ((1 + b i) * a i) < ∏ i, ((1 + a i) * b i) := by
    apply Finset.prod_lt_prod
    · intro i _
      exact Nat.mul_pos (by omega) (apos i)
    · intro i _
      simp only [add_mul, one_mul, Nat.mul_comm (b i) (a i)]
      exact Nat.add_le_add_right (hle i) _
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simpa only [add_mul, one_mul, Nat.mul_comm (b j) (a j), Nat.add_lt_add_iff_right] using hj
  rw [prod_mul_distrib, prod_mul_distrib] at hlt
  have he := Nat.mul_lt_mul_of_pos_left hlt hA
  rw [← mul_assoc, ← mul_assoc A, beq, aeq, mul_right_comm B] at he
  exact (lt_irrefl _ he)

private lemma ratioBound (A B k : ℕ) (hA : 0 < A) :
    ∃ M : ℕ, ∀ (x : ℕ) (S : Finset ℕ) (w : ℕ → ℕ),
      0 < x → S.card ≤ k → (∀ p ∈ S, 0 < w p) →
      A * ((1 + x) * ∏ p ∈ S, (1 + w p)) = B * (x * ∏ p ∈ S, w p) →
      x * (∏ p ∈ S, w p) ≤ M := by
  classical
  let T (r : ℕ) := (fun a : Fin r → ℕ => ∏ i, a i) ''
    {a | (∀ i, 0 < a i) ∧ A * (∏ i, (1 + a i)) = B * ∏ i, a i}
  have ht : (⋃ r ∈ Set.Iic (k+1), T r).Finite :=
    Set.Finite.biUnion (Set.finite_Iic _) (fun r _ => (fixedTupleFinite A B r hA).image _)
  obtain ⟨M,hM⟩ := ht.bddAbove
  refine ⟨M, ?_⟩
  intro x S w hx hs hw h
  let e := (Finset.equivFinOfCardEq (s := S) rfl).symm
  let u : Fin (S.card+1) → ℕ := Fin.cons x (fun i => w (e i).val)
  have reindex (f : ℕ → ℕ) : ∏ i, f (e i).val = ∏ p ∈ S, f p :=
    (e.prod_comp (fun p => f p.val)).trans (Finset.prod_coe_sort _ _)
  have he : ∏ i, u i = x * ∏ p ∈ S, w p := by
    rw [Fin.prod_univ_succ]
    simpa only [u,Fin.cons_zero, Fin.cons_succ] using congrArg (x * ·) (reindex w)
  apply hM
  apply Set.mem_iUnion₂.mpr
  refine ⟨S.card+1, Nat.succ_le_succ hs, u, ⟨?_,?_⟩,he⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [u] using hx
    | succ i => simpa [u] using hw (e i).val (e i).property
  · rw [he, Fin.prod_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ]
    rw [reindex (fun p => 1 + w p)]
    exact h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2.H1 := by
  intro k
  obtain ⟨M,hM⟩ := ratioBound 1 2 k (by decide)
  refine ⟨M, ?_⟩
  intro m r hk hr _ he
  have hm : m ≠ 0 := by rintro rfl; simp at he
  have hb := hM r m.primeFactors (fun p => p ^ m.factorization p) hr.pos hk
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (by
      rw [one_mul, add_comm 1 r, ← Nat.prod_primeFactors_pow_factorization hm, mul_comm r m, ← mul_assoc]
      exact he)
  rw [← Nat.prod_primeFactors_pow_factorization hm] at hb
  exact (padicValNat_le_nat_log m).trans ((Nat.log_le_self 2 m).trans
    ((Nat.le_mul_of_pos_left m hr.pos).trans hb))
