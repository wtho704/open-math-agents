import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/298e0c99e4ed537e0e3eddea8ed1391c592c8717/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R2.H1.lean (via LTS Wiki)
-- The fixed-length tuple argument is adapted from this parallel branch.
open Finset

private lemma finite_tuples (r : ℕ) :
    {a : Fin r → ℕ | (∀ i, 0 < a i) ∧
      ∏ i, (1 + a i) = 2 * ∏ i, a i}.Finite := by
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
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, aeq, beq] at hlt
  rw [mul_right_comm 2] at hlt
  exact (lt_irrefl _ hlt)

private lemma smallSupport : ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite := by
  classical
  intro k
  let S (r : ℕ) := (fun a : Fin r → ℕ => ∏ i, a i) ''
    {a | (∀ i, 0 < a i) ∧ ∏ i, (1 + a i) = 2 * ∏ i, a i}
  apply (Set.Finite.biUnion (Set.finite_Iic k) (fun r _ => (finite_tuples r).image _)
    : (⋃ r ∈ Set.Iic k, S r).Finite).subset
  intro n hn
  obtain ⟨hperfect, hcard⟩ := hn
  have hpos := hperfect.2
  have heq := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hperfect).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at heq
  let e := (Finset.equivFinOfCardEq (s := n.primeFactors) rfl).symm
  let q (p : ℕ) := p ^ n.factorization p
  have reindex (f : ℕ → ℕ) : ∏ i, f (e i).val = ∏ p ∈ n.primeFactors, f p :=
    (e.prod_comp (fun p => f p.val)).trans (Finset.prod_coe_sort _ _)
  have hprod : ∏ i, q (e i).val = n :=
    (reindex q).trans (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  apply Set.mem_iUnion₂.mpr
  refine ⟨_, hcard, fun i => q (e i).val, ⟨?_, ?_⟩, hprod⟩
  · intro i
    exact pow_pos (Nat.prime_of_mem_primeFactors (e i).property).pos _
  · rw [reindex (fun p => 1 + q p), hprod]
    exact heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1.H1 := by
  intro r
  obtain ⟨B, hB⟩ := (smallSupport r).bddAbove
  exact ⟨B, fun n hn hk => hB (show n ∈ {m : ℕ | Erdos1052.IsUnitaryPerfect m ∧
    m.primeFactors.card ≤ r} from ⟨hn, hk.le⟩)⟩
