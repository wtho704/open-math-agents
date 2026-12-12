import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro k
  let V (r : ℕ) := (fun v : Fin r → ℕ => ∏ i, v i) ''
    {v | (∀ i, 0 < v i) ∧ 1 * ∏ i, (v i + 1) = 2 * ∏ i, v i}
  have hv : (⋃ r ∈ Set.Iic k, V r).Finite :=
    Set.Finite.biUnion (Set.finite_Iic k)
      fun r _ => (finite_ratios 1 2 r (by decide)).image _
  obtain ⟨B, hB⟩ := hv.bddAbove
  refine ⟨B, ?_⟩
  intro a ha he
  let v : Fin a.length → ℕ := fun i => a[i.val]
  have hp : (∏ i, v i) = a.prod := by
    rw [← Fin.prod_ofFn, show v = a.get from rfl, List.ofFn_get]
  have hs : (∏ i, (v i + 1)) = (a.map Nat.succ).prod := by
    rw [← Fin.prod_ofFn]
    exact congrArg List.prod (List.ofFn_getElem_eq_map a Nat.succ)
  rw [← hs, ← hp] at he
  have hvpos : ∀ i, 0 < v i := by
    intro i
    by_contra! h
    have hz : (∏ j, v j) = 0 := Finset.prod_eq_zero (mem_univ i) (by omega)
    have ht : 0 < 2 * ∏ j, v j := by
      rw [← he]
      exact prod_pos fun _ _ => by omega
    simp [hz] at ht
  apply hB
  exact Set.mem_iUnion₂.mpr ⟨a.length, ha, v, ⟨hvpos, by rw [one_mul, he]⟩, hp⟩
