import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a91059bbb2e8a33ddc12c2a9303bc316c93e451/proofs/Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R2.H2.lean (via LTS Wiki)
open Finset

private def stepFactor (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

private theorem stepFactor_pos (x : ℕ) : 0 < stepFactor x := by
  unfold stepFactor
  have h : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
  linarith

private theorem stepFactor_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    stepFactor y ≤ stepFactor x := by
  unfold stepFactor
  gcongr

private theorem stepFactor_lt {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    stepFactor y < stepFactor x := by
  unfold stepFactor
  have hq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  have hq' : (x : ℚ) < (y : ℚ) := by exact_mod_cast hxy
  exact add_lt_add_right (one_div_lt_one_div_of_lt hq hq') _

-- The cited fixed-cardinality argument generalizes to arbitrary positive
-- coordinates. Even repeated values are allowed in the product.
private theorem ratio_eq (A B x : ℕ) (S : Finset ℕ) (q : ℕ → ℕ)
    (hA : 0 < A) (hx : 0 < x) (hp : ∀ p ∈ S, 0 < q p)
    (h : ((x + 1) * A) * (∏ p ∈ S, (1 + q p)) = B * x * ∏ p ∈ S, q p) :
    stepFactor x * (∏ p ∈ S, stepFactor (q p)) = (B : ℚ) / A := by
  have ha : (0 : ℚ) < A := by exact_mod_cast hA
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hh : (((x : ℚ) + 1) * A) * (∏ p ∈ S, (1 + (q p : ℚ))) =
      (B : ℚ) * x * ∏ p ∈ S, (q p : ℚ) := by
    exact_mod_cast h
  have hu : ∀ p ∈ S, stepFactor (q p) = (1 + (q p : ℚ)) / q p := by
    intro p hps
    have hp0 : (q p : ℚ) ≠ 0 := by exact_mod_cast (hp p hps).ne'
    unfold stepFactor
    field_simp [hp0]
    ring
  have ht : stepFactor x = ((x : ℚ) + 1) / x := by
    unfold stepFactor
    field_simp
  have hprod : (0 : ℚ) < ∏ p ∈ S, (q p : ℚ) :=
    Finset.prod_pos fun p hm => by exact_mod_cast hp p hm
  rw [ht, Finset.prod_congr rfl hu, Finset.prod_div_distrib, ← mul_div_mul_comm]
  apply (div_eq_div_iff (ne_of_gt (mul_pos hx' hprod)) ha.ne').2
  linear_combination hh

private theorem fixedCard (A B k : ℕ) (hA : 0 < A) :
    ∃ D : ℕ, ∀ (x : ℕ) (S : Finset ℕ) (q : ℕ → ℕ),
      0 < x → S.card = k → (∀ p ∈ S, 0 < q p) →
      ((x + 1) * A) * (∏ p ∈ S, (1 + q p)) = B * x * ∏ p ∈ S, q p → x ≤ D := by
  classical
  by_contra! h
  have h' (M : ℕ) : ∃ x > M, ∃ (S : Finset ℕ) (q : ℕ → ℕ), 0 < x ∧ S.card = k ∧
      (∀ p ∈ S, 0 < q p) ∧
      ((x + 1) * A) * (∏ p ∈ S, (1 + q p)) = B * x * ∏ p ∈ S, q p := by
    obtain ⟨x, S, q, hx, hs, hp, hb, hmx⟩ := h M
    exact ⟨x, hmx, S, q, hx, hs, hp, hb⟩
  obtain ⟨X, hX, hg⟩ := Nat.exists_strictMono_subsequence h'
  choose S q hx hS hp hb using hg
  let E (n : ℕ) := (S n).equivFinOfCardEq (hS n)
  let P (n : ℕ) (i : Fin k) : ℕ := q n ((E n).symm i).val
  have hpP (n i) : 0 < P n i := hp n _ ((E n).symm i).property
  have hprod (n : ℕ) : (∏ i : Fin k, stepFactor (P n i)) =
      ∏ p ∈ S n, stepFactor (q n p) := by
    change (∏ i : Fin k, stepFactor (q n (((E n).symm i : S n) : ℕ))) = _
    rw [(E n).symm.prod_comp (fun j : S n => stepFactor (q n j))]
    exact Finset.prod_coe_sort (S n) (fun p : ℕ => stepFactor (q n p))
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le P
  have hcoord : (∏ i : Fin k, stepFactor (P n i)) ≤ ∏ i : Fin k, stepFactor (P m i) :=
    Finset.prod_le_prod (fun i _ => (stepFactor_pos _).le)
      (fun i _ => stepFactor_le (hpP m i) (hle i))
  have hlt : stepFactor (X n) * (∏ i : Fin k, stepFactor (P n i)) <
      stepFactor (X m) * (∏ i : Fin k, stepFactor (P m i)) :=
    (mul_le_mul_of_nonneg_left hcoord (stepFactor_pos _).le).trans_lt
      (mul_lt_mul_of_pos_right (stepFactor_lt (hx m) (hX hmn))
        (Finset.prod_pos fun _ _ => stepFactor_pos _))
  rw [hprod n, hprod m, ratio_eq A B (X n) (S n) (q n) hA (hx n) (hp n) (hb n),
    ratio_eq A B (X m) (S m) (q m) hA (hx m) (hp m) (hb m)] at hlt
  exact (lt_irrefl _) hlt

private theorem bounded (A B K : ℕ) (hA : 0 < A) :
    ∃ D : ℕ, ∀ (x : ℕ) (S : Finset ℕ) (q : ℕ → ℕ),
      0 < x → S.card ≤ K → (∀ p ∈ S, 0 < q p) →
      ((x + 1) * A) * (∏ p ∈ S, (1 + q p)) = B * x * ∏ p ∈ S, q p → x ≤ D := by
  choose D hD using fun k => fixedCard A B k hA
  refine ⟨∑ k ∈ Finset.range (K + 1), D k, ?_⟩
  intro x S q hx hk hp hb
  exact (hD S.card x S q hx rfl hp hb).trans
    (Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro K
  obtain ⟨D, hD⟩ := bounded 1 2 K (by decide)
  refine ⟨D, ?_⟩
  intro S q hk hp h p hps
  apply hD (q p) (S.erase p) q (hp p hps) ((Finset.card_erase_le).trans hk)
    (fun a ha => hp a (Finset.mem_of_mem_erase ha))
  rw [mul_one, Nat.add_comm (q p) 1, Finset.mul_prod_erase S (fun a => 1 + q a) hps, mul_assoc 2,
    Finset.mul_prod_erase S q hps]
  exact h
