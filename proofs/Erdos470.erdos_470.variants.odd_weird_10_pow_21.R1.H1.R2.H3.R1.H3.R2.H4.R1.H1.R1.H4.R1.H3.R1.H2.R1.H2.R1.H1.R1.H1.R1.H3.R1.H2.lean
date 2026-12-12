import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- After 315 · 349, abundance restricts the next prime to [351, 598).
For each possible prime, verify a starting interval of subset sums,
extend it using sorted divisors, and propagate it up the remaining
prime powers. An extra prime fills any small missing excess. -/

namespace ProofErdos470

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L6 (via LTS Wiki)
private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L9 (via LTS Wiki)
private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L14 (via LTS Wiki)
private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L17 (via LTS Wiki)
private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L24 (via LTS Wiki)
private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L32 (via LTS Wiki)
private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L38 (via LTS Wiki)
private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L82 (via LTS Wiki)
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L86 (via LTS Wiki)
private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L396 (via LTS Wiki)
private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 1720 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 1720) (hU : 1720 ≤ U) :
    ∀ x, 1720 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 1720 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 1720 ≤ U) (hstep : 24 * p ≤ U - 1720 + 1)
    (hcov : ∀ x, 1720 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 1720 → ∃ b', b' ≤ b ∧ b - b' ≤ 23 ∧ isSubsetSum A.divisors b') :
    ∀ x, 1720 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 1720 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 23 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 1720
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 1720) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 1720 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 1720) = p * b0 + (x - 1720) % p := (Nat.div_add_mod (x - 1720) p).symm
      have hmod : (x - 1720) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 1720 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 23 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L554 (via LTS Wiki)
private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L585 (via LTS Wiki)
private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L591 (via LTS Wiki)
private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega

-- A list of larger divisors extends an interval of subset sums. Every
-- new divisor lies above its predecessors and the two intervals overlap.
private def checkSteps (A goal : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (goal ≤ u)
  | d :: ds, last, u =>
    decide (last < d ∧ d ∣ A ∧ d + 1720 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 1720 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 1720 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
  induction ds generalizing last u S with
  | nil =>
    simp only [checkSteps, decide_eq_true_eq] at hc
    exact fun x hx hx' => isSubsetSum_mono hsub (hcov x hx (hx'.trans hc))
  | cons d ds ih =>
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlt, hd, hu⟩, hds⟩ := hc
    refine ih d (u + d) (insert d S) (Finset.insert_subset (Nat.mem_divisors.mpr
      ⟨hd,hA.ne'⟩) hsub) ?_ ?_ hds
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact le_trans (hlast z hz) hlt.le
    · exact isSubsetSum_add_one (fun h => hlt.not_ge (hlast d h)) hcov
        (by omega) (by omega)


private def flag (h : Prop) [Decidable h] (y : ℕ) : ℕ :=
  if h then 1 <<< y else 0

private lemma flag_bit (h : Prop) [Decidable h] (y x : ℕ) :
    (flag h y).testBit x = true ↔ (h ∧ x = y) := by
  unfold flag
  split
  · rename_i h'
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      decide_eq_true_eq]
    simp only [h', true_and]
    omega
  · simp only [Nat.zero_testBit, Bool.false_eq_true]
    tauto

private def exceptions (q z : ℕ) : ℕ :=
  flag (q=353 ∧ z=701) 1014 |||
    flag (q=367 ∧ z=709) 1026 |||
    flag (q=367 ∧ z=719) 1026 |||
    flag (q=379 ∧ z=727) 1038 |||
    flag (q=353 ∧ z=359) 666 |||
    flag ((q=353 ∨ q=359) ∧ 667 ≤ z) 666

private def gap (q z x : ℕ) : Prop := ((q=353 ∧ z=701) ∧ x=1014) ∨
    ((q=367 ∧ z=709) ∧ x=1026) ∨
    ((q=367 ∧ z=719) ∧ x=1026) ∨
    ((q=379 ∧ z=727) ∧ x=1038) ∨
    ((q=353 ∧ z=359) ∧ x=666) ∨
    (((q=353 ∨ q=359) ∧ 667 ≤ z) ∧ x=666)

private lemma exception_iff (q z x : ℕ) :
    (exceptions q z).testBit x = true ↔ gap q z x := by
  simp only [exceptions, gap, Nat.testBit_or, Bool.or_eq_true, flag_bit, or_assoc]

private def starter (q : ℕ) : List ℕ :=
  [1,3,5,7,9,15,21,35,45,63,105,315,349,q,3*349,3*q,5*349,5*q,7*349,7*q]

-- The low bits single out all possible small excesses. A shifted
-- block of ones records the whole starting interval.
private def low : ℕ := 0x40040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040
private def ones (n l : ℕ) : ℕ := ((1 <<< n) - 1) <<< l
private def block : ℕ := ones 8281 1720

private lemma low_mem (x : ℕ) (hx : x < 1720) (hm : x%12 = 6) :
    low.testBit x = true := by
  have hv : allPow2 (fun i => !(decide (i < 1720 ∧ i%12 = 6)) || low.testBit i) 11 0 = true :=
    by decide
  simpa [hx,hm] using allPow2_sound _ 11 0 hv x (Nat.zero_le _) (by omega)

private lemma ones_mem (x n l : ℕ) (hx : l ≤ x) (hu : x-l < n) :
    (ones n l).testBit x = true := by
  rw [ones, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hx,hu⟩

private lemma block_mem (x : ℕ) (hx : 1720 ≤ x) (hu : x ≤ 10000) :
    block.testBit x = true := ones_mem x 8281 1720 hx (by omega)

private def eligible (lo hi q : ℕ) : Bool :=
  decide (lo ≤ q ∧ q < hi ∧ Nat.gcd 6469693230 q = 1)

private lemma okprime (q lo hi : ℕ) (hp : q.Prime) (hl : 31 ≤ lo)
    (h₁ : lo ≤ q) (h₂ : q < hi) : eligible lo hi q = true := by
  have h (a : ℕ) (ha : 0 < a) (hb : a < 31) : a.Coprime q :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd ha hd; omega)).symm
  have hg : (2*3*5*7*11*13*17*19*23*29 : ℕ).Coprime q := by
    repeat' first | apply Nat.Coprime.mul_left | exact h _ (by decide) (by decide)
  exact decide_eq_true ⟨h₁,h₂,hg⟩

private lemma mask_mem {m b i : ℕ} (h : m &&& b = b) (hi : b.testBit i = true) :
    m.testBit i = true := by
  have hx := congrArg (fun n : ℕ => n.testBit i) h
  simpa [Nat.testBit_and,hi] using hx

private def good (q : ℕ) : Bool :=
  let m := subsetMask (starter q)
  decide ((starter q).Nodup ∧ (∀ z ∈ starter q, z ∣ (315*349*q) ∧ z ≤ 4800) ∧
    m &&& block = block ∧ (m ||| (m <<< 12)) &&& low = low) &&
  (decide (m &&& low = low) ||
   allPow2 (fun r => !(eligible (q+2) 781 r) ||
      decide ((m ||| (m <<< r) ||| exceptions q r) &&& low = low)) 10 351)

private lemma checked (q : ℕ) (hq : eligible 351 598 q = true) :
    (starter q).Nodup ∧ (∀ z ∈ starter q, z ∣ (315*349*q) ∧ z ≤ 4800) ∧
    subsetMask (starter q) &&& block = block ∧
    (subsetMask (starter q) ||| (subsetMask (starter q) <<< 12)) &&& low = low ∧
    ∀ r, eligible (q+2) 781 r = true →
      (subsetMask (starter q) ||| (subsetMask (starter q) <<< r) ||| exceptions q r) &&& low = low := by
  have hc : allPow2 (fun i => !(eligible 351 598 i) || good i) 9 351 = true := by decide
  have bounds := hq
  simp only [eligible, decide_eq_true_eq] at bounds
  have hg := allPow2_sound _ 9 351 hc q bounds.1 (by omega)
  simp only [hq,Bool.not_true,Bool.false_or,good,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at hg
  refine ⟨hg.1.1,hg.1.2.1,hg.1.2.2.1,hg.1.2.2.2,?_⟩
  intro r hr
  rcases hg.2 with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_or]
    cases ht : low.testBit i
    · simp
    · simp [mask_mem h ht]
  · have rb := hr
    simp only [eligible, decide_eq_true_eq] at rb
    have ht := allPow2_sound _ 10 351 h r (by omega) (by omega)
    simpa only [hr,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ht

private lemma approx (q A : ℕ) (hq : eligible 351 598 q = true)
    (hsub : (starter q).toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 1720) :
    ∃ k, k ≤ b ∧ b - k ≤ 23 ∧ isSubsetSum A.divisors k := by
  by_cases h : b < 6
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  let u := 6 + 12*((b-6)/12)
  have hh := checked q hq
  have hbit := mask_mem hh.2.2.2.1 (low_mem u (by dsimp [u];omega) (by dsimp [u];omega))
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at hbit
  rcases hbit with ht | ⟨_,ht⟩
  · exact ⟨u, by dsimp [u];omega, by dsimp [u];omega,
      isSubsetSum_mono hsub (subsetMask_sound _ hh.1 _ ht)⟩
  · exact ⟨u-12, by dsimp [u];omega, by dsimp [u];omega,
      isSubsetSum_mono hsub (subsetMask_sound _ hh.1 _ ht)⟩

private def seq11 (q : ℕ) : List ℕ :=
  [5235, 21*q, 15705, 45*q, 63*q, 105*q, 109935, 315*q, 349*q, 1047*q, 1745*q]
private lemma seq11_ok (q : ℕ) (hq : eligible 351 598 q = true) :
    checkSteps (315*349^1*q^1) ((315*349^1*q^1)/50) (seq11 q) 4800 10000 = true := by
  have hv : allPow2 (fun q => !(eligible 351 598 q) ||
      checkSteps (315*349^1*q^1) ((315*349^1*q^1)/50) (seq11 q) 4800 10000) 9 351 = true :=
    by decide
  have h := hq
  simp only [eligible, decide_eq_true_eq] at h
  simpa only [hq, Bool.not_true, Bool.false_or] using allPow2_sound _ 9 351 hv q h.1 (by omega)

private def seq12 (q : ℕ) : List ℕ :=
  [5235, 21*q, 15705, 45*q, 63*q, 105*q, 109935, 315*q, 349*q, 1*q^2, 1047*q, 3*q^2, 5*q^2, 3141*q, 9*q^2, 15*q^2, 21*q^2, 15705*q, 45*q^2, 63*q^2, 105*q^2, 109935*q, 315*q^2, 349*q^2, 1047*q^2]
private lemma seq12_ok (q : ℕ) (hq : eligible 351 598 q = true) :
    checkSteps (315*349^1*q^2) ((315*349^1*q^2)/50) (seq12 q) 4800 10000 = true := by
  have hv : allPow2 (fun q => !(eligible 351 598 q) ||
      checkSteps (315*349^1*q^2) ((315*349^1*q^2)/50) (seq12 q) 4800 10000) 9 351 = true :=
    by decide
  have h := hq
  simp only [eligible, decide_eq_true_eq] at h
  simpa only [hq, Bool.not_true, Bool.false_or] using allPow2_sound _ 9 351 hv q h.1 (by omega)

private def seq13 (q : ℕ) : List ℕ :=
  [5235, 21*q, 15705, 45*q, 63*q, 105*q, 109935, 349*q, 1*q^2, 1047*q, 3*q^2, 3141*q, 9*q^2, 15*q^2, 21*q^2, 15705*q, 45*q^2, 63*q^2, 105*q^2, 109935*q, 349*q^2, 1*q^3, 1047*q^2, 3*q^3, 3141*q^2, 9*q^3, 21*q^3, 15705*q^2, 21987*q^2, 63*q^3, 105*q^3, 109935*q^2, 315*q^3, 349*q^3, 1047*q^3, 1745*q^3]
private lemma seq13_ok (q : ℕ) (hq : eligible 351 598 q = true) :
    checkSteps (315*349^1*q^3) ((315*349^1*q^3)/50) (seq13 q) 4800 10000 = true := by
  have hv : allPow2 (fun q => !(eligible 351 598 q) ||
      checkSteps (315*349^1*q^3) ((315*349^1*q^3)/50) (seq13 q) 4800 10000) 9 351 = true :=
    by decide
  have h := hq
  simp only [eligible, decide_eq_true_eq] at h
  simpa only [hq, Bool.not_true, Bool.false_or] using allPow2_sound _ 9 351 hv q h.1 (by omega)

private def seq21 (q : ℕ) : List ℕ :=
  [5235, 21*q, 15705, 45*q, 63*q, 105*q, 109935, 121801, 349*q, 365403, 1047*q, 1745*q, 1096209, 3141*q, 5235*q, 7329*q, 5481045, 15705*q, 21987*q, 36645*q, 38367315, 109935*q, 121801*q, 365403*q]
private lemma seq21_ok (q : ℕ) (hq : eligible 351 598 q = true) :
    checkSteps (315*349^2*q^1) ((315*349^2*q^1)/50) (seq21 q) 4800 10000 = true := by
  have hv : allPow2 (fun q => !(eligible 351 598 q) ||
      checkSteps (315*349^2*q^1) ((315*349^2*q^1)/50) (seq21 q) 4800 10000) 9 351 = true :=
    by decide
  have h := hq
  simp only [eligible, decide_eq_true_eq] at h
  simpa only [hq, Bool.not_true, Bool.false_or] using allPow2_sound _ 9 351 hv q h.1 (by omega)

private def seq22 (q : ℕ) : List ℕ :=
  [5235, 21*q, 15705, 45*q, 63*q, 105*q, 109935, 349*q, 1*q^2, 1047*q, 3*q^2, 3141*q, 9*q^2, 15*q^2, 21*q^2, 15705*q, 45*q^2, 63*q^2, 105*q^2, 109935*q, 121801*q, 349*q^2, 365403*q, 1047*q^2, 1745*q^2, 1096209*q, 3141*q^2, 5235*q^2, 7329*q^2, 5481045*q, 15705*q^2, 21987*q^2, 36645*q^2, 38367315*q, 109935*q^2, 121801*q^2, 365403*q^2]
private lemma seq22_ok (q : ℕ) (hq : eligible 351 598 q = true) :
    checkSteps (315*349^2*q^2) ((315*349^2*q^2)/50) (seq22 q) 4800 10000 = true := by
  have hv : allPow2 (fun q => !(eligible 351 598 q) ||
      checkSteps (315*349^2*q^2) ((315*349^2*q^2)/50) (seq22 q) 4800 10000) 9 351 = true :=
    by decide
  have h := hq
  simp only [eligible, decide_eq_true_eq] at h
  simpa only [hq, Bool.not_true, Bool.false_or] using allPow2_sound _ 9 351 hv q h.1 (by omega)

private def seq31 (q : ℕ) : List ℕ :=
  [5235, 21*q, 15705, 45*q, 63*q, 105*q, 109935, 121801, 349*q, 365403, 1047*q, 1096209, 3141*q, 5235*q, 7329*q, 5481045, 15705*q, 21987*q, 36645*q, 38367315, 42508549, 121801*q, 127525647, 365403*q, 609005*q, 382576941, 1096209*q, 1827015*q, 2557821*q, 1912884705, 5481045*q, 7673463*q, 12789105*q, 13390192935, 38367315*q, 42508549*q, 127525647*q]
private lemma seq31_ok (q : ℕ) (hq : eligible 351 598 q = true) :
    checkSteps (315*349^3*q^1) ((315*349^3*q^1)/50) (seq31 q) 4800 10000 = true := by
  have hv : allPow2 (fun q => !(eligible 351 598 q) ||
      checkSteps (315*349^3*q^1) ((315*349^3*q^1)/50) (seq31 q) 4800 10000) 9 351 = true :=
    by decide
  have h := hq
  simp only [eligible, decide_eq_true_eq] at h
  simpa only [hq, Bool.not_true, Bool.false_or] using allPow2_sound _ 9 351 hv q h.1 (by omega)

private lemma start_mem (q A : ℕ) (hq : eligible 351 598 q = true)
    (ha : 0 < A) (hd : 315*349*q ∣ A) : (starter q).toFinset ⊆ A.divisors := by
  intro u hu
  have hv := (checked q hq).2.1 u (List.mem_toFinset.mp hu)
  exact Nat.mem_divisors.mpr ⟨dvd_trans hv.1 hd, ha.ne'⟩

private lemma full (q e f : ℕ) (hq : eligible 351 598 q = true)
    (he : 1 ≤ e) (hf : 1 ≤ f) (ht : e + f ≤ 4) :
    let A := 315 * 349^e * q^f
    ∀ x, 1720 ≤ x → x ≤ A / 50 → isSubsetSum A.divisors x := by
  let A := 315 * 349^e * q^f
  have hq' := hq
  simp only [eligible, decide_eq_true_eq] at hq'
  have hp : 0 < q := by omega
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 315*349*q ∣ A :=
    mul_dvd_mul (mul_dvd_mul_left 315 (dvd_pow_self 349 (by omega : e ≠ 0)))
      (dvd_pow_self q (by omega : f ≠ 0))
  have hc : ∃ ds, checkSteps A (A/50) ds 4800 10000 = true := by
    have hcases : (e = 1 ∧ f = 1) ∨
      (e = 1 ∧ f = 2) ∨
      (e = 1 ∧ f = 3) ∨
      (e = 2 ∧ f = 1) ∨
      (e = 2 ∧ f = 2) ∨
      (e = 3 ∧ f = 1) := by omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,seq11_ok q hq⟩
    · exact ⟨_,seq12_ok q hq⟩
    · exact ⟨_,seq13_ok q hq⟩
    · exact ⟨_,seq21_ok q hq⟩
    · exact ⟨_,seq22_ok q hq⟩
    · exact ⟨_,seq31_ok q hq⟩
  obtain ⟨ds, hds⟩ := hc
  have hh := checked q hq
  exact steps_sound hA ds 4800 10000 _ (start_mem q A hq hA hd)
    (fun u hu => (hh.2.1 u (List.mem_toFinset.mp hu)).2)
    (fun x hx hu => subsetMask_sound _ hh.1 _ (mask_mem hh.2.2.1 (block_mem _ hx hu))) hds

private lemma refined (p e d : ℕ) (hd : 1 < d) (hp : p.Prime) (hl : d ≤ p) :
    (d-1) * ArithmeticFunction.sigma 1 (p ^ e) ≤ d * p ^ e := by
  have h₀ := sigma_prime_pow_bound p e hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  calc
    (p-1) * ((d-1) * ArithmeticFunction.sigma 1 (p ^ e)) =
        (d-1) * ((p-1) * ArithmeticFunction.sigma 1 (p ^ e)) := by ring
    _ ≤ (d-1) * (p * p ^ e) := Nat.mul_le_mul_left _ h₀.le
    _ = ((d-1) * p) * p ^ e := by ring
    _ ≤ ((p-1)*d) * p ^ e := Nat.mul_le_mul_right _ (by
      rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_comm d p]
      omega)
    _ = _ := by ring


private lemma cop (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hl : a < p) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hl.not_ge (Nat.le_of_dvd ha h))).symm

private lemma initial (q z A n : ℕ) (hq : eligible 351 598 q = true)
    (hz : eligible (q+2) 781 z = true) (hs : (starter q).toFinset ⊆ A.divisors)
    (hnd : ¬ z ∣ A) (hzmem : z ∈ n.divisors) (hsub : A.divisors ⊆ n.divisors)
    (x : ℕ) (hx : x < 1720) (hm : x%12 = 6) (he : ¬gap q z x) : isSubsetSum n.divisors x := by
  have h := checked q hq
  have hn : (z :: starter q).Nodup := List.nodup_cons.mpr
    ⟨fun he => hnd (Nat.dvd_of_mem_divisors (hs (List.mem_toFinset.mpr he))), h.1⟩
  have hb := mask_mem (h.2.2.2.2 z hz) (low_mem x hx hm)
  rw [Nat.testBit_or, Bool.or_eq_true, exception_iff] at hb
  have hbits : (subsetMask (z :: starter q)).testBit x = true := hb.resolve_right he
  apply isSubsetSum_mono _ (subsetMask_sound _ hn x hbits)
  rw [List.toFinset_cons]
  exact Finset.insert_subset hzmem (hs.trans hsub)

private def core : List ℕ := [1,3,5,7,9,15,21,35,45,63,105,315]

private lemma finish_gap (n d x : ℕ) (hn : 0 < n) (hd : 315 ∣ n)
    (hdn : d ∣ n) (hg : 315 < d) (hl : d + 3 ≤ x) (hu : x ≤ d + 306) :
    isSubsetSum n.divisors x := by
  have hall : allPow2 (fun i => !(decide (3 ≤ i ∧ i ≤ 306)) ||
      (subsetMask core).testBit i) 9 0 = true := by decide
  have hbit := allPow2_sound _ 9 0 hall (x-d) (by omega) (by omega)
  have hsub : ∀ a ∈ core, a ∣ 315 := by decide
  have hchosen : (subsetMask core).testBit (x-d) = true := by
    simpa [show 3 ≤ x-d by omega, show x-d ≤ 306 by omega] using hbit
  obtain ⟨S,hS,hSum⟩ := subsetMask_sound core (by decide) _ hchosen
  have hh (u : ℕ) (hm : u ∈ S) := hsub u (List.mem_toFinset.mp (hS hm))
  have hnot : d ∉ S := fun hm => hg.not_ge (Nat.le_of_dvd (by decide) (hh d hm))
  refine ⟨insert d S, Finset.insert_subset (Nat.mem_divisors.mpr ⟨hdn,hn.ne'⟩) ?_, ?_⟩
  · exact fun u hm => Nat.mem_divisors.mpr ⟨dvd_trans (hh u hm) hd, hn.ne'⟩
  · rw [Finset.sum_insert hnot,hSum]; omega

-- Sigma on powers with exponent at most two.
private def pp (p e : ℕ) := if e = 1 then p + 1 else p*p + p + 1

private lemma sig_pp (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hle : e ≤ 2) :
    ArithmeticFunction.sigma 1 (p^e) = pp p e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  interval_cases e <;> norm_num [pp, Finset.sum_range_succ] <;> ring

-- Once the prime exponents are fixed, eliminate t by divisibility.
private def impossible (A M s : ℕ) : Bool :=
  decide (¬(2*(A*s)-M*(s+1)) ∣ M*(s+1)-666)

private lemma impossible_sound (A M s t : ℕ) (ha : impossible A M s = true)
    (he : M * (s+1) * (t+1) = 2*(A*s*t)+666) : False := by
  rw [impossible, decide_eq_true_eq] at ha
  apply ha
  refine ⟨t, ?_⟩
  rw [Nat.sub_mul, mul_assoc 2 (A*s)]
  rw [mul_add, mul_one] at he
  omega

private lemma square_forced (b e : ℕ) (hb : b = 349 ∨ b = 359) (hp : b.Prime)
    (he : 1 ≤ e) (hle : e ≤ 3) (h : ¬5 ∣ ArithmeticFunction.sigma 1 (b^e)) :
    e = 2 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp] at h
  by_contra hn
  apply h
  have he' : e = 1 ∨ e = 3 := by omega
  rcases hb with rfl | rfl <;> rcases he' with rfl | rfl <;>
    norm_num [Finset.sum_range_succ]

private lemma check_many (z s : ℕ) (hz : 667 ≤ z) (hzu : z < 795)
    (hs : 667 ≤ s) (hsu : s < 923) :
    impossible (315 * 349^2 * 353^1 * z)
      (624 * (pp 349 2 * pp 353 1 * (z+1))) s = true := by
  have hc : allPow2 (fun z => allPow2 (fun s =>
    impossible (315 * 349^2 * 353^1 * z)
      (624 * (pp 349 2 * pp 353 1 * (z+1))) s) 8 667) 7 667 = true := by decide
  have hv := allPow2_sound _ 7 667 hc z hz (by omega)
  exact allPow2_sound _ 8 667 hv s hs (by omega)

private lemma check_both (s : ℕ) (hs : 667 ≤ s) (hsu : s < 1864) :
    impossible (315 * 349^2 * 353 * 359^2)
      (624 * (pp 349 2 * pp 353 1 * pp 359 2)) s = true := by
  have hc : allPow2 (fun s =>
    impossible (315 * 349^2 * 353 * 359^2)
      (624 * (pp 349 2 * pp 353 1 * pp 359 2)) s) 11 667 = true := by decide
  exact allPow2_sound _ 11 667 hc s hs (by omega)


private lemma no666_many (q z s t e f g u v : ℕ)
    (hq : q.Prime) (hz : z.Prime) (hs : s.Prime) (ht : t.Prime)
    (hcq : q=353 ∨ q=359) (hz0 : 667 ≤ z)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (htot : e + f + g + u + v ≤ 7)
    (hb : 315 * 349^e * q^f * z^g * s^u * t^v < 10^21)
    (heq : 624 * (ArithmeticFunction.sigma 1 (349^e) * ArithmeticFunction.sigma 1 (q^f) *
      ArithmeticFunction.sigma 1 (z^g) * ArithmeticFunction.sigma 1 (s^u) *
      ArithmeticFunction.sigma 1 (t^v)) =
      2 * (315 * 349^e * q^f * z^g * s^u * t^v) + 666)
    (hzu : z < 795) (hslo : 667 ≤ s) (hsu : s < 900)
    (hsv : s+2 ≤ t) : False := by
  have h5 : 5 ∣ 315 * 349^e * q^f * z^g * s^u * t^v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have hnd : ¬5 ∣ 624 * (ArithmeticFunction.sigma 1 (349^e) * ArithmeticFunction.sigma 1 (q^f) *
      ArithmeticFunction.sigma 1 (z^g) * ArithmeticFunction.sigma 1 (s^u) *
      ArithmeticFunction.sigma 1 (t^v)) := by
    rw [heq]
    omega
  have lim : e + f + g + u + v ≤ 6 := by
    by_contra! hh
    have low (a b k : ℕ) (ha : 311 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k) :
        a * 311^(k-1) ≤ b^k := by
      have := Nat.mul_le_mul hab (Nat.pow_le_pow_left (show 311 ≤ b by omega) (k-1))
      rwa [← pow_succ', Nat.sub_add_cancel hk] at this
    apply hb.not_ge
    apply le_trans (by decide : 10^21 ≤ (315*349*353*667*667*667)*311^2)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 311)
      (show 2 ≤ (e-1)+(f-1)+(g-1)+(u-1)+(v-1) by omega)))
    simp only [pow_add]
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 315 (low 349 349 e (by decide) le_rfl he))
      (low 353 q f (by decide) (by omega) hf))
      (low 667 z g (by decide) (by omega) hg))
      (low 667 s u (by decide) (by omega) hu))
      (low 667 t v (by decide) (by omega) hv)
    calc
      _ = 315*(349*311^(e-1))*(353*311^(f-1))*(667*311^(g-1))*(667*311^(u-1))*(667*311^(v-1)) := by ring
      _ ≤ _ := h
  have he2 := square_forced 349 e (Or.inl rfl) (by norm_num) (by omega) (by omega)
    (fun hd => hnd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _))
  have hqeq : q = 353 := by
    rcases hcq with hqle | hqeq
    · exact hqle
    · have hf2 := square_forced q f (Or.inr hqeq) hq (by omega) (by omega)
        (fun hd => hnd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _))
      omega
  rw [sig_pp 349 e (by norm_num) he (by omega), sig_pp q f hq hf (by omega),
      sig_pp z g hz hg (by omega), sig_pp s u hs hu (by omega),
      sig_pp t v ht hv (by omega), ← mul_assoc 624, ← mul_assoc 624] at heq
  rw [show e = 2 by omega, show f = 1 by omega, show g = 1 by omega,
    show u = 1 by omega, show v = 1 by omega] at heq
  simp only [pow_one, show pp t 1 = t+1 by rfl, show pp s 1 = s+1 by rfl] at heq
  rw [hqeq] at heq
  exact impossible_sound _ _ s t (check_many z s hz0 hzu hslo (by omega)) heq


private lemma no666_both (q z s t e f g u v : ℕ)
    (hq : q.Prime) (hz : z.Prime) (hs : s.Prime) (ht : t.Prime)
    (hcq : q = 353) (hz0 : z=359)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (htot : e + f + g + u + v ≤ 7)
    (hb : 315 * 349^e * q^f * z^g * s^u * t^v < 10^21)
    (heq : 624 * (ArithmeticFunction.sigma 1 (349^e) * ArithmeticFunction.sigma 1 (q^f) *
      ArithmeticFunction.sigma 1 (z^g) * ArithmeticFunction.sigma 1 (s^u) *
      ArithmeticFunction.sigma 1 (t^v)) =
      2 * (315 * 349^e * q^f * z^g * s^u * t^v) + 666)
    (hzu : z < 795) (hslo : 667 ≤ s) (hsu : s < 1864)
    (hsv : s+2 ≤ t) : False := by
  have h5 : 5 ∣ 315 * 349^e * q^f * z^g * s^u * t^v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have hnd : ¬5 ∣ 624 * (ArithmeticFunction.sigma 1 (349^e) * ArithmeticFunction.sigma 1 (q^f) *
      ArithmeticFunction.sigma 1 (z^g) * ArithmeticFunction.sigma 1 (s^u) *
      ArithmeticFunction.sigma 1 (t^v)) := by
    rw [heq]
    omega
  have he2 := square_forced 349 e (Or.inl rfl) (by norm_num) (by omega) (by omega)
    (fun hd => hnd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _))
  have hg2 := square_forced z g (Or.inr hz0) hz (by omega) (by omega)
    (fun hd => hnd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _))
  rw [sig_pp 349 e (by norm_num) he (by omega), sig_pp q f hq hf (by omega),
      sig_pp z g hz hg (by omega), sig_pp s u hs hu (by omega),
      sig_pp t v ht hv (by omega), ← mul_assoc 624, ← mul_assoc 624] at heq
  rw [show e = 2 by omega, show f = 1 by omega, show g = 2 by omega,
    show u = 1 by omega, show v = 1 by omega] at heq
  simp only [pow_one, show pp t 1 = t+1 by rfl, show pp s 1 = s+1 by rfl] at heq
  rw [hcq,hz0] at heq
  exact impossible_sound _ _ s t (check_both s hslo hsu) heq

private lemma solve (e q f z g s u t v : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hq : q.Prime) (hz : z.Prime) (hs : s.Prime) (ht : t.Prime)
    (hq0 : 351 ≤ q) (hz0 : q + 2 ≤ z) (hs0 : z + 2 ≤ s) (ht0 : s + 2 ≤ t)
    (hb : 315 * 349^e * q^f * z^g * s^u * t^v < 10^21) (hw : (315 * 349^e * q^f * z^g * s^u * t^v).Weird) : False := by
  let A := 315 * 349^e * q^f
  let n := 315 * 349^e * q^f * z^g * s^u * t^v
  have hqp := hq.pos
  have hzp := hz.pos
  have hsp := hs.pos
  have htp := ht.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have cP : Nat.Coprime 315 (349^e) := Nat.Coprime.pow_right _ (by decide)
  have cq : (315 * 349^e).Coprime q :=
    ((cop q 315 hq (by decide) (by omega)).mul_left
      ((cop q 349 hq (by omega) (by omega)).pow_left e))
  have cz : (315 * 349^e * q^f).Coprime z :=
    (((cop z 315 hz (by decide) (by omega)).mul_left
      ((cop z 349 hz (by omega) (by omega)).pow_left e)).mul_left
      ((cop z q hz (by omega) (by omega)).pow_left f))
  have cs : (315 * 349^e * q^f * z^g).Coprime s :=
    ((((cop s 315 hs (by decide) (by omega)).mul_left
      ((cop s 349 hs (by omega) (by omega)).pow_left e)).mul_left
      ((cop s q hs (by omega) (by omega)).pow_left f)).mul_left
      ((cop s z hs (by omega) (by omega)).pow_left g))
  have ct : (315 * 349^e * q^f * z^g * s^u).Coprime t :=
    (((((cop t 315 ht (by decide) (by omega)).mul_left
      ((cop t 349 ht (by omega) (by omega)).pow_left e)).mul_left
      ((cop t q ht (by omega) (by omega)).pow_left f)).mul_left
      ((cop t z ht (by omega) (by omega)).pow_left g)).mul_left
      ((cop t s ht (by omega) (by omega)).pow_left u))
  have heq : (∑ i ∈ n.divisors, i) = 624 * (ArithmeticFunction.sigma 1 (349^e) * ArithmeticFunction.sigma 1 (q^f) * ArithmeticFunction.sigma 1 (z^g) * ArithmeticFunction.sigma 1 (s^u) * ArithmeticFunction.sigma 1 (t^v)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (ct.pow_right v),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cs.pow_right u),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cz.pow_right g),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cq.pow_right f),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cP,
        show ArithmeticFunction.sigma 1 315 = 624 by decide]
    simp only [mul_assoc]
  have hr : 2 * n < (∑ i ∈ n.divisors, i) := by
    have ha : n < ∑ i ∈ n.properDivisors, i := hw.1
    have := properDivisors_sum_add n hn
    omega
  have hqhi : q < 598 := by
    by_contra! hupp
    apply hr.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
      (refined q f 598 (by decide) hq (by omega)))
      (refined z g 598 (by decide) hz (by omega)))
      (refined s u 598 (by decide) hs (by omega)))
      (refined t v 598 (by decide) ht (by omega)))
    have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
    linarith only [hm,hp0]
  have hzhi : z < 781 := by
    by_contra! hupp
    apply hr.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
      (refined q f 351 (by decide) hq (by omega)))
      (refined z g 781 (by decide) hz (by omega)))
      (refined s u 781 (by decide) hs (by omega)))
      (refined t v 781 (by decide) ht (by omega)))
    have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
    linarith only [hm,hp0]
  have hsig : 60 * (∑ i ∈ n.divisors, i) ≤ 121 * n := by
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
      (refined q f 351 (by decide) hq (by omega)))
      (refined z g 351 (by decide) hz (by omega)))
      (refined s u 351 (by decide) hs (by omega)))
      (refined t v 351 (by decide) ht (by omega)))
    have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
    linarith only [hm,hp0]
  have hsd : 12 ∣ (∑ i ∈ n.divisors, i) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (by decide) _
  have hdn : 3 ∣ n := by
    dsimp [n]
    repeat apply dvd_mul_of_dvd_left
    decide
  have ho : Odd n := ((((((show Odd 315 by decide).mul (show Odd 349 by decide).pow).mul (hq.odd_of_ne_two (by omega)).pow).mul (hz.odd_of_ne_two (by omega)).pow).mul (hs.odd_of_ne_two (by omega)).pow).mul (ht.odd_of_ne_two (by omega)).pow)
  let y := (∑ i ∈ n.divisors, i) - 2 * n
  have hy : y % 12 = 6 := by
    obtain ⟨k,hk⟩ := ho
    dsimp [y]
    omega
  have hl : 30000000 ≤ A := by
    unfold A
    exact le_trans (by decide : 30000000 ≤ 315 * 349 * 351)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
        (le_trans hq0 (Nat.le_self_pow (by omega : f ≠ 0) q)))
  have htot : e + f + g + u + v ≤ 7 := by
    by_contra! h
    apply hb.not_ge
    apply le_trans (by decide : 10^21 ≤ 315 * 311^8)
    apply le_trans (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right
      (by decide : 0 < 311) (show 8 ≤ e+f+g+u+v by omega)))
    simp only [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 315)
      (Nat.pow_le_pow_left (by omega) e))
      (Nat.pow_le_pow_left (by omega) f))
      (Nat.pow_le_pow_left (by omega) g))
      (Nat.pow_le_pow_left (by omega) u))
      (Nat.pow_le_pow_left (by omega) v))
  have hes : e + f ≤ 4 := by omega
  have hsmax : s ≤ 600000 := by
    by_contra! h
    have hgz : 311 ≤ z^g := le_trans (by omega) (Nat.le_self_pow (by omega : g ≠ 0) z)
    have hu' : s ≤ s^u := Nat.le_self_pow (by omega) _
    have hv' : t ≤ t^v := Nat.le_self_pow (by omega) _
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 30000000 * 311 * 600000 * 600000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl hgz) (by omega)) (by omega)))
  have htmax : t ≤ 400000000 := by
    by_contra! h
    have hgz : 311 ≤ z^g := le_trans (by omega) (Nat.le_self_pow (by omega : g ≠ 0) z)
    have hu' : s ≤ s^u := Nat.le_self_pow (by omega) _
    have hv' : t ≤ t^v := Nat.le_self_pow (by omega) _
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 30000000 * 311 * 311 * 400000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl hgz) (by omega)) (by omega)))
  have hqok := okprime q 351 598 hq (by decide) hq0 hqhi
  have hzok := okprime z (q+2) 781 hz (by omega) hz0 hzhi
  have had : 315*349*q ∣ A := mul_dvd_mul (mul_dvd_mul_left 315
    (dvd_pow_self 349 (by omega : e ≠ 0))) (dvd_pow_self q (by omega : f ≠ 0))
  have hstart := start_mem q A hqok hA had
  have hAz : 0 < A * z^g := by positivity
  have hzdiv := Nat.divisors_subset_of_dvd hAz.ne' (dvd_mul_right A (z^g))
  have hzmem := Nat.mem_divisors.mpr
    (show z ∣ A*z^g ∧ A*z^g ≠ 0 from
      ⟨dvd_mul_of_dvd_right (dvd_pow_self z (by omega)) A, hAz.ne'⟩)
  have hAs : 0 < A * z^g * s^u := by positivity
  have hsdiv := Nat.divisors_subset_of_dvd hAs.ne' (dvd_mul_right (A*z^g) (s^u))
  have htdiv := Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_right (A*z^g*s^u) (t^v))
  have hzn := hsdiv.trans htdiv
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  by_cases hy0 : y < 1720
  · by_cases hg0 : gap q z y
    · have hd315 : 315 ∣ n := by
        unfold n
        exact dvd_trans (dvd_mul_right 315 _)
          (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _)
          (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))))
      have hsN : s ∣ n := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self s (by omega : u ≠ 0)) _) _
      have htN : t ∣ n := dvd_mul_of_dvd_right (dvd_pow_self t (by omega : v ≠ 0)) _
      change isSubsetSum n.divisors y
      unfold gap at hg0
      rcases hg0 with ⟨⟨hqcase,hzcase⟩,hycase⟩ | ⟨⟨hqcase,hzcase⟩,hycase⟩ | ⟨⟨hqcase,hzcase⟩,hycase⟩ | ⟨⟨hqcase,hzcase⟩,hycase⟩ | ⟨⟨hqcase,hzcase⟩,hycase⟩ | ⟨⟨hqcase,hzcase⟩,hycase⟩
      · rw [hycase]
        have hsmax : s < 828 := by
          by_contra! hupp
          apply hr.not_ge
          rw [heq]
          unfold n
          have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
            (refined q f 353 (by decide) hq (by omega)))
            (refined z g 701 (by decide) hz (by omega)))
            (refined s u 828 (by decide) hs (by omega)))
            (refined t v 828 (by decide) ht (by omega)))
          have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
          linarith only [hm,hp0]
        have hslow : 708 ≤ s := by
          by_contra! h
          have : 703 ≤ s := by omega
          interval_cases s <;> norm_num at hs
        exact finish_gap n s _ hn hd315 hsN (by omega) (by omega) (by omega)
      · rw [hycase]
        have hsmax : s < 787 := by
          by_contra! hupp
          apply hr.not_ge
          rw [heq]
          unfold n
          have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
            (refined q f 367 (by decide) hq (by omega)))
            (refined z g 709 (by decide) hz (by omega)))
            (refined s u 787 (by decide) hs (by omega)))
            (refined t v 787 (by decide) ht (by omega)))
          have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
          linarith only [hm,hp0]
        have hslow : 719 ≤ s := by
          by_contra! h
          have : 711 ≤ s := by omega
          interval_cases s <;> norm_num at hs
        by_cases h719 : s = 719
        · have htsm : t < 1000 := by
            by_contra! hupp
            apply hr.not_ge
            rw [heq]
            unfold n
            have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
              (refined q f 367 (by decide) hq (by omega)))
              (refined z g 709 (by decide) hz (by omega)))
              (refined s u 719 (by decide) hs (by omega)))
              (refined t v 1000 (by decide) ht (by omega)))
            have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
            linarith only [hm,hp0]
          exact finish_gap n t _ hn hd315 htN (by omega) (by omega) (by omega)
        · exact finish_gap n s _ hn hd315 hsN (by omega) (by omega) (by omega)
      · rw [hycase]
        have hsmax : s < 781 := by
          by_contra! hupp
          apply hr.not_ge
          rw [heq]
          unfold n
          have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
            (refined q f 367 (by decide) hq (by omega)))
            (refined z g 719 (by decide) hz (by omega)))
            (refined s u 781 (by decide) hs (by omega)))
            (refined t v 781 (by decide) ht (by omega)))
          have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
          linarith only [hm,hp0]
        exact finish_gap n s _ hn hd315 hsN (by omega) (by omega) (by omega)
      · rw [hycase]
        have hsmax : s < 751 := by
          by_contra! hupp
          apply hr.not_ge
          rw [heq]
          unfold n
          have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
            (refined q f 379 (by decide) hq (by omega)))
            (refined z g 727 (by decide) hz (by omega)))
            (refined s u 751 (by decide) hs (by omega)))
            (refined t v 751 (by decide) ht (by omega)))
          have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
          linarith only [hm,hp0]
        have hslow : 732 ≤ s := by
          by_contra! h
          have : 729 ≤ s := by omega
          interval_cases s <;> norm_num at hs
        exact finish_gap n s _ hn hd315 hsN (by omega) (by omega) (by omega)
      · rw [hycase]
        have hsmax : s < 1864 := by
          by_contra! hupp
          apply hr.not_ge
          rw [heq]
          unfold n
          have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
            (refined q f 353 (by decide) hq (by omega)))
            (refined z g 359 (by decide) hz (by omega)))
            (refined s u 1864 (by decide) hs (by omega)))
            (refined t v 1864 (by decide) ht (by omega)))
          have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
          linarith only [hm,hp0]
        by_cases hslow : s < 667
        · have hsmall : s ≤ 663 := by
            by_contra! h
            interval_cases s <;> norm_num at hs
          exact finish_gap n s _ hn hd315 hsN (by omega) (by omega) (by omega)
        have hval : (∑ i ∈ n.divisors, i) = 2 * n + 666 := by
          dsimp only [y] at hycase
          omega
        rw [heq] at hval
        exact (no666_both q z s t e f g u v hq hz hs ht hqcase hzcase he hf hg hu hv
          htot hb hval (by omega) (by omega) hsmax ht0).elim
      · rw [hycase]
        have hsmax : s < 900 := by
          by_contra! hupp
          apply hr.not_ge
          rw [heq]
          unfold n
          have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 349 e 349 (by decide) (by norm_num) (by omega))
            (refined q f 353 (by decide) hq (by omega)))
            (refined z g 667 (by decide) hz (by omega)))
            (refined s u 900 (by decide) hs (by omega)))
            (refined t v 900 (by decide) ht (by omega)))
          have hp0 : 0 ≤ 349^e * q^f * z^g * s^u * t^v := Nat.zero_le _
          linarith only [hm,hp0]
        have hval : (∑ i ∈ n.divisors, i) = 2 * n + 666 := by
          dsimp only [y] at hycase
          omega
        rw [heq] at hval
        exact (no666_many q z s t e f g u v hq hz hs ht hqcase hzcase he hf hg hu hv
          htot hb hval (by omega) (by omega) hsmax ht0).elim
    · exact initial q z A n hqok hzok hstart (hz.coprime_iff_not_dvd.mp cz.symm)
        (hzn hzmem) (hzdiv.trans hzn) y hy0 hy hg0
  have hcovZ := prop_prime_pow A z g (A/50) hA hz
    (hz.coprime_iff_not_dvd.mp cz.symm) (by omega) (by omega)
    (full q e f hqok he hf hes) (approx q A hqok hstart)
  have hsz1 : 600000 * 311 ≤ A/50 * z^g :=
    Nat.mul_le_mul (by omega) (le_trans (by omega) (Nat.le_self_pow (by omega : g ≠ 0) z))
  have hcovS := prop_prime_pow (A*z^g) s u (A/50*z^g) hAz hs
    (hs.coprime_iff_not_dvd.mp cs.symm) (by omega) (by omega)
    hcovZ (approx q _ hqok (hstart.trans hzdiv))
  have hsz2 : 600000 * 311 * 311 ≤ A/50*z^g*s^u :=
    Nat.mul_le_mul hsz1 (le_trans (by omega) (Nat.le_self_pow (by omega : u ≠ 0) s))
  apply prop_prime_pow (A*z^g*s^u) t v (A/50*z^g*s^u) hAs ht
    (ht.coprime_iff_not_dvd.mp ct.symm) (by omega) (by omega)
    hcovS (approx q _ hqok (hstart.trans (hzdiv.trans hsdiv))) y (by omega)
  have h1 : A ≤ 60 * (A/50) := by omega
  have h2 : n ≤ 60 * (A/50 * z^g * s^u * t^v) := by
    simpa only [n, A, mul_assoc] using Nat.mul_le_mul_right (t^v)
      (Nat.mul_le_mul_right (s^u) (Nat.mul_le_mul_right (z^g) h1))
  dsimp only [y]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 1, true), (7, 1, true), (349, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 351) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, hx4e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, hy4c, _, hy4p, _, hy4e, _⟩
  have h1e : x1.2 = 2 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have hn_eq : (([x1, x2, x3, x4] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
      315 * 349 ^ x4.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, h1e, h2e, h3e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x4.2 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2 y4.1 y4.2 hx4e
    hy1e hy2e hy3e hy4e hy1p hy2p hy3p hy4p hy1c hy2c hy3c hy4c hbound hweird

end ProofErdos470
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  exact ProofErdos470.close_case
