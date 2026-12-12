import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- We represent the excess of the divisor sum over twice the number.
The size bound limits the initial exponents. A checked sequence of divisors
extends an interval of subset sums for each permissible tuple. The last
prime powers preserve that interval. -/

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
    (hcov : ∀ x, 48 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 48) (hU : 48 ≤ U) :
    ∀ x, 48 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 48 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 48 ≤ U) (hstep : 12 * p ≤ U - 48 + 1)
    (hcov : ∀ x, 48 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 48 → ∃ b', b' ≤ b ∧ b - b' ≤ 11 ∧ isSubsetSum A.divisors b') :
    ∀ x, 48 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 48 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 11 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 48
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 48) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 48 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 48) = p * b0 + (x - 48) % p := (Nat.div_add_mod (x - 48) p).symm
      have hmod : (x - 48) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 48 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 11 * p := by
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
    decide (last < d ∧ d ∣ A ∧ d + 48 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 48 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 48 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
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

private def starter : List ℕ := [1, 3, 5, 9, 15, 23, 31, 37, 45, 69, 93, 111, 115, 155, 185]

private lemma small (x : ℕ) (h : x ≤ 640) (hi : 48 ≤ x ∨ x % 6 = 0) :
    isSubsetSum starter.toFinset x := by
  have hcheck : allPow2 (fun t => !(decide (t ≤ 640 ∧ (48 ≤ t ∨ t % 6 = 0))) ||
      (subsetMask starter).testBit t) 10 0 = true := by decide
  have hx := allPow2_sound _ 10 0 hcheck x (Nat.zero_le _) (by omega)
  apply subsetMask_sound starter (by decide)
  simpa [h, hi] using hx

private lemma start_mem (A : ℕ) (hA : 0 < A) (hd : 27304335 ∣ A) :
    starter.toFinset ⊆ A.divisors := by
  have hs : ∀ z ∈ starter, z ∣ 27304335 := by decide
  exact fun z hz => Nat.mem_divisors.mpr ⟨dvd_trans (hs z (List.mem_toFinset.mp hz)) hd, hA.ne'⟩

private lemma approx (A : ℕ) (hsub : starter.toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 48) :
    ∃ k, k ≤ b ∧ b - k ≤ 11 ∧ isSubsetSum A.divisors k := by
  by_cases h : b < 6
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  refine ⟨6 + 12 * ((b-6)/12), by omega, by omega, isSubsetSum_mono hsub ?_⟩
  exact small _ (by omega) (Or.inr (by omega))


set_option maxHeartbeats 650000 in
private lemma full (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f)
    (ht : e + f ≤ 5) :
    let A := 23805 * 31^e * 37^f
    ∀ x, 48 ≤ x → x ≤ A/4 → isSubsetSum A.divisors x := by
  let A := 23805 * 31^e * 37^f
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 27304335 ∣ A :=
    (mul_dvd_mul (mul_dvd_mul (dvd_refl 23805)
      (dvd_pow_self 31 (by omega : e ≠ 0)))
      (dvd_pow_self 37 (by omega : f ≠ 0)))
  have hc : ∃ ds, checkSteps A (A/4) ds 200 640 = true := by
    dsimp only [A]
    have : e ≤ 4 := by omega
    interval_cases e
    · have : f ≤ 4 := by omega
      interval_cases f
      · exact ⟨[555, 1147, 2139, 4255, 7935, 16399, 32085, 58719, 97865, 176157, 395715, 737955, 1187145, 1820289, 3033815], by decide⟩
      · exact ⟨[555, 1147, 2139, 4255, 7935, 16399, 32085, 61605, 97865, 212195, 395715, 737955, 1416915, 2928291, 5460867, 10863015, 14641455, 32589045, 67350693, 112251155, 202052079], by decide⟩
      · exact ⟨[555, 1147, 2139, 4255, 7935, 16399, 32085, 61605, 97865, 212195, 395715, 759795, 1570243, 3033815, 5825095, 10863015, 22450231, 43924365, 80386311, 133977185, 241158933, 541733835, 1010260395, 1625201505, 2491975641, 4153292735], by decide⟩
      · exact ⟨[555, 1147, 2139, 4255, 7935, 16399, 32085, 61605, 97865, 212195, 395715, 759795, 1570243, 3033815, 5825095, 10863015, 22450231, 43924365, 84337245, 133977185, 290494955, 541733835, 1010260395, 1939756635, 4008830379, 7475926923, 14871467535, 20044151895, 44614402605, 92203098717, 153671831195, 276609296151], by decide⟩
    · have : f ≤ 3 := by omega
      interval_cases f
      · exact ⟨[555, 1147, 2139, 4255, 8649, 17205, 32085, 66309, 131905, 245985, 508369, 994635, 1820289, 3033815, 5460867, 12267165, 22876605, 36801495, 56428959, 94048265], by decide⟩
      · exact ⟨[555, 1147, 2139, 4255, 8649, 17205, 32085, 66309, 131905, 245985, 508369, 994635, 1909755, 3621005, 7360299, 14641455, 27304335, 56428959, 112251155, 202052079, 336753465, 695957161, 1361655315, 2087871483, 3479785805], by decide⟩
      · exact ⟨[555, 1147, 2139, 4255, 8649, 17205, 32085, 66309, 131905, 253265, 508369, 994635, 1909755, 3621005, 7360299, 14641455, 27304335, 56428959, 112251155, 202052079, 401931555, 730162995, 1361655315, 2491975641, 4153292735, 7475926923, 16793748885, 31318072245, 50381246655, 77251244871, 128752074785], by decide⟩
    · have : f ≤ 2 := by omega
      interval_cases f
      · exact ⟨[555, 1147, 2139, 4255, 8649, 17205, 32085, 66309, 131905, 245985, 508369, 994635, 1820289, 3425965, 6166737, 12267165, 25352141, 49602015, 94048265, 169286877, 282144795, 583099243, 1140846345, 1749297729, 2915496215], by decide⟩
      · exact ⟨[555, 1147, 2139, 4255, 8649, 17205, 32085, 66309, 131905, 245985, 508369, 994635, 1909755, 3621005, 7360299, 14641455, 27304335, 56428959, 112251155, 203919395, 380282115, 709174755, 1361655315, 2814087651, 5247893187, 10439357415, 14070438255, 31318072245, 64724015973, 107873359955, 194172047919], by decide⟩
    · have : f = 1 := by omega
      subst f
      exact ⟨[555, 1147, 2139, 4255, 8649, 17205, 32085, 66309, 131905, 245985, 508369, 994635, 1820289, 3425965, 6166737, 12267165, 25352141, 49602015, 94048265, 191168847, 380282115, 709174755, 1465627827, 2915496215, 5247893187, 8746488645, 18076076533, 35366236695, 54228229599, 90380382665], by decide⟩
  obtain ⟨ds, hds⟩ := hc
  have hlast : ∀ z ∈ starter, z ≤ 200 := by decide
  exact steps_sound hA ds 200 640 _ (start_mem A hA hd)
    (fun z hz => hlast z (List.mem_toFinset.mp hz))
    (fun x hx hx' => small x hx' (Or.inl hx)) hds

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

private lemma fixed_sigma : ArithmeticFunction.sigma 1 23805 = 43134 := by
  rw [show (23805 : ℕ) = 45 * 23^2 by decide]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 45 (23^2)),
    show ArithmeticFunction.sigma 1 45 = 78 by decide,
    ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
  decide

set_option maxHeartbeats 550000 in
private lemma solve (e f p a q b r c s d z u : ℕ)
    (he : 1 ≤ e) (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hu : 1 ≤ u)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hz : z.Prime)
    (hp0 : 39 ≤ p) (hq0 : p + 2 ≤ q) (hr0 : q + 2 ≤ r)
    (hs0 : r + 2 ≤ s) (hz0 : s + 2 ≤ z)
    (hbnd : 23805 * 31^e * 37^f * p^a * q^b * r^c * s^d * z^u < 10^21)
    (hw : (23805 * 31^e * 37^f * p^a * q^b * r^c * s^d * z^u).Weird) : False := by
  let A := 23805 * 31^e * 37^f
  let n := 23805 * 31^e * 37^f * p^a * q^b * r^c * s^d * z^u
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hspos := hs.pos
  have hzpos := hz.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have c31 : (23805).Coprime 31 :=
    (show Nat.Coprime 23805 31 by decide)
  have c37 : (23805 * 31^e).Coprime 37 :=
    ((show Nat.Coprime 23805 37 by decide).mul_left
      (Nat.Coprime.pow_left e (by decide)))
  have cp : (23805 * 31^e * 37^f).Coprime p :=
    (((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p 3 hp (by decide) (by omega)).pow_left 2)
      ((cop p 5 hp (by decide) (by omega)).pow_left 1))
      ((cop p 23 hp (by decide) (by omega)).pow_left 2)).mul_left
      ((cop p 31 hp (by omega) (by omega)).pow_left e)).mul_left
      ((cop p 37 hp (by omega) (by omega)).pow_left f))
  have cq : (23805 * 31^e * 37^f * p^a).Coprime q :=
    ((((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop q 3 hq (by decide) (by omega)).pow_left 2)
      ((cop q 5 hq (by decide) (by omega)).pow_left 1))
      ((cop q 23 hq (by decide) (by omega)).pow_left 2)).mul_left
      ((cop q 31 hq (by omega) (by omega)).pow_left e)).mul_left
      ((cop q 37 hq (by omega) (by omega)).pow_left f)).mul_left
      ((cop q p hq (by omega) (by omega)).pow_left a))
  have cr : (23805 * 31^e * 37^f * p^a * q^b).Coprime r :=
    (((((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop r 3 hr (by decide) (by omega)).pow_left 2)
      ((cop r 5 hr (by decide) (by omega)).pow_left 1))
      ((cop r 23 hr (by decide) (by omega)).pow_left 2)).mul_left
      ((cop r 31 hr (by omega) (by omega)).pow_left e)).mul_left
      ((cop r 37 hr (by omega) (by omega)).pow_left f)).mul_left
      ((cop r p hr (by omega) (by omega)).pow_left a)).mul_left
      ((cop r q hr (by omega) (by omega)).pow_left b))
  have cs : (23805 * 31^e * 37^f * p^a * q^b * r^c).Coprime s :=
    ((((((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop s 3 hs (by decide) (by omega)).pow_left 2)
      ((cop s 5 hs (by decide) (by omega)).pow_left 1))
      ((cop s 23 hs (by decide) (by omega)).pow_left 2)).mul_left
      ((cop s 31 hs (by omega) (by omega)).pow_left e)).mul_left
      ((cop s 37 hs (by omega) (by omega)).pow_left f)).mul_left
      ((cop s p hs (by omega) (by omega)).pow_left a)).mul_left
      ((cop s q hs (by omega) (by omega)).pow_left b)).mul_left
      ((cop s r hs (by omega) (by omega)).pow_left c))
  have cz : (23805 * 31^e * 37^f * p^a * q^b * r^c * s^d).Coprime z :=
    (((((((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop z 3 hz (by decide) (by omega)).pow_left 2)
      ((cop z 5 hz (by decide) (by omega)).pow_left 1))
      ((cop z 23 hz (by decide) (by omega)).pow_left 2)).mul_left
      ((cop z 31 hz (by omega) (by omega)).pow_left e)).mul_left
      ((cop z 37 hz (by omega) (by omega)).pow_left f)).mul_left
      ((cop z p hz (by omega) (by omega)).pow_left a)).mul_left
      ((cop z q hz (by omega) (by omega)).pow_left b)).mul_left
      ((cop z r hz (by omega) (by omega)).pow_left c)).mul_left
      ((cop z s hz (by omega) (by omega)).pow_left d))
  have heq : (∑ i ∈ n.divisors, i) = 43134 * (ArithmeticFunction.sigma 1 (31^e) *
      ArithmeticFunction.sigma 1 (37^f) *
      ArithmeticFunction.sigma 1 (p^a) *
      ArithmeticFunction.sigma 1 (q^b) *
      ArithmeticFunction.sigma 1 (r^c) *
      ArithmeticFunction.sigma 1 (s^d) *
      ArithmeticFunction.sigma 1 (z^u)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cz.pow_right u),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cs.pow_right d),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cr.pow_right c),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cq.pow_right b),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right a),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (c37.pow_right f),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (c31.pow_right e),
        fixed_sigma]
    simp only [mul_assoc]
  have hsig : 5 * (∑ i ∈ n.divisors, i) ≤ 11 * n := by
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 31 e 31 (by decide) (by norm_num) (by omega))
      (refined 37 f 37 (by decide) (by norm_num) (by omega)))
      (refined p a 39 (by decide) hp (by omega)))
      (refined q b 39 (by decide) hq (by omega)))
      (refined r c 39 (by decide) hr (by omega)))
      (refined s d 39 (by decide) hs (by omega)))
      (refined z u 39 (by decide) hz (by omega)))
    have hp₀ : 0 ≤ 31^e * 37^f * p^a * q^b * r^c * s^d * z^u := Nat.zero_le _
    linarith only [hm,hp₀]
  have hdn : 3 ∣ n := by
    dsimp [n]
    repeat apply dvd_mul_of_dvd_left
    decide
  let y := (∑ i ∈ n.divisors, i) - 2*n
  have hd : 27304335 ∣ A :=
    (mul_dvd_mul (mul_dvd_mul (dvd_refl 23805)
      (dvd_pow_self 31 (by omega : e ≠ 0)))
      (dvd_pow_self 37 (by omega : f ≠ 0)))
  have hl := Nat.le_of_dvd hA hd
  have hstart := start_mem A hA hd
  have hlp : 39 ≤ p^a := le_trans (by omega) (Nat.le_self_pow (by omega : a ≠ 0) p)
  have hlq : 39 ≤ q^b := le_trans (by omega) (Nat.le_self_pow (by omega : b ≠ 0) q)
  have hlr : 39 ≤ r^c := le_trans (by omega) (Nat.le_self_pow (by omega : c ≠ 0) r)
  have hls : 39 ≤ s^d := le_trans (by omega) (Nat.le_self_pow (by omega : d ≠ 0) s)
  have hlz : 39 ≤ z^u := le_trans (by omega) (Nat.le_self_pow (by omega : u ≠ 0) z)
  have hexp : e + f ≤ 5 := by
    by_contra! h
    have hmin : 23805 * 31^6 ≤ A := by
      apply le_trans (Nat.mul_le_mul_left 23805 (Nat.pow_le_pow_right
        (by decide : 0 < 31) (show 6 ≤ e + f by omega)))
      simp only [pow_add, ← mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 23805)
      (Nat.pow_le_pow_left (by decide) e))
      (Nat.pow_le_pow_left (by decide) f))
    apply hbnd.not_ge
    apply le_trans (by decide : 10^21 ≤ 23805 * 31^6 * 39 * 39 * 39 * 39 * 39)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hmin
      hlp)
      hlq)
      hlr)
      hls)
      hlz)
  have hsd : 6 ∣ (∑ i ∈ n.divisors, i) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (by decide) _
  have hy : y % 6 = 0 := by unfold y; omega
  have hphi : p ≤ 2000 := by
    by_contra! h
    apply hbnd.not_ge
    apply le_trans (by decide : 10^21 ≤ 27304335 * 2000 * 2000 * 2000 * 2000 * 2000)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
      (le_trans (by omega) (Nat.le_self_pow (by omega : a ≠ 0) p)))
      (le_trans (by omega) (Nat.le_self_pow (by omega : b ≠ 0) q)))
      (le_trans (by omega) (Nat.le_self_pow (by omega : c ≠ 0) r)))
      (le_trans (by omega) (Nat.le_self_pow (by omega : d ≠ 0) s)))
      (le_trans (by omega) (Nat.le_self_pow (by omega : u ≠ 0) z)))
  have hzhi : z ≤ 15831060 := by
    by_contra! h
    apply hbnd.not_ge
    apply le_trans (by decide : 10^21 ≤ 27304335 * 39 * 39 * 39 * 39 * 15831060)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
      hlp)
      hlq)
      hlr)
      hls)
      (le_trans (by omega) (Nat.le_self_pow (by omega : u ≠ 0) z)))
  have hdiv3 := Nat.divisors_subset_of_dvd (show A * p^a ≠ 0 by positivity)
    (dvd_mul_right (A) (p^a))
  have hst3 := hstart.trans hdiv3
  have hdiv4 := Nat.divisors_subset_of_dvd (show A * p^a * q^b ≠ 0 by positivity)
    (dvd_mul_right (A * p^a) (q^b))
  have hst4 := hst3.trans hdiv4
  have hdiv5 := Nat.divisors_subset_of_dvd (show A * p^a * q^b * r^c ≠ 0 by positivity)
    (dvd_mul_right (A * p^a * q^b) (r^c))
  have hst5 := hst4.trans hdiv5
  have hdiv6 := Nat.divisors_subset_of_dvd (show A * p^a * q^b * r^c * s^d ≠ 0 by positivity)
    (dvd_mul_right (A * p^a * q^b * r^c) (s^d))
  have hst6 := hst5.trans hdiv6
  have hdiv7 := Nat.divisors_subset_of_dvd (show A * p^a * q^b * r^c * s^d * z^u ≠ 0 by positivity)
    (dvd_mul_right (A * p^a * q^b * r^c * s^d) (z^u))
  have hst7 := hst6.trans hdiv7
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  by_cases hlower : y < 48
  · exact isSubsetSum_mono hst7 (small y (by omega) (Or.inr hy))
  have hcov3 := prop_prime_pow (A) p a (A/4)
    (by positivity) hp (hp.coprime_iff_not_dvd.mp cp.symm) (by omega) (by omega)
    (full e f he hf hexp) (approx _ hstart)
  have hsize3 : 6826083 * 39 ≤ A/4 * p^a := Nat.mul_le_mul (by omega) hlp
  have hcov4 := prop_prime_pow (A * p^a) q b (A/4 * p^a)
    (by positivity) hq (hq.coprime_iff_not_dvd.mp cq.symm) (by omega) (by omega)
    hcov3 (approx _ hst3)
  have hsize4 : 6826083 * 39 ≤ A/4 * p^a * q^b :=
    le_trans hsize3 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov5 := prop_prime_pow (A * p^a * q^b) r c (A/4 * p^a * q^b)
    (by positivity) hr (hr.coprime_iff_not_dvd.mp cr.symm) (by omega) (by omega)
    hcov4 (approx _ hst4)
  have hsize5 : 6826083 * 39 ≤ A/4 * p^a * q^b * r^c :=
    le_trans hsize4 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov6 := prop_prime_pow (A * p^a * q^b * r^c) s d (A/4 * p^a * q^b * r^c)
    (by positivity) hs (hs.coprime_iff_not_dvd.mp cs.symm) (by omega) (by omega)
    hcov5 (approx _ hst5)
  have hsize6 : 6826083 * 39 ≤ A/4 * p^a * q^b * r^c * s^d :=
    le_trans hsize5 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov7 := prop_prime_pow (A * p^a * q^b * r^c * s^d) z u (A/4 * p^a * q^b * r^c * s^d)
    (by positivity) hz (hz.coprime_iff_not_dvd.mp cz.symm) (by omega) (by omega)
    hcov6 (approx _ hst6)
  have hle : A ≤ 5 * (A/4) := by omega
  have hle' : n ≤ 5 * (A/4 * p^a * q^b * r^c * s^d * z^u) := by
    simpa only [n, A, mul_assoc] using
      (Nat.mul_le_mul_right (z^u) (Nat.mul_le_mul_right (s^d) (Nat.mul_le_mul_right (r^c) (Nat.mul_le_mul_right (q^b) (Nat.mul_le_mul_right (p^a) hle)))))
  apply hcov7 y (by omega)
  dsimp only [y]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 1, true), (23, 2, true), (31, 1, false), (37, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 39) ∧ ys.length = 5 →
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
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y5, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, hy4c, _, hy4p, _, hy4e, hy5c, _, hy5p, _, hy5e, _⟩
  have h1e : x1.2 = 2 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 2 := (hx3e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [y1, y2, y3, y4, y5]).map fun (p, e) => p ^ e).prod =
      23805 * 31 ^ x4.2 * 37 ^ x5.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 * y5.1 ^ y5.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h3e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x4.2 x5.2 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2 y4.1 y4.2 y5.1 y5.2
    hx4e hx5e hy1e hy2e hy3e hy4e hy5e
    hy1p hy2p hy3p hy4p hy5p
    hy1c hy2c hy3c hy4c hy5c hbound hweird

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  exact ProofErdos470.close_case
