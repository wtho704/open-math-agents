import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- Build a dense subset-sum interval from small divisors of 315 · 461 · 463.
The exponent bound leaves six prefix patterns. Extend the interval
by a checked increasing sequence of divisors and then by each of
the three remaining prime powers. The excess is 6 modulo 12. -/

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

private def starter : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 461, 463, 1383, 1389, 2305, 2315, 3227]

private lemma small (x : ℕ) (h : x ≤ 6500) (hi : 1720 ≤ x ∨ x % 12 = 6 ∧ x ≠ 774) :
    isSubsetSum starter.toFinset x := by
  have hcheck : allPow2 (fun t => !(decide (t ≤ 6500 ∧ (1720 ≤ t ∨ t % 12 = 6 ∧ t ≠ 774))) ||
      (subsetMask starter).testBit t) 13 0 = true := by decide
  have hx := allPow2_sound _ 13 0 hcheck x (Nat.zero_le _) (by omega)
  apply subsetMask_sound starter (by decide)
  simpa [h, hi] using hx

private lemma start_mem (A : ℕ) (hA : 0 < A) (hd : 67234545 ∣ A) :
    starter.toFinset ⊆ A.divisors := by
  have hs : ∀ z ∈ starter, z ∣ 67234545 := by decide
  exact fun z hz => Nat.mem_divisors.mpr ⟨dvd_trans (hs z (List.mem_toFinset.mp hz)) hd, hA.ne'⟩

private lemma approx (A : ℕ) (hsub : starter.toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 1720) :
    ∃ k, k ≤ b ∧ b - k ≤ 23 ∧ isSubsetSum A.divisors k := by
  by_cases h : b < 6
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  by_cases hm : 6 + 12 * ((b-6)/12) = 774
  · exact ⟨774 - 12, by omega, by omega, isSubsetSum_mono hsub
      (small _ (by decide) (Or.inr (by decide)))⟩
  refine ⟨6 + 12 * ((b-6)/12), by omega, by omega, isSubsetSum_mono hsub ?_⟩
  exact small _ (by omega) (Or.inr (by constructor <;> omega))


private lemma full (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) (ht : e + f ≤ 4) :
    let A := 315 * 461^e * 463^f
    ∀ x, 1720 ≤ x → x ≤ A / 50 → isSubsetSum A.divisors x := by
  let A := 315 * 461^e * 463^f
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 67234545 ∣ A :=
    mul_dvd_mul (mul_dvd_mul_left 315 (dvd_pow_self 461 (by omega : e ≠ 0)))
      (dvd_pow_self 463 (by omega : f ≠ 0))
  have hc : ∃ ds, checkSteps A (A/50) ds 3227 6500 = true := by
    have hcases : (e = 1 ∧ f = 1) ∨
        (e = 1 ∧ f = 2) ∨
        (e = 1 ∧ f = 3) ∨
        (e = 2 ∧ f = 1) ∨
        (e = 2 ∧ f = 2) ∨
        (e = 3 ∧ f = 1) := by omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨[4167, 6945, 9723, 20835, 29043, 29169, 48405, 48615, 145215, 145845, 213443, 640329], by dsimp only [A]; decide⟩
    · exact ⟨[4167, 6945, 9723, 20835, 29169, 48405, 48615, 145845, 213443, 214369, 643107, 1071845, 1929321, 3215535, 7502915, 9646605, 13446909, 13505247, 22411515, 22508745, 67234545, 67526235, 98824109, 296472327], by dsimp only [A]; decide⟩
    · exact ⟨[4167, 6945, 9723, 20835, 29169, 48405, 48615, 145845, 213443, 214369, 643107, 1071845, 1929321, 3215535, 7502915, 13505247, 22411515, 22508745, 67526235, 98824109, 99252847, 297758541, 496264235, 893275623, 1488792705, 3473849645, 4466378115, 6225918867, 6252929361, 10376531445, 10421548935, 31129594335, 31264646805, 45755562467, 137266687401], by dsimp only [A]; decide⟩
    · exact ⟨[4167, 6945, 9723, 20835, 29169, 48405, 48615, 145845, 212521, 213443, 640329, 1067215, 1920987, 3201645, 7470505, 9604935, 13388823, 13446909, 22314705, 22411515, 66944115, 67234545, 98397223, 295191669], by dsimp only [A]; decide⟩
    · exact ⟨[4167, 6945, 9723, 20835, 29169, 48405, 48615, 145845, 213443, 214369, 643107, 1071845, 1929321, 3215535, 7502915, 13505247, 22411515, 22508745, 67526235, 98397223, 98824109, 296472327, 494120545, 889416981, 1482361635, 3458843815, 4447084905, 6199025049, 6225918867, 10331708415, 10376531445, 30995125245, 31129594335, 45557914249, 136673742747], by dsimp only [A]; decide⟩
    · exact ⟨[4167, 6945, 9723, 20835, 29169, 48405, 48615, 145845, 212521, 213443, 640329, 1067215, 1920987, 3201645, 7470505, 13446909, 22314705, 22411515, 67234545, 97972181, 98397223, 295191669, 491986115, 885575007, 1475958345, 3443902805, 4427875035, 6172247403, 6199025049, 10287079005, 10331708415, 30861237015, 30995125245, 45361119803, 136083359409], by dsimp only [A]; decide⟩
  obtain ⟨ds, hds⟩ := hc
  have hlast : ∀ z ∈ starter, z ≤ 3227 := by decide
  exact steps_sound hA ds 3227 6500 _ (start_mem A hA hd)
    (fun z hz => hlast z (List.mem_toFinset.mp hz))
    (fun x hx hx' => small x hx' (Or.inl hx)) hds


private lemma bound (p e : ℕ) (hp : p.Prime) (hl : 337 ≤ p) :
    336 * ArithmeticFunction.sigma 1 (p ^ e) ≤ 337 * p ^ e := by
  have h₀ := sigma_prime_pow_bound p e hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  calc
    (p-1) * (336 * ArithmeticFunction.sigma 1 (p ^ e)) =
        336 * ((p-1) * ArithmeticFunction.sigma 1 (p ^ e)) := by ring
    _ ≤ 336 * (p * p ^ e) := Nat.mul_le_mul_left _ h₀.le
    _ = (336 * p) * p ^ e := by ring
    _ ≤ ((p-1)*337) * p ^ e := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private lemma cop (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hl : a < p) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hl.not_ge (Nat.le_of_dvd ha h))).symm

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


private lemma complete_exception {A n a : ℕ} (hp : a.Prime)
    (hl : 465 ≤ a) (hu : a < 774) (hne : a ≠ 467)
    (hsub : starter.toFinset ⊆ A.divisors) (hcop : ¬a ∣ A)
    (hinc : A.divisors ⊆ n.divisors) (hin : a ∈ n.divisors) :
    isSubsetSum n.divisors 774 := by
  have hmod (d : ℕ) (hd : 2 ≤ d) (hlt : d < a) : a % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have hb : isSubsetSum starter.toFinset (774 - a) := by
    have hcheck : allPow2 (fun v =>
        !(decide (465 ≤ v ∧ v < 774 ∧ v ≠ 467 ∧ v%2 ≠ 0 ∧ v%5 ≠ 0 ∧ v%13 ≠ 0)) ||
        (subsetMask starter).testBit (774 - v)) 10 0 = true := by decide
    have hval := allPow2_sound _ 10 0 hcheck a (Nat.zero_le _) (by omega)
    apply subsetMask_sound starter (by decide)
    simpa [hl, hu, hne, hmod 2 (by decide) (by omega),
      hmod 5 (by decide) (by omega), hmod 13 (by decide) (by omega)] using hval
  obtain ⟨T,hT,hSum⟩ := hb
  have ha : a ∉ T := fun h => hcop (Nat.dvd_of_mem_divisors (hsub (hT h)))
  exact ⟨insert a T, Finset.insert_subset hin ((hT.trans hsub).trans hinc),
    by rw [Finset.sum_insert ha, hSum]; omega⟩

private lemma excess_bound (e f z g s u t v : ℕ)
    (hz : z.Prime) (hz0 : 465 ≤ z) (hs : s.Prime) (ht : t.Prime) (hs0 : z + 2 ≤ s) (hst : s + 2 ≤ t)
    (cZ : (315 * 461^e * 463^f).Coprime z)
    (c4 : (315 * 461^e * 463^f * z^g).Coprime s)
    (c5 : (315 * 461^e * 463^f * z^g * s^u).Coprime t) :
    let n := 315 * 461^e * 463^f * z^g * s^u * t^v
    12 ∣ (∑ i ∈ n.divisors, i) ∧ 80 * (∑ i ∈ n.divisors, i) ≤ 161 * n ∧ (467 ≤ z → 774 ≤ s → (∑ i ∈ n.divisors, i) ≤ 2 * n) := by
  let n := 315 * 461^e * 463^f * z^g * s^u * t^v
  have c1 : Nat.Coprime 315 (461^e) := Nat.Coprime.pow_right _ (by decide)
  have c2 : Nat.Coprime (315 * 461^e) (463^f) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))
  have c3 := cZ.pow_right g
  have heq : (∑ i ∈ n.divisors, i) =
      624 * (ArithmeticFunction.sigma 1 (461^e) * ArithmeticFunction.sigma 1 (463^f) *
       ArithmeticFunction.sigma 1 (z^g) * ArithmeticFunction.sigma 1 (s^u) *
       ArithmeticFunction.sigma 1 (t^v)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (c5.pow_right v),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (c4.pow_right u),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c3,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c1,
      show ArithmeticFunction.sigma 1 315 = 624 by decide]
    simp only [mul_assoc]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (bound 461 e (by norm_num) (by decide)) (bound 463 f (by norm_num) (by decide)))
    (bound z g hz (by omega))) (bound s u hs (by omega))) (bound t v ht (by omega))
  dsimp only
  rw [heq]
  constructor
  · exact dvd_mul_of_dvd_left (by decide) _
  constructor
  · have hpos : 0 ≤ 461^e * 463^f * z^g * s^u * t^v := Nat.zero_le _
    linarith only [h,hpos]

  · intro hcz hcs
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (refined 461 e 461 (by decide) (by norm_num) le_rfl)
      (refined 463 f 463 (by decide) (by norm_num) le_rfl))
      (refined z g 467 (by decide) hz hcz))
      (refined s u 774 (by decide) hs hcs))
      (refined t v 774 (by decide) ht (by omega))
    have hp0 : 0 ≤ 461^e * 463^f * z^g * s^u * t^v := Nat.zero_le _
    linarith only [hm,hp0]

private lemma limits (e f z g s u t v : ℕ)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hz0 : 465 ≤ z) (hs0 : z + 2 ≤ s) (hst : s + 2 ≤ t)
    (hb : 315 * 461^e * 463^f * z^g * s^u * t^v < 10^21) :
    e + f ≤ 4 ∧ 37040000 ≤ 315 * 461^e * 463^f ∧
      z ≤ 30000 ∧ s ≤ 300000 ∧ t ≤ 250000000 := by
  have hz : z ≤ z^g := Nat.le_self_pow (by omega) _
  have hs : s ≤ s^u := Nat.le_self_pow (by omega) _
  have ht : t ≤ t^v := Nat.le_self_pow (by omega) _
  have ha : 37040000 ≤ 315 * 461^e * 463^f :=
    le_trans (by decide : 37040000 ≤ 315 * 461 * 463)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
        (Nat.le_self_pow (by omega) _))
  refine ⟨?_, ha, ?_, ?_, ?_⟩
  · by_contra! h
    apply hb.not_ge
    apply le_trans (by decide : 10^21 ≤ 315 * 337^8)
    apply le_trans (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right
      (by decide : 0 < 337) (show 8 ≤ e+f+g+u+v by omega)))
    simp only [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) e))
      (Nat.pow_le_pow_left (by decide) f)) (Nat.pow_le_pow_left (by omega) g))
      (Nat.pow_le_pow_left (by omega) u)) (Nat.pow_le_pow_left (by omega) v)
  · by_contra! h
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 37040000 * 30000 * 30000 * 30000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)))
  · by_contra! h
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 37040000 * 337 * 300000 * 300000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)))
  · by_contra! h
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 37040000 * 337 * 337 * 250000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)))

private lemma solve (e f z g s u t v : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hz : z.Prime) (hz0 : 465 ≤ z) (hs : s.Prime) (ht : t.Prime)
    (hs0 : z + 2 ≤ s) (hst : s + 2 ≤ t)
    (hb : 315 * 461^e * 463^f * z^g * s^u * t^v < 10^21)
    (hw : (315 * 461^e * 463^f * z^g * s^u * t^v).Weird) : False := by
  let A := 315 * 461^e * 463^f
  let n := A * z^g * s^u * t^v
  have hzpos := hz.pos
  have hspos := hs.pos
  have htpos := ht.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨hes, hbig, hzl, hsub, htub⟩ := limits e f z g s u t v he hf hg hu hv hz0 hs0 hst hb
  change 37040000 ≤ A at hbig
  have cz : A.Coprime z :=
    ((cop z 315 hz (by decide) (by omega)).mul_left
      ((cop z 461 hz (by decide) (by omega)).pow_left e)).mul_left
      ((cop z 463 hz (by decide) (by omega)).pow_left f)
  have cs : (A * z^g).Coprime s :=
    (((cop s 315 hs (by decide) (by omega)).mul_left
      ((cop s 461 hs (by decide) (by omega)).pow_left e)).mul_left
      ((cop s 463 hs (by decide) (by omega)).pow_left f)).mul_left
      ((cop s z hs hzpos (by omega)).pow_left g)
  have ct : (A * z^g * s^u).Coprime t :=
    ((((cop t 315 ht (by decide) (by omega)).mul_left
      ((cop t 461 ht (by decide) (by omega)).pow_left e)).mul_left
      ((cop t 463 ht (by decide) (by omega)).pow_left f)).mul_left
      ((cop t z ht hzpos (by omega)).pow_left g)).mul_left
      ((cop t s ht hspos (by omega)).pow_left u)
  have hsig : 12 ∣ (∑ i ∈ n.divisors, i) ∧ 80 * (∑ i ∈ n.divisors, i) ≤ 161 * n ∧
      (467 ≤ z → 774 ≤ s → (∑ i ∈ n.divisors, i) ≤ 2 * n) :=
    excess_bound e f z g s u t v hz hz0 hs ht hs0 hst cz cs ct
  have hdn : 3 ∣ n := by
    dsimp [n,A]
    repeat apply dvd_mul_of_dvd_left
    decide
  have ho : Odd n :=
    (((((show Odd 315 by decide).mul (show Odd 461 by decide).pow).mul
      (show Odd 463 by decide).pow).mul (hz.odd_of_ne_two (by omega)).pow).mul
      (hs.odd_of_ne_two (by omega)).pow).mul (ht.odd_of_ne_two (by omega)).pow
  have hr : (∑ i ∈ n.divisors, i) > 2 * n := by
    have ha : n < ∑ i ∈ n.properDivisors, i := hw.1
    have := properDivisors_sum_add n hn
    omega
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  let x := (∑ i ∈ n.divisors, i) - 2 * n
  have hx : x % 12 = 6 := by
    obtain ⟨k,hk⟩ := ho
    dsimp [x]
    omega
  have had : 67234545 ∣ A :=
    mul_dvd_mul (mul_dvd_mul_left 315 (dvd_pow_self 461 (by omega : e ≠ 0)))
      (dvd_pow_self 463 (by omega : f ≠ 0))
  have hstart := start_mem A hA had
  have hAz : 0 < A * z^g := by positivity
  have hAs : 0 < A * z^g * s^u := by positivity
  have hzdiv := Nat.divisors_subset_of_dvd hAz.ne' (dvd_mul_right A (z^g))
  have hsdiv := Nat.divisors_subset_of_dvd hAs.ne' (dvd_mul_right (A*z^g) (s^u))
  have htdiv := Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_right (A*z^g*s^u) (t^v))
  have hsn := hstart.trans (hzdiv.trans (hsdiv.trans htdiv))
  by_cases hx0 : x < 1720
  · change isSubsetSum n.divisors x
    by_cases hxe : x = 774
    · rw [hxe]
      by_cases hcz : z < 467
      · have hzmem := Nat.mem_divisors.mpr
          (show z ∣ A*z^g ∧ A*z^g ≠ 0 from
            ⟨dvd_mul_of_dvd_right (dvd_pow_self z (by omega)) A, hAz.ne'⟩)
        exact complete_exception hz hz0 (by omega) (by omega) hstart
          (hz.coprime_iff_not_dvd.mp cz.symm) (hzdiv.trans (hsdiv.trans htdiv))
          (htdiv (hsdiv hzmem))
      · have hcs : s < 774 := by
          by_contra! h
          exact hr.not_ge (hsig.2.2 (by omega) h)
        have hsmem := Nat.mem_divisors.mpr
          (show s ∣ A*z^g*s^u ∧ A*z^g*s^u ≠ 0 from
            ⟨dvd_mul_of_dvd_right (dvd_pow_self s (by omega)) _, hAs.ne'⟩)
        exact complete_exception hs (by omega) hcs (by omega) (hstart.trans hzdiv)
          (hs.coprime_iff_not_dvd.mp cs.symm) (hsdiv.trans htdiv) (htdiv hsmem)
    · exact isSubsetSum_mono hsn (small x (by omega) (Or.inr ⟨hx,hxe⟩))
  have hcovZ := prop_prime_pow A z g (A/50) hA hz
    (hz.coprime_iff_not_dvd.mp cz.symm) (by omega) (by omega)
    (full e f he hf hes) (approx A hstart)
  have hsz1 : 740800 * 337 ≤ A/50 * z^g :=
    Nat.mul_le_mul (by omega) (le_trans (by omega) (Nat.le_self_pow (by omega : g ≠ 0) z))
  have hcovS := prop_prime_pow (A*z^g) s u (A/50*z^g) hAz hs
    (hs.coprime_iff_not_dvd.mp cs.symm) (by omega) (by omega)
    hcovZ (approx _ (hstart.trans hzdiv))
  have hsz2 : 740800 * 337 * 337 ≤ A/50*z^g*s^u :=
    Nat.mul_le_mul hsz1 (le_trans (by omega) (Nat.le_self_pow (by omega : u ≠ 0) s))
  apply prop_prime_pow (A*z^g*s^u) t v (A/50*z^g*s^u) hAs ht
    (ht.coprime_iff_not_dvd.mp ct.symm) (by omega) (by omega)
    hcovS (approx _ (hstart.trans (hzdiv.trans hsdiv))) x (by omega)
  have h1 : A ≤ 80 * (A/50) := by omega
  have h2 : n ≤ 80 * (A/50 * z^g * s^u * t^v) := by
    simpa only [n, mul_assoc] using Nat.mul_le_mul_right (t^v)
      (Nat.mul_le_mul_right (s^u) (Nat.mul_le_mul_right (z^g) h1))
  dsimp only [x]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (5, 1, true), (7, 1, true), (461, 1, false), (463, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 465) ∧ ys.length = 3 →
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
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, _⟩
  have h1e : x1.2 = 2 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
      315 * 461 ^ x4.2 * 463 ^ x5.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h3e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x4.2 x5.2 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2 hx4e hx5e
    hy1e hy2e hy3e hy1p hy1c hy2p hy3p hy2c hy3c hbound hweird

end ProofErdos470
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  exact ProofErdos470.close_case
