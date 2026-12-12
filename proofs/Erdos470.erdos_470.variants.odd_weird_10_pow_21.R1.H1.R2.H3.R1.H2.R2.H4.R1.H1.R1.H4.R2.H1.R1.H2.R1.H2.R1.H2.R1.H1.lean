import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- For 315 followed by four prime powers, write the excess as a sum
of distinct divisors. Bit masks check the initial interval, and
small representatives of residues allow raising the first two
exponents. For the other primes we use abundance and the size limit.
The two possible gaps at 666 and 690 are excluded by congruences. -/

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


private def starter (p q : ℕ) : List ℕ :=
  [1,3,5,7,9,15,21,35,45,63,105,315,p,q,3*p,3*q,5*p,5*q,7*p,7*q]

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



private def extra (p q : ℕ) : List ℕ :=
  [15*p, 21*p, 35*p, 45*p, 63*p, 105*p, 105*q] ++
  (if q < 315 then [p*q, 315*p, 315*q] else if p < 315 then [315*p, p*q, 315*q]
   else [315*p, 315*q, p*q]) ++ [3*p*q, 5*p*q, 7*p*q]

private def exception (p q r : ℕ) : ℕ :=
  if p = 349 ∧ q = 353 ∧ r = 359 then 1 <<< 666
  else if p = 373 ∧ q = 379 ∧ r = 383 then 1 <<< 690 else 0

private def good (p q : ℕ) : Bool :=
  let m := subsetMask (starter p q)
  decide ((starter p q).Nodup ∧ (∀ z ∈ starter p q, z ∣ (315*p*q) ∧ z ≤ 3400) ∧
    m &&& block = block ∧ (m ||| (m <<< 12)) &&& low = low) &&
  checkSteps (315*p*q) (1100000) (extra p q) 3400 10000 &&
  (decide (m &&& low = low) ||
   allPow2 (fun r => !(eligible (q+2) 640 r) ||
      decide ((m ||| (m <<< r) ||| exception p q r) &&& low = low)) 9 311)

set_option maxHeartbeats 5300000 in
private lemma all_good :
    allPow2 (fun p => !(eligible 311 419 p) ||
      allPow2 (fun q => !(eligible (p+2) 474 q) || good p q) 8 311) 8 311 = true := by
  decide

private lemma checked (p q : ℕ) (hp : eligible 311 419 p = true)
    (hq : eligible (p+2) 474 q = true) :
    (starter p q).Nodup ∧ (∀ z ∈ starter p q, z ∣ (315*p*q) ∧ z ≤ 3400) ∧
    subsetMask (starter p q) &&& block = block ∧
    (subsetMask (starter p q) ||| (subsetMask (starter p q) <<< 12)) &&& low = low ∧
    checkSteps (315*p*q) (1100000) (extra p q) 3400 10000 = true ∧
    ∀ r, eligible (q+2) 640 r = true → 
      (subsetMask (starter p q) ||| (subsetMask (starter p q) <<< r) ||| exception p q r) &&& low = low := by
  have pb := hp
  have qb := hq
  simp only [eligible, decide_eq_true_eq] at pb qb
  have hc := allPow2_sound _ 8 311 all_good p (by omega) (by omega)
  simp only [hp,Bool.not_true,Bool.false_or] at hc
  have hg := allPow2_sound _ 8 311 hc q (by omega) (by omega)
  simp only [hq,Bool.not_true,Bool.false_or,good,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at hg
  refine ⟨hg.1.1.1,hg.1.1.2.1,hg.1.1.2.2.1,hg.1.1.2.2.2,hg.1.2,?_⟩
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
    have ht := allPow2_sound _ 9 311 h r (by omega) (by omega)
    simpa [hr] using ht

private lemma approx (p q A : ℕ) (hp : eligible 311 419 p = true)
    (hq : eligible (p+2) 474 q = true)
    (hsub : (starter p q).toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 1720) :
    ∃ k, k ≤ b ∧ b - k ≤ 23 ∧ isSubsetSum A.divisors k := by
  by_cases h : b < 6
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  let u := 6 + 12*((b-6)/12)
  have hh := checked p q hp hq
  have hbit := mask_mem hh.2.2.2.1 (low_mem u (by dsimp [u];omega) (by dsimp [u];omega))
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at hbit
  rcases hbit with ht | ⟨_,ht⟩
  · exact ⟨u, by dsimp [u];omega, by dsimp [u];omega,
      isSubsetSum_mono hsub (subsetMask_sound _ hh.1 _ ht)⟩
  · exact ⟨u-12, by dsimp [u];omega, by dsimp [u];omega,
      isSubsetSum_mono hsub (subsetMask_sound _ hh.1 _ ht)⟩

private lemma start_mem (p q : ℕ) (hp : eligible 311 419 p = true)
    (hq : eligible (p+2) 474 q = true) (ha : 0 < 315*p*q) :
    (starter p q).toFinset ⊆ (315*p*q).divisors := by
  intro u hu
  have hv := (checked p q hp hq).2.1 u (List.mem_toFinset.mp hu)
  exact Nat.mem_divisors.mpr ⟨hv.1, ha.ne'⟩

private lemma full (p q : ℕ) (hp : eligible 311 419 p = true)
    (hq : eligible (p+2) 474 q = true) (ha : 0 < 315*p*q) :
    ∀ x, 1720 ≤ x → x ≤ 1100000 → isSubsetSum (315*p*q).divisors x := by
  have hh := checked p q hp hq
  exact steps_sound ha (extra p q) 3400 10000 _ (start_mem p q hp hq ha)
    (fun u hu => (hh.2.1 u (List.mem_toFinset.mp hu)).2)
    (fun x hx hu => subsetMask_sound _ hh.1 _ (mask_mem hh.2.2.1 (block_mem _ hx hu)))
    hh.2.2.2.2.1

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


private def digits (q : ℕ) : List ℕ :=
  [1,3,5,7,9,15,21,35,45,63,105,315,q,3*q]

private def canLift (p q : ℕ) : Bool :=
  let m := subsetMask (digits q)
  decide ((digits q).Nodup ∧ (∀ z ∈ digits q, z ∣ 315*p*q ∧ ¬p ∣ z) ∧
    (m ||| (m >>> p) ||| (m >>> (p*2)) ||| (m >>> (p*3)) ||| (m >>> (p*4))) &&&
    ones p 0 = ones p 0)

set_option maxHeartbeats 3000000 in
private lemma all_lift :
    allPow2 (fun p => !(eligible 311 419 p) ||
      allPow2 (fun q => !(eligible (p+2) 474 q) ||
        (canLift p q && canLift q p)) 8 311) 8 311 = true := by decide

private lemma both_lift (p q : ℕ) (hp : eligible 311 419 p = true)
    (hq : eligible (p+2) 474 q = true) : canLift p q = true ∧ canLift q p = true := by
  have pb := hp
  have qb := hq
  simp only [eligible, decide_eq_true_eq] at pb qb
  have hc := allPow2_sound _ 8 311 all_lift p (by omega) (by omega)
  simp only [hp,Bool.not_true,Bool.false_or] at hc
  have hg := allPow2_sound _ 8 311 hc q (by omega) (by omega)
  simpa only [hq,Bool.not_true,Bool.false_or,Bool.and_eq_true] using hg

private def Residues (p q : ℕ) (S : Finset ℕ) : Prop :=
  (∀ z ∈ S, z ∣ 315*p*q ∧ ¬ p ∣ z) ∧
  ∀ r, r < p → ∃ t, t ≤ 2400 ∧ t % p = r ∧ isSubsetSum S t

private lemma residues (p q : ℕ) (hu : p ≤ 474) (h : canLift p q = true) :
    Residues p q (digits q).toFinset := by
  simp only [canLift,decide_eq_true_eq] at h
  refine ⟨fun z hz => h.2.1 _ (List.mem_toFinset.mp hz),?_⟩
  intro r hr
  have hc := mask_mem h.2.2 (ones_mem r p 0 (Nat.zero_le r) (by omega))
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hc
  rcases hc with (((h1 | h1) | h1) | h1) | h1
  · exact ⟨r,by omega,Nat.mod_eq_of_lt hr,subsetMask_sound _ h.1 _ h1⟩
  · exact ⟨r+p,by omega,by simp [Nat.mod_eq_of_lt hr],subsetMask_sound _ h.1 _ (by simpa only [add_comm] using h1)⟩
  · exact ⟨r+p*2,by omega,by simp [Nat.mod_eq_of_lt hr],subsetMask_sound _ h.1 _ (by simpa only [add_comm] using h1)⟩
  · exact ⟨r+p*3,by omega,by simp [Nat.mod_eq_of_lt hr],subsetMask_sound _ h.1 _ (by simpa only [add_comm] using h1)⟩
  · exact ⟨r+p*4,by omega,by simp [Nat.mod_eq_of_lt hr],subsetMask_sound _ h.1 _ (by simpa only [add_comm] using h1)⟩

private lemma lift_more (A U p q k : ℕ) (hA : 0 < A) (hd : 315*p*q ∣ A)
    (hu : 1100000 ≤ U) (hp : 0 < p) (hp' : p ≤ 474)
    (S : Finset ℕ) (hr : Residues p q S)
    (hc : ∀ x, 1720 ≤ x → x ≤ U → isSubsetSum A.divisors x) :
    ∀ x, 1720 ≤ x → x ≤ U * p^k → isSubsetSum (A*p^k).divisors x := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro x hx hx'
    have hpos : 0 < A*p^k*p := by positivity
    by_cases h : x ≤ U*p^k
    · exact isSubsetSum_mono (Nat.divisors_subset_of_dvd hpos.ne'
        (dvd_mul_right _ _)) (ih x hx h)
    have hU : U ≤ U*p^k := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨t, ht, hm, hs⟩ := hr.2 (x%p) (Nat.mod_lt x hp)
    obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' (show t ≤ x by omega)).mp hm
    have hlo : 1720 ≤ y := by
      by_contra! hh
      have := Nat.mul_le_mul hp' (show y ≤ 1719 by omega)
      omega
    have hhi : y ≤ U*p^k := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [mul_comm p (U*p^k)]
      omega
    have dis : Disjoint S ((A*p^k).divisors.image (p*·)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz'
      exact (hr.1 _ hz).2 (dvd_mul_right _ _)
    have hsub : S ∪ (A*p^k).divisors.image (p*·) ⊆ (A*p^k*p).divisors := by
      apply Finset.union_subset
      · intro z hz
        exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_trans (hr.1 _ hz).1 hd)
          (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)), hpos.ne'⟩
      · intro z hz
        obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hz
        refine Nat.mem_divisors.mpr ⟨?_, hpos.ne'⟩
        rw [mul_comm (A*p^k)]
        exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hu')
    rw [show x = t + p*y by omega]
    exact isSubsetSum_mono hsub
      (isSubsetSum_add_disj dis hs (isSubsetSum_image_mul hp (ih y hlo hhi)))


private lemma big_interval (p q e f : ℕ)
    (hp : eligible 311 419 p = true) (hq : eligible (p+2) 474 q = true)
    (he : 1 ≤ e) (hf : 1 ≤ f) :
    ∀ x, 1720 ≤ x → x ≤ 1100000*p^(e-1)*q^(f-1) →
      isSubsetSum (315*p^e*q^f).divisors x := by
  have h1 := hp
  have h2 := hq
  simp only [eligible,decide_eq_true_eq] at h1 h2
  have hpp : 0 < p := by omega
  have hqp : 0 < q := by omega
  obtain ⟨hpL,hqL⟩ := both_lift p q hp hq
  have hA : 0 < 315*p*q := by positivity
  have step := lift_more (315*p*q) 1100000 p q (e-1) hA dvd_rfl le_rfl
    hpp (by omega) _ (residues _ _ (by omega) hpL) (full p q hp hq hA)
  have hd : 315*q*p ∣ 315*p*q*p^(e-1) := by
    rw [mul_right_comm 315 q p]
    exact dvd_mul_right _ _
  have step2 := lift_more _ _ q p (f-1) (by positivity : 0 < 315*p*q*p^(e-1)) hd
    (Nat.le_mul_of_pos_right _ (by positivity)) hqp (by omega) _
    (residues _ _ (by omega) hqL) step
  have hh : 315*p*q*p^(e-1)*q^(f-1) = 315*p^e*q^f := by
    have hpe : p^e = p^(e-1)*p := by rw [← pow_succ, Nat.sub_add_cancel he]
    have hqf : q^f = q^(f-1)*q := by rw [← pow_succ, Nat.sub_add_cancel hf]
    rw [hpe,hqf]; ring
  rwa [hh] at step2

-- A short recursion keeps the small prime-power divisor sums computable.
private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geom p e + p^(e+1)

private lemma geom_sigma (p e : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p^e) = geom p e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [Finset.sum_range_succ, ih, geom]

-- The only possible uncovered values are 666 and 690. Test the
-- divisor sum identity at those two triples, first reducing modulo 624.
private def avoid (p q r x : ℕ) : Bool :=
  allPow2 (fun a => allPow2 (fun b => allPow2 (fun c => allPow2 (fun d =>
    !(decide (a+b+c+d ≤ 7)) ||
    allPow2 (fun t => !(decide (r+2 ≤ t ∧ t < 932)) ||
      let lhs := 2*(315*p^a*q^b*r^c*t^d) + x
      decide (lhs%624 ≠ 0) ||
        decide (lhs ≠ 624 * (geom p a * geom q b * geom r c * geom t d))) 10 0)
     2 1) 2 1) 2 1) 2 1

set_option maxHeartbeats 3000000 in
private lemma first_exception : avoid 349 353 359 666 = true := by decide

set_option maxHeartbeats 3000000 in
private lemma second_exception : avoid 373 379 383 690 = true := by decide

private lemma avoid_sound (p q r t a b c d x : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hs : a+b+c+d ≤ 7) (ht : r+2 ≤ t) (ht' : t < 932)
    (hy : 2*(315*p^a*q^b*r^c*t^d) + x = 624 * (geom p a * geom q b * geom r c * geom t d))
    (check : avoid p q r x = true) : False := by
  unfold avoid at check
  have h1 := allPow2_sound _ 2 1 check a ha (by omega)
  have h2 := allPow2_sound _ 2 1 h1 b hb (by omega)
  have h3 := allPow2_sound _ 2 1 h2 c hc (by omega)
  have h4 := allPow2_sound _ 2 1 h3 d hd (by omega)
  simp only [hs,decide_true,Bool.not_true,Bool.false_or] at h4
  have h5 := allPow2_sound _ 10 0 h4 t (Nat.zero_le _) (by omega)
  simp [ht,ht',hy] at h5

private lemma gap (p q r t a b c d x : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hs : a+b+c+d ≤ 7) (ht : r+2 ≤ t)
    (ht' : 349 ≤ p → 353 ≤ q → 359 ≤ r → t < 932)
    (hy : 2*(315*p^a*q^b*r^c*t^d) + x = 624 * (geom p a * geom q b * geom r c * geom t d)) :
    (exception p q r).testBit x = false := by
  by_contra! h
  unfold exception at h
  split at h
  next he =>
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h; simp at h
    subst x
    exact avoid_sound _ _ _ _ _ _ _ _ _ ha hb hc hd hs ht
      (ht' le_rfl le_rfl le_rfl) hy first_exception
  next =>
    split at h
    next he =>
      obtain ⟨rfl,rfl,rfl⟩ := he
      simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h; simp at h
      subst x
      exact avoid_sound _ _ _ _ _ _ _ _ _ ha hb hc hd hs ht
        (ht' (by decide) (by decide) (by decide)) hy second_exception
    next => simp at h

private lemma sharp (p a k : ℕ) (hp : p.Prime) (ha : a = 1) (hb : k ≤ p) :
    k * ArithmeticFunction.sigma 1 (p^a) ≤ (k+1) * p^a := by
  rw [geom_sigma p a hp, ha]
  simp only [geom, zero_add, pow_one]
  linarith

private lemma small_sum (p q r A n : ℕ) (hp : eligible 311 419 p = true)
    (hq : eligible (p+2) 474 q = true) (hr : eligible (q+2) 640 r = true)
    (hs : (starter p q).toFinset ⊆ A.divisors)
    (hnd : ¬ r ∣ A) (hrmem : r ∈ n.divisors) (hsub : A.divisors ⊆ n.divisors)
    (x : ℕ) (hx : x < 1720) (hm : x%12 = 6)
    (hgap : (exception p q r).testBit x = false) : isSubsetSum n.divisors x := by
  have h := checked p q hp hq
  have hn : (r :: starter p q).Nodup := List.nodup_cons.mpr
    ⟨fun he => hnd (Nat.dvd_of_mem_divisors (hs (List.mem_toFinset.mpr he))), h.1⟩
  have hbits := mask_mem (h.2.2.2.2.2 r hr) (low_mem x hx hm)
  rw [Nat.testBit_or, hgap, Bool.or_false] at hbits
  apply isSubsetSum_mono _ (subsetMask_sound _ hn x hbits)
  rw [List.toFinset_cons]
  exact Finset.insert_subset hrmem (hs.trans hsub)

set_option maxHeartbeats 3000000 in
private lemma solve (p q r t a b c d : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hp0 : 311 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (ht0 : r+2 ≤ t)
    (hN : 315*p^a*q^b*r^c*t^d < 10^21)
    (hw : (315*p^a*q^b*r^c*t^d).Weird) : False := by
  let A := 315*p^a*q^b
  let U := 1100000*p^(a-1)*q^(b-1)
  let n := 315*p^a*q^b*r^c*t^d
  have hpp := hp.pos
  have hqp := hq.pos
  have hrp := hr.pos
  have htp := ht.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hr317 : 317 ≤ r := by
    by_contra! h
    have h1 : r ≠ 315 := fun he => (by norm_num : ¬ Nat.Prime 315) (he ▸ hr)
    have h2 : r ≠ 316 := fun he => (by norm_num : ¬ Nat.Prime 316) (he ▸ hr)
    omega
  have hsum : a+b+c+d ≤ 7 := by
    by_contra! h
    apply hN.not_ge
    apply le_trans (by decide : 10^21 ≤ 315 * 311^8)
    apply le_trans (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right
      (by decide : 0 < 311) (show 8 ≤ a+b+c+d by omega)))
    simp only [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 315)
      (Nat.pow_le_pow_left (by omega) a))
      (Nat.pow_le_pow_left (by omega) b))
      (Nat.pow_le_pow_left (by omega) c))
      (Nat.pow_le_pow_left (by omega) d))
  have cp : (315).Coprime p :=
    ((cop p 45 hp (by decide) (by omega)).mul_left (cop p 7 hp (by decide) (by omega)))
  have cq : (315*p^a).Coprime q :=
    (((cop q 45 hq (by decide) (by omega)).mul_left (cop q 7 hq (by decide) (by omega))).mul_left
      ((cop q p hq (by omega) (by omega)).pow_left a))
  have cr : (315*p^a*q^b).Coprime r :=
    ((((cop r 45 hr (by decide) (by omega)).mul_left (cop r 7 hr (by decide) (by omega))).mul_left
      ((cop r p hr (by omega) (by omega)).pow_left a)).mul_left
      ((cop r q hr (by omega) (by omega)).pow_left b))
  have ct : (315*p^a*q^b*r^c).Coprime t :=
    (((((cop t 45 ht (by decide) (by omega)).mul_left (cop t 7 ht (by decide) (by omega))).mul_left
      ((cop t p ht (by omega) (by omega)).pow_left a)).mul_left
      ((cop t q ht (by omega) (by omega)).pow_left b)).mul_left
      ((cop t r ht (by omega) (by omega)).pow_left c))
  have heq : (∑ i ∈ n.divisors, i) = 624 * (ArithmeticFunction.sigma 1 (p^a) * ArithmeticFunction.sigma 1 (q^b) * ArithmeticFunction.sigma 1 (r^c) * ArithmeticFunction.sigma 1 (t^d)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (ct.pow_right d),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cr.pow_right c),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cq.pow_right b),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right a),
        show ArithmeticFunction.sigma 1 315 = 624 by decide]
    simp only [mul_assoc]
  have hab : 2 * n < (∑ i ∈ n.divisors, i) := by
    have ha' : n < ∑ i ∈ n.properDivisors, i := hw.1
    have := properDivisors_sum_add n hn
    omega
  have hphi : p < 419 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p a 419 (by decide) hp (by omega))
      (refined q b 419 (by decide) hq (by omega)))
      (refined r c 419 (by decide) hr (by omega)))
      (refined t d 419 (by decide) ht (by omega)))
    have hpos : 0 ≤ p^a*q^b*r^c*t^d := Nat.zero_le _
    linarith only [hm,hpos]
  have hqhi : q < 474 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p a 311 (by decide) hp (by omega))
      (refined q b 474 (by decide) hq (by omega)))
      (refined r c 474 (by decide) hr (by omega)))
      (refined t d 474 (by decide) ht (by omega)))
    have hpos : 0 ≤ p^a*q^b*r^c*t^d := Nat.zero_le _
    linarith only [hm,hpos]
  have hrhi : r < 640 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p a 311 (by decide) hp (by omega))
      (refined q b 311 (by decide) hq (by omega)))
      (refined r c 640 (by decide) hr (by omega)))
      (refined t d 640 (by decide) ht (by omega)))
    have hpos : 0 ≤ p^a*q^b*r^c*t^d := Nat.zero_le _
    linarith only [hm,hpos]
  have hthi : 349 ≤ p → 353 ≤ q → 359 ≤ r → t < 932 := by
    intro ha0 hb0 hc0
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p a 349 (by decide) hp (by omega))
      (refined q b 353 (by decide) hq (by omega)))
      (refined r c 359 (by decide) hr (by omega)))
      (refined t d 932 (by decide) ht (by omega)))
    have hpos : 0 ≤ p^a*q^b*r^c*t^d := Nat.zero_le _
    linarith only [hm,hpos]
  have htlast : a+b+c ≤ 3 → t < 60000 := by
    intro hl
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sharp p a 311 hp (by omega) (by omega))
      (sharp q b 313 hq (by omega) (by omega)))
      (sharp r c 317 hr (by omega) (by omega)))
      (refined t d 60000 (by decide) ht (by omega)))
    have hpos : 0 ≤ p^a*q^b*r^c*t^d := Nat.zero_le _
    linarith only [hm,hpos]
  have hsig : 60 * (∑ i ∈ n.divisors, i) ≤ 121 * n := by
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p a 311 (by decide) hp (by omega))
      (refined q b 311 (by decide) hq (by omega)))
      (refined r c 311 (by decide) hr (by omega)))
      (refined t d 311 (by decide) ht (by omega)))
    have hpos : 0 ≤ p^a*q^b*r^c*t^d := Nat.zero_le _
    linarith only [hm,hpos]
  have hsd : 12 ∣ (∑ i ∈ n.divisors, i) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (by decide) _
  have hdn : 3 ∣ n := by
    dsimp [n]
    repeat apply dvd_mul_of_dvd_left
    decide
  have ho : Odd n := (((((show Odd 315 by decide).mul (hp.odd_of_ne_two (by omega)).pow).mul
    (hq.odd_of_ne_two (by omega)).pow).mul (hr.odd_of_ne_two (by omega)).pow).mul
    (ht.odd_of_ne_two (by omega)).pow)
  let y := (∑ i ∈ n.divisors, i) - 2 * n
  have hy : y % 12 = 6 := by
    obtain ⟨k,hk⟩ := ho
    dsimp [y]
    omega
  have hpok := okprime p 311 419 hp (by decide) hp0 hphi
  have hqok := okprime q (p+2) 474 hq (by omega) hq0 hqhi
  have hrok := okprime r (q+2) 640 hr (by omega) hr0 hrhi
  have hpq : 315*p*q ∣ A := mul_dvd_mul (mul_dvd_mul_left 315
    (dvd_pow_self p (by omega : a ≠ 0))) (dvd_pow_self q (by omega : b ≠ 0))
  have hstart := (start_mem p q hpok hqok (by positivity)).trans
    (Nat.divisors_subset_of_dvd hA.ne' hpq)
  have hAr : 0 < A*r^c := by positivity
  have hrdiv := Nat.divisors_subset_of_dvd hAr.ne' (dvd_mul_right A (r^c))
  have htdiv := Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_right (A*r^c) (t^d))
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  by_cases hy0 : y < 1720
  · have hrm : r ∈ (A*r^c).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _,hAr.ne'⟩
    apply small_sum p q r A n hpok hqok hrok hstart (hr.coprime_iff_not_dvd.mp cr.symm)
      (htdiv hrm) (hrdiv.trans htdiv) y hy0 hy
    apply gap p q r t a b c d y ha hb hc hd hsum ht0 hthi
    rw [← geom_sigma _ _ hp, ← geom_sigma _ _ hq, ← geom_sigma _ _ hr, ← geom_sigma _ _ ht,
      ← heq]
    change 2*n + ((∑ i ∈ n.divisors, i)-2*n) = _
    omega
  have hU : 1100000 ≤ U :=
    (Nat.le_mul_of_pos_right _ (pow_pos hpp (a-1))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hqp (b-1)))
  have hscale : A ≤ 60*U := by
    have hp1 : p^a = p * p^(a-1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    have hq1 : q^b = q * q^(b-1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
    have h0 : 315*p*q ≤ 60 * 1100000 := le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hphi.le) hqhi.le) (by decide)
    unfold A U
    rw [hp1,hq1]
    linarith only [Nat.mul_le_mul_right (q^(b-1)) (Nat.mul_le_mul_right (p^(a-1)) h0)]
  have hD : A*r^c ≤ 60 * (U*r^c) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hscale
  have hlarge : 1100000*311 ≤ U*r^c := Nat.mul_le_mul hU
    ((show 311 ≤ r by omega).trans (Nat.le_self_pow (by omega : c ≠ 0) r))
  have hstep : 24*t ≤ U*r^c - 1720 + 1 := by
    by_cases h : a+b+c ≤ 3
    · have := htlast h
      omega
    have hdmin : 2000000000000 ≤ A*r^c := by
      apply le_trans (by decide : 2000000000000 ≤ 315*311^4)
      apply le_trans (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right
        (by decide : 0 < 311) (show 4 ≤ a+b+c by omega)))
      unfold A
      simp only [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp0 a))
        (Nat.pow_le_pow_left (by omega) b)) (Nat.pow_le_pow_left (by omega) c)
    have hT : t ≤ 500000000 := by
      by_contra! hbad
      apply hN.not_ge
      exact le_trans (by decide : 10^21 ≤ 2000000000000 * 500000000)
        (Nat.mul_le_mul hdmin ((show 500000000 ≤ t by omega).trans
          (Nat.le_self_pow (by omega : d ≠ 0) t)))
    omega
  have hcov := prop_prime_pow A r c U hA hr (hr.coprime_iff_not_dvd.mp cr.symm)
    (by omega) (by omega) (big_interval _ _ _ _ hpok hqok ha hb)
    (approx p q _ hpok hqok hstart)
  apply prop_prime_pow (A*r^c) t d (U*r^c) hAr ht
    (ht.coprime_iff_not_dvd.mp ct.symm) (by omega) hstep hcov
    (approx p q _ hpok hqok (hstart.trans hrdiv)) y (by omega)
  have hN' : n ≤ 60 * (U*r^c*t^d) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hD
  dsimp only [y]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close_case :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 2, true), (5, 1, true), (7, 1, true), (331, 1, false)] 333 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false)] 339 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (347, 1, false)] 349 3 (10 ^ 21) ∧
    closes [(3, 2, true), (5, 1, true), (7, 1, true)] 355 4 (10 ^ 21)) →
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 319 4 (10 ^ 21) := by
  dsimp only
  intro _
  intro xs ys ⟨hxs, hys, hlen⟩ _ hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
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
  have hn_eq : (([x1, x2, x3] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
      315 * y1.1^y1.2 * y2.1^y2.2 * y3.1^y3.2 * y4.1^y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, h1e, h2e, h3e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve y1.1 y2.1 y3.1 y4.1 y1.2 y2.2 y3.2 y4.2
    hy1e hy2e hy3e hy4e
    hy1p hy2p hy3p hy4p
    (by omega) hy2c hy3c hy4c hbound hweird

end ProofErdos470
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact ProofErdos470.close_case
