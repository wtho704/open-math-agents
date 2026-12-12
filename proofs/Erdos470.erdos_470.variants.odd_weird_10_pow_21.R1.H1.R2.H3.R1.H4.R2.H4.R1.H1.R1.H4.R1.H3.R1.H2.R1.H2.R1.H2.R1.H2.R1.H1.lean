import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- For 315 followed by six primes at least 541, size forces the first
two exponents to equal one. Abundance gives short ranges for the
initial primes. The divisors of 315pq cover an interval, which extends
to the full product. A third prime (or fourth when r = 619) covers
the remaining small excesses congruent to 6 modulo 12. -/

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
    (hcov : ∀ x, 2200 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 2200) (hU : 2200 ≤ U) :
    ∀ x, 2200 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 2200 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 2200 ≤ U) (hstep : 24 * p ≤ U - 2200 + 1)
    (hcov : ∀ x, 2200 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 2200 → ∃ b', b' ≤ b ∧ b - b' ≤ 23 ∧ isSubsetSum A.divisors b') :
    ∀ x, 2200 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 2200 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 23 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 2200
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 2200) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 2200 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 2200) = p * b0 + (x - 2200) % p := (Nat.div_add_mod (x - 2200) p).symm
      have hmod : (x - 2200) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 2200 ≤ a := by omega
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
    decide (last < d ∧ d ∣ A ∧ d + 2200 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 2200 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 2200 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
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
private def low : ℕ := 0x40040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040
private def ones (n l : ℕ) : ℕ := ((1 <<< n) - 1) <<< l
private def block : ℕ := ones 7801 2200

private lemma low_mem (x : ℕ) (hx : x < 2200) (hm : x%12 = 6) :
    low.testBit x = true := by
  have hv : allPow2 (fun i => !(decide (i < 2200 ∧ i%12 = 6)) || low.testBit i) 12 0 = true :=
    by decide
  simpa [hx,hm] using allPow2_sound _ 12 0 hv x (Nat.zero_le _) (by omega)

private lemma ones_mem (x n l : ℕ) (hx : l ≤ x) (hu : x-l < n) :
    (ones n l).testBit x = true := by
  rw [ones, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hx,hu⟩

private lemma block_mem (x : ℕ) (hx : 2200 ≤ x) (hu : x ≤ 10000) :
    block.testBit x = true := ones_mem x 7801 2200 hx (by omega)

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
  [9*p, 15*p, 21*p, 35*p, 45*p, 63*p, 105*p, 105*q, 315*p, 315*q]

private def good (p q : ℕ) : Bool :=
  let m := subsetMask (starter p q)
  decide ((starter p q).Nodup ∧ (∀ z ∈ starter p q, z ∣ (315*p*q) ∧ z ≤ 4800) ∧
    m &&& block = block ∧ (m ||| (m <<< 12)) &&& low = low) &&
  checkSteps (315*p*q) (900*p) (extra p q) 4800 10000 &&
  (decide (m &&& low = low) ||
   allPow2 (fun r => !(eligible (q+2) 747 r) || decide (r = 619) ||
      decide ((m ||| (m <<< r)) &&& low = low)) 8 541)

set_option maxHeartbeats 3000000 in
private lemma all_good :
    allPow2 (fun p => !(eligible 541 628 p) ||
      allPow2 (fun q => !(eligible (p+2) 649 q) || good p q) 7 541) 7 541 = true := by
  decide

private lemma checked (p q : ℕ) (hp : eligible 541 628 p = true)
    (hq : eligible (p+2) 649 q = true) :
    (starter p q).Nodup ∧ (∀ z ∈ starter p q, z ∣ (315*p*q) ∧ z ≤ 4800) ∧
    subsetMask (starter p q) &&& block = block ∧
    (subsetMask (starter p q) ||| (subsetMask (starter p q) <<< 12)) &&& low = low ∧
    checkSteps (315*p*q) (900*p) (extra p q) 4800 10000 = true ∧
    ∀ r, eligible (q+2) 747 r = true → r ≠ 619 →
      (subsetMask (starter p q) ||| (subsetMask (starter p q) <<< r)) &&& low = low := by
  have pb := hp
  have qb := hq
  simp only [eligible, decide_eq_true_eq] at pb qb
  have hc := allPow2_sound _ 7 541 all_good p (by omega) (by omega)
  simp only [hp,Bool.not_true,Bool.false_or] at hc
  have hg := allPow2_sound _ 7 541 hc q (by omega) (by omega)
  simp only [hq,Bool.not_true,Bool.false_or,good,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at hg
  refine ⟨hg.1.1.1,hg.1.1.2.1,hg.1.1.2.2.1,hg.1.1.2.2.2,hg.1.2,?_⟩
  intro r hr hne
  rcases hg.2 with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_or]
    cases ht : low.testBit i
    · simp
    · simp [mask_mem h ht]
  · have rb := hr
    simp only [eligible, decide_eq_true_eq] at rb
    have ht := allPow2_sound _ 8 541 h r (by omega) (by omega)
    simpa [hr,hne] using ht

private lemma approx (p q A : ℕ) (hp : eligible 541 628 p = true)
    (hq : eligible (p+2) 649 q = true)
    (hsub : (starter p q).toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 2200) :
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

private lemma start_mem (p q : ℕ) (hp : eligible 541 628 p = true)
    (hq : eligible (p+2) 649 q = true) (ha : 0 < 315*p*q) :
    (starter p q).toFinset ⊆ (315*p*q).divisors := by
  intro u hu
  have hv := (checked p q hp hq).2.1 u (List.mem_toFinset.mp hu)
  exact Nat.mem_divisors.mpr ⟨hv.1, ha.ne'⟩

private lemma full (p q : ℕ) (hp : eligible 541 628 p = true)
    (hq : eligible (p+2) 649 q = true) (ha : 0 < 315*p*q) :
    ∀ x, 2200 ≤ x → x ≤ 900*p → isSubsetSum (315*p*q).divisors x := by
  have hh := checked p q hp hq
  exact steps_sound ha (extra p q) 4800 10000 _ (start_mem p q hp hq ha)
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

private lemma initial (p q z A n : ℕ) (hp : eligible 541 628 p = true)
    (hq : eligible (p+2) 649 q = true) (hne : z ≠ 619)
    (hz : eligible (q+2) 747 z = true) (hs : (starter p q).toFinset ⊆ A.divisors)
    (hnd : ¬ z ∣ A) (hzmem : z ∈ n.divisors) (hsub : A.divisors ⊆ n.divisors)
    (x : ℕ) (hx : x < 2200) (hm : x%12 = 6) : isSubsetSum n.divisors x := by
  have h := checked p q hp hq
  have hn : (z :: starter p q).Nodup := List.nodup_cons.mpr
    ⟨fun he => hnd (Nat.dvd_of_mem_divisors (hs (List.mem_toFinset.mpr he))), h.1⟩
  have hbits : (subsetMask (z :: starter p q)).testBit x = true :=
    mask_mem (h.2.2.2.2.2 z hz hne) (low_mem x hx hm)
  apply isSubsetSum_mono _ (subsetMask_sound _ hn x hbits)
  rw [List.toFinset_cons]
  exact Finset.insert_subset hzmem (hs.trans hsub)

set_option maxHeartbeats 3000000 in
private lemma solve (p q r s t u c d e f : ℕ)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (_he : 1 ≤ e) (_hf : 1 ≤ f)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hp0 : 541 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (ht0 : s+2 ≤ t) (hu0 : t+2 ≤ u)
    (hw : (315 * p * q * r^c * s^d * t^e * u^f).Weird) : False := by
  let A := 315 * p * q
  let n := 315 * p * q * r^c * s^d * t^e * u^f
  have hpp := hp.pos
  have hqp := hq.pos
  have hrp := hr.pos
  have hsp := hs.pos
  have htp := ht.pos
  have hup := hu.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have cp : (315).Coprime p :=
    (cop p 315 hp (by decide) (by omega))
  have cq : (315 * p).Coprime q :=
    ((cop q 315 hq (by decide) (by omega)).mul_left
      (cop q p hq (by omega) (by omega)))
  have cr : (315 * p * q).Coprime r :=
    (((cop r 315 hr (by decide) (by omega)).mul_left
      (cop r p hr (by omega) (by omega))).mul_left
      (cop r q hr (by omega) (by omega)))
  have cs : (315 * p * q * r^c).Coprime s :=
    ((((cop s 315 hs (by decide) (by omega)).mul_left
      (cop s p hs (by omega) (by omega))).mul_left
      (cop s q hs (by omega) (by omega))).mul_left
      ((cop s r hs (by omega) (by omega)).pow_left c))
  have ct : (315 * p * q * r^c * s^d).Coprime t :=
    (((((cop t 315 ht (by decide) (by omega)).mul_left
      (cop t p ht (by omega) (by omega))).mul_left
      (cop t q ht (by omega) (by omega))).mul_left
      ((cop t r ht (by omega) (by omega)).pow_left c)).mul_left
      ((cop t s ht (by omega) (by omega)).pow_left d))
  have cu : (315 * p * q * r^c * s^d * t^e).Coprime u :=
    ((((((cop u 315 hu (by decide) (by omega)).mul_left
      (cop u p hu (by omega) (by omega))).mul_left
      (cop u q hu (by omega) (by omega))).mul_left
      ((cop u r hu (by omega) (by omega)).pow_left c)).mul_left
      ((cop u s hu (by omega) (by omega)).pow_left d)).mul_left
      ((cop u t hu (by omega) (by omega)).pow_left e))
  have heq : (∑ i ∈ n.divisors, i) = 624 * (ArithmeticFunction.sigma 1 (p) * ArithmeticFunction.sigma 1 (q) * ArithmeticFunction.sigma 1 (r^c) * ArithmeticFunction.sigma 1 (s^d) * ArithmeticFunction.sigma 1 (t^e) * ArithmeticFunction.sigma 1 (u^f)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cu.pow_right f),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (ct.pow_right e),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cs.pow_right d),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cr.pow_right c),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cq,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp,
        show ArithmeticFunction.sigma 1 315 = 624 by decide]
    simp only [mul_assoc]
  have hab : 2 * n < (∑ i ∈ n.divisors, i) := by
    have ha : n < ∑ i ∈ n.properDivisors, i := hw.1
    have := properDivisors_sum_add n hn
    omega
  have hphi : p < 628 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p 1 628 (by decide) hp (by omega))
      (refined q 1 628 (by decide) hq (by omega)))
      (refined r c 628 (by decide) hr (by omega)))
      (refined s d 628 (by decide) hs (by omega)))
      (refined t e 628 (by decide) ht (by omega)))
      (refined u f 628 (by decide) hu (by omega)))
    simp only [pow_one] at hm
    have hp0 : 0 ≤ p * q * r^c * s^d * t^e * u^f := Nat.zero_le _
    linarith only [hm,hp0]
  have hqhi : q < 649 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p 1 541 (by decide) hp (by omega))
      (refined q 1 649 (by decide) hq (by omega)))
      (refined r c 649 (by decide) hr (by omega)))
      (refined s d 649 (by decide) hs (by omega)))
      (refined t e 649 (by decide) ht (by omega)))
      (refined u f 649 (by decide) hu (by omega)))
    simp only [pow_one] at hm
    have hp0 : 0 ≤ p * q * r^c * s^d * t^e * u^f := Nat.zero_le _
    linarith only [hm,hp0]
  have hshi : s < 747 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p 1 541 (by decide) hp (by omega))
      (refined q 1 541 (by decide) hq (by omega)))
      (refined r c 541 (by decide) hr (by omega)))
      (refined s d 747 (by decide) hs (by omega)))
      (refined t e 747 (by decide) ht (by omega)))
      (refined u f 747 (by decide) hu (by omega)))
    simp only [pow_one] at hm
    have hp0 : 0 ≤ p * q * r^c * s^d * t^e * u^f := Nat.zero_le _
    linarith only [hm,hp0]
  have huhi : u < 3200 := by
    by_contra! hupp
    apply hab.not_ge
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p 1 541 (by decide) hp (by omega))
      (refined q 1 541 (by decide) hq (by omega)))
      (refined r c 541 (by decide) hr (by omega)))
      (refined s d 541 (by decide) hs (by omega)))
      (refined t e 541 (by decide) ht (by omega)))
      (refined u f 3200 (by decide) hu (by omega)))
    simp only [pow_one] at hm
    have hp0 : 0 ≤ p * q * r^c * s^d * t^e * u^f := Nat.zero_le _
    linarith only [hm,hp0]
  have hsig : 250 * (∑ i ∈ n.divisors, i) ≤ 501 * n := by
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined p 1 541 (by decide) hp (by omega))
      (refined q 1 541 (by decide) hq (by omega)))
      (refined r c 541 (by decide) hr (by omega)))
      (refined s d 541 (by decide) hs (by omega)))
      (refined t e 541 (by decide) ht (by omega)))
      (refined u f 541 (by decide) hu (by omega)))
    simp only [pow_one] at hm
    have hp0 : 0 ≤ p * q * r^c * s^d * t^e * u^f := Nat.zero_le _
    linarith only [hm,hp0]
  have hsd : 12 ∣ (∑ i ∈ n.divisors, i) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (by decide) _
  have hdn : 3 ∣ n := by
    dsimp [n]
    repeat apply dvd_mul_of_dvd_left
    decide
  have ho : Odd n := (((((((show Odd 315 by decide).mul (hp.odd_of_ne_two (by omega))).mul (hq.odd_of_ne_two (by omega))).mul (hr.odd_of_ne_two (by omega)).pow).mul (hs.odd_of_ne_two (by omega)).pow).mul (ht.odd_of_ne_two (by omega)).pow).mul (hu.odd_of_ne_two (by omega)).pow)
  let y := (∑ i ∈ n.divisors, i) - 2 * n
  have hy : y % 12 = 6 := by
    obtain ⟨k,hk⟩ := ho
    dsimp [y]
    omega
  have hpok := okprime p 541 628 hp (by decide) hp0 hphi
  have hqok := okprime q (p+2) 649 hq (by omega) hq0 hqhi
  have hstart := start_mem p q hpok hqok hA
  have hAr : 0 < A * r^c := by positivity
  have hAs : 0 < A * r^c * s^d := by positivity
  have hAt : 0 < A * r^c * s^d * t^e := by positivity
  have hrdiv := Nat.divisors_subset_of_dvd hAr.ne' (dvd_mul_right A (r^c))
  have hsdiv := Nat.divisors_subset_of_dvd hAs.ne' (dvd_mul_right (A*r^c) (s^d))
  have htdiv := Nat.divisors_subset_of_dvd hAt.ne' (dvd_mul_right (A*r^c*s^d) (t^e))
  have hudiv := Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_right (A*r^c*s^d*t^e) (u^f))
  have hsn := htdiv.trans hudiv
  have hrn := hsdiv.trans hsn
  have han := hrdiv.trans hrn
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  by_cases hy0 : y < 2200
  · by_cases hz : r = 619
    · have hsok := okprime s (q+2) 747 hs (by omega) (by omega) hshi
      have hsm : s ∈ (A*r^c*s^d).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self s (by omega)) _,hAs.ne'⟩
      have hnd : ¬ s ∣ A := fun h => hs.coprime_iff_not_dvd.mp cs.symm
        (dvd_mul_of_dvd_left h _)
      exact initial p q s A n hpok hqok (by omega) hsok hstart hnd (hsn hsm) han y hy0 hy
    · have hrok := okprime r (q+2) 747 hr (by omega) hr0 (by omega)
      have hrm : r ∈ (A*r^c).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _,hAr.ne'⟩
      exact initial p q r A n hpok hqok hz hrok hstart (hr.coprime_iff_not_dvd.mp cr.symm)
        (hrn hrm) han y hy0 hy
  have hcovr := prop_prime_pow A r c (900*p) hA hr
    (hr.coprime_iff_not_dvd.mp cr.symm) (by omega) (by omega)
    (full p q hpok hqok hA) (approx p q _ hpok hqok hstart)
  have hr1 := Nat.le_mul_of_pos_right (900*p) (pow_pos hr.pos c)
  have hcovs := prop_prime_pow (A*r^c) s d (900*p*r^c) hAr hs
    (hs.coprime_iff_not_dvd.mp cs.symm) (by omega) (by omega)
    hcovr (approx p q _ hpok hqok (hstart.trans hrdiv))
  have hs1 := Nat.le_mul_of_pos_right (900*p*r^c) (pow_pos hs.pos d)
  have hcovt := prop_prime_pow (A*r^c*s^d) t e (900*p*r^c*s^d) hAs ht
    (ht.coprime_iff_not_dvd.mp ct.symm) (by omega) (by omega)
    hcovs (approx p q _ hpok hqok (hstart.trans (hrdiv.trans hsdiv)))
  have ht1 := Nat.le_mul_of_pos_right (900*p*r^c*s^d) (pow_pos ht.pos e)
  apply prop_prime_pow (A*r^c*s^d*t^e) u f (900*p*r^c*s^d*t^e) hAt hu
    (hu.coprime_iff_not_dvd.mp cu.symm) (by omega) (by omega)
    hcovt (approx p q _ hpok hqok (hstart.trans ((hrdiv.trans hsdiv).trans htdiv))) y (by omega)
  have h1 : A ≤ 250 * (900*p) := by
    have htmp := Nat.mul_le_mul_left (315*p) (show q ≤ 649 by omega)
    unfold A
    omega
  have h2 : n ≤ 250 * (900*p*r^c*s^d*t^e*u^f) := by
    simpa only [n,A,mul_assoc] using Nat.mul_le_mul_right (u^f)
      (Nat.mul_le_mul_right (t^e) (Nat.mul_le_mul_right (s^d) (Nat.mul_le_mul_right (r^c) h1)))
  dsimp only [y]
  omega

private lemma solve_power (p q r s t u a b c d e f : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hp0 : 541 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (ht0 : s+2 ≤ t) (hu0 : t+2 ≤ u)
    (hN : 315 * p^a * q^b * r^c * s^d * t^e * u^f < 10^21)
    (hw : (315 * p^a * q^b * r^c * s^d * t^e * u^f).Weird) : False := by
  have hes : a+b+c+d+e+f ≤ 6 := by
    by_contra! h
    apply hN.not_ge
    apply le_trans (by decide : 10^21 ≤ 315 * 541^7)
    apply le_trans (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right
      (by decide : 0 < 541) (show 7 ≤ a+b+c+d+e+f by omega)))
    simp only [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 315)
      (Nat.pow_le_pow_left (by omega) a))
      (Nat.pow_le_pow_left (by omega) b))
      (Nat.pow_le_pow_left (by omega) c))
      (Nat.pow_le_pow_left (by omega) d))
      (Nat.pow_le_pow_left (by omega) e))
      (Nat.pow_le_pow_left (by omega) f))
  rw [show a = 1 by omega, show b = 1 by omega, pow_one, pow_one] at hw
  exact solve p q r s t u c d e f hc hd he hf hp hq hr hs ht hu hp0 hq0 hr0 hs0 ht0 hu0 hw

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
  (closes [(3, 2, true), (5, 1, true), (7, 1, true), (587, 1, true)] 595 5 (10 ^ 21)) →
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (587, 1, false)] 589 5 (10 ^ 21) := by
  dsimp only
  intro _
  intro xs ys ⟨hxs, hys, hlen⟩ _
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨hx4prime, hx4p, hx4e, _⟩, hxs⟩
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
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have hn_eq : (([x1, x2, x3, x4] ++ [y1, y2, y3, y4, y5]).map fun (p, e) => p ^ e).prod =
      315 * 587^x4.2 * y1.1^y1.2 * y2.1^y2.2 * y3.1^y3.2 * y4.1^y4.2 * y5.1^y5.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, h1e, h2e, h3e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve_power 587 y1.1 y2.1 y3.1 y4.1 y5.1 x4.2 y1.2 y2.2 y3.2 y4.2 y5.2
    hx4e hy1e hy2e hy3e hy4e hy5e
    (Eq.mpr (congrArg Nat.Prime hx4p) hx4prime) hy1p hy2p hy3p hy4p hy5p
    (by decide) (by omega) hy2c hy3c hy4c hy5c hbound hweird

end ProofErdos470
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact ProofErdos470.close_case
