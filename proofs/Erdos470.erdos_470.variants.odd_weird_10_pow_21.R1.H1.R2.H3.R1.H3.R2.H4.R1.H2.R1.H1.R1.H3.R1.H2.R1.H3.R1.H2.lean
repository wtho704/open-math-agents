import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- The size bound controls the product of the last 2 primes.
The logarithmic form of AM-GM then gives a lower bound on the
divisor sum. Removing the largest prime power gives an upper bound.
The excess thus lies in an interval of subset sums starting at 7. -/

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
    (hcov : ∀ x, 7 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 7) (hU : 7 ≤ U) :
    ∀ x, 7 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 7 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 7 ≤ U) (hstep : 6 * p ≤ U - 7 + 1)
    (hcov : ∀ x, 7 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 7 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 7 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 7 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 7
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 7) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 7 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 7) = p * b0 + (x - 7) % p := (Nat.div_add_mod (x - 7) p).symm
      have hmod : (x - 7) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 7 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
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
    decide (last < d ∧ d ∣ A ∧ d + 7 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 7 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 7 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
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

private def starter : List ℕ := [1, 3, 7, 9, 11, 19, 21, 33, 49, 57, 63, 77, 99, 133, 147, 171]

private lemma small (x : ℕ) (h : x ≤ 893) (hi : 7 ≤ x ∨ x % 6 = 1) :
    isSubsetSum starter.toFinset x := by
  have hcheck : allPow2 (fun t => !(decide (t ≤ 893 ∧ (7 ≤ t ∨ t % 6 = 1))) ||
      (subsetMask starter).testBit t) 10 0 = true := by decide
  have hx := allPow2_sound _ 10 0 hcheck x (Nat.zero_le _) (by omega)
  apply subsetMask_sound starter (by decide)
  simpa [h, hi] using hx

private lemma start_mem (A : ℕ) (hA : 0 < A) (hd : 645183 ∣ A) :
    starter.toFinset ⊆ A.divisors := by
  have hs : ∀ z ∈ starter, z ∣ 645183 := by decide
  exact fun z hz => Nat.mem_divisors.mpr ⟨dvd_trans (hs z (List.mem_toFinset.mp hz)) hd, hA.ne'⟩

private lemma approx (A : ℕ) (hsub : starter.toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 7) :
    ∃ k, k ≤ b ∧ b - k ≤ 5 ∧ isSubsetSum A.divisors k := by
  by_cases h : b < 1
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  refine ⟨1 + 6*((b-1)/6), by omega, by omega, isSubsetSum_mono hsub ?_⟩
  exact small _ (by omega) (Or.inr (by omega))

private lemma full (g : ℕ) (hg : 3 ≤ g) (hu : g ≤ 9) :
    let B := 1881 * 7^g
    ∀ x, 7 ≤ x → x ≤ B/8 → isSubsetSum B.divisors x := by
  let B := 1881 * 7^g
  have hB : 0 < B := by dsimp [B]; positivity
  have hd : 645183 ∣ B := mul_dvd_mul_left 1881 (pow_dvd_pow 7 hg)
  have hc : ∃ ds, checkSteps B (B/8) ds 171 893 = true := by
    dsimp only [B]
    interval_cases g
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687], by decide⟩
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687, 136857, 237699, 501809], by decide⟩
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687, 136857, 237699, 501809, 957999, 1663893, 3512663], by decide⟩
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687, 136857, 237699, 501809, 957999, 1663893, 3512663, 6705993, 11647251, 24588641], by decide⟩
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687, 136857, 237699, 501809, 957999, 1663893, 3512663, 6705993, 11647251, 24588641, 46941951, 81530757, 172120487], by decide⟩
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687, 136857, 237699, 501809, 957999, 1663893, 3512663, 6705993, 11647251, 24588641, 46941951, 81530757, 172120487, 328593657, 570715299, 1204843409], by decide⟩
    · exact ⟨[693, 1463, 2793, 4851, 10241, 19551, 33957, 71687, 136857, 237699, 501809, 957999, 1663893, 3512663, 6705993, 11647251, 24588641, 46941951, 81530757, 172120487, 328593657, 570715299, 1204843409, 2300155599, 3995007093, 8433903863], by decide⟩
  obtain ⟨ds, hds⟩ := hc
  have hlast : ∀ z ∈ starter, z ≤ 171 := by decide
  exact steps_sound hB ds 171 893 _ (start_mem B hB hd)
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

-- A bound on the product bounds the sum of the reciprocals from below.
-- Accumulate log(M/p) ≤ M/p - 1 along the list.
private lemma logsum (M : ℕ) (hM : 0 < M) (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) :
    (l.length : ℝ) + Real.log ((M:ℝ)^l.length / (l.prod : ℝ)) ≤
      M * (l.map fun (p : ℕ) => 1/(p:ℝ)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht : ∀ q ∈ l, 0 < q := fun q h => hl q (by simp [h])
    have hy : 0 < l.prod := List.prod_pos ht
    have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < M/p by positivity)
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons,
      Nat.cast_succ, Nat.cast_mul, pow_succ]
    rw [mul_comm (p:ℝ), mul_div_mul_comm, Real.log_mul (by positivity) (by positivity)]
    rw [mul_add, ← mul_div_assoc, mul_one]
    linarith only [hlog, ih ht]

private lemma oneprod (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) :
    (1 + (l.map fun (p : ℕ) => 1/(p:ℝ)).sum) * (l.prod:ℝ) ≤
      ((l.map (fun x : ℕ => x + 1)).prod : ℝ) ∧ (l.prod:ℝ) ≤ ((l.map (fun x : ℕ => x + 1)).prod : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    obtain ⟨h₁,h₂⟩ := ih (fun q h => hl q (by simp [h]))
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    constructor
    · calc
        _ = p * ((1 + (l.map fun (q : ℕ) => 1/(q:ℝ)).sum) * (l.prod:ℝ)) + (l.prod:ℝ) := by
          field_simp
          ring
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₁ hp'.le, h₂]
    · exact mul_le_mul (by linarith) h₂ (by positivity) (by positivity)

private lemma product_bound (M : ℕ) (hM : 0 < M) (l : List ℕ) (hl : ∀ p ∈ l, 0 < p)
    (h : l.prod ≤ M^l.length) : (M+l.length)*l.prod ≤ M*(l.map (fun x : ℕ => x + 1)).prod := by
  have hy : 0 < l.prod := List.prod_pos hl
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ (M:ℝ)^l.length / (l.prod:ℝ) by
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast h)
  have h₁ := logsum M hM l hl
  have h₂ := (oneprod l hl).1
  have h₃ : (l.length:ℝ) ≤ M * (l.map fun (p : ℕ) => 1/(p:ℝ)).sum := by
    linarith only [hlog, h₁]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ M by positivity),
    mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ l.prod by positivity)]

-- Removing the largest prime power gives a deficient proper divisor.
private lemma upper (D p e d : ℕ) (hD : 0 < D) (hp : p.Prime) (he : 1 ≤ e)
    (hcop : D.Coprime p) (hd : 1 < d) (hle : d ≤ p)
    (hmin : ∀ x ∈ (D*p^e).properDivisors, x.Deficient) :
    (d-1) * (∑ i ∈ (D*p^e).divisors, i) ≤ 2*d * (D*p^e) := by
  have hdef : ∑ i ∈ D.properDivisors, i < D :=
    hmin D (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
      lt_mul_of_one_lt_right hD (one_lt_pow₀ hp.one_lt (by omega))⟩)
  have h₀ : ArithmeticFunction.sigma 1 D ≤ 2 * D := by
    simp only [ArithmeticFunction.sigma_apply, pow_one, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have h₁ := Nat.mul_le_mul h₀ (refined p e d hd hp hle)
  have h : (∑ i ∈ (D*p^e).divisors, i) = ArithmeticFunction.sigma 1 (D*p^e) := by
    simp [ArithmeticFunction.sigma_apply]
  rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
  linarith only [h₁]

private lemma sigma_low (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    (p+1)*p^e ≤ p * ArithmeticFunction.sigma 1 (p^e) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [Finset.sum_range_succ]
  have h : p^k ≤ ∑ i ∈ Finset.range (k+1), p^i := by
    rw [Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_left p h]


private lemma combine (a b c d x y : ℕ) (hx : 0 < x)
    (h : a*x ≤ b*y) (h' : y*c ≤ x*d) : a*c ≤ b*d := by
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    x*(a*c) = (a*x)*c := by ac_rfl
    _ ≤ b*y*c := Nat.mul_le_mul_right _ h
    _ = b*(y*c) := mul_assoc _ _ _
    _ ≤ b*(x*d) := Nat.mul_le_mul_left _ h'
    _ = x*(b*d) := by ac_rfl

set_option maxHeartbeats 800000 in
private lemma tail_bound (p1 a1 p2 a2 : ℕ)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hprod : p1 * p2 ≤ 285593^2) :
    285595*(p1^a1 * p2^a2) ≤ 285593*(ArithmeticFunction.sigma 1 (p1^a1) * ArithmeticFunction.sigma 1 (p2^a2)) := by
  have h1 := hp1.pos
  have h2 := hp2.pos
  have hl : ∀ p ∈ ([p1, p2] : List ℕ), 0 < p := by
    intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  have hr : 285595*(p1 * p2) ≤ 285593*((p1+1) * (p2+1)) := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil, mul_assoc] using
        product_bound 285593 (by decide) _ hl (by
          simpa only [List.prod_cons, List.prod_nil, mul_one, List.length_cons,
            List.length_nil, mul_assoc] using hprod)
  have h := (Nat.mul_le_mul (sigma_low _ _ hp1 ha1)
      (sigma_low _ _ hp2 ha2))
  apply combine _ _ _ _ (p1 * p2) ((p1+1) * (p2+1)) (by positivity) hr
  convert h using 1 <;> ac_rfl

private lemma sigma_fixed : ArithmeticFunction.sigma 1 1881 = 3120 := by
  rw [show (1881 : ℕ) = 9*11*19 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9*11) 19),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9) 11)]
  decide

private lemma fixed_bound (g : ℕ) (hg : 3 ≤ g) (hu : g ≤ 9) :
    1248000 * (1881 * 7^g) ≤ 645183 * ArithmeticFunction.sigma 1 (1881 * 7^g) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (Nat.Coprime.pow_right g (by decide : Nat.Coprime 1881 7)), sigma_fixed,
    ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 7)]
  interval_cases g <;> decide

set_option maxHeartbeats 1200000 in
private lemma solve (g e f p a q b : ℕ)
    (hg : 3 ≤ g) (he : 1 ≤ e) (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hlp : 615 ≤ p) (hlq : p+2 ≤ q)
    (hbound : 1881 * 7^g * 31^e * 613^f * p^a * q^b < 10^21) (hw : (1881 * 7^g * 31^e * 613^f * p^a * q^b).Weird)
    (hmin : ∀ x ∈ (1881 * 7^g * 31^e * 613^f * p^a * q^b).properDivisors, x.Deficient) : False := by
  let B := 1881 * 7^g
  let n := B * 31^e * 613^f * p^a * q^b
  have hB : 0 < B := by dsimp [B]; positivity
  have hd : 645183 ∣ B := mul_dvd_mul_left 1881 (pow_dvd_pow 7 hg)
  have hbase := Nat.le_of_dvd hB hd
  have hppos := hp.pos
  have hqpos := hq.pos
  have hn : 0 < n := by dsimp only [n]; positivity
  have hbnd : n < 10^21 := hbound
  have hpow31 : 31 ≤ 31^e := Nat.le_self_pow (by omega) _
  have hpow613 : 613 ≤ 613^f := Nat.le_self_pow (by omega) _
  have hpowp : p ≤ p^a := Nat.le_self_pow (by omega) _
  have hpowq : q ≤ q^b := Nat.le_self_pow (by omega) _
  have hu : g ≤ 9 := by
    by_contra! h
    apply hbound.not_ge
    apply le_trans (by decide : 10^21 ≤ 1881 * 7^10 * 31 * 613 * 615 * 615)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1881 (Nat.pow_le_pow_right (by decide : 0 < 7) h))
      hpow31)
      hpow613)
      (by omega : 615 ≤ p^a))
      (by omega : 615 ≤ q^b))
  have hsize : 12260412549*(p*q) ≤ n := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase
      hpow31)
      hpow613)
      hpowp)
      hpowq)
  have hprod : p*q ≤ 285593^2 := by omega
  have cp31 : Nat.Coprime (B) 31 :=
    ((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop 31 3 (by norm_num) (by decide) (by omega)).pow_left 2)
      ((cop 31 11 (by norm_num) (by decide) (by omega)).pow_left 1))
      ((cop 31 19 (by norm_num) (by decide) (by omega)).pow_left 1)).mul_left
      ((cop 31 7 (by norm_num) (by decide) (by omega)).pow_left g))
  have cp613 : Nat.Coprime (B * 31^e) 613 :=
    (((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop 613 3 (by norm_num) (by decide) (by omega)).pow_left 2)
      ((cop 613 11 (by norm_num) (by decide) (by omega)).pow_left 1))
      ((cop 613 19 (by norm_num) (by decide) (by omega)).pow_left 1)).mul_left
      ((cop 613 7 (by norm_num) (by decide) (by omega)).pow_left g)).mul_left
      ((cop 613 31 (by norm_num) (by decide) (by omega)).pow_left e))
  have cpp : Nat.Coprime (B * 31^e * 613^f) p :=
    ((((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p 3 hp (by decide) (by omega)).pow_left 2)
      ((cop p 11 hp (by decide) (by omega)).pow_left 1))
      ((cop p 19 hp (by decide) (by omega)).pow_left 1)).mul_left
      ((cop p 7 hp (by decide) (by omega)).pow_left g)).mul_left
      ((cop p 31 hp (by decide) (by omega)).pow_left e)).mul_left
      ((cop p 613 hp (by decide) (by omega)).pow_left f))
  have cpq : Nat.Coprime (B * 31^e * 613^f * p^a) q :=
    (((((Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop q 3 hq (by decide) (by omega)).pow_left 2)
      ((cop q 11 hq (by decide) (by omega)).pow_left 1))
      ((cop q 19 hq (by decide) (by omega)).pow_left 1)).mul_left
      ((cop q 7 hq (by decide) (by omega)).pow_left g)).mul_left
      ((cop q 31 hq (by decide) (by omega)).pow_left e)).mul_left
      ((cop q 613 hq (by decide) (by omega)).pow_left f)).mul_left
      ((cop q p hq hppos (by omega)).pow_left a))
  have heq : (∑ i ∈ n.divisors, i) =
      ArithmeticFunction.sigma 1 B * (ArithmeticFunction.sigma 1 (31^e) * ArithmeticFunction.sigma 1 (613^f) * ArithmeticFunction.sigma 1 (p^a) * ArithmeticFunction.sigma 1 (q^b)) := by
    have h : (∑ i ∈ n.divisors, i) = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cpq.pow_right b),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cpp.pow_right a),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp613.pow_right f),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp31.pow_right e)]
    simp only [mul_assoc]
  have hlo : 500001 * n ≤ 250000 * (∑ i ∈ n.divisors, i) := by
    have ht := tail_bound p a q b ha hb hp hq hprod
    have hfix : 1248000*B ≤ 645183*ArithmeticFunction.sigma 1 B := by
      exact fixed_bound g hg hu
    have hlow := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hfix
      (sigma_low 31 e (by norm_num) he))
      (sigma_low 613 f (by norm_num) hf))
      ht)
    rw [heq]
    unfold n
    have hpos : 0 ≤ B * 31^e * 613^f * p^a * q^b := Nat.zero_le _
    linarith only [hlow,hpos]
  have hhi : 20*(∑ i ∈ n.divisors, i) ≤ 42*n :=
    upper (B * 31^e * 613^f * p^a) q b 21 (by positivity) hq hb cpq
      (by decide) (by omega) hmin
  have hz : q ≤ 500001 := by
    by_contra! h
    have h' : 500001 * (∑ i ∈ n.divisors, i) ≤ 1000004 * n :=
      upper (B * 31^e * 613^f * p^a) q b 500002 (by positivity) hq hb cpq
        (by decide) h hmin
    omega
  have hnlo : 12260412549 ≤ n := by
    have : 0 < p*q := by positivity
    omega
  clear heq hprod
  let y := (∑ i ∈ n.divisors, i) - 2*n
  have hy : 7 ≤ y := by unfold y; omega
  have hstart := start_mem B hB hd
  have hstep : 80647 ≤ B/8 := by omega
  have hdiv1 := Nat.divisors_subset_of_dvd (show B * 31^e ≠ 0 by positivity)
    (dvd_mul_right (B) (31^e))
  have hst1 := hstart.trans hdiv1
  have hdiv2 := Nat.divisors_subset_of_dvd (show B * 31^e * 613^f ≠ 0 by positivity)
    (dvd_mul_right (B * 31^e) (613^f))
  have hst2 := hst1.trans hdiv2
  have hdiv3 := Nat.divisors_subset_of_dvd (show B * 31^e * 613^f * p^a ≠ 0 by positivity)
    (dvd_mul_right (B * 31^e * 613^f) (p^a))
  have hst3 := hst2.trans hdiv3
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  have hprime31 : Nat.Prime 31 := by norm_num
  have hcov1 := prop_prime_pow (B) 31 e (B/8)
    (by positivity) hprime31 (hprime31.coprime_iff_not_dvd.mp cp31.symm) (by omega) (by omega)
    (full g hg hu) (approx _ hstart)
  have hstep := Nat.mul_le_mul hstep hpow31
  have hprime613 : Nat.Prime 613 := by norm_num
  have hcov2 := prop_prime_pow (B * 31^e) 613 f (B/8 * 31^e)
    (by positivity) hprime613 (hprime613.coprime_iff_not_dvd.mp cp613.symm) (by omega) (by omega)
    hcov1 (approx _ hst1)
  have hstep := Nat.mul_le_mul hstep hpow613
  have hcov3 := prop_prime_pow (B * 31^e * 613^f) p a (B/8 * 31^e * 613^f)
    (by positivity) hp (hp.coprime_iff_not_dvd.mp cpp.symm) (by omega) (by omega)
    hcov2 (approx _ hst2)
  have hstep := hstep.trans (Nat.le_mul_of_pos_right _ (show 0 < p^a by positivity))
  have hcov4 := prop_prime_pow (B * 31^e * 613^f * p^a) q b (B/8 * 31^e * 613^f * p^a)
    (by positivity) hq (hq.coprime_iff_not_dvd.mp cpq.symm) (by omega) (by omega)
    hcov3 (approx _ hst3)
  have hle : B ≤ 10 * (B/8) := by omega
  have hle' : n ≤ 10 * (B/8 * 31^e * 613^f * p^a * q^b) := by
    simpa only [n, mul_assoc] using (Nat.mul_le_mul_right (q^b) (Nat.mul_le_mul_right (p^a) (Nat.mul_le_mul_right (613^f) (Nat.mul_le_mul_right (31^e) hle))))
  apply hcov4 y hy
  dsimp only [y]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 2, true), (7, 3, false), (11, 1, true), (19, 1, true), (31, 1, false), (613, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 615) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird hmin
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, hx2e, _⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 2 := (hx1e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      1881 * 7 ^ x2.2 * 31 ^ x5.2 * 613 ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird hmin
  exact solve x2.2 x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx2e hx5e hx6e hy1e hy2e
    hy1p hy2p
    hy1c hy2c hbound hweird hmin

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  exact ProofErdos470.close_case
