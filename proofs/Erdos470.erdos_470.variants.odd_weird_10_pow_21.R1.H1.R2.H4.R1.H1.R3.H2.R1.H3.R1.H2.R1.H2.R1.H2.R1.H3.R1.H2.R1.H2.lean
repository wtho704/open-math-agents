import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- Only 2, 7, and 11 are missing in the first 340 subset sums. The excess
of the divisor sum over 2n is a multiple of six. The size bound limits
the two initial exponents and ensures that the interval of representable
sums can be extended successively by each remaining prime power. -/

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
    (hcov : ∀ x, 12 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 12) (hU : 12 ≤ U) :
    ∀ x, 12 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 12 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 12 ≤ U) (hstep : 6 * p ≤ U - 12 + 1)
    (hcov : ∀ x, 12 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 12 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 12 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 12 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 12
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 12) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 12 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 12) = p * b0 + (x - 12) % p := (Nat.div_add_mod (x - 12) p).symm
      have hmod : (x - 12) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 12 ≤ a := by omega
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
    decide (last < d ∧ d ∣ A ∧ d + 12 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 12 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 12 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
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

private def starter : List ℕ := [1, 3, 5, 9, 13, 15, 27, 39, 45, 61, 65, 81]

private lemma small (x : ℕ) (h : x ≤ 340) (hi : 12 ≤ x ∨ x % 6 = 0) :
    isSubsetSum starter.toFinset x := by
  have hcheck : allPow2 (fun t => !(decide (t ≤ 340 ∧ (12 ≤ t ∨ t % 6 = 0))) ||
      (subsetMask starter).testBit t) 9 0 = true := by decide
  have hx := allPow2_sound _ 9 0 hcheck x (Nat.zero_le _) (by omega)
  apply subsetMask_sound starter (by decide)
  simpa [h, hi] using hx

private lemma start_mem (A : ℕ) (hA : 0 < A) (hd : 321165 ∣ A) :
    starter.toFinset ⊆ A.divisors := by
  have hs : ∀ z ∈ starter, z ∣ 321165 := by decide
  exact fun z hz => Nat.mem_divisors.mpr ⟨dvd_trans (hs z (List.mem_toFinset.mp hz)) hd, hA.ne'⟩

private lemma approx (A : ℕ) (hsub : starter.toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 12) :
    ∃ k, k ≤ b ∧ b - k ≤ 5 ∧ isSubsetSum A.divisors k := by
  refine ⟨6 * (b/6), by omega, by omega, isSubsetSum_mono hsub ?_⟩
  exact small _ (by omega) (Or.inr (by omega))

private lemma full (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) (ht : e + f ≤ 4) :
    let A := 405 * 13^e * 61^f
    ∀ x, 12 ≤ x → x ≤ 4*A/5 → isSubsetSum A.divisors x := by
  let A := 405 * 13^e * 61^f
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 321165 ∣ A :=
    mul_dvd_mul (mul_dvd_mul_left 405 (dvd_pow_self 13 (by omega : e ≠ 0)))
      (dvd_pow_self 61 (by omega : f ≠ 0))
  have hc : ∃ ds, checkSteps A (4*A/5) ds 81 340 = true := by
    have hcases : (e = 1 ∧ f = 1) ∨
        (e = 1 ∧ f = 2) ∨
        (e = 1 ∧ f = 3) ∨
        (e = 2 ∧ f = 1) ∨
        (e = 2 ∧ f = 2) ∨
        (e = 3 ∧ f = 1) := by omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨[305, 585, 1053, 1755, 3965, 7137, 11895, 24705, 35685, 64233, 107055], by dsimp only [A]; decide⟩
    · exact ⟨[305, 585, 1053, 1755, 3965, 7137, 11895, 24705, 48373, 64233, 145119, 301401, 502335, 725595, 1507005, 2176785, 3918213, 6530355], by dsimp only [A]; decide⟩
    · exact ⟨[305, 585, 1053, 1755, 3965, 7137, 11895, 24705, 48373, 64233, 145119, 301401, 502335, 725595, 1507005, 2950753, 6128487, 10214145, 19591065, 30642435, 44261295, 91927305, 132783885, 239010993, 398351655], by dsimp only [A]; decide⟩
    · exact ⟨[305, 585, 1053, 1755, 3965, 7605, 13689, 24705, 51545, 92781, 154635, 321165, 463905, 835029, 1391715], by dsimp only [A]; decide⟩
    · exact ⟨[305, 585, 1053, 1755, 3965, 7605, 13689, 24705, 51545, 100467, 167445, 321165, 628849, 1306071, 2176785, 4175145, 6530355, 9432735, 19591065, 28298205, 50936769, 84894615], by dsimp only [A]; decide⟩
    · exact ⟨[305, 585, 1053, 2197, 3965, 8235, 13689, 24705, 51545, 98865, 177957, 321165, 670085, 1206153, 2010255, 4175145, 6030765, 10855377, 18092295], by dsimp only [A]; decide⟩
  obtain ⟨ds, hds⟩ := hc
  have hlast : ∀ z ∈ starter, z ≤ 81 := by decide
  exact steps_sound hA ds 81 340 _ (start_mem A hA hd)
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

private lemma solve (e f p a q b r c s d t u z v : ℕ)
    (he : 1 ≤ e) (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hz : z.Prime)
    (hp0 : 151 ≤ p) (hq0 : p + 2 ≤ q) (hr0 : q + 2 ≤ r)
    (hs0 : r + 2 ≤ s) (ht0 : s + 2 ≤ t) (hz0 : t + 2 ≤ z)
    (hbnd : 405 * 13^e * 61^f * p^a * q^b * r^c * s^d * t^u * z^v < 10^21)
    (hw : (405 * 13^e * 61^f * p^a * q^b * r^c * s^d * t^u * z^v).Weird) : False := by
  let A := 405 * 13^e * 61^f
  let n := 405 * 13^e * 61^f * p^a * q^b * r^c * s^d * t^u * z^v
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hspos := hs.pos
  have htpos := ht.pos
  have hzpos := hz.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have c13 : Nat.Coprime 405 13 := by decide
  have c61 : Nat.Coprime (405 * 13^e) 61 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))
  have cp : (405 * 13^e * 61^f).Coprime p :=
    (((((cop p 3 hp (by decide) (by omega)).pow_left 4).mul_left (cop p 5 hp (by decide) (by omega))).mul_left
      ((cop p 13 hp (by omega) (by omega)).pow_left e)).mul_left
      ((cop p 61 hp (by omega) (by omega)).pow_left f))
  have cq : (405 * 13^e * 61^f * p^a).Coprime q :=
    ((((((cop q 3 hq (by decide) (by omega)).pow_left 4).mul_left (cop q 5 hq (by decide) (by omega))).mul_left
      ((cop q 13 hq (by omega) (by omega)).pow_left e)).mul_left
      ((cop q 61 hq (by omega) (by omega)).pow_left f)).mul_left
      ((cop q p hq (by omega) (by omega)).pow_left a))
  have cr : (405 * 13^e * 61^f * p^a * q^b).Coprime r :=
    (((((((cop r 3 hr (by decide) (by omega)).pow_left 4).mul_left (cop r 5 hr (by decide) (by omega))).mul_left
      ((cop r 13 hr (by omega) (by omega)).pow_left e)).mul_left
      ((cop r 61 hr (by omega) (by omega)).pow_left f)).mul_left
      ((cop r p hr (by omega) (by omega)).pow_left a)).mul_left
      ((cop r q hr (by omega) (by omega)).pow_left b))
  have cs : (405 * 13^e * 61^f * p^a * q^b * r^c).Coprime s :=
    ((((((((cop s 3 hs (by decide) (by omega)).pow_left 4).mul_left (cop s 5 hs (by decide) (by omega))).mul_left
      ((cop s 13 hs (by omega) (by omega)).pow_left e)).mul_left
      ((cop s 61 hs (by omega) (by omega)).pow_left f)).mul_left
      ((cop s p hs (by omega) (by omega)).pow_left a)).mul_left
      ((cop s q hs (by omega) (by omega)).pow_left b)).mul_left
      ((cop s r hs (by omega) (by omega)).pow_left c))
  have ct : (405 * 13^e * 61^f * p^a * q^b * r^c * s^d).Coprime t :=
    (((((((((cop t 3 ht (by decide) (by omega)).pow_left 4).mul_left (cop t 5 ht (by decide) (by omega))).mul_left
      ((cop t 13 ht (by omega) (by omega)).pow_left e)).mul_left
      ((cop t 61 ht (by omega) (by omega)).pow_left f)).mul_left
      ((cop t p ht (by omega) (by omega)).pow_left a)).mul_left
      ((cop t q ht (by omega) (by omega)).pow_left b)).mul_left
      ((cop t r ht (by omega) (by omega)).pow_left c)).mul_left
      ((cop t s ht (by omega) (by omega)).pow_left d))
  have cz : (405 * 13^e * 61^f * p^a * q^b * r^c * s^d * t^u).Coprime z :=
    ((((((((((cop z 3 hz (by decide) (by omega)).pow_left 4).mul_left (cop z 5 hz (by decide) (by omega))).mul_left
      ((cop z 13 hz (by omega) (by omega)).pow_left e)).mul_left
      ((cop z 61 hz (by omega) (by omega)).pow_left f)).mul_left
      ((cop z p hz (by omega) (by omega)).pow_left a)).mul_left
      ((cop z q hz (by omega) (by omega)).pow_left b)).mul_left
      ((cop z r hz (by omega) (by omega)).pow_left c)).mul_left
      ((cop z s hz (by omega) (by omega)).pow_left d)).mul_left
      ((cop z t hz (by omega) (by omega)).pow_left u))
  have heq : (∑ i ∈ n.divisors, i) = 726 * (ArithmeticFunction.sigma 1 (13^e) *
      ArithmeticFunction.sigma 1 (61^f) *
      ArithmeticFunction.sigma 1 (p^a) *
      ArithmeticFunction.sigma 1 (q^b) *
      ArithmeticFunction.sigma 1 (r^c) *
      ArithmeticFunction.sigma 1 (s^d) *
      ArithmeticFunction.sigma 1 (t^u) *
      ArithmeticFunction.sigma 1 (z^v)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cz.pow_right v),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (ct.pow_right u),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cs.pow_right d),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cr.pow_right c),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cq.pow_right b),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right a),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (c61.pow_right f),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (c13.pow_right e),
        show ArithmeticFunction.sigma 1 405 = 726 by decide]
    simp only [mul_assoc]
  have hsig : 2 * (∑ i ∈ n.divisors, i) ≤ 5 * n := by
    rw [heq]
    unfold n
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (refined 13 e 13 (by decide) (by norm_num) (by omega))
      (refined 61 f 61 (by decide) (by norm_num) (by omega)))
      (refined p a 151 (by decide) hp (by omega)))
      (refined q b 151 (by decide) hq (by omega)))
      (refined r c 151 (by decide) hr (by omega)))
      (refined s d 151 (by decide) hs (by omega)))
      (refined t u 151 (by decide) ht (by omega)))
      (refined z v 151 (by decide) hz (by omega)))
    have hp₀ : 0 ≤ 13^e * 61^f * p^a * q^b * r^c * s^d * t^u * z^v := Nat.zero_le _
    linarith only [hm,hp₀]
  have hsd : 6 ∣ (∑ i ∈ n.divisors, i) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (by decide) _
  have hdn : 3 ∣ n := by
    dsimp [n]
    repeat apply dvd_mul_of_dvd_left
    decide
  let y := (∑ i ∈ n.divisors, i) - 2*n
  have hy : y % 6 = 0 := by unfold y; omega
  have hd : 321165 ∣ A :=
    mul_dvd_mul (mul_dvd_mul_left 405 (dvd_pow_self 13 (by omega : e ≠ 0)))
      (dvd_pow_self 61 (by omega : f ≠ 0))
  have hl := Nat.le_of_dvd hA hd
  have hstart := start_mem A hA hd
  have hlp : 151 ≤ p^a := le_trans (by omega) (Nat.le_self_pow (by omega : a ≠ 0) p)
  have hlq : 151 ≤ q^b := le_trans (by omega) (Nat.le_self_pow (by omega : b ≠ 0) q)
  have hlr : 151 ≤ r^c := le_trans (by omega) (Nat.le_self_pow (by omega : c ≠ 0) r)
  have hls : 151 ≤ s^d := le_trans (by omega) (Nat.le_self_pow (by omega : d ≠ 0) s)
  have hlt : 151 ≤ t^u := le_trans (by omega) (Nat.le_self_pow (by omega : u ≠ 0) t)
  have hlz : 151 ≤ z^v := le_trans (by omega) (Nat.le_self_pow (by omega : v ≠ 0) z)
  have hes : e + f ≤ 4 := by
    by_contra! h
    have hmin : 405 * 13^5 ≤ A := by
      apply le_trans (Nat.mul_le_mul_left 405 (Nat.pow_le_pow_right
        (by decide : 0 < 13) (show 5 ≤ e + f by omega)))
      rw [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) f)
    apply hbnd.not_ge
    apply le_trans (by decide : 10^21 ≤ 405 * 13^5 * 151 * 151 * 151 * 151 * 151 * 151)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hmin
      hlp)
      hlq)
      hlr)
      hls)
      hlt)
      hlz)
  have hzhi : z ≤ 40000 := by
    by_contra! h
    apply hbnd.not_ge
    apply le_trans (by decide : 10^21 ≤ 321165 * 151 * 151 * 151 * 151 * 151 * 40000)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
      hlp)
      hlq)
      hlr)
      hls)
      hlt)
      (le_trans (by omega) (Nat.le_self_pow (by omega : v ≠ 0) z)))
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
  have hdiv7 := Nat.divisors_subset_of_dvd (show A * p^a * q^b * r^c * s^d * t^u ≠ 0 by positivity)
    (dvd_mul_right (A * p^a * q^b * r^c * s^d) (t^u))
  have hst7 := hst6.trans hdiv7
  have hdiv8 := Nat.divisors_subset_of_dvd (show A * p^a * q^b * r^c * s^d * t^u * z^v ≠ 0 by positivity)
    (dvd_mul_right (A * p^a * q^b * r^c * s^d * t^u) (z^v))
  have hst8 := hst7.trans hdiv8
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  by_cases hlower : y < 12
  · exact isSubsetSum_mono hst8 (small y (by omega) (Or.inr hy))
  have hsize2 : 250000 ≤ 4*A/5 := by omega
  have hcov3 := prop_prime_pow (A) p a (4*A/5)
    (by positivity) hp (hp.coprime_iff_not_dvd.mp cp.symm) (by omega) (by omega)
    (full e f he hf hes) (approx _ hstart)
  have hsize3 : 250000 ≤ 4*A/5 * p^a :=
    le_trans hsize2 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov4 := prop_prime_pow (A * p^a) q b (4*A/5 * p^a)
    (by positivity) hq (hq.coprime_iff_not_dvd.mp cq.symm) (by omega) (by omega)
    hcov3 (approx _ hst3)
  have hsize4 : 250000 ≤ 4*A/5 * p^a * q^b :=
    le_trans hsize3 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov5 := prop_prime_pow (A * p^a * q^b) r c (4*A/5 * p^a * q^b)
    (by positivity) hr (hr.coprime_iff_not_dvd.mp cr.symm) (by omega) (by omega)
    hcov4 (approx _ hst4)
  have hsize5 : 250000 ≤ 4*A/5 * p^a * q^b * r^c :=
    le_trans hsize4 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov6 := prop_prime_pow (A * p^a * q^b * r^c) s d (4*A/5 * p^a * q^b * r^c)
    (by positivity) hs (hs.coprime_iff_not_dvd.mp cs.symm) (by omega) (by omega)
    hcov5 (approx _ hst5)
  have hsize6 : 250000 ≤ 4*A/5 * p^a * q^b * r^c * s^d :=
    le_trans hsize5 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov7 := prop_prime_pow (A * p^a * q^b * r^c * s^d) t u (4*A/5 * p^a * q^b * r^c * s^d)
    (by positivity) ht (ht.coprime_iff_not_dvd.mp ct.symm) (by omega) (by omega)
    hcov6 (approx _ hst6)
  have hsize7 : 250000 ≤ 4*A/5 * p^a * q^b * r^c * s^d * t^u :=
    le_trans hsize6 (Nat.le_mul_of_pos_right _ (by positivity))
  have hcov8 := prop_prime_pow (A * p^a * q^b * r^c * s^d * t^u) z v (4*A/5 * p^a * q^b * r^c * s^d * t^u)
    (by positivity) hz (hz.coprime_iff_not_dvd.mp cz.symm) (by omega) (by omega)
    hcov7 (approx _ hst7)
  have hle : A ≤ 2 * (4*A/5) := by omega
  have hle' : n ≤ 2 * (4*A/5 * p^a * q^b * r^c * s^d * t^u * z^v) := by
    simpa only [n, A, mul_assoc] using
      (Nat.mul_le_mul_right (z^v) (Nat.mul_le_mul_right (t^u) (Nat.mul_le_mul_right (s^d) (Nat.mul_le_mul_right (r^c) (Nat.mul_le_mul_right (q^b) (Nat.mul_le_mul_right (p^a) hle))))))
  apply hcov8 y (by omega)
  dsimp only [y]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close6 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 1, true), (13, 1, false), (61, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 159) ∧ ys.length = 6 →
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
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, hx3e, _⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, hx4e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y5, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y6, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, hy4c, _, hy4p, _, hy4e, hy5c, _, hy5p, _, hy5e, hy6c, _, hy6p, _, hy6e, _⟩
  have h1e : x1.2 = 4 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have hn_eq : (([x1, x2, x3, x4] ++ [y1, y2, y3, y4, y5, y6]).map fun (p, e) => p ^ e).prod =
      405 * 13 ^ x3.2 * 61 ^ x4.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 * y5.1 ^ y5.2 * y6.1 ^ y6.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, h1e, h2e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x3.2 x4.2 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2 y4.1 y4.2 y5.1 y5.2 y6.1 y6.2
    hx3e hx4e
    hy1e hy2e hy3e hy4e hy5e hy6e
    hy1p hy2p hy3p hy4p hy5p hy6p
    (by omega) hy2c hy3c hy4c hy5c hy6c hbound hweird

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close5 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 4, true), (5, 1, true), (13, 1, false), (61, 1, false), (157, 1, true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 165) ∧ ys.length = 5 →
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
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, hx3e, _⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, hx4e, _⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, _, hx5e⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y5, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, hy4c, _, hy4p, _, hy4e, hy5c, _, hy5p, _, hy5e, _⟩
  have h1e : x1.2 = 4 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h5e : x5.2 = 1 := (hx5e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [y1, y2, y3, y4, y5]).map fun (p, e) => p ^ e).prod =
      405 * 13 ^ x3.2 * 61 ^ x4.2 * 157^1 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 * y5.1 ^ y5.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h5e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x3.2 x4.2 157 1 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2 y4.1 y4.2 y5.1 y5.2
    hx3e hx4e
    (by decide) hy1e hy2e hy3e hy4e hy5e
    (by norm_num) hy1p hy2p hy3p hy4p hy5p
    (by decide) (by omega) hy2c hy3c hy4c hy5c hbound hweird

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  exact ⟨ProofErdos470.close6, ProofErdos470.close5⟩
