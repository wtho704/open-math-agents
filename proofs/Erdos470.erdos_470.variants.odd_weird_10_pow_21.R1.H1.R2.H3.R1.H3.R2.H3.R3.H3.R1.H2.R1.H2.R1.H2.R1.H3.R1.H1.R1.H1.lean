import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- The divisors of 3315 cover [28,2705]. To increase the exponents
of 13 and 17, use small divisors for all residues and disjoint
multiples for the rest. Abundance bounds the next three primes.
For a very large final prime, the deficiency of the preceding
product places the excess in the interval already covered. -/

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
    (hcov : ∀ x, 28 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 28) (hU : 28 ≤ U) :
    ∀ x, 28 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 28 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 28 ≤ U) (hstep : 4 * p ≤ U - 28 + 1)
    (hcov : ∀ x, 28 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 28 → ∃ b', b' ≤ b ∧ b - b' ≤ 3 ∧ isSubsetSum A.divisors b') :
    ∀ x, 28 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 28 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 3 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 28
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 28) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 28 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 28) = p * b0 + (x - 28) % p := (Nat.div_add_mod (x - 28) p).symm
      have hmod : (x - 28) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 28 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 3 * p := by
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
    decide (last < d ∧ d ∣ A ∧ d + 28 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 28 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 28 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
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

private def starter : List ℕ := [1, 3, 5, 13, 15, 17, 39, 51, 65, 85]

private lemma small (x : ℕ) (h : x ≤ 266) (hi : 28 ≤ x ∨ x % 4 = 1 ∨ x % 12 = 6) :
    isSubsetSum starter.toFinset x := by
  have hcheck : allPow2 (fun t => !(decide (t ≤ 266 ∧ (28 ≤ t ∨ t % 4 = 1 ∨ t % 12 = 6))) ||
      (subsetMask starter).testBit t) 9 0 = true := by decide
  have hx := allPow2_sound _ 9 0 hcheck x (Nat.zero_le _) (by omega)
  apply subsetMask_sound starter (by decide)
  simpa [h, hi] using hx

private lemma start_mem (A : ℕ) (hA : 0 < A) (hd : 3315 ∣ A) :
    starter.toFinset ⊆ A.divisors := by
  have hs : ∀ z ∈ starter, z ∣ 3315 := by decide
  exact fun z hz => Nat.mem_divisors.mpr ⟨dvd_trans (hs z (List.mem_toFinset.mp hz)) hd, hA.ne'⟩

private lemma approx (A : ℕ) (hsub : starter.toFinset ⊆ A.divisors)
    (b : ℕ) (hb : b < 28) :
    ∃ k, k ≤ b ∧ b - k ≤ 3 ∧ isSubsetSum A.divisors k := by
  by_cases h : b = 0
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  refine ⟨1 + 4*((b-1)/4), by omega, by omega, isSubsetSum_mono hsub ?_⟩
  exact small _ (by omega) (Or.inr (Or.inl (by omega)))

private lemma full :
    ∀ x, 28 ≤ x → x ≤ 2705 → isSubsetSum (3315:ℕ).divisors x := by
  have hlast : ∀ z ∈ starter, z ≤ 171 := by decide
  exact steps_sound (by decide) [195,221,255,663,1105] 171 266 _
    (start_mem 3315 (by decide) (dvd_refl _))
    (fun z hz => hlast z (List.mem_toFinset.mp hz))
    (fun x hx hx' => small x hx' (Or.inl hx)) (by decide)

-- Small representatives avoid all multiples of the prime being lifted.
private def Residues (p : ℕ) (S : Finset ℕ) : Prop :=
  (∀ z ∈ S, z ∣ 3315 ∧ ¬ p ∣ z) ∧
  ∀ r, r < p → ∃ t, t ≤ 44 ∧ t % p = r ∧ isSubsetSum S t

private lemma residue_check (p : ℕ) (l : List ℕ) (hl : l.Nodup)
    (hd : ∀ z ∈ l, z ∣ 3315 ∧ ¬ p ∣ z)
    (hc : ∀ r ∈ List.range p, ∃ t ∈ List.range 45,
      t % p = r ∧ (subsetMask l).testBit t = true) : Residues p l.toFinset := by
  refine ⟨fun z hz => hd z (List.mem_toFinset.mp hz), ?_⟩
  intro r hr
  obtain ⟨t, ht, hmod, hm⟩ := hc r (List.mem_range.mpr hr)
  exact ⟨t, Nat.le_of_lt_succ (List.mem_range.mp ht), hmod, subsetMask_sound l hl t hm⟩

private lemma lift_more (A U p k : ℕ) (hA : 0 < A) (hd : 3315 ∣ A)
    (hu : 2705 ≤ U) (hp : 0 < p) (hp' : p ≤ 17)
    (S : Finset ℕ) (hr : Residues p S)
    (hc : ∀ x, 28 ≤ x → x ≤ U → isSubsetSum A.divisors x) :
    ∀ x, 28 ≤ x → x ≤ U * p^k → isSubsetSum (A*p^k).divisors x := by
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
    have hlo : 28 ≤ y := by
      by_contra! hh
      have := Nat.mul_le_mul hp' (show y ≤ 27 by omega)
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

private lemma initial (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) :
    let A := 15*13^e*17^f
    ∀ x, 28 ≤ x → x ≤ 2705*13^(e-1)*17^(f-1) → isSubsetSum A.divisors x := by
  have h13 := residue_check 13 [1,3,5,15,17,51,85] (by decide) (by decide) (by decide)
  have h17 := residue_check 17 [1,3,5,13,15,39,65] (by decide) (by decide) (by decide)
  have h₁ := lift_more 3315 2705 13 (e-1) (by decide) (dvd_refl _) le_rfl
    (by decide) (by decide) _ h13 full
  have h₂ := lift_more _ _ 17 (f-1) (by positivity) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_right 2705 (by positivity)) (by decide) (by decide) _ h17 h₁
  have h : 3315*13^(e-1)*17^(f-1) = 15*13^e*17^f := by
    have hu : 13^(e-1)*13 = 13^e := by rw [← pow_succ, Nat.sub_add_cancel he]
    have hv : 17^(f-1)*17 = 17^f := by rw [← pow_succ, Nat.sub_add_cancel hf]
    conv => rhs; rw [← hu, ← hv]
    ring
  rw [h] at h₂
  exact h₂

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

-- When the final prime is large compared with the prefix, the deficiency
-- is a positive multiple of six. The excess then falls in the old interval.
private lemma finish (D U z c : ℕ) (hD : 60000000 ≤ D) (hU : 81*D ≤ 100*U)
    (hodd : Odd D) (hd : 3315 ∣ D) (hs : 24 ∣ ArithmeticFunction.sigma 1 D)
    (hz : z.Prime) (hzl : 23 ≤ z) (hc : 1 ≤ c) (hcop : D.Coprime z)
    (hcov : ∀ x, 28 ≤ x → x ≤ U → isSubsetSum D.divisors x)
    (hbound : D*z^c < 10^21) (hw : (D*z^c).Weird)
    (hmin : ∀ x ∈ (D*z^c).properDivisors, x.Deficient) : False := by
  let n := D*z^c
  have hdp : 0 < D := by omega
  have hzp := hz.pos
  have hn : 0 < n := by dsimp only [n]; positivity
  have h₁ : (∑ i ∈ n.divisors, i) =
      ArithmeticFunction.sigma 1 D * ArithmeticFunction.sigma 1 (z^c) := by
    have he : (∑ i ∈ n.divisors, i) = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [he]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right c)
  have h24 : 24 ∣ (∑ i ∈ n.divisors, i) := by
    rw [h₁]
    exact dvd_mul_of_dvd_left hs _
  have h3 : 3 ∣ D := dvd_trans (by decide : 3 ∣ 3315) hd
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left h3 _
  have hon : Odd n := hodd.mul ((hz.odd_of_ne_two (by omega)).pow)
  obtain ⟨w, hw'⟩ := hon
  have hhi : 20*(∑ i ∈ n.divisors, i) ≤ 42*n :=
    upper D z c 21 hdp hz hc hcop (by decide) (by omega) hmin
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  have ha := properDivisors_sum_add n hn
  let y := (∑ i ∈ n.divisors, i) - 2*n
  have hy : y % 12 = 6 := by dsimp only [y]; omega
  have hsub : D.divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_right _ _)
  have hst := start_mem D hdp hd
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  by_cases hl : 28 ≤ y
  · by_cases hstep : 4*z ≤ U-28+1
    · have hh := prop_prime_pow D z c U hdp hz (hz.coprime_iff_not_dvd.mp hcop.symm)
        (by omega) hstep hcov (approx D hst)
      have hnu : 81*n ≤ 100*(U*z^c) := by
        simpa only [n, mul_assoc] using Nat.mul_le_mul_right (z^c) hU
      exact hh y hl (by dsimp only [y]; omega)
    have hbig : 10000000 ≤ z := by omega
    have hc1 : c = 1 := by
      by_contra! h
      apply hbound.not_ge
      apply le_trans (by decide : 10^21 ≤ 60000000*10000000^2)
      exact Nat.mul_le_mul hD (le_trans (Nat.pow_le_pow_left hbig _)
        (Nat.pow_le_pow_right hzp (by omega)))
    have hdef : ∑ i ∈ D.properDivisors, i < D :=
      hmin D (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
        lt_mul_of_one_lt_right hdp (one_lt_pow₀ hz.one_lt (by omega))⟩)
    have hdef' : ArithmeticFunction.sigma 1 D + 6 ≤ 2*D := by
      have h : ArithmeticFunction.sigma 1 D = (∑ i ∈ D.divisors, i) := by
        simp [ArithmeticFunction.sigma_apply]
      have ht := properDivisors_sum_add D hdp
      omega
    have he : ArithmeticFunction.sigma 1 (z^c) = z+1 := by
      rw [hc1, ArithmeticFunction.sigma_apply_prime_pow hz]
      simp [Finset.sum_range_succ, add_comm]
    have hnz : n = D*z := by simp [n, hc1]
    have h₂ : (∑ i ∈ n.divisors, i) ≤ 2*n+U := by
      rw [h₁, he, hnz]
      have h₃ : 2*D ≤ 6*z+U := by omega
      linarith only [hdef', Nat.mul_le_mul_right z hdef', h₃]
    exact isSubsetSum_mono hsub (hcov y hl (by dsimp only [y]; omega))
  · exact isSubsetSum_mono (hst.trans hsub)
      (small y (by omega) (Or.inr (Or.inr hy)))

private lemma base_aux (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) :
    let B := 15*13^e*17^f
    let U := 2705*13^(e-1)*17^(f-1)
    3315 ∣ B ∧ 81*B ≤ 100*U ∧ 24 ∣ ArithmeticFunction.sigma 1 B ∧
    (12*16) * ArithmeticFunction.sigma 1 B ≤ 24*13*17*(13^e*17^f) := by
  dsimp only
  have hu : 13^(e-1)*13 = 13^e := by rw [← pow_succ, Nat.sub_add_cancel he]
  have hv : 17^(f-1)*17 = 17^f := by rw [← pow_succ, Nat.sub_add_cancel hf]
  have h13 := refined 13 e 13 (by decide) (by decide) le_rfl
  have h17 := refined 17 f 17 (by decide) (by decide) le_rfl
  have hcp : (15*13^e).Coprime 17 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right f),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_right e (by decide : Nat.Coprime 15 13)),
    show ArithmeticFunction.sigma 1 15 = 24 by decide]
  refine ⟨?_, ?_, dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩
  · exact mul_dvd_mul (mul_dvd_mul_left _ (dvd_pow_self 13 (by omega : e ≠ 0)))
      (dvd_pow_self 17 (by omega : f ≠ 0))
  · rw [← hu, ← hv]
    linarith only [Nat.zero_le (13^(e-1)*17^(f-1))]
  · linarith only [Nat.mul_le_mul h13 h17]

set_option maxHeartbeats 1100000 in
private lemma solve (e f p1 a1 p2 a2 p3 a3 p4 a4 : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h2 : 29 ≤ p2)
    (hl1 : 23 ≤ p1) (hl2 : p1+2 ≤ p2) (hl3 : p2+2 ≤ p3)
    (hl4 : p3+2 ≤ p4)
    (hbound : 15 * 13^e * 17^f * p1^a1 * p2^a2 * p3^a3 * p4^a4 < 10^21)
    (hw : (15 * 13^e * 17^f * p1^a1 * p2^a2 * p3^a3 * p4^a4).Weird)
    (hmin : ∀ x ∈ (15 * 13^e * 17^f * p1^a1 * p2^a2 * p3^a3 * p4^a4).properDivisors, x.Deficient) : False := by
  let B := 15 * 13^e * 17^f
  let U := 2705*13^(e-1)*17^(f-1)
  let n := B * p1^a1 * p2^a2 * p3^a3 * p4^a4
  obtain ⟨hd,hscale,hmult,hb⟩ := base_aux e f he hf
  have hB : 0 < B := by dsimp only [B]; positivity
  have hu : 2705 ≤ U := by
    dsimp only [U]
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hb0 : 3315 ≤ B := Nat.le_of_dvd hB hd
  have hp1pos := hp1.pos
  have hpow1 : p1 ≤ p1^a1 := Nat.le_self_pow (by omega) _
  have hp2pos := hp2.pos
  have hpow2 : p2 ≤ p2^a2 := Nat.le_self_pow (by omega) _
  have hp3pos := hp3.pos
  have hpow3 : p3 ≤ p3^a3 := Nat.le_self_pow (by omega) _
  have hp4pos := hp4.pos
  have hpow4 : p4 ≤ p4^a4 := Nat.le_self_pow (by omega) _
  have cp1 : Nat.Coprime (B) p1 :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p1 3 hp1 (by decide) (by omega)).pow_left 1)
      ((cop p1 5 hp1 (by decide) (by omega)).pow_left 1))
      ((cop p1 13 hp1 (by decide) (by omega)).pow_left e))
      ((cop p1 17 hp1 (by decide) (by omega)).pow_left f))
  have cp2 : Nat.Coprime (B * p1^a1) p2 :=
    ((Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p2 3 hp2 (by decide) (by omega)).pow_left 1)
      ((cop p2 5 hp2 (by decide) (by omega)).pow_left 1))
      ((cop p2 13 hp2 (by decide) (by omega)).pow_left e))
      ((cop p2 17 hp2 (by decide) (by omega)).pow_left f)).mul_left
      ((cop p2 p1 hp2 hp1pos (by omega)).pow_left a1))
  have cp3 : Nat.Coprime (B * p1^a1 * p2^a2) p3 :=
    (((Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p3 3 hp3 (by decide) (by omega)).pow_left 1)
      ((cop p3 5 hp3 (by decide) (by omega)).pow_left 1))
      ((cop p3 13 hp3 (by decide) (by omega)).pow_left e))
      ((cop p3 17 hp3 (by decide) (by omega)).pow_left f)).mul_left
      ((cop p3 p1 hp3 hp1pos (by omega)).pow_left a1)).mul_left
      ((cop p3 p2 hp3 hp2pos (by omega)).pow_left a2))
  have cp4 : Nat.Coprime (B * p1^a1 * p2^a2 * p3^a3) p4 :=
    ((((Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p4 3 hp4 (by decide) (by omega)).pow_left 1)
      ((cop p4 5 hp4 (by decide) (by omega)).pow_left 1))
      ((cop p4 13 hp4 (by decide) (by omega)).pow_left e))
      ((cop p4 17 hp4 (by decide) (by omega)).pow_left f)).mul_left
      ((cop p4 p1 hp4 hp1pos (by omega)).pow_left a1)).mul_left
      ((cop p4 p2 hp4 hp2pos (by omega)).pow_left a2)).mul_left
      ((cop p4 p3 hp4 hp3pos (by omega)).pow_left a3))
  have hn : 0 < n := by dsimp only [n]; positivity
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  have heq : ArithmeticFunction.sigma 1 (B * p1^a1 * p2^a2 * p3^a3) =
      ArithmeticFunction.sigma 1 B * (ArithmeticFunction.sigma 1 (p1^a1) * ArithmeticFunction.sigma 1 (p2^a2) * ArithmeticFunction.sigma 1 (p3^a3)) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp3.pow_right a3),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp2.pow_right a2),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp1.pow_right a1)]
    simp only [mul_assoc]
  have hgt : 2*n < ArithmeticFunction.sigma 1 B * (ArithmeticFunction.sigma 1 (p1^a1) * ArithmeticFunction.sigma 1 (p2^a2) * ArithmeticFunction.sigma 1 (p3^a3) * ArithmeticFunction.sigma 1 (p4^a4)) := by
    have ht : 2*n < ArithmeticFunction.sigma 1 n := by
      simp only [ArithmeticFunction.sigma_apply, pow_one,
        Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    unfold n at ht
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cp4.pow_right a4),
      heq] at ht
    simpa only [n, mul_assoc] using ht
  have hu1 : p1 ≤ 240 := by
    by_contra! h
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb
      (refined p1 a1 241 (by decide) hp1 (by omega)))
      (refined p2 a2 241 (by decide) hp2 (by omega)))
      (refined p3 a3 241 (by decide) hp3 (by omega)))
      (refined p4 a4 241 (by decide) hp4 (by omega)))
    have hpos : 0 ≤ 13^e * 17^f * p1^a1 * p2^a2 * p3^a3 * p4^a4 := Nat.zero_le _
    dsimp only [n,B] at hgt
    linarith only [hgt,hm,hpos]
  have hu2 : p2 ≤ 1000 := by
    by_contra! h
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb
      (refined p1 a1 23 (by decide) hp1 (by omega)))
      (refined p2 a2 1001 (by decide) hp2 (by omega)))
      (refined p3 a3 1001 (by decide) hp3 (by omega)))
      (refined p4 a4 1001 (by decide) hp4 (by omega)))
    have hpos : 0 ≤ 13^e * 17^f * p1^a1 * p2^a2 * p3^a3 * p4^a4 := Nat.zero_le _
    dsimp only [n,B] at hgt
    linarith only [hgt,hm,hpos]
  have hu3 : p3 ≤ 3000 := by
    by_contra! h
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb
      (refined p1 a1 23 (by decide) hp1 (by omega)))
      (refined p2 a2 29 (by decide) hp2 (by omega)))
      (refined p3 a3 3001 (by decide) hp3 (by omega)))
      (refined p4 a4 3001 (by decide) hp4 (by omega)))
    have hpos : 0 ≤ 13^e * 17^f * p1^a1 * p2^a2 * p3^a3 * p4^a4 := Nat.zero_le _
    dsimp only [n,B] at hgt
    linarith only [hgt,hm,hpos]
  have hsize : 60000000 ≤ B * p1^a1 * p2^a2 * p3^a3 := by
    apply le_trans (by decide : 60000000 ≤ 3315*23*29*31)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb0 (by omega)) (by omega)) (by omega)
  have hstart := start_mem B hB hd
  have hdiv1 := Nat.divisors_subset_of_dvd (show B * p1^a1 ≠ 0 by positivity)
    (dvd_mul_right (B) (p1^a1))
  have hst1 := hstart.trans hdiv1
  have hcov1 := prop_prime_pow (B) p1 a1 (U)
    (by positivity) hp1 (hp1.coprime_iff_not_dvd.mp cp1.symm) (by omega) (by omega)
    (initial e f he hf) (approx _ hstart)
  have hu := Nat.mul_le_mul hu (by omega : 23 ≤ p1^a1)
  have hdiv2 := Nat.divisors_subset_of_dvd (show B * p1^a1 * p2^a2 ≠ 0 by positivity)
    (dvd_mul_right (B * p1^a1) (p2^a2))
  have hst2 := hst1.trans hdiv2
  have hcov2 := prop_prime_pow (B * p1^a1) p2 a2 (U * p1^a1)
    (by positivity) hp2 (hp2.coprime_iff_not_dvd.mp cp2.symm) (by omega) (by omega)
    hcov1 (approx _ hst1)
  have hu := Nat.mul_le_mul hu (by omega : 29 ≤ p2^a2)
  have hdiv3 := Nat.divisors_subset_of_dvd (show B * p1^a1 * p2^a2 * p3^a3 ≠ 0 by positivity)
    (dvd_mul_right (B * p1^a1 * p2^a2) (p3^a3))
  have hst3 := hst2.trans hdiv3
  have hcov3 := prop_prime_pow (B * p1^a1 * p2^a2) p3 a3 (U * p1^a1 * p2^a2)
    (by positivity) hp3 (hp3.coprime_iff_not_dvd.mp cp3.symm) (by omega) (by omega)
    hcov2 (approx _ hst2)
  have hratio : 81*(B * p1^a1 * p2^a2 * p3^a3) ≤ 100*(U * p1^a1 * p2^a2 * p3^a3) := by
    simpa only [B, U, mul_assoc] using (Nat.mul_le_mul_right (p3^a3) (Nat.mul_le_mul_right (p2^a2) (Nat.mul_le_mul_right (p1^a1) hscale)))
  have h24 : 24 ∣ ArithmeticFunction.sigma 1 (B * p1^a1 * p2^a2 * p3^a3) := by
    rw [heq]
    exact dvd_mul_of_dvd_left hmult _
  have ho : Odd (B * p1^a1 * p2^a2 * p3^a3) := ((((show Odd B from ((by decide : Odd 15).mul ((by decide : Odd 13).pow)).mul ((by decide : Odd 17).pow)).mul (hp1.odd_of_ne_two (by omega)).pow).mul (hp2.odd_of_ne_two (by omega)).pow).mul (hp3.odd_of_ne_two (by omega)).pow)
  exact finish _ _ p4 a4 hsize hratio ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd (p1^a1)) (p2^a2)) (p3^a3))
    h24 hp4 (by omega) ha4 cp4 hcov3 hbound hw hmin

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (13, 1, false), (17, 1, false), (23, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 29) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird hmin
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, hx3e, _⟩, hxs⟩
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
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
      15 * 13 ^ x3.2 * 17 ^ x4.2 * 23 ^ x5.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e]
    ring
  rw [hn_eq] at hbound hweird hmin
  exact solve x3.2 x4.2 23 x5.2 y1.1 y1.2 y2.1 y2.2 y3.1 y3.2
    hx3e hx4e hx5e hy1e hy2e hy3e
    (by norm_num) hy1p hy2p hy3p (le_trans (by decide) hy1c)
    (by decide) (le_trans (by decide) hy1c) hy2c hy3c hbound hweird hmin

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro _
  exact ProofErdos470.close_case
