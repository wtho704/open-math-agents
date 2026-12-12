import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Exclude an odd weird number by representing the excess of the divisor
sum over twice the number. Small exponents force divisibility of the
excess. For large exponents, the size bound and AM-GM put the excess
inside an interval of attainable sums. -/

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
    (hcov : ∀ x, 27 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 27) (hU : 27 ≤ U) :
    ∀ x, 27 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 27 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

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
    decide (last < d ∧ d ∣ A ∧ d + 27 ≤ u) && checkSteps A goal ds d (u+d)

private lemma steps_sound {A goal : ℕ} (hA : 0 < A)
    (ds : List ℕ) (last u : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ A.divisors) (hlast : ∀ z ∈ S, z ≤ last)
    (hcov : ∀ x, 27 ≤ x → x ≤ u → isSubsetSum S x)
    (hc : checkSteps A goal ds last u = true) :
    ∀ x, 27 ≤ x → x ≤ goal → isSubsetSum A.divisors x := by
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



private def Covered (A : ℕ) : Prop :=
  ∃ U, A ≤ 2*U ∧ ∀ x, 27 ≤ x → x ≤ U → isSubsetSum A.divisors x

-- Check the first 128 sums above the cutoff. The remaining divisors
-- extend this interval by overlap.
private def initial : List ℕ := [1, 3, 7, 9, 11, 21, 23, 33, 63, 69, 77]

set_option maxHeartbeats 2000000 in
private lemma start : Covered 15939 := by
  refine ⟨7970, by decide, ?_⟩
  refine steps_sound (by decide) [99, 161, 207, 231, 253, 483, 693, 759, 1449, 1771, 2277]
    77 154 initial.toFinset ?_ (by decide) ?_ (by decide)
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(show ∀ a ∈ initial.toFinset, a ∣ 15939 by decide) d hd, by decide⟩
  · intro x hx hx'
    apply subsetMask_sound _ (by decide)
    exact allPow2_sound (fun i => (subsetMask initial).testBit i) 7 27 (by decide)
      x hx (by omega)

-- Separate a small residue representative, then use multiples of p
-- for the rest of the sum. This also handles primes already dividing A.
private def Residues (A p T : ℕ) (S : Finset ℕ) : Prop :=
  (∀ z ∈ S, z ∣ A ∧ ¬ p ∣ z) ∧
  ∀ r, r < p → ∃ t, t ≤ T ∧ t % p = r ∧ isSubsetSum S t

private lemma lift_more (A U p k T : ℕ) (hA : 0 < A)
    (hu : 26*p + T ≤ U) (hp : 0 < p)
    (S : Finset ℕ) (hr : Residues A p T S)
    (hc : ∀ x, 27 ≤ x → x ≤ U → isSubsetSum A.divisors x) :
    ∀ x, 27 ≤ x → x ≤ U * p^k → isSubsetSum (A*p^k).divisors x := by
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
    have hlo : 27 ≤ y := by
      by_contra! hh
      have := Nat.mul_le_mul_left p (show y ≤ 26 by omega)
      rw [mul_comm p 26] at this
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
        exact Nat.mem_divisors.mpr ⟨dvd_trans (hr.1 _ hz).1
          (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)), hpos.ne'⟩
      · intro z hz
        obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hz
        refine Nat.mem_divisors.mpr ⟨?_, hpos.ne'⟩
        rw [mul_comm (A*p^k)]
        exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hu')
    rw [show x = t + p*y by omega]
    exact isSubsetSum_mono hsub
      (isSubsetSum_add_disj dis hs (isSubsetSum_image_mul hp (ih y hlo hhi)))

private lemma grow {A B p T : ℕ} (k : ℕ) (hA : 0 < A) (hd : B ∣ A)
    (hp : 0 < p) (hs : 2*(26*p+T) ≤ A) (h : Covered A)
    (S : Finset ℕ) (hr : Residues B p T S) : Covered (A*p^k) := by
  obtain ⟨U, hU, hc⟩ := h
  refine ⟨U*p^k, by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hU,
    lift_more A U p k T hA (by omega) hp S ⟨?_,hr.2⟩ hc⟩
  exact fun z hz => ⟨dvd_trans (hr.1 z hz).1 hd, (hr.1 z hz).2⟩

private lemma grow_new {A p : ℕ} (k : ℕ) (hp : 14 ≤ p)
    (hs : 58*p ≤ A) (hcop : A.Coprime p) (h : Covered A) : Covered (A*p^k) := by
  apply grow (T := 3*p) k (by omega) (dvd_refl A) (by omega) (by omega) h A.divisors
  constructor
  · intro z hz
    have hd := Nat.dvd_of_mem_divisors hz
    exact ⟨hd, fun hdz => (by omega : p ≠ 1) (Nat.eq_one_of_dvd_coprimes hcop
      (dvd_trans hdz hd) (dvd_refl _))⟩
  · obtain ⟨U,hU,hc⟩ := h
    intro r hr
    exact ⟨r+p*2,by omega,by simp [Nat.mod_eq_of_lt hr],hc _ (by omega) (by omega)⟩

private def small : List ℕ := [1,3,7,9,11,21,33,63]

private lemma small_sum {n x : ℕ} (hn : 0 < n) (hd : 693 ∣ n)
    (hx : x < 27) (h : 7 ∣ x ∨ 9 ∣ x) : isSubsetSum n.divisors x := by
  apply isSubsetSum_mono (S := small.toFinset)
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨dvd_trans
      ((show ∀ d ∈ small.toFinset, d ∣ 693 by decide) z hz) hd, hn.ne'⟩
  · apply subsetMask_sound _ (by decide)
    have hx' : x = 0 ∨ x = 7 ∨ x = 9 ∨ x = 14 ∨ x = 21 ∨ x = 18 := by omega
    rcases hx' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma digits11 : Residues 693 11 65 [1, 3, 7, 9, 21].toFinset := by
  refine ⟨by decide, ?_⟩
  intro r hr
  interval_cases r
  · exact ⟨0, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨1, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨13, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨3, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨4, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨16, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨17, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨7, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨8, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨9, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩
  · exact ⟨10, by decide, by decide, subsetMask_sound _ (by decide) _ (by decide)⟩


private lemma digits23 : Residues 693 23 65 small.toFinset := by
  refine ⟨by decide, ?_⟩
  intro r hr
  have hc : ∀ x, 27 ≤ x → x < 59 → isSubsetSum small.toFinset x := by
    intro x hx hx'
    exact subsetMask_sound _ (by decide) x
      (allPow2_sound (fun i => (subsetMask small).testBit i) 5 27 (by decide) x hx hx')
  by_cases h : r < 4
  · exact ⟨r+46,by omega,by omega,hc _ (by omega) (by omega)⟩
  · exact ⟨r+23,by omega,by omega,hc _ (by omega) (by omega)⟩

-- All quantities in the mean inequality are natural numbers.
private lemma am_two (x y : ℕ) : 2^2*(x*y) ≤ (x+y)^2 := by
  zify
  nlinarith only [sq_nonneg ((x:ℤ)-y)]

private lemma am_double {k x y a b : ℕ} (ha : k^k*a ≤ x^k) (hb : k^k*b ≤ y^k) :
    (2*k)^(2*k)*(a*b) ≤ (x+y)^(2*k) := by
  calc
    _ = (2^2)^k*((k^k*a)*(k^k*b)) := by
      rw [mul_pow, pow_mul, two_mul k, pow_add]
      ac_rfl
    _ ≤ (2^2)^k*(x^k*y^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = (2^2*(x*y))^k := by rw [mul_pow, mul_pow]
    _ ≤ ((x+y)^2)^k := Nat.pow_le_pow_left (am_two x y) _
    _ = _ := by rw [pow_mul]

private lemma am_four (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  rw [mul_assoc (a*b), add_assoc (a+b)]
  exact am_double (am_two a b) (am_two c d)

private lemma sig_lower (p e b : ℕ) (hp : p.Prime) (he : b ≤ e) :
    ArithmeticFunction.sigma 1 (p^b) * p^e ≤ p^b * ArithmeticFunction.sigma 1 (p^e) := by
  induction e, he using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ e he ih =>
    have hnext : ArithmeticFunction.sigma 1 (p^(e+1)) =
        p * ArithmeticFunction.sigma 1 (p^e) + 1 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hp,
        ArithmeticFunction.sigma_apply_prime_pow hp]
      simp only [mul_one]
      rw [Finset.sum_range_succ']
      simp only [pow_succ', pow_zero, Finset.mul_sum]
    rw [hnext, pow_succ]
    linarith only [Nat.mul_le_mul_right p ih, Nat.zero_le (p^b)]

private lemma combine {a b x y c d u v : ℕ} (h₁ : a*x ≤ b*y) (h₂ : c*u ≤ d*v) :
    (a*c)*(x*u) ≤ (b*d)*(y*v) := by
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]
  exact Nat.mul_le_mul h₁ h₂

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


-- Bound the sum of the products obtained by omitting one prime.
set_option maxHeartbeats 3000000 in
private lemma factors (g : ℕ) (p q r s : ℕ) (h : p*q*r*s ≤ g^4) :
    (g+4)*(p*q*r*s) ≤ g*((p+1)*(q+1)*(r+1)*(s+1)) := by
  have hc : (4*(p*q*r*s))^4 ≤ (g*(p*q*r+p*q*s+p*r*s+q*r*s))^4 := by
    calc
      (4*(p*q*r*s))^4 = (p*q*r*s)*(4^4*((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s))) := by ring
      _ ≤ g^4*(p*q*r+p*q*s+p*r*s+q*r*s)^4 := Nat.mul_le_mul h (am_four _ _ _ _)
      _ = _ := by rw [mul_pow]
  have hl : 4*(p*q*r*s) ≤ g*(p*q*r+p*q*s+p*r*s+q*r*s) :=
    le_of_not_gt fun hgt => hc.not_gt (Nat.pow_lt_pow_left hgt (by decide))
  have hsum : p*q*r*s + (p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    linarith only [Nat.zero_le (p),
    Nat.zero_le (q),
    Nat.zero_le (r),
    Nat.zero_le (s),
    Nat.zero_le (p*q),
    Nat.zero_le (p*r),
    Nat.zero_le (p*s),
    Nat.zero_le (q*r),
    Nat.zero_le (q*s),
    Nat.zero_le (r*s)]
  linarith only [hl, Nat.mul_le_mul_left g hsum]

set_option maxHeartbeats 2000000 in
private lemma tail_lower (g : ℕ) (p q r s i j k u : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hu : 1 ≤ u) (hl : p*q*r*s ≤ g^4) :
    (g+4)*(p^i*q^j*r^k*s^u) ≤ g*((ArithmeticFunction.sigma 1 (p^i))*(ArithmeticFunction.sigma 1 (q^j))*(ArithmeticFunction.sigma 1 (r^k))*(ArithmeticFunction.sigma 1 (s^u))) := by
  have hm := (combine (combine (combine (sigma_low _ _ hp hi)
      (sigma_low _ _ hq hj))
      (sigma_low _ _ hr hk))
      (sigma_low _ _ hs hu))
  have h₁ := Nat.mul_le_mul_right (p^i*q^j*r^k*s^u) (factors g p q r s hl)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p*q*r*s from (mul_pos (mul_pos (mul_pos hp.pos
      hq.pos)
      hr.pos)
      hs.pos))
  linarith only [Nat.mul_le_mul_left g hm, h₁]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma solve (c d e f p q r s i j k u : ℕ)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hu : 1 ≤ u)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hlp : 75 ≤ p) (hlq : p+2 ≤ q) (hlr : q+2 ≤ r) (hls : r+2 ≤ s)
    (hbound : 3^2*7^1*11^c*23^d*29^e*73^f*p^i*q^j*r^k*s^u < 10^21)
    (hw : Nat.Weird (3^2*7^1*11^c*23^d*29^e*73^f*p^i*q^j*r^k*s^u)) : False := by
  let n := 3^2*7^1*11^c*23^d*29^e*73^f*p^i*q^j*r^k*s^u
  change n < 10^21 at hbound
  change n.Weird at hw
  have hpre : 33742863 ≤ 3^2*7^1*11^c*23^d*29^e*73^f :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^2))
      (Nat.le_refl (7^1)))
      (Nat.pow_le_pow_right (by decide : 0 < 11) (show 1 ≤ c by omega)))
      (Nat.pow_le_pow_right (by decide : 0 < 23) (show 1 ≤ d by omega)))
      (Nat.pow_le_pow_right (by decide : 0 < 29) (show 1 ≤ e by omega)))
      (Nat.pow_le_pow_right (by decide : 0 < 73) (show 1 ≤ f by omega)))
  have hpe : p ≤ p^i := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hi
  have hqe : q ≤ q^j := by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hj
  have hre : r ≤ r^k := by simpa only [pow_one] using Nat.pow_le_pow_right hr.pos hk
  have hse : s ≤ s^u := by simpa only [pow_one] using Nat.pow_le_pow_right hs.pos hu
  have hboundp : p < 2334 := by
    by_contra! hh
    have ht : 1001348693435034928368 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 2334 ≤ p^i by omega))
      (show 2334 ≤ q^j by omega))
      (show 2334 ≤ r^k by omega))
      (show 2334 ≤ s^u by omega))
    omega
  have hboundq : q < 7339 := by
    by_contra! hh
    have ht : 1000354327309554299775 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 75 ≤ p^i by omega))
      (show 7339 ≤ q^j by omega))
      (show 7339 ≤ r^k by omega))
      (show 7339 ≤ s^u by omega))
    omega
  have hboundr : r < 72586 := by
    by_contra! hh
    have ht : 1000023450230107957500 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 75 ≤ p^i by omega))
      (show 75 ≤ q^j by omega))
      (show 72586 ≤ r^k by omega))
      (show 72586 ≤ s^u by omega))
    omega
  have hbounds : s < 70248052 := by
    by_contra! hh
    have ht : 1000000010244182062500 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 75 ≤ p^i by omega))
      (show 75 ≤ q^j by omega))
      (show 75 ≤ r^k by omega))
      (show 70248052 ≤ s^u by omega))
    omega
  have hn : 0 < n := by
    unfold n
    exact (mul_pos (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by decide : 0 < 33742863) hpre)
      (pow_pos hp.pos i))
      (pow_pos hq.pos j))
      (pow_pos hr.pos k))
      (pow_pos hs.pos u))
  have cop7 : (3^2).Coprime 7 :=
    ((by decide : Nat.Coprime 3 7).pow_left 2)
  have cop11 : (3^2*7^1).Coprime 11 :=
    (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 11).pow_left 2)
      ((by decide : Nat.Coprime 7 11).pow_left 1))
  have cop23 : (3^2*7^1*11^c).Coprime 23 :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 23).pow_left 2)
      ((by decide : Nat.Coprime 7 23).pow_left 1))
      ((by decide : Nat.Coprime 11 23).pow_left c))
  have cop29 : (3^2*7^1*11^c*23^d).Coprime 29 :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 29).pow_left 2)
      ((by decide : Nat.Coprime 7 29).pow_left 1))
      ((by decide : Nat.Coprime 11 29).pow_left c))
      ((by decide : Nat.Coprime 23 29).pow_left d))
  have cop73 : (3^2*7^1*11^c*23^d*29^e).Coprime 73 :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 73).pow_left 2)
      ((by decide : Nat.Coprime 7 73).pow_left 1))
      ((by decide : Nat.Coprime 11 73).pow_left c))
      ((by decide : Nat.Coprime 23 73).pow_left d))
      ((by decide : Nat.Coprime 29 73).pow_left e))
  have copp : (3^2*7^1*11^c*23^d*29^e*73^f).Coprime p :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p 3 hp (by omega) (by omega)).pow_left 2)
      ((cop p 7 hp (by omega) (by omega)).pow_left 1))
      ((cop p 11 hp (by omega) (by omega)).pow_left c))
      ((cop p 23 hp (by omega) (by omega)).pow_left d))
      ((cop p 29 hp (by omega) (by omega)).pow_left e))
      ((cop p 73 hp (by omega) (by omega)).pow_left f))
  have copq : (3^2*7^1*11^c*23^d*29^e*73^f*p^i).Coprime q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop q 3 hq (by omega) (by omega)).pow_left 2)
      ((cop q 7 hq (by omega) (by omega)).pow_left 1))
      ((cop q 11 hq (by omega) (by omega)).pow_left c))
      ((cop q 23 hq (by omega) (by omega)).pow_left d))
      ((cop q 29 hq (by omega) (by omega)).pow_left e))
      ((cop q 73 hq (by omega) (by omega)).pow_left f))
      ((cop q p hq (by omega) (by omega)).pow_left i))
  have copr : (3^2*7^1*11^c*23^d*29^e*73^f*p^i*q^j).Coprime r :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop r 3 hr (by omega) (by omega)).pow_left 2)
      ((cop r 7 hr (by omega) (by omega)).pow_left 1))
      ((cop r 11 hr (by omega) (by omega)).pow_left c))
      ((cop r 23 hr (by omega) (by omega)).pow_left d))
      ((cop r 29 hr (by omega) (by omega)).pow_left e))
      ((cop r 73 hr (by omega) (by omega)).pow_left f))
      ((cop r p hr (by omega) (by omega)).pow_left i))
      ((cop r q hr (by omega) (by omega)).pow_left j))
  have cops : (3^2*7^1*11^c*23^d*29^e*73^f*p^i*q^j*r^k).Coprime s :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop s 3 hs (by omega) (by omega)).pow_left 2)
      ((cop s 7 hs (by omega) (by omega)).pow_left 1))
      ((cop s 11 hs (by omega) (by omega)).pow_left c))
      ((cop s 23 hs (by omega) (by omega)).pow_left d))
      ((cop s 29 hs (by omega) (by omega)).pow_left e))
      ((cop s 73 hs (by omega) (by omega)).pow_left f))
      ((cop s p hs (by omega) (by omega)).pow_left i))
      ((cop s q hs (by omega) (by omega)).pow_left j))
      ((cop s r hs (by omega) (by omega)).pow_left k))
  have heq : (∑ i ∈ n.divisors, i) = (ArithmeticFunction.sigma 1 (3^2))*(ArithmeticFunction.sigma 1 (7^1))*(ArithmeticFunction.sigma 1 (11^c))*(ArithmeticFunction.sigma 1 (23^d))*(ArithmeticFunction.sigma 1 (29^e))*(ArithmeticFunction.sigma 1 (73^f))*(ArithmeticFunction.sigma 1 (p^i))*(ArithmeticFunction.sigma 1 (q^j))*(ArithmeticFunction.sigma 1 (r^k))*(ArithmeticFunction.sigma 1 (s^u)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cops.pow_right u),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (copr.pow_right k),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (copq.pow_right j),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (copp.pow_right i),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop73.pow_right f),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop29.pow_right e),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop23.pow_right d),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop11.pow_right c),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop7.pow_right 1)]
  have hsum : 2 * (∑ i ∈ n.divisors, i) ≤ 5 * n := by
    have hu : 159595754250240 * (∑ i ∈ n.divisors, i) ≤ 355881758203125 * n := by
      rw [heq]
      exact (combine (combine (combine (combine (combine (combine (combine (combine (combine (refined 3 2 3 (by decide) (by decide) (by decide))
      (refined 7 1 7 (by decide) (by decide) (by decide)))
      (refined 11 c 11 (by decide) (by decide) (by decide)))
      (refined 23 d 23 (by decide) (by decide) (by decide)))
      (refined 29 e 29 (by decide) (by decide) (by decide)))
      (refined 73 f 73 (by decide) (by decide) (by decide)))
      (refined p i 75 (by decide) hp (by omega)))
      (refined q j 75 (by decide) hq (by omega)))
      (refined r k 75 (by decide) hr (by omega)))
      (refined s u 75 (by decide) hs (by omega)))
    omega
  have hb : 3^2*7^1*11^c*23^d = 15939*11^(c-1)*23^(d-1) := by
    have h11 : 11^c = 11*11^(c-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have h23 : 23^d = 23*23^(d-1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [h11,h23]
    ring
  have hbase : 693 ∣ 3^2*7^1*11^c*23^d := by
    rw [hb]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 693 ∣ 15939) _) _
  have hd : 693 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hbase) _) _) _) _) _) _
  have cv23 : Covered (3^2*7^1*11^c*23^d) := by
    rw [hb]
    have h11 := grow (c-1) (by decide : 0 < 15939) (by decide : 693 ∣ 15939)
      (by decide) (by decide) start _ digits11
    exact grow (d-1) (by positivity) (dvd_mul_of_dvd_left (by decide : 693 ∣ 15939) _)
      (by decide) (le_trans (by decide : 2*(26*23+65) ≤ 15939)
        (Nat.le_mul_of_pos_right _ (by positivity))) h11 _ digits23
  have cv29 := grow_new e (by omega : 14 ≤ 29) (le_trans (by decide : 58*29 ≤ 15939) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^2))
      (Nat.le_refl (7^1)))
      (Nat.pow_le_pow_right (by decide : 0 < 11) (show 1 ≤ c by omega)))
      (Nat.pow_le_pow_right (by decide : 0 < 23) (show 1 ≤ d by omega)))) cop29 cv23
  have cv73 := grow_new f (by omega : 14 ≤ 73) (le_trans (by decide : 58*73 ≤ 462231) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^2))
      (Nat.le_refl (7^1)))
      (Nat.pow_le_pow_right (by decide : 0 < 11) (show 1 ≤ c by omega)))
      (Nat.pow_le_pow_right (by decide : 0 < 23) (show 1 ≤ d by omega)))
      (Nat.pow_le_pow_right (by decide : 0 < 29) (show 1 ≤ e by omega)))) cop73 cv29
  have cvp := grow_new i (by omega : 14 ≤ p) (by omega) copp cv73
  have cvq := grow_new j (by omega : 14 ≤ q) (le_trans (by omega : 58*q ≤ 2530714725) (Nat.mul_le_mul hpre
      (show 75 ≤ p^i by omega))) copq cvp
  have cvr := grow_new k (by omega : 14 ≤ r) (le_trans (by omega : 58*r ≤ 189803604375) (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 75 ≤ p^i by omega))
      (show 75 ≤ q^j by omega))) copr cvq
  have cvs := grow_new u (by omega : 14 ≤ s) (le_trans (by omega : 58*s ≤ 14235270328125) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 75 ≤ p^i by omega))
      (show 75 ≤ q^j by omega))
      (show 75 ≤ r^k by omega))) cops cvr
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  let x := (∑ i ∈ n.divisors, i) - 2*n
  change isSubsetSum n.divisors x
  by_cases hx : 27 ≤ x
  · obtain ⟨U,hU,hc⟩ := cvs
    change n ≤ 2*U at hU
    exact hc _ hx (by unfold x; omega)
  apply small_sum hn hd (by omega)
  by_cases hxd1 : d = 1
  · by_cases hxc1 : c = 1
    · right
      apply Nat.dvd_sub _ (dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 693) hd) 2)
      rw [heq]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_right (show 3 ∣ (ArithmeticFunction.sigma 1 (11^c)) by
          rw [hxc1, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 11)]
          decide) ((ArithmeticFunction.sigma 1 (3^2))*(ArithmeticFunction.sigma 1 (7^1)))) (show 3 ∣ (ArithmeticFunction.sigma 1 (23^d)) by
          rw [hxd1, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
          decide)) _) _) _) _) _) _)
    by_cases hxe1 : e = 1
    · right
      apply Nat.dvd_sub _ (dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 693) hd) 2)
      rw [heq]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_right (show 3 ∣ (ArithmeticFunction.sigma 1 (23^d)) by
          rw [hxd1, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
          decide) ((ArithmeticFunction.sigma 1 (3^2))*(ArithmeticFunction.sigma 1 (7^1))*(ArithmeticFunction.sigma 1 (11^c)))) (show 3 ∣ (ArithmeticFunction.sigma 1 (29^e)) by
          rw [hxe1, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 29)]
          decide)) _) _) _) _) _)
    have hpre' : 10763973297 ≤ 3^2*7^1*11^c*23^d*29^e*73^f :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^2))
          (Nat.le_refl (7^1)))
          (Nat.pow_le_pow_right (by decide : 0 < 11) (show 2 ≤ c by omega)))
          (Nat.pow_le_pow_right (by decide : 0 < 23) (show 1 ≤ d by omega)))
          (Nat.pow_le_pow_right (by decide : 0 < 29) (show 2 ≤ e by omega)))
          (Nat.pow_le_pow_right (by decide : 0 < 73) (show 1 ≤ f by omega)))
    have hmprod : 10763973297*(p*q*r*s) ≤ n := by
      simp only [← mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre'
          hpe)
          hqe)
          hre)
          hse)
    have hn' : 10763973297 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by
      exact (mul_pos (mul_pos (mul_pos hp.pos
          hq.pos)
          hr.pos)
          hs.pos) : 0 < p*q*r*s)) hmprod
    have htail := tail_lower 553 p q r s i j k u hp hq hr hs hi hj hk hu (by omega)
    have lb3 : 13*3^2 ≤ 9*(ArithmeticFunction.sigma 1 (3^2)) := by
      rw [show ArithmeticFunction.sigma 1 (3^2) = 13 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 3)]
          decide]
      decide
    have lb7 : 8*7^1 ≤ 7*(ArithmeticFunction.sigma 1 (7^1)) := by
      rw [show ArithmeticFunction.sigma 1 (7^1) = 8 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 7)]
          decide]
      decide
    have lb11 : 133*11^c ≤ 121*(ArithmeticFunction.sigma 1 (11^c)) := by
      have h := sig_lower 11 c 2 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (11^2) = 133 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 11)]
          decide] at h
      exact h
    have lb23 : 24*23^d ≤ 23*(ArithmeticFunction.sigma 1 (23^d)) := by
      have h := sig_lower 23 d 1 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (23^1) = 24 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
          decide] at h
      exact h
    have lb29 : 871*29^e ≤ 841*(ArithmeticFunction.sigma 1 (29^e)) := by
      have h := sig_lower 29 e 2 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (29^2) = 871 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 29)]
          decide] at h
      exact h
    have lb73 : 74*73^f ≤ 73*(ArithmeticFunction.sigma 1 (73^f)) := by
      have h := sig_lower 73 f 1 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (73^1) = 74 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 73)]
          decide] at h
      exact h
    have low : 11917942667904 * n ≤ 5952477233241 * (∑ i ∈ n.divisors, i) := by
      rw [heq]
      have hh := combine (combine (combine (combine (combine (combine lb3
          lb7)
          lb11)
          lb23)
          lb29)
          lb73) htail
      unfold n
      simp only [← mul_assoc] at hh ⊢
      exact hh
    unfold x at hx
    omega
  by_cases hxe1 : e = 1
  · by_cases hxc1 : c = 1
    · right
      apply Nat.dvd_sub _ (dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 693) hd) 2)
      rw [heq]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 3 ∣ (ArithmeticFunction.sigma 1 (11^c)) by
          rw [hxc1, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 11)]
          decide) ((ArithmeticFunction.sigma 1 (3^2))*(ArithmeticFunction.sigma 1 (7^1)))) _) (show 3 ∣ (ArithmeticFunction.sigma 1 (29^e)) by
          rw [hxe1, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 29)]
          decide)) _) _) _) _) _)
    have hpre' : 8536944339 ≤ 3^2*7^1*11^c*23^d*29^e*73^f :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^2))
          (Nat.le_refl (7^1)))
          (Nat.pow_le_pow_right (by decide : 0 < 11) (show 2 ≤ c by omega)))
          (Nat.pow_le_pow_right (by decide : 0 < 23) (show 2 ≤ d by omega)))
          (Nat.pow_le_pow_right (by decide : 0 < 29) (show 1 ≤ e by omega)))
          (Nat.pow_le_pow_right (by decide : 0 < 73) (show 1 ≤ f by omega)))
    have hmprod : 8536944339*(p*q*r*s) ≤ n := by
      simp only [← mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre'
          hpe)
          hqe)
          hre)
          hse)
    have hn' : 8536944339 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by
      exact (mul_pos (mul_pos (mul_pos hp.pos
          hq.pos)
          hr.pos)
          hs.pos) : 0 < p*q*r*s)) hmprod
    have htail := tail_lower 586 p q r s i j k u hp hq hr hs hi hj hk hu (by omega)
    have lb3 : 13*3^2 ≤ 9*(ArithmeticFunction.sigma 1 (3^2)) := by
      rw [show ArithmeticFunction.sigma 1 (3^2) = 13 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 3)]
          decide]
      decide
    have lb7 : 8*7^1 ≤ 7*(ArithmeticFunction.sigma 1 (7^1)) := by
      rw [show ArithmeticFunction.sigma 1 (7^1) = 8 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 7)]
          decide]
      decide
    have lb11 : 133*11^c ≤ 121*(ArithmeticFunction.sigma 1 (11^c)) := by
      have h := sig_lower 11 c 2 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (11^2) = 133 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 11)]
          decide] at h
      exact h
    have lb23 : 553*23^d ≤ 529*(ArithmeticFunction.sigma 1 (23^d)) := by
      have h := sig_lower 23 d 2 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (23^2) = 553 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
          decide] at h
      exact h
    have lb29 : 30*29^e ≤ 29*(ArithmeticFunction.sigma 1 (29^e)) := by
      have h := sig_lower 29 e 1 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (29^1) = 30 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 29)]
          decide] at h
      exact h
    have lb73 : 74*73^f ≤ 73*(ArithmeticFunction.sigma 1 (73^f)) := by
      have h := sig_lower 73 f 1 (by decide) (by omega)
      rw [show ArithmeticFunction.sigma 1 (73^1) = 74 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 73)]
          decide] at h
      exact h
    have low : 10018785940800 * n ≤ 5002649382654 * (∑ i ∈ n.divisors, i) := by
      rw [heq]
      have hh := combine (combine (combine (combine (combine (combine lb3
          lb7)
          lb11)
          lb23)
          lb29)
          lb73) htail
      unfold n
      simp only [← mul_assoc] at hh ⊢
      exact hh
    unfold x at hx
    omega
  by_cases hxd2 : d = 2
  · left
    apply Nat.dvd_sub _ (dvd_mul_of_dvd_right (dvd_trans (by decide : 7 ∣ 693) hd) 2)
    rw [heq]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 7 ∣ (ArithmeticFunction.sigma 1 (23^d)) by
        rw [hxd2, ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
        decide) ((ArithmeticFunction.sigma 1 (3^2))*(ArithmeticFunction.sigma 1 (7^1))*(ArithmeticFunction.sigma 1 (11^c)))) _) _) _) _) _) _)
  have hpre' : 517649261283 ≤ 3^2*7^1*11^c*23^d*29^e*73^f :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^2))
        (Nat.le_refl (7^1)))
        (Nat.pow_le_pow_right (by decide : 0 < 11) (show 1 ≤ c by omega)))
        (Nat.pow_le_pow_right (by decide : 0 < 23) (show 3 ≤ d by omega)))
        (Nat.pow_le_pow_right (by decide : 0 < 29) (show 2 ≤ e by omega)))
        (Nat.pow_le_pow_right (by decide : 0 < 73) (show 1 ≤ f by omega)))
  have hmprod : 517649261283*(p*q*r*s) ≤ n := by
    simp only [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre'
        hpe)
        hqe)
        hre)
        hse)
  have hn' : 517649261283 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by
    exact (mul_pos (mul_pos (mul_pos hp.pos
        hq.pos)
        hr.pos)
        hs.pos) : 0 < p*q*r*s)) hmprod
  have htail := tail_lower 210 p q r s i j k u hp hq hr hs hi hj hk hu (by omega)
  have lb3 : 13*3^2 ≤ 9*(ArithmeticFunction.sigma 1 (3^2)) := by
    rw [show ArithmeticFunction.sigma 1 (3^2) = 13 by
        rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 3)]
        decide]
    decide
  have lb7 : 8*7^1 ≤ 7*(ArithmeticFunction.sigma 1 (7^1)) := by
    rw [show ArithmeticFunction.sigma 1 (7^1) = 8 by
        rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 7)]
        decide]
    decide
  have lb11 : 12*11^c ≤ 11*(ArithmeticFunction.sigma 1 (11^c)) := by
    have h := sig_lower 11 c 1 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (11^1) = 12 by
        rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 11)]
        decide] at h
    exact h
  have lb23 : 12720*23^d ≤ 12167*(ArithmeticFunction.sigma 1 (23^d)) := by
    have h := sig_lower 23 d 3 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (23^3) = 12720 by
        rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 23)]
        decide] at h
    exact h
  have lb29 : 871*29^e ≤ 841*(ArithmeticFunction.sigma 1 (29^e)) := by
    have h := sig_lower 29 e 2 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (29^2) = 871 by
        rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 29)]
        decide] at h
    exact h
  have lb73 : 74*73^f ≤ 73*(ArithmeticFunction.sigma 1 (73^f)) := by
    have h := sig_lower 73 f 1 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (73^1) = 74 by
        rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 73)]
        decide] at h
    exact h
  have low : 218960282511360 * n ≤ 108706344869430 * (∑ i ∈ n.divisors, i) := by
    rw [heq]
    have hh := combine (combine (combine (combine (combine (combine lb3
        lb7)
        lb11)
        lb23)
        lb29)
        lb73) htail
    unfold n
    simp only [← mul_assoc] at hh ⊢
    exact hh
  unfold x at hx
  omega

private lemma close_case : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ _ hbound hweird _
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
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, hx6e, _⟩, hxs⟩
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
  have hn_eq : (([x1, x2, x3, x4, x5, x6] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
      3^2*7^1*11^x3.2*23^x4.2*29^x5.2*73^x6.2*y1.1^y1.2*y2.1^y2.2*y3.1^y3.2*y4.1^y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, h1e, h2e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x3.2 x4.2 x5.2 x6.2 y1.1 y2.1 y3.1 y4.1 y1.2 y2.2 y3.2 y4.2
    hx3e hx4e hx5e hx6e
    hy1e hy2e hy3e hy4e
    hy1p hy2p hy3p hy4p
    hy1c hy2c hy3c hy4c hbound hweird

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  exact ProofErdos470.close_case
