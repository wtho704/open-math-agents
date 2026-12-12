import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3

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
private def initial : List ℕ := [1, 3, 7, 9, 11, 21, 27, 33, 63, 77]

set_option maxHeartbeats 2000000 in
private lemma start : Covered 2079 := by
  refine ⟨1040, by decide, ?_⟩
  refine steps_sound (by decide) [99, 189, 231, 297, 693]
    77 154 initial.toFinset ?_ (by decide) ?_ (by decide)
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(show ∀ a ∈ initial.toFinset, a ∣ 2079 by decide) d hd, by decide⟩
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
    (hx : x < 27) (h : x%9 = 0 ∨ x%9 = 3) : isSubsetSum n.divisors x := by
  apply isSubsetSum_mono (S := small.toFinset)
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨dvd_trans
      ((show ∀ d ∈ small.toFinset, d ∣ 693 by decide) z hz) hd, hn.ne'⟩
  · apply subsetMask_sound _ (by decide)
    have hx' : x = 0 ∨ x = 3 ∨ x = 9 ∨ x = 12 ∨ x = 18 ∨ x = 21 := by omega
    rcases hx' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma prime_residue (p : ℕ) (hp : p.Prime) (hl : 3 < p) :
    (p+1)%3 = 0 ∨ (p+1)%3 = 2 := by
  have hd : ¬ 3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  omega

private lemma pair_residue (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hl : 3 < p) (hl' : 3 < q) : ((p+1)*(q+1))%3 = 0 ∨ ((p+1)*(q+1))%3 = 1 := by
  rw [Nat.mul_mod]
  rcases prime_residue p hp hl with h|h <;>
    rcases prime_residue q hq hl' with h'|h' <;> rw [h,h'] <;> decide

private lemma sigma_one (p : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p^1) = p+1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [Finset.sum_range_succ,add_comm]

private lemma scale_mod (y : ℕ) (h : y%3 = 0 ∨ y%3 = 1) :
    (73090560*y)%9 = 0 ∨ (73090560*y)%9 = 3 := by
  rw [Nat.mul_mod, show 73090560%9 = 3 by decide]
  have hm : y%9%3 = y%3 := Nat.mod_mod_of_dvd y (by decide : 3 ∣ 9)
  generalize y%9 = z at hm ⊢
  omega

private lemma sub_mod {n z : ℕ} (hn : 9 ∣ n) (hz : z%9 = 0 ∨ z%9 = 3) :
    (z - 2*n)%9 = 0 ∨ (z - 2*n)%9 = 3 := by
  omega

private lemma tail_mod (p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hlp : 3 < p) (hlq : 3 < q) (hlr : 3 < r) (hls : 3 < s) :
    let m := 73090560 * ((p+1)*(q+1)*((r+1)*(s+1)))
    m % 9 = 0 ∨ m % 9 = 3 := by
  have h : ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 0 ∨
      ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 1 := by
    rw [Nat.mul_mod]
    rcases pair_residue p q hp hq hlp hlq with h|h <;>
      rcases pair_residue r s hr hs hlr hls with h'|h' <;> rw [h,h'] <;> decide
  exact scale_mod _ h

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
private lemma factors (p q r s : ℕ) (h : p*q*r*s ≤ 818^4) :
    822*(p*q*r*s) ≤ 818*((p+1)*(q+1)*(r+1)*(s+1)) := by
  have hc : (4*(p*q*r*s))^4 ≤ (818*(p*q*r+p*q*s+p*r*s+q*r*s))^4 := by
    calc
      (4*(p*q*r*s))^4 = (p*q*r*s)*(4^4*((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s))) := by ring
      _ ≤ 818^4*(p*q*r+p*q*s+p*r*s+q*r*s)^4 := Nat.mul_le_mul h (am_four _ _ _ _)
      _ = _ := by rw [mul_pow]
  have hl : 4*(p*q*r*s) ≤ 818*(p*q*r+p*q*s+p*r*s+q*r*s) :=
    le_of_not_gt fun hgt => hc.not_gt (Nat.pow_lt_pow_left hgt (by decide))
  linarith only [hl, Nat.zero_le (p),
    Nat.zero_le (q),
    Nat.zero_le (r),
    Nat.zero_le (s),
    Nat.zero_le (p*q),
    Nat.zero_le (p*r),
    Nat.zero_le (p*s),
    Nat.zero_le (q*r),
    Nat.zero_le (q*s),
    Nat.zero_le (r*s)]

set_option maxHeartbeats 2000000 in
private lemma tail_lower (p q r s i j k u : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hu : 1 ≤ u) (hl : p*q*r*s ≤ 818^4) :
    822*(p^i*q^j*r^k*s^u) ≤ 818*((ArithmeticFunction.sigma 1 (p^i))*(ArithmeticFunction.sigma 1 (q^j))*(ArithmeticFunction.sigma 1 (r^k))*(ArithmeticFunction.sigma 1 (s^u))) := by
  have hm := (combine (combine (combine (sigma_low _ _ hp hi)
      (sigma_low _ _ hq hj))
      (sigma_low _ _ hr hk))
      (sigma_low _ _ hs hu))
  have h₁ := Nat.mul_le_mul_right (p^i*q^j*r^k*s^u) (factors p q r s hl)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p*q*r*s from (mul_pos (mul_pos (mul_pos hp.pos
      hq.pos)
      hr.pos)
      hs.pos))
  linarith only [hm, h₁]

set_option maxHeartbeats 9000000 in
private lemma solve (e p q r s i j k u : ℕ)
    (he : 1 ≤ e)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hu : 1 ≤ u)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hlp : 501 ≤ p) (hlq : p+2 ≤ q) (hlr : q+2 ≤ r) (hls : r+2 ≤ s)
    (hbound : 3^3*7^1*11^1*17^2*61^e*p^i*q^j*r^k*s^u < 10^21)
    (hw : Nat.Weird (3^3*7^1*11^1*17^2*61^e*p^i*q^j*r^k*s^u)) : False := by
  let n := 3^3*7^1*11^1*17^2*61^e*p^i*q^j*r^k*s^u
  change n < 10^21 at hbound
  change n.Weird at hw
  have hpre : 36650691 ≤ 3^3*7^1*11^1*17^2*61^e :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^3))
      (Nat.le_refl (7^1)))
      (Nat.le_refl (11^1)))
      (Nat.le_refl (17^2)))
      (Nat.pow_le_pow_right (by decide : 0 < 61) (show 1 ≤ e by omega)))
  have hpe : p ≤ p^i := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hi
  have hqe : q ≤ q^j := by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hj
  have hre : r ≤ r^k := by simpa only [pow_one] using Nat.pow_le_pow_right hr.pos hk
  have hse : s ≤ s^u := by simpa only [pow_one] using Nat.pow_le_pow_right hs.pos hu
  have hsmall : p < 6000 := by
    by_contra! hh
    have ht : 47499295536000000000000 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 6000 ≤ p^i by omega))
      (show 6000 ≤ q^j by omega))
      (show 6000 ≤ r^k by omega))
      (show 6000 ≤ s^u by omega))
    omega
  have hlast : s < 3000000 := by
    by_contra! hh
    have ht : 13826638217811573000000 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 501 ≤ p^i by omega))
      (show 501 ≤ q^j by omega))
      (show 501 ≤ r^k by omega))
      (show 3000000 ≤ s^u by omega))
    omega
  have hn : 0 < n := by
    unfold n
    exact (mul_pos (mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by decide : 0 < 36650691) hpre)
      (pow_pos hp.pos i))
      (pow_pos hq.pos j))
      (pow_pos hr.pos k))
      (pow_pos hs.pos u))
  have cop7 : (3^3).Coprime 7 :=
    ((by decide : Nat.Coprime 3 7).pow_left 3)
  have cop11 : (3^3*7^1).Coprime 11 :=
    (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 11).pow_left 3)
      ((by decide : Nat.Coprime 7 11).pow_left 1))
  have cop17 : (3^3*7^1*11^1).Coprime 17 :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 17).pow_left 3)
      ((by decide : Nat.Coprime 7 17).pow_left 1))
      ((by decide : Nat.Coprime 11 17).pow_left 1))
  have cop61 : (3^3*7^1*11^1*17^2).Coprime 61 :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 61).pow_left 3)
      ((by decide : Nat.Coprime 7 61).pow_left 1))
      ((by decide : Nat.Coprime 11 61).pow_left 1))
      ((by decide : Nat.Coprime 17 61).pow_left 2))
  have copp : (3^3*7^1*11^1*17^2*61^e).Coprime p :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop p 3 hp (by omega) (by omega)).pow_left 3)
      ((cop p 7 hp (by omega) (by omega)).pow_left 1))
      ((cop p 11 hp (by omega) (by omega)).pow_left 1))
      ((cop p 17 hp (by omega) (by omega)).pow_left 2))
      ((cop p 61 hp (by omega) (by omega)).pow_left e))
  have copq : (3^3*7^1*11^1*17^2*61^e*p^i).Coprime q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop q 3 hq (by omega) (by omega)).pow_left 3)
      ((cop q 7 hq (by omega) (by omega)).pow_left 1))
      ((cop q 11 hq (by omega) (by omega)).pow_left 1))
      ((cop q 17 hq (by omega) (by omega)).pow_left 2))
      ((cop q 61 hq (by omega) (by omega)).pow_left e))
      ((cop q p hq (by omega) (by omega)).pow_left i))
  have copr : (3^3*7^1*11^1*17^2*61^e*p^i*q^j).Coprime r :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop r 3 hr (by omega) (by omega)).pow_left 3)
      ((cop r 7 hr (by omega) (by omega)).pow_left 1))
      ((cop r 11 hr (by omega) (by omega)).pow_left 1))
      ((cop r 17 hr (by omega) (by omega)).pow_left 2))
      ((cop r 61 hr (by omega) (by omega)).pow_left e))
      ((cop r p hr (by omega) (by omega)).pow_left i))
      ((cop r q hr (by omega) (by omega)).pow_left j))
  have cops : (3^3*7^1*11^1*17^2*61^e*p^i*q^j*r^k).Coprime s :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((cop s 3 hs (by omega) (by omega)).pow_left 3)
      ((cop s 7 hs (by omega) (by omega)).pow_left 1))
      ((cop s 11 hs (by omega) (by omega)).pow_left 1))
      ((cop s 17 hs (by omega) (by omega)).pow_left 2))
      ((cop s 61 hs (by omega) (by omega)).pow_left e))
      ((cop s p hs (by omega) (by omega)).pow_left i))
      ((cop s q hs (by omega) (by omega)).pow_left j))
      ((cop s r hs (by omega) (by omega)).pow_left k))
  have heq : (∑ i ∈ n.divisors, i) = (ArithmeticFunction.sigma 1 (3^3))*(ArithmeticFunction.sigma 1 (7^1))*(ArithmeticFunction.sigma 1 (11^1))*(ArithmeticFunction.sigma 1 (17^2))*(ArithmeticFunction.sigma 1 (61^e))*(ArithmeticFunction.sigma 1 (p^i))*(ArithmeticFunction.sigma 1 (q^j))*(ArithmeticFunction.sigma 1 (r^k))*(ArithmeticFunction.sigma 1 (s^u)) := by
    have h : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cops.pow_right u),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (copr.pow_right k),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (copq.pow_right j),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (copp.pow_right i),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop61.pow_right e),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop17.pow_right 2),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop11.pow_right 1),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop7.pow_right 1)]
  have hsum : 2 * (∑ i ∈ n.divisors, i) ≤ 5 * n := by
    have hu : 7200000000000000 * (∑ i ∈ n.divisors, i) ≤ 15091820799833547 * n := by
      rw [heq]
      exact (combine (combine (combine (combine (combine (combine (combine (combine (refined 3 3 3 (by decide) (by decide) (by decide))
      (refined 7 1 7 (by decide) (by decide) (by decide)))
      (refined 11 1 11 (by decide) (by decide) (by decide)))
      (refined 17 2 17 (by decide) (by decide) (by decide)))
      (refined 61 e 61 (by decide) (by decide) (by decide)))
      (refined p i 501 (by decide) hp (by omega)))
      (refined q j 501 (by decide) hq (by omega)))
      (refined r k 501 (by decide) hr (by omega)))
      (refined s u 501 (by decide) hs (by omega)))
    omega
  have cv11 : Covered (3^3*7^1*11^1) := start
  have hbase : 693 ∣ 3^3*7^1*11^1 := by decide
  have hd : 693 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hbase) _) _) _) _) _) _
  have cv17 := grow_new 2 (by omega : 14 ≤ 17) (le_trans (by decide : 58*17 ≤ 2079) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^3))
      (Nat.le_refl (7^1)))
      (Nat.le_refl (11^1)))) cop17 cv11
  have cv61 := grow_new e (by omega : 14 ≤ 61) (le_trans (by decide : 58*61 ≤ 600831) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^3))
      (Nat.le_refl (7^1)))
      (Nat.le_refl (11^1)))
      (Nat.le_refl (17^2)))) cop61 cv17
  have cvp := grow_new i (by omega : 14 ≤ p) (by omega) copp cv61
  have cvq := grow_new j (by omega : 14 ≤ q) (le_trans (by omega : 58*q ≤ 18361996191) (Nat.mul_le_mul hpre
      (show 501 ≤ p^i by omega))) copq cvp
  have cvr := grow_new k (by omega : 14 ≤ r) (le_trans (by omega : 58*r ≤ 9199360091691) (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 501 ≤ p^i by omega))
      (show 501 ≤ q^j by omega))) copr cvq
  have cvs := grow_new u (by omega : 14 ≤ s) (le_trans (by omega : 58*s ≤ 4608879405937191) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (show 501 ≤ p^i by omega))
      (show 501 ≤ q^j by omega))
      (show 501 ≤ r^k by omega))) cops cvr
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  let x := (∑ i ∈ n.divisors, i) - 2*n
  change isSubsetSum n.divisors x
  by_cases hx : 27 ≤ x
  · obtain ⟨U,hU,hc⟩ := cvs
    change n ≤ 2*U at hU
    exact hc _ hx (by unfold x; omega)
  have htotal : i+j+k+u ≤ 4 := by
    by_contra! ht
    apply hbound.not_ge
    apply le_trans (by decide : 10^21 ≤ 36650691*501^5)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 501) (show 5 ≤ i+j+k+u by omega)))
    simp only [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpre
      (Nat.pow_le_pow_left hlp i)) (Nat.pow_le_pow_left (by omega) j))
      (Nat.pow_le_pow_left (by omega) k)) (Nat.pow_le_pow_left (by omega) u))
  by_cases hcase : e = 1
  · apply small_sum hn hd (by omega)
    have hsig : (∑ i ∈ n.divisors, i) =
        73090560*((p+1)*(q+1)*((r+1)*(s+1))) := by
      rw [heq, hcase, show i = 1 by omega, show j = 1 by omega,
        show k = 1 by omega, show u = 1 by omega,
        sigma_one p hp, sigma_one q hq, sigma_one r hr, sigma_one s hs,
        sigma_one 7 (by decide), sigma_one 11 (by decide), sigma_one 61 (by decide),
        show ArithmeticFunction.sigma 1 (3^3) = 40 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 3)]
          decide,
        show ArithmeticFunction.sigma 1 (17^2) = 307 by
          rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 17)]
          decide]
      ring
    have hdiv := dvd_trans (by decide : 9 ∣ 693) hd
    have hres := tail_mod p q r s hp hq hr hs (by omega) (by omega) (by omega) (by omega)
    apply sub_mod hdiv
    rw [hsig]
    exact hres
  have hmin : 2235692151 ≤ 3^3*7^1*11^1*17^2*61^e :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (3^3))
      (Nat.le_refl (7^1)))
      (Nat.le_refl (11^1)))
      (Nat.le_refl (17^2)))
      (Nat.pow_le_pow_right (by decide : 0 < 61) (show 2 ≤ e by omega)))
  have hmin' : 2235692151*(p*q*r*s) ≤ n := by
    simp only [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hmin
      hpe)
      hqe)
      hre)
      hse)
  have htail := tail_lower p q r s i j k u hp hq hr hs hi hj hk hu (by omega)
  have lb3 : 40*3^3 ≤ 27*(ArithmeticFunction.sigma 1 (3^3)) := by
    have h := sig_lower 3 3 3 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (3^3) = 40 by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 3)]
      decide] at h
    exact h
  have lb7 : 8*7^1 ≤ 7*(ArithmeticFunction.sigma 1 (7^1)) := by
    have h := sig_lower 7 1 1 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (7^1) = 8 by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 7)]
      decide] at h
    exact h
  have lb11 : 12*11^1 ≤ 11*(ArithmeticFunction.sigma 1 (11^1)) := by
    have h := sig_lower 11 1 1 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (11^1) = 12 by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 11)]
      decide] at h
    exact h
  have lb17 : 307*17^2 ≤ 289*(ArithmeticFunction.sigma 1 (17^2)) := by
    have h := sig_lower 17 2 2 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (17^2) = 307 by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 17)]
      decide] at h
    exact h
  have lb61 : 3783*61^e ≤ 3721*(ArithmeticFunction.sigma 1 (61^e)) := by
    have h := sig_lower 61 e 2 (by decide) (by omega)
    rw [show ArithmeticFunction.sigma 1 (61^2) = 3783 by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by decide : Nat.Prime 61)]
      decide] at h
    exact h
  have low : 3665875898880 * n ≤ 1828796179518 * (∑ i ∈ n.divisors, i) := by
    rw [heq]
    have hh := combine (combine (combine (combine (combine lb3
      lb7)
      lb11)
      lb17)
      lb61) htail
    unfold n
    simp only [← mul_assoc] at hh ⊢
    exact hh
  have hn' : 2235692151 ≤ n := by
    have ht' : 0 < p*q*r*s := (mul_pos (mul_pos (mul_pos hp.pos
      hq.pos)
      hr.pos)
      hs.pos)
    exact le_trans (Nat.le_mul_of_pos_right _ ht') hmin'
  unfold x at hx
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
private lemma close_case : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3.H4
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ _ hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, hy4c, _, hy4p, _, hy4e, _⟩
  have h1e : x1.2 = 3 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 2 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
      3^3*7^1*11^1*17^2*61^x5.2*y1.1^y1.2*y2.1^y2.2*y3.1^y3.2*y4.1^y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact solve x5.2 y1.1 y2.1 y3.1 y4.1 y1.2 y2.2 y3.2 y4.2
    hx5e
    hy1e hy2e hy3e hy4e
    hy1p hy2p hy3p hy4p
    hy1c hy2c hy3c hy4c hbound hweird

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3.H4 := by
  exact ProofErdos470.close_case
