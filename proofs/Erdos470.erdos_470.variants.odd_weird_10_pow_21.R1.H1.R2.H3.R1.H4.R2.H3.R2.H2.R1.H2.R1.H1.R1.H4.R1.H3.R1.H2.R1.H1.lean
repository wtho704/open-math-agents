import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- The first five primes are 3, 5, 7, 11, 1831. The size bound
forces squarefree exponents. Abundance confines the next prime
below 1960 and the last below 2600. To realize a small excess,
use the last prime to steer the remainder away from the central
gap in the divisor sums of 1155. For larger excesses adapt the
interval lemmas from the neighbouring wiki proofs. -/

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L30 (via LTS Wiki)
private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L66 (via LTS Wiki)
private lemma D1155_nodup : D1155.Nodup := by decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L68 (via LTS Wiki)
private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L75 (via LTS Wiki)
private def mask1155 : ℕ := subsetMask D1155
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L76 (via LTS Wiki)
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L78 (via LTS Wiki)
private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L101 (via LTS Wiki)
private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L104 (via LTS Wiki)
private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L106 (via LTS Wiki)
private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L116 (via LTS Wiki)
private def S_abc_set (q : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪
    ((1155 : ℕ).divisors.image (1831 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L121 (via LTS Wiki)
private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1831 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1831 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1831 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1831, by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L131 (via LTS Wiki)
private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1831 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1831 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1831 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hdvd : 1831 ∣ 1155 := dvd_trans (dvd_mul_right 1831 y) (Nat.mem_divisors.mp hx1).1
    revert hdvd; decide
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1831 * ·))
      ((1155 : ℕ).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hq_dvd : q ∣ q * y := dvd_mul_right q y
    simp only [Finset.mem_union, Finset.mem_image] at hx1
    rcases hx1 with hx1 | ⟨z, hz, hzeq⟩
    · have hle : q * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
      nlinarith
    · have hq_dvd2 : q ∣ 1831 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1831 | hqz
      · have := Nat.le_of_dvd (by decide) hq1831; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L170 (via LTS Wiki)
private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1831 + Δ)
    (hΔ1 : 4 ≤ Δ) (hΔ2 : Δ ≤ 150) (c0 y : ℕ) (hc0 : c0 = 0)
    (hy1 : 8000 ≤ y) (hy2 : y ≤ 1700000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 471 + (y - 471) % 1831 + 1831 * ((y - 471) / 1831) := by omega
  set k : ℕ := (y - 471) / 1831
  set r : ℕ := (y - 471) % 1831
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 1145 := by omega
  have hr2 : r ≤ 1830 := by omega
  have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 471 + r ∧
      (471 + r - Δ * dc = 0 ∨ 471 + r - Δ * dc = 1 ∨
        (3 ≤ 471 + r - Δ * dc ∧ 471 + r - Δ * dc ≤ 1146) ∨
        (1158 ≤ 471 + r - Δ * dc ∧ 471 + r - Δ * dc ≤ 2301)) ∧
      (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
      (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
    by_cases hsafe : r ≤ 675 ∨ 687 ≤ r
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk5 : k = 5
      · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
  rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
  have hsum : (471 + r - Δ * dc) + 1831 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
    zify [hdc_k, hdc_r]
    have hqZ : (q : ℤ) = 1831 + (Δ : ℤ) := by exact_mod_cast hqeq
    have hyZ : (y : ℤ) = 471 + (r : ℤ) + 1831 * (k : ℤ) := by exact_mod_cast hk_eq
    nlinarith
  rw [← hsum]
  exact S_abc_mem q hqprime (by omega) (inI_subsetSum _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)

-- Use the largest prime when a remainder would otherwise lie
-- between the two main intervals of the divisors of 1155.
private lemma small_or_shift (q t x : ℕ) (hqp : q.Prime)
    (hq : 1831 + 4 ≤ q) (hqmax : q ≤ 1960)
    (ht : 1831 + 12 ≤ t) (htmax : t ≤ 2600)
    (hx : x < 8000) (h3 : x % 3 = 0) (h4 : x % 4 = 2) :
    isSubsetSum (S_abc_set q) x ∨
    (t ≤ x ∧ isSubsetSum (S_abc_set q) (x - t)) := by
  have take (y b c : ℕ) (hb : b = 0 ∨ b = 1 ∨ b = 3) (hc : c = 0 ∨ c = 1 ∨ c = 3)
      (hlo : 1831 * b + q * c ≤ y)
      (hs : let a := y - 1831 * b - q * c
            a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 1146) ∨ (1158 ≤ a ∧ a ≤ 2301)) :
      isSubsetSum (S_abc_set q) y := by
    have h := S_abc_mem q hqp (by omega) (inI_subsetSum _ hs)
      (inI_subsetSum b (by omega)) (inI_subsetSum c (by omega))
    rwa [show y - 1831 * b - q * c + 1831 * b + q * c = y by omega] at h
  by_cases h0 : x ≤ 2301
  · exact Or.inl (take x 0 0 (by omega) (by omega) (by omega) (by dsimp; omega))
  by_cases h1 : x ≤ 1831 + 2301
  · by_cases hm : x ≤ 1831 + 1146 ∨ 1831 + 1158 ≤ x
    · exact Or.inl (take x 1 0 (by omega) (by omega) (by omega) (by dsimp; omega))
    · exact Or.inr ⟨by omega, take (x - t) 0 0 (by omega) (by omega) (by omega) (by dsimp; omega)⟩
  by_cases h2 : x ≤ 1831 + q + 2301
  · by_cases hm : x ≤ 1831 + q + 1146 ∨ 1831 + q + 1158 ≤ x
    · exact Or.inl (take x 1 1 (by omega) (by omega) (by omega) (by dsimp; omega))
    · exact Or.inr ⟨by omega, take (x - t) 0 1 (by omega) (by omega) (by omega) (by dsimp; omega)⟩
  by_cases h5 : x ≤ 3 * 1831 + 2301
  · by_cases hm : x ≤ 3 * 1831 + 1146 ∨ 3 * 1831 + 1158 ≤ x
    · exact Or.inl (take x 3 0 (by omega) (by omega) (by omega) (by dsimp; omega))
    · exact Or.inl (take x 0 3 (by omega) (by omega) (by omega) (by dsimp; omega))
  exact Or.inl (take x 3 1 (by omega) (by omega) (by omega) (by dsimp; omega))

-- Only the fixed 1155 table is needed to allow a gap of five.
private lemma gap_base (x : ℕ) (hx : x ≤ 2301) :
    ∃ z, z ≤ x ∧ x - z ≤ 5 ∧ isSubsetSum (1155 : ℕ).divisors z := by
  have h0 : allPow2 (fun t => decide (2301 < t) || isSum1155 t ||
      (1 ≤ t && isSum1155 (t - 1)) || (2 ≤ t && isSum1155 (t - 2)) ||
      (3 ≤ t && isSum1155 (t - 3)) || (4 ≤ t && isSum1155 (t - 4)) ||
      (5 ≤ t && isSum1155 (t - 5))) 12 0 = true := by decide
  have h := allPow2_sound _ _ _ h0 x (by omega) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((h | h) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
  · omega
  · exact ⟨x, le_rfl, by omega, isSum1155_sound x h⟩
  · exact ⟨x - 1, by omega, by omega, isSum1155_sound _ h⟩
  · exact ⟨x - 2, by omega, by omega, isSum1155_sound _ h⟩
  · exact ⟨x - 3, by omega, by omega, isSum1155_sound _ h⟩
  · exact ⟨x - 4, by omega, by omega, isSum1155_sound _ h⟩
  · exact ⟨x - 5, by omega, by omega, isSum1155_sound _ h⟩

private lemma small_gap (q x : ℕ) (hqp : q.Prime)
    (hq : 1831 + 4 ≤ q) (hqmax : q ≤ 1960) (hx : x < 8000) :
    ∃ z, z ≤ x ∧ x - z ≤ 5 ∧ isSubsetSum (S_abc_set q) z := by
  have take (b c : ℕ) (hb : b = 0 ∨ b = 1 ∨ b = 3) (hc : c = 0 ∨ c = 1)
      (hlo : 1831 * b + q * c ≤ x) (hhi : x ≤ 1831 * b + q * c + 2301) :
      ∃ z, z ≤ x ∧ x - z ≤ 5 ∧ isSubsetSum (S_abc_set q) z := by
    obtain ⟨a, ha, he, hs⟩ := gap_base (x - 1831 * b - q * c) (by omega)
    exact ⟨_, by omega, by omega, S_abc_mem q hqp (by omega) hs
      (inI_subsetSum b (by omega)) (inI_subsetSum c (by omega))⟩
  by_cases h0 : x ≤ 2301
  · exact take 0 0 (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : x ≤ 1831 + 2301
  · exact take 1 0 (by omega) (by omega) (by omega) (by omega)
  by_cases h2 : x ≤ 1831 + q + 2301
  · exact take 1 1 (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : x ≤ 3 * 1831 + 2301
  · exact take 3 0 (by omega) (by omega) (by omega) (by omega)
  exact take 3 1 (by omega) (by omega) (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 8000 ≤ U) (hstep : 6 * p ≤ U - 8000 + 1)
    (hcov : ∀ x, 8000 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 8000 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 8000 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 8000 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 8000
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 8000) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 8000 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 8000) = p * b0 + (x - 8000) % p := (Nat.div_add_mod (x - 8000) p).symm
      have hmod : (x - 8000) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 8000 ≤ a := by omega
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L573 (via LTS Wiki)
private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl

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

-- The product of t/(t-1) decreases in each factor for t > 1.
private lemma ratio_four (K L a b c d q r s t : ℕ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (hq : a ≤ q) (hr : b ≤ r) (hs : c ≤ s) (ht : d ≤ t)
    (h : K * a * b * c * d ≤ L * (a - 1) * (b - 1) * (c - 1) * (d - 1)) :
    K * q * r * s * t ≤ L * (q - 1) * (r - 1) * (s - 1) * (t - 1) := by
  have dec (t y : ℕ) (ht : 1 < t) (hy : t ≤ y) : (t - 1) * y ≤ t * (y - 1) := by
    have ht' : 1 ≤ t := by omega
    have hy' : 1 ≤ y := by omega
    zify [ht', hy']
    linarith
  have h1 := Nat.mul_le_mul_left K
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (dec a q ha hq) (dec b r hb hr))
      (dec c s hc hs)) (dec d t hd ht))
  have h2 := Nat.mul_le_mul_right ((q - 1) * (r - 1) * (s - 1) * (t - 1)) h
  have h0 : 0 < (a - 1) * (b - 1) * (c - 1) * (d - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ h0
  linarith only [h1, h2]


private lemma coprime_larger {a b : ℕ} (hp : b.Prime) (ha : 0 < a) (h : a < b) :
    a.Coprime b :=
  (hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt h) (Nat.le_of_dvd ha hd))).symm

private lemma prime_bound (p : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 p < p * p := by
  simpa only [pow_one] using sigma_prime_pow_bound p 1 hp

private lemma raise_interval (A p U : ℕ) (hA : 0 < A) (hp : p.Prime)
    (hc : A.Coprime p) (hU : 1700000 ≤ U) (hmax : p ≤ 2600)
    (hcov : ∀ x, 8000 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 8000 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 8000 ≤ x → x ≤ U * p → isSubsetSum (A * p).divisors x := by
  have hnd := hp.coprime_iff_not_dvd.mp hc.symm
  simpa only [pow_one] using prop_prime_pow A p 1 U hA hp hnd (by omega) (by omega) hcov hgap

private lemma main_core (q r s t : ℕ)
    (hqp : q.Prime) (hrp : r.Prime) (hsp : s.Prime) (htp : t.Prime)
    (hq : 1831 + 4 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s) (ht : s + 2 ≤ t)
    (hw : (1155 * 1831 * q * r * s * t).Weird) : False := by
  let A : ℕ := 1155 * 1831 * q
  let n := A * r * s * t
  have hp : Nat.Prime 1831 := by norm_num
  have hA : 0 < A := by dsimp [A]; omega
  have hAr : 0 < A * r := Nat.mul_pos hA hrp.pos
  have hArs : 0 < A * r * s := Nat.mul_pos hAr hsp.pos
  have hn : 0 < n := Nat.mul_pos hArs htp.pos
  have cp : Nat.Coprime 1155 1831 := coprime_larger hp (by decide) (by decide)
  have cq : Nat.Coprime (1155 * 1831) q := Nat.Coprime.mul_left
    (coprime_larger hqp (by decide) (by omega)) (coprime_larger hqp (by decide) (by omega))
  have cr : Nat.Coprime A r := Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_larger hrp (by decide) (by omega)) (coprime_larger hrp (by decide) (by omega)))
    (coprime_larger hrp (by omega) (by omega))
  have cs : Nat.Coprime (A * r) s := Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (coprime_larger hsp (by decide) (by omega))
      (coprime_larger hsp (by decide) (by omega)))
    (coprime_larger hsp (by omega) (by omega))) (coprime_larger hsp (by omega) (by omega))
  have ct : Nat.Coprime (A * r * s) t := Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_larger htp (by decide) (by omega))
      (coprime_larger htp (by decide) (by omega))) (coprime_larger htp (by omega) (by omega)))
    (coprime_larger htp (by omega) (by omega))) (coprime_larger htp (by omega) (by omega))
  have sig : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 1831 * ArithmeticFunction.sigma 1 q *
        ArithmeticFunction.sigma 1 r * ArithmeticFunction.sigma 1 s * ArithmeticFunction.sigma 1 t := by
    have eq : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [eq]
    unfold n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ct,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cs,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cr]
    unfold A
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cq,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp, sigma_1155]
  let D := 1155 * 1830 * (q - 1) * (r - 1) * (s - 1) * (t - 1)
  let N := 2304 * 1831 * q * r * s * t
  have hD : 0 < D := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by decide) (by omega)) (by omega)) (by omega)) (by omega)
  have hsig : D * (∑ i ∈ n.divisors, i) < N * n := by
    rw [sig]
    have hmul := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt (prime_bound _ hp) (prime_bound _ hqp)) (prime_bound _ hrp))
        (prime_bound _ hsp)) (prime_bound _ htp)) (by decide : 0 < 1155 * 2304)
    unfold D N n A
    linarith only [hmul]
  have hab : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab' : n < ∑ i ∈ n.properDivisors, i := hw.1
    have := properDivisors_sum_add n hn
    omega
  have hforce : ¬ N ≤ 2 * D := by
    intro hh
    have h1 := Nat.mul_lt_mul_of_pos_left hab hD
    have h2 := Nat.mul_le_mul_right n hh
    linarith only [h1, h2, hsig]
  have hqmax : q < 1960 := by
    by_contra! h
    apply hforce
    unfold N D
    simpa only [mul_assoc] using ratio_four (2304 * 1831) (2 * (1155 * 1830))
      1960 1960 1960 1960 q r s t (by decide) (by decide) (by decide) (by decide)
      h (by omega) (by omega) (by omega) (by decide)
  have htmax : t < 2600 := by
    by_contra! h
    apply hforce
    unfold N D
    simpa only [mul_assoc] using ratio_four (2304 * 1831) (2 * (1155 * 1830))
      1815 1817 1819 2600 q r s t (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) h (by decide)
  have hscale : 10000 * N ≤ 20004 * D := by
    unfold N D
    simpa only [mul_assoc] using ratio_four (10000 * (2304 * 1831)) (20004 * (1155 * 1830))
      1815 1817 1819 1821 q r s t (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide)
  let R := (∑ i ∈ n.divisors, i) - 2 * n
  have htight : 10000 * R < 4 * n := by
    have hm := Nat.mul_le_mul_right n hscale
    have hlt : D * (10000 * ∑ i ∈ n.divisors, i) < D * (20004 * n) := by
      linarith only [hsig, hm]
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig12 : 12 ∣ ∑ i ∈ n.divisors, i := by
    rw [sig]
    exact ⟨192 * ArithmeticFunction.sigma 1 1831 * ArithmeticFunction.sigma 1 q *
      ArithmeticFunction.sigma 1 r * ArithmeticFunction.sigma 1 s * ArithmeticFunction.sigma 1 t, by ring⟩
  have h3n : 3 ∣ n := by unfold n A; exact ⟨385 * 1831 * q * r * s * t, by ring⟩
  have hodd : Odd n := by
    have hu : Odd 1155 := by decide
    exact ((((hu.mul (hp.odd_of_ne_two (by decide))).mul (hqp.odd_of_ne_two (by omega))).mul
      (hrp.odd_of_ne_two (by omega))).mul (hsp.odd_of_ne_two (by omega))).mul (htp.odd_of_ne_two (by omega))
  obtain ⟨j, hj⟩ := hodd
  have hR3 : R % 3 = 0 := by omega
  have hR4 : R % 4 = 2 := by omega
  apply not_weird_of_subsetSum_excess n hn hw (by omega)
  have sub := S_abc_subset_divisors q (by omega)
  by_cases hsmall : R < 8000
  · have away (u : ℕ) (hu : u.Prime) (h : 3 < u) : ¬ 3 ∣ u := by
      intro hd
      have := (Nat.dvd_prime hu).mp hd
      omega
    have hq3 := away q hqp (by omega)
    have hr3 := away r hrp (by omega)
    have hs3 := away s hsp (by omega)
    have ht3 := away t htp (by omega)
    have htmin : 1831 + 12 ≤ t := by omega
    have subB : S_abc_set q ⊆ (A * r * s).divisors := by
      intro z hz
      have hd : z ∣ A := (Nat.mem_divisors.mp (sub hz)).1
      exact Nat.mem_divisors.mpr ⟨dvd_trans hd ⟨r * s, by ring⟩, hArs.ne'⟩
    have subn : S_abc_set q ⊆ n.divisors := by
      intro z hz
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (subB hz)).1 _, hn.ne'⟩
    rcases small_or_shift q t R hqp hq (by omega) htmin (by omega) hsmall hR3 hR4 with h | ⟨hlt, h⟩
    · exact isSubsetSum_mono subn h
    · obtain ⟨u, hu, he⟩ := h
      have hnot : t ∉ u := fun hm => htp.coprime_iff_not_dvd.mp ct.symm
        (Nat.mem_divisors.mp (subB (hu hm))).1
      refine ⟨insert t u, Finset.insert_subset (Nat.mem_divisors.mpr
        ⟨dvd_mul_left _ _, hn.ne'⟩) (hu.trans subn), ?_⟩
      rw [Finset.sum_insert hnot, he]
      omega
  · have hgap (D : ℕ) (hd : A ∣ D) (hD : 0 < D) : ∀ b, b < 8000 →
        ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum D.divisors b' := by
      intro b hb
      obtain ⟨u,hu,he,hsu⟩ := small_gap q b hqp hq (by omega) hb
      refine ⟨u,hu,he,isSubsetSum_mono ?_ hsu⟩
      exact fun z hz => Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp (sub hz)).1 hd, hD.ne'⟩
    have cov : ∀ x, 8000 ≤ x → x ≤ 1700000 → isSubsetSum A.divisors x := by
      intro x hx1 hx2
      have h := S_abc_step q (q - 1831) hqp (by omega) (by omega) (by omega) 0 x rfl hx1 hx2
      apply isSubsetSum_mono sub
      simpa using h
    have h1 := raise_interval A r _ hA hrp cr (by decide) (by omega) cov (hgap _ dvd_rfl hA)
    have h2 := raise_interval (A * r) s (1700000 * r) hAr hsp cs (by omega)
      (by omega) h1 (hgap _ (dvd_mul_right _ _) hAr)
    have h3 := raise_interval (A * r * s) t (1700000 * r * s) hArs htp ct
      (by have := Nat.le_mul_of_pos_right (1700000 * r) hsp.pos; omega)
      (by omega) h2 (hgap _ ⟨r * s, by ring⟩ hArs)
    have hA' : 4 * A ≤ 10000 * 1700000 := by dsimp [A]; omega
    have hle : R ≤ 1700000 * r * s * t := by
      have hm := Nat.mul_le_mul_right (r * s * t) hA'
      unfold n at htight
      linarith only [htight, hm]
    exact h3 R (by omega) hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma five_closes :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1831,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1833) ∧ ys.length = 4 →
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
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨q, ys⟩; · simp at hlen
  rcases ys with _ | ⟨r, ys⟩; · simp at hlen
  rcases ys with _ | ⟨s, ys⟩; · simp at hlen
  rcases ys with _ | ⟨t, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hqc, _, hqp, _, hqe, hrc, _, hrp, _, hre,
      hsc, _, hsp, _, hse, htc, _, htp, _, hte, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1,x2,x3,x4,x5] ++ [q,r,s,t]).map fun (p,e) => p ^ e).prod =
      1155 * 1831 ^ x5.2 * q.1 ^ q.2 * r.1 ^ r.2 * s.1 ^ s.2 * t.1 ^ t.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  have hq : 1831 + 4 ≤ q.1 := by
    by_contra! h
    have hpair : q.1 = 1833 ∨ q.1 = 1834 := by omega
    rcases hpair with he | he <;> rw [he] at hqp <;> norm_num at hqp
  have hes : x5.2 + q.2 + r.2 + s.2 + t.2 ≤ 5 := by
    by_contra! high
    have hpw : 1831 ^ 6 ≤ 1831 ^ x5.2 * q.1 ^ q.2 * r.1 ^ r.2 * s.1 ^ s.2 * t.1 ^ t.2 := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 1831)
        (show 6 ≤ x5.2 + q.2 + r.2 + s.2 + t.2 by omega))
      rw [pow_add,pow_add,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) q.2))
        (Nat.pow_le_pow_left (by omega) r.2)) (Nat.pow_le_pow_left (by omega) s.2))
        (Nat.pow_le_pow_left (by omega) t.2)
    have hbig := Nat.mul_le_mul_left 1155 hpw
    simp only [← mul_assoc] at hbig
    have : 10 ^ 21 < 1155 * 1831 ^ 6 := by decide
    omega
  change 1 ≤ x5.2 at hx5e
  rw [show x5.2 = 1 by omega, show q.2 = 1 by omega, show r.2 = 1 by omega,
    show s.2 = 1 by omega, show t.2 = 1 by omega] at hweird
  simp only [pow_one] at hweird
  exact main_core q.1 r.1 s.1 t.1 hqp hrp hsp htp hq hrc hsc htc hweird

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  exact ProofErdos470.five_closes
