import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/- Fix the fifth prime at 1301. Abundance forces the sixth prime q
into [1303, 1636], and the last prime below 9000. The finite sum
certificate is uniform in q. Above 5100 a few exchanges shift
the remainder away from the gap in the divisor sums of 1155.
For a small excess, the seventh prime fills the upper gap.
The interval argument adapts the neighbouring wiki proofs. -/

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
    ((1155 : ℕ).divisors.image (1301 * ·)) ∪
    ((1155 : ℕ).divisors.image (q * ·))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L121 (via LTS Wiki)
private lemma S_abc_subset_divisors (q : ℕ) (hq : 0 < q) :
    S_abc_set q ⊆ (1155 * 1301 * q).divisors := by
  intro d hd
  simp only [S_abc_set, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hd ⊢
  refine ⟨?_, by positivity⟩
  rcases hd with (⟨hd1, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨a, ⟨ha, _⟩, rfl⟩
  · exact dvd_trans hd1 ⟨1301 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1301 ha) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q ha) ⟨1301, by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L131 (via LTS Wiki)
private lemma S_abc_mem (q : ℕ) (hqprime : q.Prime) (hqgt : 1301 < q)
    {a b c : ℕ}
    (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hb : isSubsetSum (1155 : ℕ).divisors b)
    (hc : isSubsetSum (1155 : ℕ).divisors c) :
    isSubsetSum (S_abc_set q) (a + 1301 * b + q * c) := by
  have hdisj1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1301 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hdvd : 1301 ∣ 1155 := dvd_trans (dvd_mul_right 1301 y) (Nat.mem_divisors.mp hx1).1
    revert hdvd; decide
  have hdisj2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1301 * ·))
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
    · have hq_dvd2 : q ∣ 1301 * z := hzeq ▸ hq_dvd
      rcases hqprime.dvd_mul.mp hq_dvd2 with hq1301 | hqz
      · have := Nat.le_of_dvd (by decide) hq1301; omega
      · have hle : q ≤ 1155 := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hz).1 (by decide)) hqz)
          (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz).1)
        omega
  exact isSubsetSum_add_disj hdisj2
    (isSubsetSum_add_disj hdisj1 ha (isSubsetSum_image_mul (by decide) hb))
    (isSubsetSum_image_mul (by omega) hc)

private lemma flexible (x : ℕ) (h : (3 ≤ x ∧ x ≤ 1146) ∨
    (1158 ≤ x ∧ x ≤ 2301) ∨ x = 1148 ∨ x = 1149 ∨ x = 1155 ∨ x = 1156) :
    isSubsetSum (1155 : ℕ).divisors x := by
  rcases h with h | h | rfl | rfl | rfl | rfl
  · exact inI_subsetSum _ (by omega)
  · exact inI_subsetSum _ (by omega)
  all_goals exact isSum1155_sound _ (by decide)

set_option maxHeartbeats 900000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L170 (via LTS Wiki)
private lemma S_abc_step (q Δ : ℕ) (hqprime : q.Prime) (hqeq : q = 1301 + Δ)
    (hΔ1 : 2 ≤ Δ) (hΔ2 : Δ ≤ 600) (c0 y : ℕ) (hc0 : c0 = 0 ∨ c0 = 762 ∨ c0 = 1524 ∨ c0 = 2286)
    (hy1 : 5100 ≤ y) (hy2 : y ≤ 1300000) :
    isSubsetSum (S_abc_set q) (y + q * c0) := by
  have hk_eq : y = 1001 + (y - 1001) % 1301 + 1301 * ((y - 1001) / 1301) := by omega
  set k : ℕ := (y - 1001) / 1301
  set r : ℕ := (y - 1001) % 1301
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 1145 := by omega
  have hr2 : r ≤ 1300 := by omega
  have choose_dc : ∃ dc, dc ≤ k ∧ Δ * dc ≤ 1001 + r ∧
      ((1001 + r - Δ * dc ≥ 3 ∧ 1001 + r - Δ * dc ≤ 1146) ∨ (1158 ≤ 1001 + r - Δ * dc ∧ 1001 + r - Δ * dc ≤ 2301) ∨
        1001 + r - Δ * dc = 1148 ∨ 1001 + r - Δ * dc = 1149 ∨ 1001 + r - Δ * dc = 1155 ∨ 1001 + r - Δ * dc = 1156) ∧
      (k - dc = 0 ∨ k - dc = 1 ∨ (3 ≤ k - dc ∧ k - dc ≤ 1146) ∨ (1158 ≤ k - dc ∧ k - dc ≤ 2301)) ∧
      (c0 + dc = 0 ∨ c0 + dc = 1 ∨ (3 ≤ c0 + dc ∧ c0 + dc ≤ 1146) ∨ (1158 ≤ c0 + dc ∧ c0 + dc ≤ 2301)) := by
    by_cases h0 : 1001 + r ≤ 1146 ∨ 1158 ≤ 1001 + r ∨ 1001 + r = 1148 ∨ 1001 + r = 1149 ∨ 1001 + r = 1155 ∨ 1001 + r = 1156
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
    have hk4 : 4 ≤ k := by omega
    by_cases h1 : 1001 + r - Δ ≤ 1146 ∨ 1001 + r - Δ = 1148 ∨ 1001 + r - Δ = 1149 ∨ 1001 + r - Δ = 1155 ∨ 1001 + r - Δ = 1156
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    have hΔ : Δ ≤ 11 := by omega
    by_cases he : 5 ≤ k ∧ k ≠ 7
    · exact ⟨5, by omega, by omega, by omega, by omega, by omega⟩
    by_cases h4 : 1001 + r - Δ * 4 ≤ 1146 ∨ 1001 + r - Δ * 4 = 1148 ∨ 1001 + r - Δ * 4 = 1149
    · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
  rcases choose_dc with ⟨dc, hdc_k, hdc_r, ha, hb, hc⟩
  have hsum : (1001 + r - Δ * dc) + 1301 * (k - dc) + q * (c0 + dc) = y + q * c0 := by
    zify [hdc_k, hdc_r]
    have hqZ : (q : ℤ) = 1301 + (Δ : ℤ) := by exact_mod_cast hqeq
    have hyZ : (y : ℤ) = 1001 + (r : ℤ) + 1301 * (k : ℤ) := by exact_mod_cast hk_eq
    nlinarith
  rw [← hsum]
  exact S_abc_mem q hqprime (by omega) (flexible _ ha) (inI_subsetSum _ hb) (inI_subsetSum _ hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L200 (via LTS Wiki)
private lemma S_abc_covers_range (q : ℕ) (hq : q.Prime ∧ 1303 ≤ q ∧ q ≤ 1636)
    (x : ℕ) (hx1 : 5100 ≤ x) (hx2 : x ≤ 4278658) :
    isSubsetSum (S_abc_set q) x := by
  obtain ⟨hqp,hlo,hhi⟩ := hq
  by_cases hx0 : x ≤ 1300000
  · have h := S_abc_step q (q - 1301) hqp (by omega) (by omega) (by omega) 0 x (by omega) hx1 hx0
    simpa using h
  by_cases hx762 : x ≤ 1300000 + 762 * q
  · have h := S_abc_step q (q - 1301) hqp (by omega) (by omega) (by omega) 762 (x - 762 * q)
        (by omega) (by omega) (by omega)
    rwa [show x - 762 * q + q * 762 = x by omega] at h
  by_cases hx1524 : x ≤ 1300000 + 1524 * q
  · have h := S_abc_step q (q - 1301) hqp (by omega) (by omega) (by omega) 1524 (x - 1524 * q)
        (by omega) (by omega) (by omega)
    rwa [show x - 1524 * q + q * 1524 = x by omega] at h
  have h := S_abc_step q (q - 1301) hqp (by omega) (by omega) (by omega) 2286 (x - 2286 * q)
      (by omega) (by omega) (by omega)
  rwa [show x - 2286 * q + q * 2286 = x by omega] at h
-- Below 5100, subtracting multiples of P and q leaves only
-- short gaps near translates of 1152 and the value 2.
private lemma low (q x : ℕ) (hq : q.Prime ∧ 1303 ≤ q ∧ q ≤ 1636)
    (hx : x < 5100) :
    isSubsetSum (S_abc_set q) x ∨ x = 2 ∨ (1147 ≤ x ∧ x ≤ 1157) ∨ (1301 + 1147 ≤ x ∧ x ≤ 1301 + 1157) ∨
      (3*1301 + 1147 ≤ x ∧ x ≤ 3*1301 + 1157) ∨
    (1301 + q + 1147 ≤ x ∧ x ≤ 1301 + q + 1157) := by
  obtain ⟨hp, hq, hq'⟩ := hq
  have step (b c : ℕ) (hb : b = 0 ∨ b = 1 ∨ b = 3) (hc : c = 0 ∨ c = 1 ∨ c = 3)
      (hs : 1301 * b + q * c ≤ x)
      (ha : let t := x - (1301 * b + q * c)
            t = 0 ∨ t = 1 ∨ (3 ≤ t ∧ t ≤ 1146) ∨ (1158 ≤ t ∧ t ≤ 2301)) :
        isSubsetSum (S_abc_set q) x := by
    have h := S_abc_mem q hp (by omega) (inI_subsetSum _ ha)
      (inI_subsetSum b (by omega)) (inI_subsetSum c (by omega))
    rwa [show x - (1301 * b + q * c) + 1301 * b + q * c = x by omega] at h
  by_cases h : x = 2 ∨ (1147 ≤ x ∧ x ≤ 1157) ∨ (1301 + 1147 ≤ x ∧ x ≤ 1301 + 1157) ∨
      (3*1301 + 1147 ≤ x ∧ x ≤ 3*1301 + 1157) ∨
      (1301 + q + 1147 ≤ x ∧ x ≤ 1301 + q + 1157)
  · exact Or.inr h
  left
  by_cases h1 : x ≤ 2301
  · exact step 0 0 (by decide) (by decide) (by omega) (by dsimp only; omega)
  by_cases h2 : x ≤ 1301 + 2301
  · by_cases he : 1301 + 1147 ≤ x ∧ x ≤ 1301 + 1157
    · exact step 0 1 (by decide) (by decide) (by omega) (by dsimp only; omega)
    exact step 1 0 (by decide) (by decide) (by omega) (by dsimp only; omega)
  by_cases h3 : x ≤ 1301 + q + 2301
  · exact step 1 1 (by decide) (by decide) (by omega) (by dsimp only; omega)
  by_cases h4 : x ≤ 3 * 1301 + 1157
  · exact step 3 0 (by decide) (by decide) (by omega) (by dsimp only; omega)
  exact step 3 0 (by decide) (by decide) (by omega) (by dsimp only; omega)

private lemma S_abc_gap (q : ℕ) (hq : q.Prime ∧ 1303 ≤ q ∧ q ≤ 1636)
    (x : ℕ) (hx : x < 5100) :
    ∃ x', x' ≤ x ∧ x - x' ≤ 11 ∧ isSubsetSum (S_abc_set q) x' := by
  have h0 := isSubsetSum_zero (1155 : ℕ).divisors
  have h1 := inI_subsetSum 1 (by decide)
  have h2 := inI_subsetSum 1146 (by decide)
  have hq' : 1301 < q := by have := hq.2.1; omega
  rcases low q x hq hx with h | h | h | h | h | h
  · exact ⟨x, le_rfl, by omega, h⟩
  · exact ⟨0, by omega, by omega, isSubsetSum_zero _⟩
  · exact ⟨1146+1301*0+q*0, by omega, by omega, S_abc_mem q hq.1 hq' h2 h0 h0⟩
  · exact ⟨1146+1301*1+q*0, by omega, by omega, S_abc_mem q hq.1 hq' h2 h1 h0⟩
  · exact ⟨1146+1301*3+q*0, by omega, by omega, S_abc_mem q hq.1 hq' h2 (inI_subsetSum 3 (by decide)) h0⟩
  · exact ⟨1146+1301*1+q*1, by omega, by omega, S_abc_mem q hq.1 hq' h2 h1 h1⟩

-- In the remaining upper gap, replace P by the seventh prime r.
-- This moves the residual sum below 1147 without making it too small.
private lemma small (A n q r x : ℕ) (hq : q.Prime ∧ 1303 ≤ q ∧ q ≤ 1636)
    (hl : q+2 ≤ r) (hu : r ≤ 2200)
    (hql : q = 1301 ∨ q = 1303 ∨ q = 1307 ∨ 1309 ≤ q)
    (hexc : x = 2454 → 1309 ≤ r)
    (hs : S_abc_set q ⊆ A.divisors) (hn : A.divisors ⊆ n.divisors)
    (hnd : ¬ r ∣ A) (hr : r ∈ n.divisors)
    (hx : x < 5100) (h3 : x % 3 = 0) (h4 : x % 4 = 2) :
    isSubsetSum n.divisors x := by
  have hqmin := hq.2.1
  have finish (z : ℕ) (hz : isSubsetSum (S_abc_set q) z) (he : x = r+z) :
      isSubsetSum n.divisors x := by
    obtain ⟨s, hsub, hsum⟩ := isSubsetSum_mono hs hz
    have hnot : r ∉ s := fun h => hnd (Nat.dvd_of_mem_divisors (hsub h))
    refine ⟨insert r s, Finset.insert_subset hr (hsub.trans hn), ?_⟩
    rw [Finset.sum_insert hnot, hsum, he]
  rcases low q x hq hx with h | h | h | h | h | h
  · exact isSubsetSum_mono (hs.trans hn) h
  · omega
  · omega
  · have he : x = 2454 := by omega
    have hr' := hexc he
    exact finish _ (S_abc_mem q hq.1 (by omega) (inI_subsetSum (x-r) (by omega))
      (isSubsetSum_zero _) (isSubsetSum_zero _)) (by omega)
  · have he : x = 1155 + 1301 * 3 + q * 0 := by omega
    rw [he]
    exact isSubsetSum_mono (hs.trans hn) (S_abc_mem q hq.1 (by omega)
      (isSum1155_sound 1155 (by decide)) (inI_subsetSum 3 (by decide)) (isSubsetSum_zero _))
  have hlo := hq.2.1
  have hb := S_abc_mem q hq.1 (by omega) (inI_subsetSum (x-q-r) (by omega))
    (isSubsetSum_zero _) (inI_subsetSum 1 (by decide))
  exact finish _ hb (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L317 (via LTS Wiki)
private lemma S_base_covers (q : ℕ) (hq : q.Prime ∧ 1303 ≤ q ∧ q ≤ 1636)
    (x : ℕ) (hx1 : 5100 ≤ x) (hx2 : x ≤ 1942702638) :
    isSubsetSum (1155 * 1301 * q).divisors x := by
  have hlo := hq.2.1
  have hhi := hq.2.2
  have hdisj : Disjoint (S_abc_set q) ((1155 : ℕ).divisors.image ((1301 * q) * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    have hbig : 1301 * q ≤ 1301 * q * y := Nat.le_mul_of_pos_right _ hy1
    simp only [S_abc_set, Finset.mem_union, Finset.mem_image] at hz1
    rcases hz1 with (hz1 | ⟨w, hw, hweq⟩) | ⟨w, hw, hweq⟩
    · have := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hz1).1; omega
    · have hwle := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hw).1
      have h1 : 1301 * q * y ≤ 1301 * 1155 := by rw [← hweq]; exact Nat.mul_le_mul_left 1301 hwle
      have h2 : 1301 * 1155 < 1301 * q := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      omega
    · have h1301_dvd : 1301 ∣ w := by
        have h2 : q * (1301 * y) = q * w := by linarith
        have h3 : 1301 * y = w := Nat.eq_of_mul_eq_mul_left (by omega) h2
        exact ⟨y, h3.symm⟩
      have hdvd : 1301 ∣ 1155 := dvd_trans h1301_dvd (Nat.mem_divisors.mp hw).1
      revert hdvd; decide
  have hsub : S_abc_set q ∪ (1155 : ℕ).divisors.image ((1301 * q) * ·) ⊆ (1155 * 1301 * q).divisors := by
    refine Finset.union_subset (S_abc_subset_divisors q (by omega)) ?_
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, by omega⟩
    rcases hy.1 with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  let m := 1301 * q
  have hm : 0 < m := by dsimp [m]; omega
  let d := (x - 5100) / m
  have hd0 : 0 ≤ d := Nat.zero_le d
  have hd : d ≤ 1146 := by
    have hx : x - 5100 < 1147 * m := by dsimp [m]; omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hx)
  have hde : m * d + (x - 5100) % m = x - 5100 := Nat.div_add_mod _ _
  have hrem : (x - 5100) % m < m := Nat.mod_lt _ hm
  have hm2 : 2 * m + 5100 ≤ 4278658 := by dsimp [m]; omega
  have huse (b : ℕ) (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 1146))
      (hlo : m * b + 5100 ≤ x) (hhi : x ≤ m * b + 4278658) :
      isSubsetSum (1155 * 1301 * q).divisors x := by
    have hs := S_abc_covers_range q hq (x - m * b) (by omega) (by omega)
    have he : x - m * b + m * b = x := by omega
    rw [← he]
    exact isSubsetSum_mono hsub (isSubsetSum_add_disj hdisj hs
      (isSubsetSum_image_mul hm (inI_subsetSum b (by omega))))
  by_cases h2 : d = 2
  · rw [h2] at hde
    exact huse 1 (by omega) (by omega) (by omega)
  · exact huse d (by omega) (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L484 (via LTS Wiki)
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 5100 ≤ U) (hstep : 12 * p ≤ U - 5100 + 1)
    (hcov : ∀ x, 5100 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 5100 → ∃ b', b' ≤ b ∧ b - b' ≤ 11 ∧ isSubsetSum A.divisors b') :
    ∀ x, 5100 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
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
      have hUk_ge : 5100 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 11 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 5100
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 5100) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 5100 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 5100) = p * b0 + (x - 5100) % p := (Nat.div_add_mod (x - 5100) p).symm
      have hmod : (x - 5100) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 5100 ≤ a := by omega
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
private lemma ratio_three (K L a b c q r s : ℕ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hq : a ≤ q) (hr : b ≤ r) (hs : c ≤ s)
    (h : K * a * b * c ≤ L * (a - 1) * (b - 1) * (c - 1)) :
    K * q * r * s ≤ L * (q - 1) * (r - 1) * (s - 1) := by
  have dec (t y : ℕ) (ht : 1 < t) (hy : t ≤ y) : (t - 1) * y ≤ t * (y - 1) := by
    have ht' : 1 ≤ t := by omega
    have hy' : 1 ≤ y := by omega
    zify [ht', hy']
    linarith
  have h1 := Nat.mul_le_mul_left K
    (Nat.mul_le_mul (Nat.mul_le_mul (dec a q ha hq) (dec b r hb hr)) (dec c s hc hs))
  have h2 := Nat.mul_le_mul_right ((q - 1) * (r - 1) * (s - 1)) h
  have h0 : 0 < (a - 1) * (b - 1) * (c - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ h0
  linarith only [h1, h2]
-- If r occurs twice, the divisors r²d with d ∣ 1155 are disjoint
-- from the divisors of 1155rs. The shifts below come from subset
-- sums of 1155. Consecutive shifts overlap even for the largest r.
private lemma add_square (r s : ℕ) (hp : r.Prime) (hs : 0 < s)
    (hnd : ¬ r ∣ 1155 * s) (hr : r ≤ 1636) (hshi : s ≤ 1636)
    (hcov : ∀ x, 5100 ≤ x → x ≤ 1942702638 → isSubsetSum (1155 * r * s).divisors x) :
    ∀ x, 5100 ≤ x → x ≤ (1155 * r^2 * s)/710 →
      isSubsetSum (1155 * r^2 * s).divisors x := by
  have hrp := hp.pos
  have hrr : 0 < r^2 := by positivity
  have hdisj : Disjoint (1155*r*s).divisors
      ((1155:ℕ).divisors.image (r^2 * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hz'
    have h : r * r ∣ r * (1155*s) := by
      rw [show r * (1155*s) = 1155*r*s by ring, ← sq]
      exact dvd_trans (dvd_mul_right (r^2) d) (Nat.dvd_of_mem_divisors hz)
    exact hnd ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
  have hsub : (1155*r*s).divisors ∪ ((1155:ℕ).divisors.image (r^2 * ·)) ⊆
      (1155*r^2*s).divisors := by
    refine Finset.union_subset ?_ ?_
    · exact Nat.divisors_subset_of_dvd (by positivity) ⟨r, by ring⟩
    · intro z hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.mem_divisors.mpr ⟨dvd_trans (mul_dvd_mul_left (r^2)
        (Nat.dvd_of_mem_divisors hd)) ⟨s, by ring⟩, by positivity⟩
  have hr2 := Nat.pow_le_pow_left hr 2
  have width : 500 * r^2 + 5100 ≤ 1942702638 := by omega
  intro x hL hU
  have hx : x ≤ 1942702638 + r^2*2300 := by
    have hA : 1155*r^2*s ≤ (1155*1636)*r^2 := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hshi)
    omega
  have use_shift (k : ℕ) (hk : (k=0 ∨ 3 ≤ k ∧ k ≤ 1146 ∨ 1158 ≤ k ∧ k ≤ 2301))
      (hl : 5100 + r^2*k ≤ x) (hu : x ≤ 1942702638 + r^2*k) :
      isSubsetSum (1155*r^2*s).divisors x := by
    have h := isSubsetSum_add_disj hdisj
      (hcov (x - r^2*k) (by omega) (by omega)) (isSubsetSum_image_mul hrr (inI_subsetSum k (by omega)))
    rw [Nat.sub_add_cancel (show r^2*k ≤ x by omega)] at h
    exact isSubsetSum_mono hsub h
  by_cases h0 : x ≤ 1942702638
  · exact use_shift 0 (by decide) (by omega) (by omega)
  by_cases h1 : x ≤ 1942702638 + r^2*500
  · exact use_shift 500 (by decide) (by omega) h1
  by_cases h2 : x ≤ 1942702638 + r^2*1000
  · exact use_shift 1000 (by decide) (by omega) h2
  by_cases h3 : x ≤ 1942702638 + r^2*1500
  · exact use_shift 1500 (by decide) (by omega) h3
  by_cases h4 : x ≤ 1942702638 + r^2*2000
  · exact use_shift 2000 (by decide) (by omega) h4
  exact use_shift 2300 (by decide) (by omega) hx


private lemma close_primes (q : ℕ) (hq : q.Prime) (hl : 1299 ≤ q) :
    q = 1301 ∨ q = 1303 ∨ q = 1307 ∨ 1309 ≤ q := by
  by_cases h : 1309 ≤ q
  · omega
  have hu : q ≤ 1308 := by omega
  interval_cases q <;> first | omega | norm_num at hq

-- The only possible residual obstruction is 2454 with r below 1309.
-- A single copy of P forces an extra factor shared with 1155.
-- With P squared all other exponents are 1 by the size bound.
private lemma exceptional (q r t a b c d : ℕ) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hab : a+b ≤ 3) (hl : 1303 ≤ q) (hrl : q+2 ≤ r) (htl : r+2 ≤ t)
    (hsize : 1155 * 1301^a * q^b * r^c * t^d < 10^21)
    (heq : 2304 * ArithmeticFunction.sigma 1 (1301^a) * ArithmeticFunction.sigma 1 (q^b) *
      ArithmeticFunction.sigma 1 (r^c) * ArithmeticFunction.sigma 1 (t^d) =
      2 * (1155 * 1301^a * q^b * r^c * t^d) + 2454) :
    1309 ≤ r := by
  by_contra! h
  have hq' := close_primes q hq (by omega)
  have hr' := close_primes r hr (by omega)
  by_cases h1 : a = 1
  · have hs : ArithmeticFunction.sigma 1 (1301^1) = 1302 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 1301)]
      norm_num [Finset.sum_range_succ]
    rw [h1, hs, pow_one] at heq
    have hleft : 7 ∣ 2304 * 1302 * ArithmeticFunction.sigma 1 (q^b) *
        ArithmeticFunction.sigma 1 (r^c) * ArithmeticFunction.sigma 1 (t^d) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by decide : 7 ∣ 2304 * 1302) _) _) _
    have hright : 7 ∣ 2 * (1155 * 1301 * q^b * r^c * t^d) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 7 ∣ 1155 * 1301) _) _) _) _
    omega
  have h2 : a = 2 := by omega
  have hb1 : b = 1 := by omega
  rw [h2,hb1,pow_one] at hsize
  have hcd : c + d ≤ 2 := by
    by_contra! hbad
    apply hsize.not_ge
    have ht' : 1297^3 ≤ r^c * t^d := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 1297) (by omega : 3 ≤ c+d))
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    rw [mul_assoc (1155 * 1301^2 * q)]
    exact le_trans (by decide : 10^21 ≤ 1155 * 1301^2 * 1297 * 1297^3)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ht')
  have hsig (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 (p^1) = p+1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    simp [Finset.sum_range_succ, add_comm]
  have hP : ArithmeticFunction.sigma 1 (1301^2) = 1693903 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 1301)]
    norm_num [Finset.sum_range_succ]
  rw [h2,hb1,show c = 1 by omega,show d = 1 by omega,
    hsig q hq, hsig r hr, hsig t ht, hP, pow_one,pow_one,pow_one] at heq
  rcases hq' with hq' | hq' | hq' | hq' <;>
    rcases hr' with hr' | hr' | hr' | hr' <;> first | omega |
      (rw [hq',hr'] at heq; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L617 (via LTS Wiki)
set_option maxHeartbeats 950000 in
private lemma main_core (q next : ℕ) (hqp : q.Prime) (hq_ge : 1303 ≤ q) (hnext : next = q + 2)
    (e1 e2 p3 e3 p4 e4 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hnext_le : next ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1301 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1301 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1301 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4
  have h1301 : Nat.Prime 1301 := by norm_num
  have hp3_ge : 1307 ≤ p3 := by
    have h := close_primes p3 hp3 (by omega)
    omega
  have hp4_ge : 1307 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1301 ^ e1) :=
    (h1301.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1301 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hqp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
  have hcop3 : Nat.Coprime (1155 * 1301 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1301 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1301 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1]
    dsimp [n]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1301 e1 h1301
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1301 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1300 * ArithmeticFunction.sigma 1 (1301 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1301 * 1301 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1301 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1300 * ArithmeticFunction.sigma 1 (1301 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1301 * q * p3 * p4 * n =
        1155 * 2304 * ((1301 * 1301 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      dsimp [n]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hforce : ¬ 2304 * 1301 * q * p3 * p4 ≤
      2 * 1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1) := by
    intro h
    have hc := lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have hd := Nat.mul_le_mul_right n h
    linarith only [hc,hd]
  have hq_hi : q ≤ 1636 := by
    by_contra! hq'
    apply hforce
    exact ratio_three (2304 * 1301) (2 * 1155 * 1300) (1636+1) (1636+3) (1636+5)
      q p3 p4 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  have hp3_hi : p3 ≤ 2200 := by
    by_contra! h
    apply hforce
    exact ratio_three (2304 * 1301) (2 * 1155 * 1300) 1303 2201 2203
      q p3 p4 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  have hp4_lt : p4 < 9000 := by
    by_contra! hp'
    apply hforce
    exact ratio_three (2304 * 1301) (2 * 1155 * 1300) 1303 (1303+2) 9000
      q p3 p4 (by decide) (by decide) (by decide) (by omega) (by omega) hp' (by decide)
  have hq : q.Prime ∧ 1303 ≤ q ∧ q ≤ 1636 := ⟨hqp, hq_ge, hq_hi⟩

  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1301 ^ 4 ≤ 1301 ^ e1 * q ^ e2 := by
      calc 1301 ^ 4 ≤ 1301 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1301 ^ e1 * 1301 ^ e2 := pow_add 1301 e1 e2
        _ ≤ 1301 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1307 * 1307 ≤ p3 ^ e3 * p4 ^ e4 := by
      have h1 : 1307 ≤ p3 ^ e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h2 : 1307 ≤ p4 ^ e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      exact Nat.mul_le_mul h1 h2
    have hbig : 1155 * 1301 ^ 4 * (1307 * 1307) ≤ n := by
      dsimp [n]
      calc 1155 * 1301 ^ 4 * (1307 * 1307)
          ≤ 1155 * (1301 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1301 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 10 ^ 21 < 1155 * 1301 ^ 4 * (1307 * 1307) := by decide
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n
  have hR_tight : 10000 * R < 14 * n := by
    have hcoeff : 10000 * (2304 * 1301 * q * p3 * p4) ≤
        20014 * (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      simpa only [mul_assoc] using ratio_three (10000 * (2304 * 1301)) (20014 * (1155 * 1300))
        1303 (1303 + 2) (1303 + 4) q p3 p4 (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by decide)
    have hlt : (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1301 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1301 * q * p3 * p4)) * n := by ring
        _ ≤ (20014 * (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1300 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20014 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1301 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by dsimp [n]; exact ⟨385 * 1301 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  set A : ℕ := 1155 * 1301 ^ e1 * q ^ e2
  have hA_pos : 0 < A := by positivity
  have hA_sub : (1155 * 1301 * q).divisors ⊆ A.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    refine ⟨dvd_trans hz.1 ?_, by omega⟩
    dsimp [A]
    have h1 : 1301 ∣ 1301 ^ e1 := dvd_pow_self 1301 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    have := mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2
    simpa [mul_assoc] using this
  have hAn_sub : A.divisors ⊆ n.divisors := by
    intro z hz
    rw [Nat.mem_divisors] at hz ⊢
    exact ⟨dvd_trans hz.1 ⟨p3 ^ e3 * p4 ^ e4, by dsimp [n, A]; ring⟩, by omega⟩
  have hR_even : R % 4 = 2 := by
    have hsig2 : 4 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨576 * ArithmeticFunction.sigma 1 (1301 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hodd : Odd n := by
      have hu : Odd 1155 := by decide
      exact (((hu.mul ((h1301.odd_of_ne_two (by decide)).pow)).mul
        ((hqp.odd_of_ne_two (by omega)).pow)).mul
        ((hp3.odd_of_ne_two (by omega)).pow)).mul ((hp4.odd_of_ne_two (by omega)).pow)
    obtain ⟨j, hj⟩ := hodd
    omega
  have hp3_ndvd : ¬ p3 ∣ A := by
    intro hd
    have h1 : p3 ∣ Nat.gcd A (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
    rw [hcop3.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by decide) h1; omega
  by_cases hR_small : R < 5100
  · have hd : p3 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p3 (by omega : e3 ≠ 0)) _) _
    have hexc : R = 2454 → 1309 ≤ p3 := by
      intro he
      apply exceptional q p3 p4 e1 e2 e3 e4 hqp hp3 hp4 he1 he2 he3 he4 he12 hq_ge
        (by omega) hp34 hbound
      rw [← hsig_eq]
      change (∑ i ∈ n.divisors, i) = 2*n+2454
      omega
    exact small A n q p3 R hq (by omega) hp3_hi (close_primes _ hqp (by omega)) hexc ((S_abc_subset_divisors q hqp.pos).trans hA_sub)
      hAn_sub hp3_ndvd (Nat.mem_divisors.mpr ⟨hd, hn_pos.ne'⟩) hR_small hR_mod3 hR_even
  · have hA_gap : ∀ b, b < 5100 → ∃ b', b' ≤ b ∧ b - b' ≤ 11 ∧ isSubsetSum A.divisors b' := by
      intro b hb
      rcases S_abc_gap q hq b hb with ⟨b', h1, h2, h3⟩
      exact ⟨b', h1, h2, isSubsetSum_mono ((S_abc_subset_divisors q (by omega)).trans hA_sub) h3⟩
    have hp4_ndvd : ¬ p4 ∣ A * p3 ^ e3 := by
      intro hd
      have h1 : p4 ∣ Nat.gcd (A * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
      rw [hcop4.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    have hAp3_gap : ∀ b, b < 5100 → ∃ b', b' ≤ b ∧ b - b' ≤ 11 ∧ isSubsetSum (A * p3 ^ e3).divisors b' := by
      intro b hb
      rcases hA_gap b hb with ⟨b', h1, h2, h3⟩
      refine ⟨b', h1, h2, isSubsetSum_mono ?_ h3⟩
      intro z hz
      rw [Nat.mem_divisors] at hz ⊢
      exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp3.ne_zero)⟩
    have hn_eq : n = A * p3 ^ e3 * p4 ^ e4 := rfl
    have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
    rw [hn_eq]
    have hinit := S_base_covers q hq
    have hA_cov : ∀ x, 5100 ≤ x → x ≤ A/710 → isSubsetSum A.divisors x := by
      have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [A, pow_one]
        exact fun x h1 h2 => hinit x h1 (by omega)
      · have hnd : ¬ 1301 ∣ 1155 * q := by
          intro h
          rcases h1301.dvd_mul.mp h with h | h
          · revert h; decide
          · have := (Nat.dvd_prime hqp).mp h
            omega
        simpa only [A, pow_one] using
          add_square 1301 q h1301 hqp.pos hnd (by decide) hq_hi hinit
      · have hnd : ¬ q ∣ 1155 * 1301 := by
          intro h
          rcases hqp.dvd_mul.mp h with h | h
          · have := Nat.le_of_dvd (by decide) h; omega
          · have := Nat.le_of_dvd (by decide) h; omega
        have hcov' := add_square q 1301 hqp (by decide) hnd hq_hi (by decide)
          (by rw [mul_right_comm 1155 q]; exact hinit)
        simp only [A, pow_one]
        rw [mul_right_comm 1155 1301 (q^2)]
        exact hcov'
    have hAmin : 1155 * 1301 * 1303 ≤ A := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e1 ≠ 0) 1301))
        (le_trans hq_ge (Nat.le_self_pow (by omega : e2 ≠ 0) q))
    have h1 := prop_prime_pow A p3 e3 (A/710) hA_pos hp3 hp3_ndvd (by omega) (by omega) hA_cov hA_gap
    have hU1 : A/710 ≤ A/710 * p3 ^ e3 := Nat.le_mul_of_pos_right _ hp3_pow1
    have h2 := prop_prime_pow (A * p3 ^ e3) p4 e4 (A/710 * p3 ^ e3) (by positivity)
      hp4 hp4_ndvd (by omega) (by omega) h1 hAp3_gap
    apply h2 R (by omega)
    have hl : 14*A ≤ 10000*(A/710) := by omega
    have hr : 14*n ≤ 10000*(A/710 * p3^e3 * p4^e4) := by
      rw [hn_eq]
      simpa only [mul_assoc] using
        Nat.mul_le_mul_right (p4^e4) (Nat.mul_le_mul_right (p3^e3) hl)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.lean#L919 (via LTS Wiki)
lemma solve_closes_1301 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1303) ∧ ys.length = 3 →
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
  rcases ys with _ | ⟨x6, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hx6c, _, hx6p, _, hx6e, hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [x6, y1, y2]).map fun (p, e) => p ^ e).prod =
      1155 * 1301 ^ x5.2 * x6.1 ^ x6.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core x6.1 (x6.1 + 2) hx6p hx6c rfl x5.2 x6.2 y1.1 y1.2 y2.1 y2.2
    hx5e hx6e hy1e hy2e hy1p hy2p hy1c hy2c hbound hweird

end ProofErdos470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro _
  exact ProofErdos470.solve_closes_1301
