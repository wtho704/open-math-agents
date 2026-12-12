import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A bound on the number of prime divisors gives a finite set of possible
products. The finiteness argument below is due to @Timochouk. -/

namespace BoundedUnitary

open OMA.R_Erdos1052_erdos_1052_R2

private theorem balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hn,hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rwa [sum_udiv_eq_prod hn.ne'] at hs

-- Section 1. Finiteness of bounded-size solutions of `∏ (1 + 1 / q) = r`.

-- `(1 + x) ^ j ≤ 1 + (2 ^ j - 1) x` on `[0, 1]`.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L106 (via LTS Wiki)
theorem pow_le_linear {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ j : ℕ, (1 + x) ^ j ≤ 1 + ((2 : ℚ) ^ j - 1) * x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : (0 : ℚ) ≤ 2 ^ j - 1 := by
      have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := j)
      linarith
    have hxx : x * x ≤ x := by nlinarith
    calc (1 + x) ^ (j + 1) = (1 + x) ^ j * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℚ) ^ j - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 ^ j) * x + (2 ^ j - 1) * (x * x) := by ring
      _ ≤ 1 + (2 ^ j) * x + (2 ^ j - 1) * x := by
          have := mul_le_mul_of_nonneg_left hxx hc
          linarith
      _ = 1 + ((2 : ℚ) ^ (j + 1) - 1) * x := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L125 (via LTS Wiki)
theorem one_le_prod_aux (S : Finset ℕ) :
    1 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
  have h := Finset.prod_le_prod (s := S) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun q : ℕ => 1 + 1 / (q : ℚ)) (fun _ _ => zero_le_one) (fun q _ => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  simpa using h

-- Bound on the least element.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L134 (via LTS Wiki)
theorem min_le_bound {k : ℕ} {r : ℚ} {T : Finset ℕ} (hT : T ∈ {T : Finset ℕ | T.card ≤ (k + 1) ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}) {m : ℕ}
    (hm : m ∈ T) (hmin : ∀ q ∈ T, m ≤ q) :
    m ≤ ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊ := by
  obtain ⟨hcard, hpos, hprod⟩ := hT
  have hm0 : 0 < m := hpos m hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have hx0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have hx1 : 1 / (m : ℚ) ≤ 1 := by
    rw [div_le_one hmq]; exact_mod_cast hm0
  -- lower bound: r ≥ 1 + 1 / m
  have hlow : 1 + 1 / (m : ℚ) ≤ r := by
    rw [← hprod, ← Finset.mul_prod_erase T _ hm]
    have h1 := one_le_prod_aux (T.erase m)
    have h2 : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by linarith
    nlinarith
  -- upper bound: r ≤ 1 + (2 ^ (k+1) - 1) / m
  have hup : r ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) := by
    have h1 : r ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
      rw [← hprod, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
      · have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith
      · have hq0 : (0 : ℚ) < q := by exact_mod_cast hpos q hq
        have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmin q hq
        have : 1 / (q : ℚ) ≤ 1 / (m : ℚ) := one_div_le_one_div_of_le hmq hmq'
        linarith
    have h2 : (1 + 1 / (m : ℚ)) ^ T.card ≤ (1 + 1 / (m : ℚ)) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) hcard
    exact h1.trans (h2.trans (pow_le_linear hx0 hx1 (k + 1)))
  have hm1 : (0 : ℚ) < 1 / (m : ℚ) := by positivity
  have hr : 0 < r - 1 := by linarith
  have key : (r - 1) * m ≤ (2 : ℚ) ^ (k + 1) := by
    have h3 : (r - 1) * m ≤ ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m :=
      mul_le_mul_of_nonneg_right (by linarith) hmq.le
    have h4 : ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m = (2 : ℚ) ^ (k + 1) - 1 := by
      field_simp
    linarith
  have hmle : (m : ℚ) ≤ (2 : ℚ) ^ (k + 1) / (r - 1) := by
    rw [le_div_iff₀ hr]; linarith
  have := hmle.trans (Nat.le_ceil _)
  exact_mod_cast this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L176 (via LTS Wiki)
theorem good_finite : ∀ (k : ℕ) (r : ℚ), {T : Finset ℕ | T.card ≤ k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}.Finite := by
  intro k
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    intro T hT
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hT.1)
  | succ k ih =>
    intro r
    set B := ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊
    refine ((Set.finite_singleton (∅ : Finset ℕ)).union
      ((Finset.range (B + 1)).finite_toSet.biUnion fun m _ =>
        (ih (r / (1 + 1 / (m : ℚ)))).image (insert m))).subset ?_
    intro T hT
    rcases T.eq_empty_or_nonempty with hE | hne
    · exact Or.inl hE
    right
    set m := T.min' hne
    have hm : m ∈ T := T.min'_mem hne
    have hmin : ∀ q ∈ T, m ≤ q := fun q hq => T.min'_le q hq
    have hB := min_le_bound hT hm hmin
    obtain ⟨hcard, hpos, hprod⟩ := hT
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨m, by omega, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hm⟩
    · rw [Finset.card_erase_of_mem hm]; omega
    · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
    · have hmq : (0 : ℚ) < m := by exact_mod_cast hpos m hm
      have hf : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
      rw [eq_div_iff hf.ne', mul_comm]
      exact (Finset.mul_prod_erase T (fun q : ℕ => 1 + 1 / (q : ℚ)) hm).trans hprod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L208 (via LTS Wiki)
theorem injOn_ppow (n : ℕ) : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq hpq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hfp : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  have h1 : p ∣ q ^ n.factorization q := by
    simp only at hpq
    rw [← hpq]; exact dvd_pow_self p hfp
  exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow h1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L219 (via LTS Wiki)
theorem mem_good {n K : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hK : n.primeFactors.card ≤ K) :
    n.primeFactors.image (fun p => p ^ n.factorization p) ∈ {T : Finset ℕ | T.card ≤ K ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = 2} ∧
      ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n := by
  have hn : n ≠ 0 := h.2.ne'
  have hinj := injOn_ppow n
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact Finset.card_image_le.trans hK
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have hpos : ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := fun p hp => by
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
    rw [Finset.prod_congr rfl (fun p hp => by
      rw [add_comm (1 : ℚ), div_add_one (hpos p hp)])]
    rw [Finset.prod_div_distrib]
    have e1 : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)) = 2 * n := by
      have := congrArg (Nat.cast : ℕ → ℚ) (balance_eq h)
      push_cast at this ⊢
      exact this
    have e2 : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
      have := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn)
      push_cast at this ⊢
      exact this
    rw [e1, e2]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp
  · rw [Finset.prod_image hinj]
    exact prod_primeFactors_pow_self hn

-- Finitely many unitary perfect numbers have at most `K` distinct prime factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L250 (via LTS Wiki)
theorem finite_of_primeFactors_card_le (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}.Finite := by
  refine ((good_finite K 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hK⟩
  obtain ⟨hg, he⟩ := mem_good h hK
  exact ⟨_, hg, he⟩

end BoundedUnitary

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1.H1 := by
  intro k
  obtain ⟨B,hB⟩ := (BoundedUnitary.finite_of_primeFactors_card_le k).bddAbove
  exact ⟨B, fun n hn hk => hB (show n ∈ {m : ℕ | Erdos1052.IsUnitaryPerfect m ∧
    m.primeFactors.card ≤ k} from ⟨hn,hk.le⟩)⟩
