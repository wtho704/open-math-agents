import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A finite product of one plus reciprocals, with one distinguished factor.

The minimum bound adapts @Timochouk's argument. Keeping the distinguished
factor separate also covers the case where the distinguished factor belongs to S. -/

namespace ProductExponents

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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L135 (via LTS Wiki)
private lemma min_bound {k a m : ℕ} {r : ℚ} {T : Finset ℕ}
    (hcard : T.card ≤ k) (hm0 : 0 < m) (ha : m ≤ a)
    (hmin : ∀ q ∈ T, m ≤ q)
    (hprod : (1 + 1 / ((a : ℕ) : ℚ)) * (∏ q ∈ T, (1 + 1 / (q : ℚ))) = r) :
    m ≤ ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊ := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have hx0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have hx1 : 1 / (m : ℚ) ≤ 1 := by
    rw [div_le_one hmq]; exact_mod_cast hm0
  have ha0 : 0 < a := hm0.trans_le ha
  have hy0 : (0 : ℚ) < 1 / ((a : ℕ) : ℚ) := by positivity
  have hr : 0 < r - 1 := by
    rw [← hprod]
    nlinarith [one_le_prod_aux T]
  have h1 : (∏ q ∈ T, (1 + 1 / (q : ℚ))) ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
    exact add_le_add_right (one_div_le_one_div_of_le hmq (by exact_mod_cast hmin q hq)) _
  have hup : r ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) := by
    apply le_trans _ (pow_le_linear hx0 hx1 (k+1))
    rw [← hprod, pow_succ']
    exact mul_le_mul (add_le_add_right (one_div_le_one_div_of_le hmq
      (by exact_mod_cast ha)) _) (h1.trans (pow_le_pow_right₀ (by linarith) hcard))
      (by positivity) (by positivity)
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

private def possible (k : ℕ) (r : ℚ) : Set ℕ :=
  {a | ∃ S : Finset ℕ, S.card < k ∧ (∀ q ∈ S, 0 < q) ∧
    (1 + 1 / ((a : ℕ) : ℚ)) * (∏ q ∈ S, (1 + 1 / (q : ℚ))) = r}

private lemma finite_possible (k : ℕ) : ∀ r : ℚ, (possible k r).Finite := by
  induction k with
  | zero =>
    intro r
    apply Set.finite_empty.subset
    rintro a ⟨S,h,_,_⟩
    omega
  | succ k ih =>
    intro r
    let B := ⌈(2 : ℚ) ^ (k+1) / (r - 1)⌉₊
    refine ((Set.finite_Iic B).union ((Set.finite_Iic B).biUnion
      (fun q _ => ih (r / (1 + 1 / (q : ℚ)))))).subset ?_
    rintro a ⟨S,hcard,hpos,heq⟩
    by_cases ha : a ≤ B
    · exact Or.inl (Set.mem_Iic.mpr ha)
    have hs : ∃ q ∈ S, q ≤ B := by
      by_contra! h
      have hpow : B+1 ≤ a := by omega
      have hh : B+1 ≤ B := min_bound (k := k) (by omega) (by omega) hpow
        (fun q hq => h q hq) heq
      omega
    obtain ⟨q,hq,hB⟩ := hs
    refine Or.inr (Set.mem_biUnion (x := q) (Set.mem_Iic.mpr hB) ?_)
    refine ⟨S.erase q,?_,fun p hp => hpos _ (Finset.mem_of_mem_erase hp),?_⟩
    · have := Finset.card_pos.mpr (show S.Nonempty from ⟨q,hq⟩)
      rw [Finset.card_erase_of_mem hq]; omega
    · rw [eq_div_iff (by positivity : (1 : ℚ) + 1 / q ≠ 0), ← heq,
        ← Finset.mul_prod_erase S _ hq]
      ring

end ProductExponents

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2.H1 := by
  intro A B k hA hB
  obtain ⟨M,hM⟩ := (ProductExponents.finite_possible (k+1) ((B:ℚ)/A)).bddAbove
  refine ⟨M, ?_⟩
  intro x S hcard hpos heq
  by_cases hx0 : x = 0
  · omega
  have hx : 0 < x := Nat.pos_of_ne_zero hx0
  apply hM
  refine ⟨S,by omega,hpos,?_⟩
  have hd : (0 : ℚ) < A := by exact_mod_cast hA
  have hs : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hrat := congrArg (Nat.cast : ℕ → ℚ) heq
  push_cast at hrat ⊢
  rw [Finset.prod_congr rfl (fun p hp => by
    rw [add_comm (1 : ℚ), div_add_one (by exact_mod_cast (hpos p hp).ne')])]
  rw [Finset.prod_div_distrib, add_comm (1 : ℚ), div_add_one (by positivity)]
  field_simp
  simp only [add_comm (1:ℚ)] at hrat ⊢
  linear_combination hrat
