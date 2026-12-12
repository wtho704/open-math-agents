import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A finite product of one plus reciprocals, with factors indexed with repetition.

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
theorem one_le_prod_aux (S : Finset ℕ) (f : ℕ → ℕ) :
    1 ≤ ∏ q ∈ S, (1 + 1 / (f q : ℚ)) := by
  have h := Finset.prod_le_prod (s := S) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun q : ℕ => 1 + 1 / (f q : ℚ)) (fun _ _ => zero_le_one) (fun q _ => by
      have : (0 : ℚ) ≤ 1 / (f q : ℚ) := by positivity
      linarith)
  simpa using h


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L135 (via LTS Wiki)
private lemma min_bound {k a m : ℕ} {r : ℚ} {T : Finset ℕ} {f : ℕ → ℕ}
    (hcard : T.card ≤ k) (hm0 : 0 < m) (ha : m ≤ a)
    (hmin : ∀ q ∈ T, m ≤ f q)
    (hprod : (1 + 1 / ((a : ℕ) : ℚ)) * (∏ q ∈ T, (1 + 1 / (f q : ℚ))) = r) :
    m ≤ ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊ := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have hx0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have hx1 : 1 / (m : ℚ) ≤ 1 := by
    rw [div_le_one hmq]; exact_mod_cast hm0
  have ha0 : 0 < a := hm0.trans_le ha
  have hy0 : (0 : ℚ) < 1 / ((a : ℕ) : ℚ) := by positivity
  have hr : 0 < r - 1 := by
    rw [← hprod]
    nlinarith [one_le_prod_aux T f]
  have h1 : (∏ q ∈ T, (1 + 1 / (f q : ℚ))) ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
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

private def products (k : ℕ) (r : ℚ) : Set ℕ :=
  {b | ∃ (S : Finset ℕ) (f : ℕ → ℕ), S.card ≤ k ∧ (∀ p ∈ S, 0 < f p) ∧
    (∏ p ∈ S, (1 + 1 / (f p : ℚ))) = r ∧ (∏ p ∈ S, f p) = b}

-- Adapt the minimum argument to indexed factors by erasing just one index.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L176 (via LTS Wiki)
private lemma finite_products (k : ℕ) : ∀ r : ℚ, (products k r).Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton 1).subset ?_
    rintro b ⟨S,f,h,_,_,rfl⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h), Finset.prod_empty]
    exact Set.mem_singleton _
  | succ k ih =>
    intro r
    let B := ⌈(2 : ℚ) ^ (k+1) / (r - 1)⌉₊
    refine ((Set.finite_singleton 1).union ((Set.finite_Iic B).biUnion
      (fun m _ => (ih (r / (1 + 1 / (m : ℚ)))).image (fun n => m*n)))).subset ?_
    rintro b ⟨S,f,hcard,hpos,heq,rfl⟩
    rcases S.eq_empty_or_nonempty with hs | hs
    · left; simp [hs]
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image f hs
    have hi0 := hpos i hi
    have hc : (S.erase i).card ≤ k := by rw [Finset.card_erase_of_mem hi]; omega
    rw [← Finset.mul_prod_erase S _ hi] at heq
    have hiB : f i ≤ B := min_bound (f := f) hc hi0 le_rfl
      (fun q hq => hmin q (Finset.mem_of_mem_erase hq)) heq
    refine Or.inr (Set.mem_biUnion (x := f i) (Set.mem_Iic.mpr hiB) ?_)
    refine ⟨∏ p ∈ S.erase i, f p, ?_, Finset.mul_prod_erase S f hi⟩
    refine ⟨S.erase i,f,hc,fun p hp => hpos p (Finset.mem_of_mem_erase hp),?_,rfl⟩
    rw [eq_div_iff (by positivity : (1 : ℚ) + 1 / f i ≠ 0),mul_comm]
    exact heq

private lemma product_bound (k : ℕ) : ∃ B : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ),
    S.card ≤ k → (∏ p ∈ S, (1+f p)) * (1+t) = 2 * (∏ p ∈ S, f p) * t →
      (∏ p ∈ S, f p) ≤ B := by
  obtain ⟨B,hB⟩ := (finite_products (k+1) 2).bddAbove
  refine ⟨B, ?_⟩
  intro S f t hcard heq
  have hpos : 0 < 2 * (∏ p ∈ S, f p) * t := by
    rw [← heq]
    exact Nat.mul_pos (Finset.prod_pos (fun p _ => by omega)) (by omega)
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hpr : (∏ p ∈ S, f p) ≠ 0 := by intro h; simp [h] at hpos
  have hf : ∀ p ∈ S, f p ≠ 0 := Finset.prod_ne_zero_iff.mp hpr
  let j := S.sup id + 1
  have hj : j ∉ S := by
    intro hh
    have h : j ≤ S.sup id := Finset.le_sup (f := id) hh
    unfold j at h
    omega
  let g := Function.update f j t
  have hg (i : ℕ) (hi : i ∈ S) : g i = f i :=
    Function.update_of_ne (by rintro rfl; exact hj hi) _ _
  have hjg : g j = t := Function.update_self _ _ _
  apply le_trans (Nat.le_mul_of_pos_left _ ht)
  apply hB
  refine ⟨insert j S, g, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hj]; omega
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · rwa [hjg]
    · rw [hg i h]; exact Nat.pos_of_ne_zero (hf i h)
  · rw [Finset.prod_insert hj, hjg]
    have hfg : (∏ p ∈ S, (1 + 1 / (g p : ℚ))) =
        ∏ p ∈ S, ((1 + (f p : ℚ)) / f p) := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [hg p hp, add_comm (1 : ℚ), div_add_one (by exact_mod_cast hf p hp)]
    have hpr' : (∏ p ∈ S, (f p : ℚ)) ≠ 0 := by exact_mod_cast hpr
    have hrat := congrArg (Nat.cast : ℕ → ℚ) heq
    push_cast at hrat
    rw [hfg,Finset.prod_div_distrib,add_comm (1:ℚ),div_add_one (by positivity)]
    field_simp
    linear_combination hrat
  · rw [Finset.prod_insert hj, hjg,Finset.prod_congr (s₂ := S) rfl hg]

end ProductExponents

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2.H1 := by
  intro k
  obtain ⟨B,hB⟩ := ProductExponents.product_bound k
  refine ⟨B, ?_⟩
  intro m r hcard hr _ heq
  by_cases hm : m = 0
  · simp [hm]
  have hprod := Nat.prod_primeFactors_pow_factorization hm
  have hb := hB m.primeFactors (fun p => p ^ m.factorization p) r hcard (by
    rw [add_comm (1:ℕ) r, mul_comm _ (r+1)]
    exact heq.trans (congrArg (fun z => 2*z*r) hprod))
  rw [← hprod] at hb
  exact (Nat.padicValNat_le_self m).trans hb
