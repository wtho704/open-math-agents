import OMAStatements.S_mo_267200

/- Pólya–Vinogradov lemmas by @JJYYY-JJY, adapted there from
   github.com/lsernau/grh-lean, grh/src/Lib/Analytic/PolyaVinogradov.lean (Apache-2.0). -/
section
open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat
namespace New
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-337565.lean#L40-L50 (via LTS Wiki)
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  -- Fourier inversion at `-1`: the Gauss sum times its complex conjugate is `q`.
  have h_dft : dft (χ : ZMod q → ℂ) = fun k : ZMod q ↦ χ⁻¹ (-k) * gaussSum χ stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h_inversion : dft (dft (χ : ZMod q → ℂ)) (-1) = q := by simp [dft_dft]
  have h_conj : star (gaussSum χ stdAddChar) * gaussSum χ stdAddChar = q := by
    rw [← h_inversion, h_dft, dft_mul_const, dft_comp_neg, star_gaussSum_eq]
    simp [fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift]
  have h_sq : ‖gaussSum χ stdAddChar‖ * ‖gaussSum χ stdAddChar‖ = q := by
    simpa using congrArg norm h_conj
  rw [← h_sq, Real.sqrt_mul_self (norm_nonneg _)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-337565.lean#L54-L69 (via LTS Wiki)
lemma four_mul_le_norm_stdAddChar_sub_one {k : ZMod q} {x : ℝ} (hx : (k.val : ℝ) = q * x)
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ 1) : 4 * (x * (1 - x)) ≤ ‖stdAddChar k - 1‖ := by
  -- With `y = π x / 2` the chord has length `2 sin (2 y) = 4 sin y cos y`, where `sin y ≥ x` and
  -- `cos y ≥ 1 - x` by concavity.
  have h_sin : x ≤ Real.sin (π / 2 * x) := le_sin_mul hx_nonneg hx_le
  have h_cos : 1 - x ≤ Real.cos (π / 2 * x) := by
    simpa [field] using
      one_sub_mul_le_cos (by positivity) (mul_le_of_le_one_right pi_div_two_pos.le hx_le)
  have h_angle : 2 * π * (q * x / q) / 2 = 2 * (π / 2 * x) := by field [NeZero.ne]
  calc 4 * (x * (1 - x))
      ≤ 4 * (Real.sin (π / 2 * x) * Real.cos (π / 2 * x)) := by nlinarith
    _ = 2 * Real.sin (2 * (π / 2 * x)) := by linear_combination -2 * Real.sin_two_mul (π / 2 * x)
    _ ≤ ‖stdAddChar k - 1‖ := by
        rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
          norm_exp_I_mul_ofReal_sub_one, h_angle]
        exact le_norm_self _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-337565.lean#L74-L94 (via LTS Wiki)
lemma norm_sum_stdAddChar_pow_le {k : ZMod q} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤
      q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
  have hq_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  let x : ℝ := k.val / q
  have hx : (k.val : ℝ) = q * x := (mul_div_cancel₀ _ hq_pos.ne').symm
  have hx_pos : 0 < x := div_pos (mod_cast val_pos.mpr hk) hq_pos
  have hx_lt : x < 1 := (div_lt_one hq_pos).mpr (mod_cast k.val_lt)
  have h_sub_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have h_ne : stdAddChar k ≠ 1 := by simpa using injective_stdAddChar.ne hk
  calc ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖
      = ‖stdAddChar k ^ (X + 1) - stdAddChar k ^ 1‖ / ‖stdAddChar k - 1‖ := by
        rw [← Ico_add_one_add_one_eq_Ioc, zero_add, geom_sum_Ico h_ne (Nat.le_add_left 1 X),
          norm_div]
    _ ≤ (1 + 1) / (4 * (x * (1 - x))) := by
        grw [norm_sub_le, ← four_mul_le_norm_stdAddChar_sub_one hx hx_pos.le hx_lt.le]
        simp [norm_pow, AddChar.norm_apply]
    _ = q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_sub (val_le k), hx]
        field_simp
        ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-337565.lean#L98-L129 (via LTS Wiki)
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  -- Fourier inversion; the Fourier coefficients of `χ` are `χ⁻¹ (-k)` times the Gauss sum.
  have h_expand : ∑ v ∈ Ioc 0 X, χ v = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      (∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum,
      sum_comm (s := Ioc 0 X), ← sum_smul, hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  -- The term `k = 0` vanishes, and the bounds `f k` of the others add up to twice a harmonic sum
  -- (the terms `0⁻¹ = 0` do no harm).
  let f (n : ℕ) : ℝ := √q * q / 2 * ((n : ℝ)⁻¹ + ((q - n : ℕ) : ℝ)⁻¹)
  have h_term (k : ZMod q) (hk : k ∈ univ.erase 0) :
      ‖(∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar)‖ ≤ f k.val := by
    grw [norm_mul, norm_mul, norm_le_one, norm_gaussSum_of_isPrimitive hχ,
      norm_sum_stdAddChar_pow_le (ne_of_mem_erase hk)]
    exact le_of_eq (by ring)
  have h_subset : ((univ : Finset (ZMod q)).erase 0).image ZMod.val ⊆ range (q + 1) :=
    image_subset_iff.mpr fun k _ ↦ mem_range.mpr (Nat.lt_succ_of_lt k.val_lt)
  have h_harmonic : ∑ n ∈ range (q + 1), (n : ℝ)⁻¹ = harmonic q := by
    simp [harmonic, sum_range_succ']
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0, f k.val := by
        grw [h_expand, ← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]), norm_mul,
          norm_sum_le_of_le _ h_term]
        simp
    _ ≤ (q : ℝ)⁻¹ * ∑ n ∈ range (q + 1), f n := by
        rw [← sum_image (val_injective q).injOn]
        gcongr
    _ = √q * harmonic q := by
        rw [← mul_sum, sum_add_distrib, sum_flip fun n : ℕ ↦ (n : ℝ)⁻¹, h_harmonic]
        field [NeZero.ne]
    _ ≤ √q * (1 + Real.log q) := by grw [harmonic_le_one_add_log]

end New
end

open OMA.S_mo_267200

namespace HybridEstimate

private noncomputable def s (t : ℝ) : ℂ := -(1 / 2 : ℂ) - t * Complex.I

private lemma re_s (t : ℝ) : (s t).re = -(1 / 2 : ℝ) := by
  simp [s]

private lemma norm_s (t : ℝ) : ‖s t‖ ≤ 1 / 2 + |t| := by
  simpa [s, norm_div, norm_mul] using
    norm_sub_le (-(1 / 2 : ℂ)) ((t : ℂ) * Complex.I)

private lemma powerNorm (t x : ℝ) (hx : 0 < x) :
    ‖(x : ℂ) ^ s t‖ = (Real.sqrt x)⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, re_s, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

private lemma variation (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ s t - (b : ℂ) ^ s t‖ ≤
      (1 + 2 * |t|) * ((Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹) := by
  let r := -(1 / 2 : ℝ)
  let f := fun x : ℝ => (x : ℂ) ^ s t - (a : ℂ) ^ s t
  let F := fun x : ℝ => s t * (x : ℂ) ^ (s t - 1)
  let g := fun x : ℝ => (1 + 2 * |t|) * (a ^ r - x ^ r)
  let G := fun x : ℝ => (1 + 2 * |t|) * (0 - r * x ^ (r - 1))
  have hs : s t ≠ 0 := by
    intro h
    have h' := re_s t
    rw [h] at h'
    norm_num at h'
  have hf (x : ℝ) (hx : a ≤ x) : HasDerivAt f (F x) x :=
    (hasDerivAt_ofReal_cpow_const (ha.trans_le hx).ne' hs).sub_const _
  have hg (x : ℝ) (hx : a ≤ x) : HasDerivAt g (G x) x :=
    ((hasDerivAt_const x (a ^ r)).fun_sub
      (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx).ne'))).const_mul _
  have h : ‖f b‖ ≤ g b := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (a := a) (b := b) (f := f) (f' := F) (B := g) (B' := G)
      (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf x hx.1).hasDerivWithinAt) (by simp [f, g])
      (fun x hx => (hg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hg x hx.1).hasDerivWithinAt) ?_ ⟨hab, le_rfl⟩
    intro x hx
    have hx' := ha.trans_le hx.1
    unfold F G
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re,
      Complex.one_re, re_s]
    refine (mul_le_mul_of_nonneg_right (norm_s t) (by positivity)).trans ?_
    unfold r
    exact le_of_eq (by ring)
  rw [norm_sub_rev]
  simpa only [f, g, r, Real.rpow_neg ha.le, Real.rpow_neg (ha.le.trans hab),
    Real.sqrt_eq_rpow] using h

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)

private noncomputable def plain (N : ℕ) : ℂ := ∑ n ∈ Finset.Ioc 0 N, χ n
private noncomputable def wt (N : ℕ) : ℂ := (((N : ℝ) + 1 : ℝ) : ℂ) ^ s t
private noncomputable def decay (N : ℕ) : ℝ := (Real.sqrt ((N : ℝ) + 1))⁻¹

private lemma decay_nn (N : ℕ) : 0 ≤ decay N := by unfold decay; positivity

private lemma norm_wt (N : ℕ) : ‖wt t N‖ = decay N :=
  powerNorm _ _ (by positivity)

private lemma step (N : ℕ) :
    partialSum χ t (N+1) = partialSum χ t N + χ ((N+1 : ℕ) : ZMod q) * wt t N := by
  unfold partialSum
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
  simp only [wt, s, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one]

private lemma decay_sum (N : ℕ) :
    decay N ≤ 2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N) := by
  have hx : 0 < Real.sqrt ((N : ℝ) + 1) := by positivity
  have hy : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  unfold decay
  apply (inv_le_iff_one_le_mul₀ hx).mpr
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N),
    Real.sq_sqrt (show 0 ≤ (N : ℝ) + 1 by positivity),
    sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N)]

private lemma shortSum (N : ℕ) : ‖partialSum χ t N‖ ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [step, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_wt]
    have h := mul_le_of_le_one_left (decay_nn N) (χ.norm_le_one ((N + 1 : ℕ) : ZMod q))
    simp only [Nat.cast_succ] at h ⊢
    linarith [decay_sum N]

private noncomputable def remainderTerm (N : ℕ) : ℂ :=
  partialSum χ t N - plain χ N * wt t N

private lemma increment (N : ℕ) :
    remainderTerm χ t (N+1) = remainderTerm χ t N +
      plain χ (N+1) * (wt t N - wt t (N+1)) := by
  have hp : plain χ (N+1) = plain χ N + χ ((N+1 : ℕ) : ZMod q) :=
    Finset.sum_Ioc_succ_top (Nat.zero_le N) _
  unfold remainderTerm
  rw [step, hp]
  ring

private lemma longSum {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ N, ‖plain χ N‖ ≤ B) (N : ℕ) :
    ‖partialSum χ t N‖ ≤ 4 * Real.sqrt ((1 + |t|) * B) := by
  let D := (1 + |t|) * B
  have hD : 0 ≤ D := by unfold D; positivity
  let M := ⌊D⌋₊
  have hm : (M : ℝ) ≤ D := Nat.floor_le hD
  have hm' : D < (M : ℝ) + 1 := Nat.lt_floor_add_one D
  have hs : 2 * Real.sqrt M ≤ 2 * Real.sqrt D :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num)
  have ht : D * decay M ≤ Real.sqrt D := by
    unfold decay
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt ((M : ℝ) + 1))).mpr
    exact (Real.mul_self_sqrt hD).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm'.le) (Real.sqrt_nonneg _))
  rcases le_total N M with h | h
  · exact (shortSum χ t N).trans
      (le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (Nat.cast_le.mpr h : (N : ℝ) ≤ M)) (by norm_num))
        (by change 2 * Real.sqrt M ≤ 4 * Real.sqrt D; linarith [Real.sqrt_nonneg D]))
  let C := 1 + 2 * |t|
  have hC : 1 ≤ C := by unfold C; linarith [abs_nonneg t]
  have htail (m : ℕ) : ‖plain χ m * wt t m‖ ≤ B * decay m := by
    rw [norm_mul, norm_wt]
    exact mul_le_mul_of_nonneg_right (bound m) (decay_nn _)
  have hmain : ‖remainderTerm χ t N‖ + B * C * decay N ≤ 4 * Real.sqrt D := by
    induction N, h using Nat.le_induction with
    | base =>
      have h0 := (norm_sub_le (partialSum χ t M) (plain χ M * wt t M)).trans
        (add_le_add (shortSum χ t M) (htail M))
      have hid : B * decay M + B * C * decay M = 2 * (D * decay M) := by
        unfold C D
        ring
      unfold remainderTerm
      linarith only [h0, hs, ht, hid]
    | succ n hn ih =>
      have hv : ‖wt t n - wt t (n+1)‖ ≤ C * (decay n - decay (n+1)) :=
        variation t _ _ (by positivity) (by push_cast; linarith)
      have hterm : ‖plain χ (n+1) * (wt t n - wt t (n+1))‖ ≤
          B * (C * (decay n - decay (n+1))) := by
        rw [norm_mul]
        exact mul_le_mul (bound _) hv (norm_nonneg _) hB
      rw [increment]
      exact le_trans (add_le_add_left (norm_add_le _ _) _) (by linarith only [ih, hterm])
  have heq : partialSum χ t N = remainderTerm χ t N + plain χ N * wt t N := by
    simp [remainderTerm]
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans hmain)
  exact (htail N).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hB hC) (decay_nn N))

end HybridEstimate

theorem OMA.solution : type_of% @OMA.S_mo_267200.main := by
  intro q hq χ hχ X t hX
  let : NeZero q := ⟨by omega⟩
  refine le_min ((HybridEstimate.shortSum χ t _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hX)) (by norm_num))) ?_
  have hlog := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hq.le)
  exact HybridEstimate.longSum χ t (by positivity)
    (fun n => New.norm_sum_le_of_isPrimitive hχ (by omega) n) _
