import OMAStatements.S_mo_319735

/- On the square each Dirichlet eigenmode gives an exact flow because
   the vorticity and stream function are proportional. The initial
   spatial integral cancels out. The squared time derivative norm costs
   a factor of order n² relative to the squared initial L² norm. -/
open OMA.S_mo_319735 MeasureTheory Set Real
open scoped ContDiff

namespace VorticityMode

noncomputable def box : Set Point := Ioo 0 π ×ˢ Ioo 0 π

lemma box_open : IsOpen box := isOpen_Ioo.prod isOpen_Ioo

lemma box_closure : closure box = Icc 0 π ×ˢ Icc 0 π := by
  rw [box, closure_prod_eq, closure_Ioo Real.pi_pos.ne]

noncomputable def wave (k a : ℝ) : Scalar := fun t z =>
  a * exp (-(2*k^2)*t) * sin (k*z.1) * sin (k*z.2)

lemma wave_smooth (k a : ℝ) : ContDiff ℝ ∞ (Function.uncurry (wave k a)) := by
  unfold Function.uncurry wave
  fun_prop

lemma wave_zero (n : ℕ) (a t : ℝ) (z : Point) (hz : z ∈ frontier box) :
    wave n a t z = 0 := by
  rw [frontier, box_closure, box_open.interior_eq] at hz
  obtain ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,hout⟩ := hz
  have he : z.1 = 0 ∨ z.1 = π ∨ z.2 = 0 ∨ z.2 = π := by
    by_contra! h
    exact hout ⟨⟨h₁.lt_of_ne h.1.symm,h₂.lt_of_ne h.2.1⟩,
      ⟨h₃.lt_of_ne h.2.2.1.symm,h₄.lt_of_ne h.2.2.2⟩⟩
  rcases he with h | h | h | h <;> simp [wave, h, Real.sin_nat_mul_pi]

lemma dsin (k x : ℝ) : HasDerivAt (fun y => sin (k*y)) (cos (k*x)*k) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).sin

lemma dcos (k x : ℝ) : HasDerivAt (fun y => cos (k*y)) (-sin (k*x)*k) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).cos

lemma dexp (k x : ℝ) : HasDerivAt (fun y => exp (k*y)) (exp (k*x)*k) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).exp

lemma dx_wave (k a : ℝ) : dx (wave k a) = fun t z =>
    a * exp (-(2*k^2)*t) * (cos (k*z.1)*k) * sin (k*z.2) := by
  funext t z
  exact (((dsin k z.1).const_mul (a * exp (-(2*k^2)*t))).mul_const (sin (k*z.2))).deriv

lemma dy_wave (k a : ℝ) : dy (wave k a) = fun t z =>
    a * exp (-(2*k^2)*t) * sin (k*z.1) * (cos (k*z.2)*k) := by
  funext t z
  exact ((dsin k z.2).const_mul (a * exp (-(2*k^2)*t) * sin (k*z.1))).deriv

lemma lap_wave (k a : ℝ) (t : ℝ) (z : Point) :
    lap (wave k a) t z = -(2*k^2) * wave k a t z := by
  rw [lap, dx_wave, dy_wave]
  unfold dx dy wave
  dsimp only
  rw [((((dcos k z.1).mul_const k).const_mul (a * exp (-(2*k^2)*t))).mul_const
    (sin (k*z.2))).deriv, (((dcos k z.2).mul_const k).const_mul
    (a * exp (-(2*k^2)*t) * sin (k*z.1))).deriv]
  ring

lemma dt_wave (k a t : ℝ) (z : Point) :
    dt (wave k a) t z = -(2*k^2) * wave k a t z := by
  unfold dt wave
  rw [((((dexp (-(2*k^2)) t).const_mul a).mul_const (sin (k*z.1))).mul_const
    (sin (k*z.2))).deriv]
  ring

lemma mode_solves (n : ℕ) (hn : 1 < (n : ℝ)) :
    Solves box 1 (wave n (2*(n:ℝ)^2)⁻¹) (wave n 1) (fun _ _ => 0) := by
  refine ⟨(wave_smooth _ _).contDiffOn, (wave_smooth _ _).contDiffOn,
    continuousOn_const, fun t _ z hz => ⟨wave_zero n _ t z hz, wave_zero n _ t z hz⟩, ?_⟩
  intro t _ z _
  constructor
  · rw [lap_wave, neg_mul, neg_neg]
    have h : (2*(n:ℝ)^2) ≠ 0 := by positivity
    unfold wave
    simp only [← mul_assoc, mul_inv_cancel₀ h]
  · rw [dt_wave, lap_wave, dy_wave, dx_wave, dx_wave, dy_wave]
    ring

lemma mass_pos (n : ℕ) (hn : 1 < (n : ℝ)) : 0 < ∫ z in box, (wave n 1 0 z)^2 := by
  have hc : Continuous (fun z => (wave n 1 0 z)^2) := by
    unfold wave
    fun_prop
  have hK : IsCompact (closure box) := by
    rw [box_closure]
    exact isCompact_Icc.prod isCompact_Icc
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall
    (fun z => sq_nonneg _)) ((hc.continuousOn.integrableOn_compact hK).mono_set subset_closure)]
  apply (hc.isOpen_support.inter box_open).measure_pos volume
  let x := π / (2 * (n:ℝ))
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : x ∈ Ioo 0 π := by
    refine ⟨by unfold x; positivity, (div_lt_iff₀ (by positivity : 0 < 2 * (n:ℝ))).mpr ?_⟩
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hn)]
  have he : (n : ℝ)*x = π/2 := by unfold x; field_simp
  refine ⟨(x,x), ?_, hx, hx⟩
  simp [Function.mem_support, wave, he, Real.sin_pi_div_two]

lemma time_bound (A : ℝ) (ha : 2 < A) :
    A / 4 ≤ A ^ 2 * ∫ t in Ioc (0:ℝ) 1, exp (-(2*A)*t) := by
  have ha0 : 0 < A := by linarith
  have hne : -(2*A) ≠ 0 := by linarith
  have hi : (∫ t in (0:ℝ)..1, exp (-(2*A)*t)) = exp (-(2*A)*1) / (-(2*A)) -
      exp (-(2*A)*0) / (-(2*A)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => exp (-(2*A)*t) / (-(2*A)))
    · intro t _
      simpa only [mul_div_cancel_right₀ _ hne] using
        (dexp (-(2*A)) t).div_const (-(2*A))
    · exact (by fun_prop : Continuous (fun t : ℝ => exp (-(2*A)*t))).intervalIntegrable _ _
  have he : exp (-(2*A)) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2*A)])
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hi, mul_one, mul_zero,
    exp_zero]
  calc
    A / 4 ≤ A / 2 * (1 - exp (-(2*A))) := by nlinarith
    _ = _ := by field_simp; ring

lemma derivative_factor (k t : ℝ) (z : Point) :
    (dt (wave k 1) t z)^2 =
      ((2*k^2)^2 * exp (-(2*(2*k^2))*t)) * (wave k 1 0 z)^2 := by
  rw [dt_wave, wave, wave, mul_zero, exp_zero]
  have he : exp (-(2*(2*k^2))*t) = exp (-(2*k^2)*t) ^ 2 := by
    rw [sq (exp _), ← exp_add]
    congr 1
    ring
  rw [he]
  ring

lemma norm_factor (k : ℝ) :
    (∫ z in box, ∫ t in Ioc (0:ℝ) 1, (dt (wave k 1) t z)^2) =
      ((2*k^2)^2 * ∫ t in Ioc (0:ℝ) 1, exp (-(2*(2*k^2))*t)) *
        (∫ z in box, (wave k 1 0 z)^2) := by
  simp_rw [derivative_factor, integral_mul_const, integral_const_mul]

end VorticityMode

open VorticityMode

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro h
  have hK : IsCompact (closure box) := by
    rw [box_closure]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC,hest⟩ := h box box_open ((isConnected_Ioo Real.pi_pos).prod
    (isConnected_Ioo Real.pi_pos)) (hK.isBounded.subset subset_closure) 1 2
    zero_lt_one (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (2*C^2))
  obtain ⟨hn1, hnC⟩ := max_lt_iff.mp hn
  have hs := hest _ _ _ (mode_solves n hn1)
  simp only [spaceTime, initial, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
    zero_pow (by decide : 2 ≠ 0), integral_zero, Real.sqrt_zero, zero_add] at hs
  rw [norm_factor] at hs
  have hle := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hs
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hA : 2 < 2 * (n:ℝ)^2 := by nlinarith
  have hb := time_bound (2*(n:ℝ)^2) hA
  have hm := mass_pos n hn1
  rw [Real.sq_sqrt (mul_nonneg (le_trans (by linarith) hb) hm.le),
    mul_pow C, Real.sq_sqrt hm.le] at hsquare
  have hc : C^2 < 2 * (n:ℝ)^2 / 4 := by nlinarith
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (lt_of_lt_of_le hc hb) hm))
    hsquare
