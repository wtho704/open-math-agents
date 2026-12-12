import OMAStatements.S_mo_495119

open OMA.S_mo_495119 Set Filter Topology MeasureTheory
open scoped Real

namespace FlatCylinder

private theorem motion : Continuous (fun p : ℝ × Torus => tube p.1 p.2) := by
  unfold tube
  fun_prop

private theorem inj {c : ℝ} (hc : 1 < c) : Function.Injective (tube c) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ he
  have h1 : (s : ℂ)^2 = (t : ℂ)^2 := by
    simpa [tube] using congrArg (fun x : Ambient => (x.1 : ℂ)) he
  have h2 : (s : ℂ) * ((c : ℂ) + (u : ℂ)) = (t : ℂ) * ((c : ℂ) + (v : ℂ)) :=
    congrArg Prod.snd he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hp | hn
  · rw [hp] at h2
    have huv := add_left_cancel (mul_left_cancel₀ (Circle.coe_ne_zero t) h2)
    exact Prod.ext (Circle.ext hp) (Circle.ext huv)
  · rw [hn, neg_mul, ← mul_neg] at h2
    have hr := congrArg Complex.re (mul_left_cancel₀ (Circle.coe_ne_zero t) h2)
    have bound (w : Circle) : -1 ≤ (w : ℂ).re := by
      have l := (abs_le.mp (Complex.abs_re_le_norm (w : ℂ))).1
      rwa [Circle.norm_coe] at l
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re] at hr
    exfalso
    linarith [bound u, bound v]

private theorem circleVelocity (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Circle.exp x : ℂ)) ((Circle.exp t : ℂ) * Complex.I) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  simpa only [Circle.coe_exp, Complex.ofReal_one, one_mul] using h

private theorem angular (c t : ℝ) :
    HasDerivAt (profile c) ((Circle.exp t : ℂ) * Complex.I) t ∧
    ‖deriv (profile c) t‖ = 1 ∧
    HasDerivAt (deriv (profile c)) (-(Circle.exp t : ℂ)) t := by
  have h (x : ℝ) : HasDerivAt (profile c) ((Circle.exp x : ℂ) * Complex.I) x :=
    (circleVelocity x).const_add (c : ℂ)
  refine ⟨h t, ?_, ?_⟩
  · rw [(h t).deriv, norm_mul, Circle.norm_coe, Complex.norm_I, one_mul]
  · rw [show deriv (profile c) = fun x => (Circle.exp x : ℂ) * Complex.I
        from funext fun x => (h x).deriv]
    exact ((circleVelocity t).mul_const Complex.I).congr_deriv (by
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one])

private theorem mass (c : ℝ) : test c (fun _ => 1) = 4 * π ^ 2 := by
  unfold test box
  rw [setIntegral_const, Measure.real_def, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal (show 0 ≤ 2 * π by positivity)]
  simp only [smul_eq_mul]
  ring

private theorem weak (f : Ambient × ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun c => test c f) (𝓝[>] 1) (𝓝 (test 1 f)) := by
  have hc : Continuous (fun c => test c f) := by
    unfold test
    apply continuous_parametric_integral_of_continuous
    · unfold Function.uncurry tube angles normal
      fun_prop
    · exact isCompact_Icc.prod isCompact_Icc
  exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Approach the contact point along the two different unit circles.
The angular shifts give the same tangential coordinate at every step. -/
private theorem touching :
    (1, 0) ∈ range (tube 1) ∧
    ∀ U ∈ 𝓝 ((1, 0) : Ambient),
      ∃ x ∈ U ∩ range (tube 1), ∃ y ∈ U ∩ range (tube 1),
        x ≠ y ∧ tangentCoordinates x = tangentCoordinates y := by
  let x := fun t : ℝ => tube 1 (1, -Circle.exp t)
  let y := fun t : ℝ => tube 1 (-1, -Circle.exp (-t))
  have hx : x 0 = (1,0) := by simp [x, tube]
  have hy : y 0 = (1,0) := by simp [y, tube]
  refine ⟨⟨_,hx⟩, ?_⟩
  intro U hU
  have hcx : Continuous x := by unfold x tube; fun_prop
  have hcy : Continuous y := by unfold y tube; fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ U ∧ y t ∈ U ∧ 0 < t ∧ t < π := by
    have hxU := (hcx.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hyU := (hcy.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [hx] at hxU
    rw [hy] at hyU
    exact (hxU.eventually hU).and ((hyU.eventually hU).and
      ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos))))
  obtain ⟨t,hxt,hyt,hpos,hpi⟩ := ht.exists
  have hn : Complex.normSq (Complex.exp (↑t * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← Circle.coe_exp, Circle.norm_coe, one_pow]
  refine ⟨x t, ⟨hxt,⟨_,rfl⟩⟩, y t, ⟨hyt,⟨_,rfl⟩⟩, ?_, ?_⟩
  · intro e
    have hrt := congrArg (fun p : Ambient => p.2.re) e
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hpi.le hpos
    rw [Real.cos_zero] at hlt
    simp [x,y,tube,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,hn] at hrt
    linarith
  · simp [x,y,tube,tangentCoordinates,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,hn]

end FlatCylinder

open FlatCylinder

theorem OMA.solution : type_of% @OMA.S_mo_495119.main := by
  refine ⟨?_, angular, ?_, mass, weak, touching⟩
  · intro c hc
    have h : Continuous (tube c) := motion.comp (continuous_const.prodMk continuous_id)
    exact ⟨h.isClosedEmbedding (inj hc), isConnected_range h⟩
  · intro p
    rw [normal, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]
