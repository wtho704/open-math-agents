import OMAStatements.S_mo_361937
open OMA.S_mo_361937 Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

private noncomputable def potMA (a b s : ℝ) :=
  Real.log (a+b*s) - Real.log (1+s)
private noncomputable def rhsMA (a b s : ℝ) :=
  Real.log (a*b*((1+s)/(a+b*s))^2)
private noncomputable def wMA : Pair :=
  (fun s => (s/(1+s))^2, fun s => (1/(1+s))^2)

private lemma derivMA {a b s : ℝ} (h : 0 < a+b*s) :
    HasDerivAt (fun t => Real.log (a+b*t)) (b/(a+b*s)) s := by
  have d : HasDerivAt (fun t => a+b*t) b s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul b).const_add a
  exact d.log h.ne'

private lemma equationMA {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ChartEquation (potMA a b) (rhsMA a b) := by
  intro s hs
  let U := fun t => potMA a b t + Real.log (1+t)
  change (1+s)^2 * (deriv U s + s * deriv (deriv U) s) = Real.exp (rhsMA a b s)
  have h : 0 < a+b*s := by positivity
  have hu : U = fun t => Real.log (a+b*t) := by funext t; exact sub_add_cancel _ _
  have d : HasDerivAt (fun t => a+b*t) b s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul b).const_add a
  have d1 : deriv U s = b / (a+b*s) := hu.symm ▸ (derivMA h).deriv
  have d2 : HasDerivAt (deriv U) ((0*(a+b*s)-b*b)/(a+b*s)^2) s := by
    refine ((hasDerivAt_const s b).fun_div d h.ne').congr_of_eventuallyEq ?_
    rw [hu]
    filter_upwards [d.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact (derivMA ht).deriv
  unfold rhsMA
  rw [d1, d2.deriv, Real.exp_log (by positivity)]
  field_simp
  ring

private lemma chartSmoothMA {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ (potMA a b) s ∧ ContDiffAt ℝ ∞ (rhsMA a b) s := by
  have h : 0 < a+b*s := by positivity
  have h' : 0 < 1+s := by positivity
  have d : ContDiffAt ℝ ∞ (fun t => a+b*t) s := by fun_prop
  have e : ContDiffAt ℝ ∞ (fun t : ℝ => 1+t) s := by fun_prop
  exact ⟨(d.log h.ne').sub (e.log h'.ne'),
    (contDiffAt_const.mul ((e.div d h.ne').pow 2)).log
      (show a*b*((1+s)/(a+b*s))^2 ≠ 0 by positivity)⟩
private lemma smoothWMA : SmoothPair wMA := by
  constructor
  · intro s hs
    change (s/(1+s))^2 = (1/(1+1/s))^2
    congr 1
    field_simp
    ring
  · intro s hs
    have h : 0 < 1+s := by positivity
    have e : ContDiffAt ℝ ∞ (fun t : ℝ => 1+t) s := by fun_prop
    exact ⟨(contDiffAt_id.div e h.ne').pow 2,
      (contDiffAt_const.div e h.ne').pow 2⟩

private lemma solutionMA {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    Solution (potMA a 1, potMA 1 a) (rhsMA a 1, rhsMA 1 a) := by
  refine ⟨⟨?_, fun s hs => ⟨(chartSmoothMA ha one_pos hs).1,
    (chartSmoothMA one_pos ha hs).1⟩⟩,
    ⟨?_, fun s hs => ⟨(chartSmoothMA ha one_pos hs).2, (chartSmoothMA one_pos ha hs).2⟩⟩,
    equationMA ha one_pos, equationMA one_pos ha, ?_, ?_⟩
  · intro s hs
    change potMA a 1 s = potMA 1 a (1/s)
    unfold potMA
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  · intro s hs
    change rhsMA a 1 s = rhsMA 1 a (1/s)
    unfold rhsMA
    congr 1
    field_simp
    ring
  · simp [potMA]
  · intro s hs
    exact ⟨sub_nonpos.mpr (Real.log_le_log (by positivity)
      (show a+1*s ≤ 1+s by linarith)), sub_nonpos.mpr
      (Real.log_le_log (by positivity) (add_le_add le_rfl (mul_le_of_le_one_left hs hb)))⟩

private lemma controlMA {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    Controlled wMA (rhsMA a 1, rhsMA 1 a) := by
  have h₁ : ∀ s : ℝ, 0 ≤ s → Real.exp (rhsMA a 1 s) * wMA.1 s ≤ 1 := by
    intro s hs
    change Real.exp (rhsMA a 1 s) * (s/(1+s))^2 ≤ 1
    unfold rhsMA
    rw [Real.exp_log (by positivity), mul_one, one_mul, mul_assoc, ← mul_pow]
    have e : (1+s)/(a+s)*(s/(1+s)) = s/(a+s) := by field_simp
    rw [e]
    exact mul_le_one₀ hb (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)))
  constructor
  · intro s hs
    refine ⟨h₁ _ hs, ?_⟩
    change Real.exp (rhsMA 1 a s) * (1/(1+s))^2 ≤ 1
    unfold rhsMA
    rw [Real.exp_log (by positivity), one_mul, mul_assoc, ← mul_pow]
    have e : (1+s)/(1+a*s)*(1/(1+s)) = 1/(1+a*s) := by field_simp
    rw [e]
    exact mul_le_one₀ hb (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))))
  · intro p _
    have h : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 1),
        ‖Real.exp (rhsMA a 1 (t/(1-t))) * wMA.1 (t/(1-t))‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h₀ : 0 ≤ wMA.1 (t/(1-t)) := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h₀)]
      exact h₁ _ (div_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))
    simpa [Real.volume_Ioo] using eLpNorm_le_of_ae_bound (p := p) h
theorem OMA.solution : type_of% @OMA.S_mo_361937.main := by
  refine ⟨wMA, smoothWMA, by simp [wMA], ?_, ?_, ?_⟩
  · intro s hs
    change 0 < (s/(1+s))^2
    positivity
  · intro s hs
    change 0 < (1/(1+s))^2
    positivity
  · intro C
    let a := Real.exp (-(|C|+1))
    have ha : 0 < a := Real.exp_pos _
    have hb : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg C])
    refine ⟨_, _, solutionMA ha hb, controlMA ha hb, ?_⟩
    simp only [potMA, mul_zero, add_zero, a, Real.log_exp, Real.log_one, sub_zero, abs_neg]
    exact lt_of_lt_of_le (by linarith [le_abs_self C]) (le_abs_self _)
