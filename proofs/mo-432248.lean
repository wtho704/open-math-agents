import OMAStatements.S_mo_432248

open OMA.S_mo_432248 MeasureTheory Filter
open scoped SchwartzMap ContDiff Topology

namespace NearDyad

private noncomputable def phase (a : ℂ) (x : ℝ) := Complex.exp (a * (Real.exp x : ℂ))

private theorem phaseD (a : ℂ) (x : ℝ) :
    deriv (phase a) x = phase a x * (a * (Real.exp x : ℂ)) :=
  (((Real.hasDerivAt_exp x).ofReal_comp.const_mul a).cexp).deriv

private theorem product (x : ℝ) :
    (deriv (phase Complex.I) x * deriv (phase (-Complex.I)) x).re = Real.exp (2*x) := by
  rw [phaseD, phaseD]
  have h : phase Complex.I x * phase (-Complex.I) x = 1 := by
    rw [phase, phase, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have e : (Complex.I * (Real.exp x : ℂ)) * (-Complex.I * (Real.exp x : ℂ)) =
      (Real.exp (2*x) : ℂ) := by
    rw [mul_mul_mul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_mul, two_mul,
      Real.exp_add, Complex.ofReal_mul]
  rw [mul_mul_mul_comm, h, e, one_mul, Complex.ofReal_re]

private theorem obstruction (φ : ℝ → ℝ) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (h0 : 0 < φ 0) (C : ℝ) (N : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ C * (1+t)^N <
      ∫ x, φ x * (deriv (phase Complex.I) (x+t) * deriv (phase (-Complex.I)) (x+t)).re := by
  let f := fun x => φ x * Real.exp (2*x)
  have hf : Continuous f := hc.continuous.mul (by fun_prop)
  have hm : 0 < ∫ x, f x :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) hf
      (hf.integrable_of_hasCompactSupport (hk.mul_right (f' := fun x => Real.exp (2*x))))
      (fun x => mul_nonneg (hp x) (Real.exp_pos _).le)
      (by simp [f, h0.ne'])
  have hh := (Real.tendsto_exp_div_pow_atTop N).comp
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  obtain ⟨t,ht,hg⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hh.eventually (eventually_gt_atTop (C / ∫ x, f x)))).exists
  change C / (∫ x, f x) < Real.exp (1+t) / (1+t)^N at hg
  have hh' := (div_lt_div_iff₀ hm (by positivity : 0 < (1+t)^N)).mp hg
  refine ⟨t, by linarith, ?_⟩
  calc
    _ < Real.exp (1+t) * (∫ x, f x) := hh'
    _ ≤ Real.exp (2*t) * (∫ x, f x) := by
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hm.le
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [f, product, mul_add, Real.exp_add]
      ring

variable {d : ℕ}

private noncomputable def cap (k : ℕ) (φ : 𝓢(E d, ℂ)) :=
  2 ^ k * (Finset.Iic (k,0)).sup (schwartzSeminormFamily ℂ (E d) ℂ) φ

private theorem bound (k : ℕ) (φ : 𝓢(E d, ℂ)) (U V : ℕ → E d → ℂ)
    (i : Band) (x : E d) :
    ‖φ x * block U V i x‖ ≤ cap k φ * cost k U V i x := by
  have h : (1 + ‖x‖)^k * ‖φ x‖ ≤ cap k φ := by
    have h' := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (k,0)) (k := k) (n := 0) le_rfl le_rfl φ x
    rw [norm_iteratedFDeriv_zero] at h'
    exact h'
  rw [norm_mul, cost, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ((1 + ‖x‖)^k * ‖φ x‖) * ‖block U V i x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem criterion (U V : ℕ → E d → ℂ) (hu : ∀ n, Continuous (U n))
    (hv : ∀ n, Continuous (V n)) (hc : Joint U V) :
    ∃ R : 𝓢(E d, ℂ) →L[ℂ] ℂ, ∀ φ : 𝓢(E d, ℂ),
      HasSum (fun i : Band => ∫ x, φ x * block U V i x) (R φ) := by
  obtain ⟨k,hc,hs⟩ := hc
  let b := fun i => ∫ x, cost k U V i x
  let term := fun (φ : 𝓢(E d, ℂ)) (i : Band) => ∫ x, φ x * block U V i x
  have hI (φ : 𝓢(E d, ℂ)) (i : Band) :
      Integrable (fun x => φ x * block U V i x) := by
    have he : Continuous (block U V i) := (hu _).mul (hv _)
    exact ((hc i).const_mul (cap k φ)).mono' (φ.continuous.mul he).aestronglyMeasurable
      (Eventually.of_forall (bound k φ U V i))
  have hnorm (φ : 𝓢(E d, ℂ)) (i : Band) : ‖term φ i‖ ≤ cap k φ * b i := by
    unfold b term
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hI φ i).norm ((hc i).const_mul _) (bound k φ U V i))
  have hsum (φ : 𝓢(E d, ℂ)) : Summable (term φ) :=
    (hs.mul_left (cap k φ)).of_norm_bounded (hnorm φ)
  let T := fun φ => ∑' i, term φ i
  have hadd (φ χ : 𝓢(E d, ℂ)) : T (φ+χ) = T φ + T χ := by
    unfold T
    rw [← (hsum φ).tsum_add (hsum χ)]
    refine tsum_congr fun i => ?_
    simp only [term, add_apply, add_mul, integral_add (hI φ i) (hI χ i)]
  have hsmul (c : ℂ) (φ : 𝓢(E d, ℂ)) : T (c • φ) = c • T φ := by
    unfold T
    rw [smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [term, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have hpos : 0 ≤ ∑' i, b i :=
    tsum_nonneg fun i => integral_nonneg fun x => by unfold cost; positivity
  have hbound (φ : 𝓢(E d, ℂ)) : ‖T φ‖ ≤ ((∑' i, b i) * 2 ^ k) *
      (Finset.Iic (k,0)).sup (schwartzSeminormFamily ℂ (E d) ℂ) φ := by
    have hsb : Summable b := hs
    refine (norm_tsum_le_tsum_norm (hsum φ).norm).trans ?_
    refine ((hsum φ).norm.tsum_le_tsum (hnorm φ) (hsb.mul_left (cap k φ))).trans ?_
    rw [tsum_mul_left]
    unfold cap
    exact le_of_eq (by ring)
  let R : 𝓢(E d, ℂ) →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace T hadd hsmul
      ⟨Finset.Iic (k,0), (∑' i, b i) * 2 ^ k, by positivity, hbound⟩
  exact ⟨R, fun φ => (hsum φ).hasSum⟩

end NearDyad

open NearDyad

theorem OMA.solution : type_of% @OMA.S_mo_432248.main := by
  refine ⟨fun U V => criterion U V, phase Complex.I, phase (-Complex.I),
    ?_, ?_, ?_, obstruction⟩
  · unfold phase
    have hc : ContDiff ℝ ∞ (fun x => (Real.exp x : ℂ)) := Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
    fun_prop
  · unfold phase
    have hc : ContDiff ℝ ∞ (fun x => (Real.exp x : ℂ)) := Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
    fun_prop
  · intro x
    simp [phase, Complex.norm_exp]
