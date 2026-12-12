import OMAStatements.S_mo_435883

open OMA.S_mo_435883 MeasureTheory Filter
open scoped ContDiff Topology

namespace LandauK

private noncomputable def profile (y x : ℝ) := Real.exp (-(x^2+y^2)/4)

private theorem horizontal (y : ℝ) : (fun x => ψ ⟨x,y⟩) = profile y := by
  funext x
  rw [ψ, profile, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  dsimp
  ring

private theorem vertical (x : ℝ) : (fun y => ψ ⟨x,y⟩) = profile x := by
  funext y
  rw [ψ, profile, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  dsimp
  ring

private theorem first (y x : ℝ) :
    HasDerivAt (profile y) ((-x/2) * profile y x) x := by
  convert ((((hasDerivAt_id' x).pow 2).add_const (y^2)).neg.div_const 4).exp using 1 <;> try rfl
  norm_num [profile]
  ring

private theorem second (y x : ℝ) :
    HasDerivAt (fun u => -u/2 * profile y u) ((x^2/4-1/2) * profile y x) x := by
  convert ((hasDerivAt_id' x).neg.div_const 2).mul (first y x) using 1 <;> try rfl
  simp only [Pi.neg_apply]
  ring

private theorem gradX (z : ℂ) : X ψ z = -z.re/2 * ψ z := by
  rw [X, horizontal, (first _ _).deriv, ← horizontal]

private theorem gradY (z : ℂ) : Y ψ z = -z.im/2 * ψ z := by
  rw [Y, vertical, (first _ _).deriv, ← vertical]

private theorem eigen : LandauOne ψ := by
  intro z
  have hx : X (X ψ) z = (z.re^2/4-1/2) * ψ z := by
    have eq : (fun x => X ψ ⟨x,z.im⟩) = fun x => -x/2 * profile z.im x := by
      funext x
      rw [gradX, ← horizontal]
    rw [X, eq, (second _ _).deriv, ← horizontal]
  have hy : Y (Y ψ) z = (z.im^2/4-1/2) * ψ z := by
    have eq : (fun y => Y ψ ⟨z.re,y⟩) = fun y => -y/2 * profile z.re y := by
      funext y
      rw [gradY, ← vertical]
    rw [Y, eq, (second _ _).deriv, ← vertical]
  rw [hx, hy, gradX, gradY, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> ring

private theorem gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (by simpa) 0 (0 : ℂ)
  refine h.norm.congr (Eventually.of_forall fun z => ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]

private theorem psiInt (k : ℕ) (hk : 0 < k) : Integrable (fun z => ψ z ^ k) := by
  have h : 0 < (k : ℝ)/4 := by positivity
  refine (gauss h).congr (Eventually.of_forall fun z => ?_)
  simp only [ψ, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem positive : 0 < ∫ z : ℂ, ψ z ^ 4 := by
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0)
    (by unfold ψ; fun_prop) (psiInt 4 (by decide)) (fun z => by simp; positivity)
    (by simp [ψ])

-- Smooth radial multipliers concentrate on the unit circle in momentum space.
private noncomputable def bump (n : ℕ) (s : ℝ) := Real.exp (-(((n:ℝ)+1)*(s-1)^2))
private noncomputable def density (n : ℕ) (z : ℂ) := radial (bump n) z ^ 2

private theorem bumpOne (n : ℕ) : bump n 1 = 1 := by simp [bump]

private theorem densityC (n : ℕ) : Continuous (density n) := by
  unfold density radial bump
  fun_prop

private theorem dom (n : ℕ) (z : ℂ) :
    ‖density n z‖ ≤ Real.exp 2 * Real.exp (-1 * ‖z‖^2) := by
  unfold density radial bump
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  nlinarith [sq_nonneg (‖z‖^2 - 5/4), mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (sq_nonneg (‖z‖^2 - 1))]

private theorem aeNe : ∀ᵐ z : ℂ, ‖z‖ ^ 2 ≠ 1 := by
  have hs : ∀ᵐ z : ℂ, z ∉ Metric.sphere (0:ℂ) 1 :=
    compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : ℂ) 1)
  filter_upwards [hs] with z hz
  intro h
  apply hz
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg z]

private theorem vanishes : Tendsto (fun n => mass (radial (bump n))) atTop (𝓝 0) := by
  have hl : ∀ᵐ z : ℂ, Tendsto (fun n => density n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [aeNe] with z hz
    have hp : 0 < (‖z‖ ^ 2 - 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
    have h := (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).atTop_mul_const hp
    have hv := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    simpa only [density, radial, bump, Function.comp_def, zero_pow (by decide : 2 ≠ 0)]
      using hv.pow 2
  have ht := tendsto_integral_of_dominated_convergence (F := density) (f := fun _ => (0:ℝ))
    _ (fun n => (densityC n).aestronglyMeasurable)
    ((gauss (by norm_num : (0:ℝ) < 1)).const_mul (Real.exp 2))
    (fun n => Eventually.of_forall (dom n)) hl
  simpa only [integral_zero, density, mass] using ht

end LandauK

open LandauK

theorem OMA.solution : type_of% @OMA.S_mo_435883.main := by
  refine ⟨eigen, psiInt 2 (by decide), psiInt 4 (by decide), ?_⟩
  intro C _
  have h := (vanishes.const_mul (C * mass ψ)).mul_const (mass ψ)
  rw [mul_zero, zero_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds positive)).exists
  refine ⟨bump n, by unfold bump; fun_prop, ?_, bumpOne n, ?_, ?_⟩
  · intro s
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  · exact ((gauss (by norm_num : (0:ℝ) < 1)).const_mul (Real.exp 2)).mono'
      (densityC n).aestronglyMeasurable (Eventually.of_forall (dom n))
  · rw [bumpOne, one_pow, one_mul]
    exact hn
