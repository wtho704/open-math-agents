import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib

/-!
# A pointwise estimate on the closed unit cube

The signed remainder along x + s²(y - x) cancels first derivatives.
After squaring, the factor s⁶ is exactly the Jacobian in dimension three.
This proves the analytic estimate even at corners, without extending or
periodizing the field. Periodicity is used only to select a representative.

H1 is the kinetic estimate already proved for R2.H2.R1.H2.R1.H1.
H2 asks only for control of the spatial Hessian. No assertion of uniform
higher regularity is made here.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

lemma cube_facts (Q : Set ℝ³) (hQ : Q = {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}) :
    IsCompact Q ∧ volume Q = 1 ∧ Convex ℝ Q ∧
    ∀ x ∈ Q, ∀ y ∈ Q, ‖y - x‖ ^ 2 ≤ 3 := by
  let K := Set.pi univ (fun _ : Fin 3 => Icc (0:ℝ) 1)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.H1.lean#L37-L45 (via LTS Wiki)
  have hcompact : IsCompact Q := by
    have himg : Q = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm '' K := by
      ext z
      simp only [hQ, K, mem_ofPred_eq, mem_image, Set.mem_pi, mem_univ, forall_true_left]
      exact ⟨fun hz => ⟨fun i => z i, hz, rfl⟩, by rintro ⟨g, hg, rfl⟩; exact hg⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  refine ⟨hcompact, ?_, ?_, ?_⟩
  · have he : (WithLp.toLp 2 : (Fin 3 → ℝ) → ℝ³) ⁻¹' Q = K := by
      ext y
      simp only [hQ, K, mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      hcompact.measurableSet.nullMeasurableSet, he]
    unfold K
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  · rw [hQ]
    intro x hx y hy a b ha hb hab i
    exact (convex_Icc (0:ℝ) 1) (hx i) (hy i) ha hb hab
  · rw [hQ]
    intro x hx y hy
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖y i - x i‖ ^ 2 ≤ 1
        apply pow_le_one₀ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (by constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2])
      _ = _ := by simp

lemma shrink_integral {Q : Set ℝ³} (hc : IsCompact Q) (hv : Convex ℝ Q)
    {x : ℝ³} (hx : x ∈ Q) (F : ℝ³ → ℝ) (hF : Continuous F) (hpos : ∀ z, 0 ≤ F z)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ y in Q, s^6 * F (x + s^2 • (y-x))) ≤ ∫ y in Q, F y := by
  by_cases h : s = 0
  · simp only [h, zero_pow (by decide : 6 ≠ 0), zero_mul, integral_zero]
    exact integral_nonneg hpos
  let f := fun y : ℝ³ => x + s^2 • (y - x)
  let L : ℝ³ →L[ℝ] ℝ³ := s^2 • ContinuousLinearMap.id ℝ ℝ³
  have hder : ∀ y ∈ Q, HasFDerivWithinAt f L Q y := by
    intro y _
    exact ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul (s^2)).const_add x).hasFDerivWithinAt
  have hi : InjOn f Q := by
    intro a _ b _ hab
    have he : a - x = b - x := smul_right_injective ℝ³ (pow_ne_zero 2 h) (add_left_cancel hab)
    simpa using he
  have hdet : |L.det| = s^6 := by
    change |LinearMap.det (s^2 • (LinearMap.id : ℝ³ →ₗ[ℝ] ℝ³))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace, Fintype.card_fin,
      mul_one, ← pow_mul, abs_of_nonneg (pow_nonneg hs.1 _)]
  have hsub : f '' Q ⊆ Q := by
    rintro _ ⟨y, hy, rfl⟩
    have ht := hv hx hy (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2 (n := 2))) (sq_nonneg s)
      (sub_add_cancel 1 (s^2))
    rw [show f y = (1-s^2) • x + s^2 • y by unfold f; module]
    exact ht
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul (f' := fun _ => L)
    volume hc.measurableSet hder hi F
  simp only [hdet, smul_eq_mul] at hchange
  rw [← hchange]
  exact setIntegral_mono_set (hF.continuousOn.integrableOn_compact hc)
    (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall fun _ => @hsub _)

-- Write φ(t) = t(1-t²)². Differentiate φ'(t)w(x+td) - φ(t)Dw(x+td)d
-- with t = s². Both endpoint coefficients vanish at s = 1.
set_option maxHeartbeats 1000000 in
lemma ray_deriv (w : ℝ³ → ℝ³) (hw : ContDiff ℝ ∞ w) (x d : ℝ³) (s : ℝ) :
    HasDerivAt (fun r : ℝ =>
      (1 - 6*r^4 + 5*r^8) • w (x + r^2 • d) -
      (r^2 - 2*r^6 + r^10) • fderiv ℝ w (x + r^2 • d) d)
      (s^3 • ((40*s^4 - 24) • w (x + s^2 • d) -
        (2*(1-s^4)^2) • fderiv ℝ (fderiv ℝ w) (x + s^2 • d) d d)) s := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hpath : HasDerivAt (fun r : ℝ => x + r^2 • d) ((2*s) • d) s := by
    simpa using (((hasDerivAt_id' s).pow 2).smul_const d).const_add x
  have hW := ((hw.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hpath
  have hV := (((hD.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hpath).clm_apply
    (hasDerivAt_const s d)
  have h := hasDerivAt_id' s
  have ha := ((hasDerivAt_const s (1 : ℝ)).sub ((h.pow 4).const_mul 6)).add
    ((h.pow 8).const_mul 5)
  have hb := ((h.pow 2).sub ((h.pow 6).const_mul 2)).add (h.pow 10)
  apply ((ha.smul hW).sub (hb.smul hV)).congr_deriv
  simp only [Function.comp_apply, map_zero, add_zero, map_smul,
    smul_apply]
  norm_num
  module

lemma ray_bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (d z : ℝ³)
    (hd : ‖d‖ ^ 2 ≤ 3) (L : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³) :
    ‖s^3 • ((40*s^4 - 24) • z - (2*(1-s^4)^2) • L d d)‖ ^ 2 ≤
      612 * (s^6 * (‖z‖^2 + ‖L‖^2)) := by
  have h4 : s^4 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have ha : |40*s^4 - 24| ≤ 24 := abs_le.mpr (by constructor <;> linarith [sq_nonneg (s^2)])
  have hb : |2*(1-s^4)^2| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have ht : (1-s^4)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith [sq_nonneg (s^2)])
    linarith
  have hL : ‖L d d‖ ≤ 3 * ‖L‖ := calc
    _ ≤ ‖L d‖ * ‖d‖ := (L d).le_opNorm d
    _ ≤ (‖L‖ * ‖d‖) * ‖d‖ := by gcongr; exact L.le_opNorm d
    _ = ‖d‖^2 * ‖L‖ := by ring
    _ ≤ _ := by gcongr
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 _), mul_pow, ← pow_mul]
  have ht : ‖(40*s^4 - 24) • z - (2*(1-s^4)^2) • L d d‖ ≤ 24 * ‖z‖ + 2 * (3 * ‖L‖) := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  rw [mul_left_comm (612 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.1 _)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (by nlinarith [sq_nonneg (6 * ‖z‖ - 24 * ‖L‖)])

lemma unit_integral_sq (g : ℝ → ℝ³) (hg : Continuous g) :
    ‖∫ s in (0:ℝ)..1, g s‖^2 ≤ ∫ s in Icc (0:ℝ) 1, ‖g s‖^2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  let m := ∫ s in Icc (0:ℝ) 1, ‖g s‖
  have h₁ : ‖∫ s in Icc (0:ℝ) 1, g s‖ ≤ m := norm_integral_le_integral_norm _
  have h₂ := integral_nonneg (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun s => ‖g s‖^2 - (2*m) * ‖g s‖ + m^2)
    (fun s => by change 0 ≤ ‖g s‖^2 - (2*m) * ‖g s‖ + m^2; nlinarith [sq_nonneg (‖g s‖ - m)])
  have hn : IntegrableOn (fun s => ‖g s‖) (Icc (0:ℝ) 1) :=
    hg.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hs : IntegrableOn (fun s => ‖g s‖^2) (Icc (0:ℝ) 1) :=
    (hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hm := Integrable.const_mul hn (2*m)
  rw [integral_add (Integrable.sub' hs hm) (integrable_const _), integral_sub hs hm,
    integral_const_mul, setIntegral_const] at h₂
  simp only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul] at h₂
  apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
  unfold m at *
  linarith

set_option maxHeartbeats 800000 in
lemma ray_estimate (w : ℝ³ → ℝ³) (hw : ContDiff ℝ ∞ w) (x d : ℝ³)
    (hd : ‖d‖^2 ≤ 3) :
    ‖w x‖^2 ≤ ∫ s in Icc (0:ℝ) 1, 612 * (s^6 *
      (‖w (x + s^2 • d)‖^2 + ‖fderiv ℝ (fderiv ℝ w) (x + s^2 • d)‖^2)) := by
  let g := fun s : ℝ => s^3 • ((40*s^4 - 24) • w (x + s^2 • d) -
      (2*(1-s^4)^2) • fderiv ℝ (fderiv ℝ w) (x + s^2 • d) d d)
  have hD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hDD := hD.continuous_fderiv (by simp)
  have hc := hw.continuous
  have hg : Continuous g := by unfold g; fun_prop
  have hint : (∫ s in (0:ℝ)..1, g s) = -w x := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ray_deriv w hw x d s) (hg.intervalIntegrable 0 1)
    change (∫ s in (0:ℝ)..1, g s) = _ at heq
    rw [heq]
    norm_num
  have h := unit_integral_sq g hg
  rw [hint, norm_neg] at h
  have hp : Continuous (fun s : ℝ => x + s^2 • d) := by fun_prop
  have hcont : Continuous fun s : ℝ => 612 * (s^6 *
      (‖w (x + s^2 • d)‖^2 + ‖fderiv ℝ (fderiv ℝ w) (x + s^2 • d)‖^2)) :=
    continuous_const.mul ((continuous_id'.pow 6).mul
      (((hc.comp hp).norm.pow 2).add ((hDD.comp hp).norm.pow 2)))
  refine h.trans (setIntegral_mono_on
    ((hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_)
  exact fun s hs => ray_bound s hs d _ hd _

-- Integrate first along the ray, then in its endpoint. Reversing the integrals
-- makes the factor s⁶ available for the change of variables.
lemma average_rays {Q : Set ℝ³} (hc : IsCompact Q) (hvol : volume Q = 1)
    (hv : Convex ℝ Q) {x : ℝ³} (hx : x ∈ Q)
    (F : ℝ³ → ℝ) (hF : Continuous F) (hpos : ∀ z, 0 ≤ F z)
    (A : ℝ) (ha : ∀ y ∈ Q, A ≤ ∫ s in Icc (0:ℝ) 1, 612 * (s^6 * F (x + s^2 • (y-x)))) :
    A ≤ 612 * ∫ y in Q, F y := by
  let J := Icc (0:ℝ) 1
  let G := fun (y : ℝ³) (s : ℝ) => 612 * (s^6 * F (x + s^2 • (y-x)))
  have hcomp : IsCompact J := isCompact_Icc
  have hg : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict Q).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (hc.prod hcomp)
  calc
    A = ∫ _y in Q, A := by simp [Measure.real, hvol]
    _ ≤ ∫ y in Q, ∫ s in J, G y s := by
      exact setIntegral_mono_on (integrableOn_const hc.measure_lt_top.ne)
        hi.integral_prod_left hc.measurableSet ha
    _ = ∫ s in J, ∫ y in Q, G y s := integral_integral_swap hi
    _ ≤ ∫ _s in J, 612 * ∫ y in Q, F y := by
      apply setIntegral_mono_on hi.integral_prod_right
        (integrableOn_const hcomp.measure_lt_top.ne) hcomp.measurableSet
      intro s hs
      simp only [G, Function.uncurry_apply_pair]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (shrink_integral hc hv hx F hF hpos s hs) (by norm_num)
    _ = _ := by simp [J, Measure.real, Real.volume_Icc]

/-- Explicit H² point evaluation on the cube, including boundary points. -/
lemma cube_sobolev (w : ℝ³ → ℝ³) (hw : ContDiff ℝ ∞ w)
    (Q : Set ℝ³) (hQ : Q = {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1})
    {x : ℝ³} (hx : x ∈ Q) :
    ‖w x‖ ^ 2 ≤ 612 * ((∫ z in Q, ‖w z‖ ^ 2) +
      ∫ z in Q, ‖iteratedFDeriv ℝ 2 w z‖ ^ 2) := by
  obtain ⟨hc, hvol, hv, hd⟩ := cube_facts Q hQ
  have hD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hDD := hD.continuous_fderiv (by simp)
  have hnorm (z : ℝ³) : ‖iteratedFDeriv ℝ 2 w z‖ = ‖fderiv ℝ (fderiv ℝ w) z‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  simp_rw [hnorm]
  rw [← integral_add (f := fun z => ‖w z‖^2) (g := fun z => ‖fderiv ℝ (fderiv ℝ w) z‖^2)
    ((hw.continuous.norm.pow 2).continuousOn.integrableOn_compact hc)
    ((hDD.norm.pow 2).continuousOn.integrableOn_compact hc)]
  exact average_rays hc hvol hv hx _ ((hw.continuous.norm.pow 2).add (hDD.norm.pow 2))
    (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)) _ fun y hy =>
      ray_estimate w hw x (y-x) (hd x hx y hy)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.lean#L22-L49 (via LTS Wiki), omitting the gradient term in H2.
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖v x t‖ ^ 2) ≤ E₀

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E_high : ℝ, 0 ≤ E_high ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2) ≤ E_high

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.lean#L45-L113 (via LTS Wiki)
lemma single_coord_eq (i j : Fin 3) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma isOnePeriodic_add_int {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (x : ℝ³) (i : Fin 3) (n : ℤ) :
    f (x + EuclideanSpace.single i (n : ℝ)) = f x := by
  induction n using Int.induction_on with
  | zero =>
      simp only [Int.cast_zero]
      have h0 : EuclideanSpace.single i (0 : ℝ) = (0 : ℝ³) := by
        ext j; rw [single_coord_eq]; simp
      rw [h0, add_zero]
  | succ k ih =>
      have hstep : x + EuclideanSpace.single i (((k + 1 : ℤ) : ℝ)) =
          (x + EuclideanSpace.single i ((k : ℤ) : ℝ)) + EuclideanSpace.single i 1 := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      rw [hstep, hf, ih]
  | pred k ih =>
      have hstep : (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) + EuclideanSpace.single i 1 =
          x + EuclideanSpace.single i (((-k : ℤ) : ℝ)) := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      have hper := hf (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) i
      rw [hstep, ih] at hper
      exact hper.symm

lemma exists_unitCube_rep {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), f x = f y := by
  let y : ℝ³ := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => Int.fract (x i))
  have hy_coord : ∀ i : Fin 3, y i = Int.fract (x i) := fun _ => rfl
  have hy_mem : y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    intro i
    rw [hy_coord i]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  refine ⟨y, hy_mem, ?_⟩
  have h0 : x = y + EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) +
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) + EuclideanSpace.single 2 (⌊x 2⌋ : ℝ) := by
    ext i
    simp only [PiLp.add_apply, hy_coord, single_coord_eq]
    fin_cases i
    · have h1 : (0 : Fin 3) ≠ 1 := by decide
      have h2 : (0 : Fin 3) ≠ 2 := by decide
      simp only [Fin.zero_eta, ↓reduceIte, h1, h2, add_zero]
      exact (Int.fract_add_floor (x 0)).symm
    · have h0' : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (1 : Fin 3) ≠ 2 := by decide
      simp only [Fin.mk_one, ↓reduceIte, h0', h2, add_zero]
      exact (Int.fract_add_floor (x 1)).symm
    · have h0' : (2 : Fin 3) ≠ 0 := by decide
      have h1 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Fin.reduceFinMk, ↓reduceIte, h0', h1, add_zero]
      exact (Int.fract_add_floor (x 2)).symm
  rw [h0]
  rw [isOnePeriodic_add_int hf _ 2 ⌊x 2⌋,
      isOnePeriodic_add_int hf _ 1 ⌊x 1⌋,
      isOnePeriodic_add_int hf _ 0 ⌊x 0⌋]

lemma slice_x_Ico {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (v · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro hk hh u₀ hu₀ T hT v p hsol
  obtain ⟨K, _, hK⟩ := hk u₀ hu₀ T hT v p hsol
  obtain ⟨D, _, hD⟩ := hh u₀ hu₀ T hT v p hsol
  refine ⟨Real.sqrt (612 * (K + D)), fun x t ht => ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_unitCube_rep (hsol.2.2.2.2.2.1 t ht) x
  change v x t = v y t at hxy
  rw [hxy]
  apply Real.le_sqrt_of_sq_le
  have hw : ContDiff ℝ ∞ (v · t) := slice_x_Ico hsol.2.2.2.1 ht
  exact (cube_sobolev (v · t) hw _ rfl hy).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hK t ht) (hD t ht)) (by norm_num))

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
