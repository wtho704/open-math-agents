import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1
import Mathlib

/-!
# Whole-space continuation from sparse scales

We isolate a short-time smoothing estimate (H1) and a nonconcentration
statement (H2). The latter concerns the spatial and temporal integral of
the velocity vector. In particular there is no absolute value inside the
integral. It is enough to find arbitrarily small good radii, each working
uniformly in the center and the end time.

The main estimate is independent of the equation. At radius r = cρ/4,
the speed of variation on the second half of a smoothing window keeps
the velocity within c/(2ρ) of the endpoint value throughout a backward
cylinder of length r². Thus the vector average controls the endpoint.
A single sufficiently small good scale then permits repeated restarts
through the full interval. H2 remains an open regularity issue.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R2
open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Metric
open scoped Laplacian

/-- The space-time cylinder has volume proportional to the fifth power of the radius. -/
lemma cylinder_volume (x : ℝ³) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r ×ˢ Icc (s-r^2) s) = (Real.pi * 4 / 3) * r^5 := by
  change ((volume : Measure ℝ³).prod (volume : Measure ℝ)).real _ = _
  rw [measureReal_prod_prod, Real.volume_real_Icc, Measure.addHaar_real_closedBall volume x hr.le,
    finrank_euclideanSpace, Fintype.card_fin, sub_sub_cancel, max_eq_left (sq_nonneg r)]
  have hV : volume.real (ball (0 : ℝ³) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  rw [hV]
  ring

/-- A uniform oscillation bound transfers the size of a single value
to the norm of the integral, even allowing vector cancellation. -/
lemma cylinder_lower {v : ℝ³ → ℝ → ℝ³} {x : ℝ³} {s r D : ℝ} (hr : 0 < r)
    (hv : ContinuousOn (↿v) (closedBall x r ×ˢ Icc (s-r^2) s))
    (hosc : ∀ y ∈ closedBall x r, ∀ t ∈ Icc (s-r^2) s, ‖v x s - v y t‖ ≤ D) :
    (‖v x s‖ - D) * ((Real.pi * 4 / 3) * r^5) ≤
      ‖∫ z in closedBall x r ×ˢ Icc (s-r^2) s, (↿v) z‖ := by
  let Q := closedBall x r ×ˢ Icc (s-r^2) s
  have hQ : IsCompact Q := (isCompact_closedBall x r).prod isCompact_Icc
  have hdiff : ‖∫ z in Q, v x s - (↿v) z‖ ≤ D * volume.real Q :=
    norm_setIntegral_le_of_norm_le_const hQ.measure_lt_top fun z hz => hosc z.1 hz.1 z.2 hz.2
  rw [integral_sub (μ := volume.restrict Q) (f := fun _ => v x s) (g := ↿v)
    (integrableOn_const hQ.measure_lt_top.ne) (hv.integrableOn_compact hQ),
    setIntegral_const] at hdiff
  have h := (norm_sub_norm_le _ _).trans hdiff
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at h
  rw [← cylinder_volume x s hr]
  change (‖v x s‖ - D) * volume.real Q ≤ ‖∫ z in Q, (↿v) z‖
  linarith only [h]

/-- Rescaled derivative control over just the back of a smoothing window. -/
lemma cylinder_oscillation {v : ℝ³ → ℝ → ℝ³} {T s ρ c r : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hs : s < T) (hs0 : 0 < s-r^2)
    (hc : c ≤ 1) (hρ : 0 < ρ) (hr : 0 < r) (he : r = c * ρ / 4)
    (hd : ∀ t ∈ Icc (s-r^2) s, ∀ y,
      ‖fderiv ℝ (v · t) y‖ ≤ 1/ρ^2 ∧ ‖deriv (v y) t‖ ≤ 1/ρ^3)
    (x : ℝ³) (y : ℝ³) (hy : y ∈ closedBall x r) (t : ℝ) (ht : t ∈ Icc (s-r^2) s) :
    ‖v x s - v y t‖ ≤ c / (2*ρ) := by
  have hs' : s ∈ Icc (s-r^2) s := ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩
  have hst : s ∈ Ico 0 T := ⟨(hs0.trans_le hs'.1).le, hs⟩
  have hxD : ContDiff ℝ ∞ (v · s) := by
    apply contDiffOn_univ.mp
    exact hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z _ => ⟨mem_univ _, hst⟩)
  have hyD : ContDiffOn ℝ ∞ (v y) (Ico 0 T) :=
    hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hu => ⟨mem_univ _, hu⟩)
  have hdT : ∀ z ∈ Icc (s-r^2) s, DifferentiableAt ℝ (v y) z := by
    intro z hz
    have hz0 := hs0.trans_le hz.1
    have hzT := hz.2.trans_lt hs
    exact (hyD.differentiableOn (by simp) z ⟨hz0.le, hzT⟩).differentiableAt
      (Ico_mem_nhds hz0 hzT)
  have hspace : ‖v x s - v y s‖ ≤ 1/ρ^2 * ‖x-y‖ :=
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hxD.differentiable (by simp) z) (fun z _ => (hd s hs' z).1)
      (mem_univ y) (mem_univ x)
  have htime : ‖v y s - v y t‖ ≤ 1/ρ^3 * ‖s-t‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hdT (fun z hz => (hd z hz y).2) ht hs'
  have hxy : ‖x-y‖ ≤ r := by rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hy
  have hts : ‖s-t‖ ≤ r^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1]
  have hrρ : r ≤ ρ := by nlinarith
  calc
    _ ≤ ‖v x s - v y s‖ + ‖v y s - v y t‖ := by
      simpa only [dist_eq_norm] using dist_triangle (v x s) (v y s) (v y t)
    _ ≤ 1/ρ^2 * r + 1/ρ^3 * (r * ρ) :=
      add_le_add (hspace.trans (mul_le_mul_of_nonneg_left hxy (by positivity)))
        (htime.trans (mul_le_mul_of_nonneg_left (hts.trans (by nlinarith)) (by positivity)))
    _ = c / (2*ρ) := by rw [he]; field_simp; ring

lemma endpoint_bound {v : ℝ³ → ℝ → ℝ³} {T s ρ c r : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hs : s < T) (hs0 : 0 < s-r^2)
    (hc : c ≤ 1) (hρ : 0 < ρ) (hr : 0 < r) (he : r = c * ρ / 4)
    (hd : ∀ t ∈ Icc (s-r^2) s, ∀ y,
      ‖fderiv ℝ (v · t) y‖ ≤ 1/ρ^2 ∧ ‖deriv (v y) t‖ ≤ 1/ρ^3)
    (x : ℝ³) (hsmall : ‖∫ z in closedBall x r ×ˢ Icc (s-r^2) s, (↿v) z‖ ≤
      (Real.pi * 4 / 3 * c^2 / 8) * r^4) :
    ρ * ‖v x s‖ ≤ c := by
  have hcont : ContinuousOn (↿v) (closedBall x r ×ˢ Icc (s-r^2) s) := by
    refine hv.continuousOn.mono ?_
    exact fun z hz => ⟨mem_univ _, (hs0.trans_le hz.2.1).le, hz.2.2.trans_lt hs⟩
  have h := (cylinder_lower hr hcont (cylinder_oscillation hv hs hs0 hc hρ hr he hd x)).trans hsmall
  have hV : 0 < (Real.pi * 4 / 3) * r^5 := by positivity
  have hle : ‖v x s‖ - c / (2*ρ) ≤ c / (2*ρ) := by
    apply le_of_mul_le_mul_right _ hV
    refine h.trans (le_of_eq ?_)
    rw [he]
    field_simp
    ring
  have hb : ‖v x s‖ ≤ c / ρ := by
    field_simp at hle ⊢
    linarith only [hle]
  rw [mul_comm]
  exact (le_div_iff₀ hρ).mp hb

/-- Only discrete restarts are needed. The first time a bound is attained
need not exist on the unbounded spatial domain. -/
lemma propagate {T δ : ℝ} (hδ : 0 < δ) (P : ℝ → Prop)
    (base : ∀ s ∈ Ico (0:ℝ) T, s ≤ δ → P s)
    (step : ∀ s ∈ Ico (0:ℝ) T, δ < s → P (s-δ) → P s) :
    ∀ s ∈ Ico (0:ℝ) T, P s := by
  have aux (n : ℕ) : ∀ s ∈ Ico (0:ℝ) T, s ≤ n * δ → P s := by
    induction n with
    | zero =>
      intro s hs h
      simp only [Nat.cast_zero, zero_mul] at h
      exact base s hs (h.trans hδ.le)
    | succ n ih =>
      intro s hs h
      by_cases h' : s ≤ δ
      · exact base s hs h'
      apply step s hs (lt_of_not_ge h')
      rw [Nat.cast_succ, add_mul, one_mul] at h
      exact ih (s-δ) ⟨by linarith, by linarith [hs.2]⟩ (by linarith)
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt (s/δ)
  exact aux n s hs ((div_lt_iff₀ hδ).mp hn).le

lemma initial_cap {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) :
    ∃ B > (0:ℝ), ∀ x, ‖u₀ x‖ ≤ B := by
  obtain ⟨C,hC⟩ := hu₀.decay 0 0
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  apply le_trans _ (le_max_left _ _)
  simpa only [norm_iteratedFDeriv_zero, Real.rpow_zero, div_one] using hC x

/-- Short-time bounded-data theory at viscosity one. This needs only
a bounded slice at the start of the window, with no terminal estimate.
The bounds on first derivatives are needed only on its second half. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ c ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ico (0:ℝ) T, ∀ ρ > (0:ℝ), (∀ x, ρ * ‖v x a‖ ≤ c) →
        ∀ t ∈ Ico (0:ℝ) T, t ∈ Icc a (a + 2*ρ^2) →
          (∀ x, ρ * ‖v x t‖ ≤ 2*c) ∧
          (a + ρ^2 ≤ t → ∀ x,
            ‖fderiv ℝ (v · t) x‖ ≤ 1/ρ^2 ∧ ‖deriv (v x) t‖ ≤ 1/ρ^3)

/-- Smallness of the scale-invariant integral of velocity on backward
parabolic cylinders along some sequence of radii going to zero. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∀ ε > (0:ℝ), ∀ R > (0:ℝ), ∃ r ∈ Ioo (0:ℝ) R, ∀ x : ℝ³, ∀ s ∈ Ico (r^2) T,
        ‖∫ z in closedBall x r ×ˢ Icc (s-r^2) s, (↿v) z‖ ≤ ε * r^4

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H2 := by
  intro localTheory small u₀ hu₀ T hT v p hsol
  obtain ⟨c, ⟨hc, hc1⟩, restart⟩ := localTheory u₀ hu₀ T hT v p hsol
  obtain ⟨B, hB, bound⟩ := initial_cap hu₀
  obtain ⟨r, ⟨hr, hrB⟩, good⟩ := small u₀ hu₀ T hT v p hsol
    (Real.pi * 4 / 3 * c^2 / 8) (by positivity) (c^2/(8*B)) (by positivity)
  let ρ := 4*r/c
  have hρ : 0 < ρ := by unfold ρ; positivity
  have he : r = c * ρ / 4 := by unfold ρ; field_simp
  have hrρ : r ≤ ρ := by nlinarith
  have hsq : r^2 ≤ ρ^2 := pow_le_pow_left₀ hr.le hrρ 2
  have init : ∀ x, (2*ρ) * ‖v x 0‖ ≤ c := by
    intro x
    rw [hsol.2.2.1 x]
    refine (mul_le_mul_of_nonneg_left (bound x) (by positivity : 0 ≤ 2*ρ)).trans ?_
    have h := (lt_div_iff₀ (by positivity : 0 < 8*B)).mp hrB
    unfold ρ
    field_simp
    nlinarith
  -- On the initial window use twice the restart scale, to absorb the factor two.
  have base : ∀ s ∈ Ico (0:ℝ) T, s ≤ 2*ρ^2 → ∀ x, ρ * ‖v x s‖ ≤ c := by
    intro s hs h x
    have h' := (restart 0 ⟨le_rfl, hT⟩ (2*ρ) (by positivity) init s hs
      ⟨hs.1, by nlinarith⟩).1 x
    linarith only [h']
  -- At later times restart exactly one full window earlier.
  have step : ∀ s ∈ Ico (0:ℝ) T, 2*ρ^2 < s →
      (∀ x, ρ * ‖v x (s-2*ρ^2)‖ ≤ c) → ∀ x, ρ * ‖v x s‖ ≤ c := by
    intro s hs hl prev x
    have hs0 : 0 < s-r^2 := by nlinarith
    have ha : s-2*ρ^2 ∈ Ico (0:ℝ) T := ⟨by linarith, by linarith [hs.2, sq_nonneg ρ]⟩
    have hd : ∀ t ∈ Icc (s-r^2) s, ∀ y,
        ‖fderiv ℝ (v · t) y‖ ≤ 1/ρ^2 ∧ ‖deriv (v y) t‖ ≤ 1/ρ^3 := by
      intro t ht
      have htT : t ∈ Ico (0:ℝ) T := ⟨(hs0.trans_le ht.1).le, ht.2.trans_lt hs.2⟩
      exact (restart _ ha ρ hρ prev t htT
        ⟨by linarith [ht.1, sq_nonneg ρ], by linarith [ht.2]⟩).2 (by linarith [ht.1])
    exact endpoint_bound hsol.2.2.2.1 hs.2 hs0 hc1 hρ hr he hd x (good x s ⟨by linarith, hs.2⟩)
  have hall := propagate (by positivity : 0 < 2*ρ^2) (fun s => ∀ x, ρ * ‖v x s‖ ≤ c) base step
  refine ⟨c/ρ, fun x t ht => (le_div_iff₀ hρ).mpr ?_⟩
  rw [mul_comm]
  exact hall t ht x

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R2
