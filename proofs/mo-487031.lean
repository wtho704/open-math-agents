import OMAStatements.S_mo_487031
open OMA.S_mo_487031 MeasureTheory Set

private noncomputable def shifted (B σ : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  B/2 * s^2 + σ * f s

private lemma shift_iff (B σ : ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) :
    ConvexOn ℝ univ (shifted B σ f) ↔ ∀ s, 0 ≤ B + σ * deriv (deriv f) s := by
  have h1 (s : ℝ) : HasDerivAt (shifted B σ f) (B*s + σ * deriv f s) s := by
    have h := ((hasDerivAt_id' s).pow 2).const_mul (B/2)
    rw [show B/2 * (↑(2 : ℕ) * s^(2-1) * 1) = B*s by norm_num; ring] at h
    exact h.add ((hf s).hasDerivAt.const_mul σ)
  have dh : deriv (shifted B σ f) = fun s => B*s + σ * deriv f s :=
    funext (fun s => (h1 s).deriv)
  have h2 (s : ℝ) : HasDerivAt (deriv (shifted B σ f)) (B + σ * deriv (deriv f) s) s := by
    rw [dh]
    have h : HasDerivAt (fun t => B*t) B s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul B
    exact h.add ((hf' s).hasDerivAt.const_mul σ)
  have d : Differentiable ℝ (shifted B σ f) := fun s => (h1 s).differentiableAt
  constructor
  · intro h s
    have hm : Monotone (deriv (shifted B σ f)) :=
      monotoneOn_univ.mp (h.monotoneOn_deriv (fun x _ => d x))
    exact (h2 s).deriv ▸ hm.deriv_nonneg (x := s)
  · intro h
    refine convexOn_univ_of_deriv2_nonneg d (fun s => (h2 s).differentiableAt) ?_
    intro s
    change 0 ≤ deriv (deriv (shifted B σ f)) s
    rw [(h2 s).deriv]
    exact h s

private lemma avg_convex {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (g : ℝ → M → ℝ) (hi : ∀ x, Integrable (g x) μ)
    (hc : ∀ z, ConvexOn ℝ univ (fun x => g x z)) :
    ConvexOn ℝ univ (fun x => ∫ z, g x z ∂μ) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  apply integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b))
  intro z
  exact (hc z).2 hx hy ha hb hab
theorem OMA.solution : type_of% @OMA.S_mo_487031.main := by
  intro M _ P Q hP τ B hτ hB hess t ht
  rcases ht.eq_or_lt with rfl | h
  · exact hess
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ t = τ+r := ⟨t-τ, sub_pos.mpr h, by ring⟩
  intro y s
  let μ := Q r y
  obtain ⟨mass, prop⟩ := hP.2 r hr y
  have hm : μ.real univ ≤ 1 := by
    simpa [μ, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top mass
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt mass ENNReal.one_lt_top⟩
  have bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      0 ≤ B + σ * deriv (deriv (fun u => P (τ+r) u y)) s := by
    let g := fun u z => shifted B σ (fun v => P τ v z) u
    have hi (u : ℝ) : Integrable (g u) μ :=
      (integrable_const _).add ((prop τ hτ u).1.const_mul σ)
    have hc (z : M) : ConvexOn ℝ univ (fun u => g u z) := by
      obtain ⟨d, d'⟩ := hP.1 τ hτ z
      apply (shift_iff B σ d d').mpr
      intro u
      obtain ⟨l, k⟩ := abs_le.mp (hess z u)
      rcases hσ with rfl | rfl <;> linarith
    have avg := avg_convex μ g hi hc
    have eg : (fun u => ∫ z, g u z ∂μ) =
        shifted (μ.real univ * B) σ (fun v => P (τ+r) v y) := by
      funext u
      dsimp only [g, shifted, μ]
      rw [integral_add (integrable_const _) ((prop τ hτ u).1.const_mul σ),
        integral_const, integral_const_mul, (prop τ hτ u).2, smul_eq_mul]
      ring
    rw [eg] at avg
    obtain ⟨d, d'⟩ := hP.1 (τ+r) (add_pos hτ hr) y
    have k := (shift_iff _ _ d d').mp avg s
    exact k.trans (add_le_add (mul_le_of_le_one_left hB hm) le_rfl)
  rw [abs_le]
  constructor <;> linarith [bound 1 (Or.inl rfl), bound (-1) (Or.inr rfl)]
