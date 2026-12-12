import OMAStatements.S_mo_446616

open OMA.S_mo_446616 Set Filter Topology

variable {d : ℕ} {H : Ham d} {U : Set (E d)}

private noncomputable def radial (u : E d → ℝ) (x : E d) : ℝ := fderiv ℝ u x x

private lemma propagate (hd : Dense U) (hc : IsPreconnected U) (hs : Separated H U)
    {u v : E d → ℝ} (hu : Solution H u) (hv : Solution H v) {a : E d} (ha : a ∈ U)
    (h : radial u a = radial v a) : ∀ y, radial u y = radial v y := by
  have cu : Continuous (radial u) := (hu.1.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have cv : Continuous (radial v) := (hv.1.continuous_fderiv one_ne_zero).clm_apply continuous_id
  let P := fun x => radial u x = radial v x
  have loc : ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, P x ↔ P y := by
    intro x hx
    by_cases he : P x
    · obtain ⟨δ, hδ, gap⟩ := hs x hx
      have sm : ∀ᶠ y in 𝓝[U] x, |radial u y - radial v y| < δ := by
        apply ((cu.sub cv).abs.continuousWithinAt).eventually_lt_const
        change |radial u x - radial v x| < δ
        rwa [show radial u x = radial v x from he, sub_self, abs_zero]
      filter_upwards [gap, sm] with y g l
      exact iff_of_true he ((g _ _ (hu.2 y) (hv.2 y)).resolve_right l.not_ge)
    · have hn : ∀ᶠ y in 𝓝[U] x, ¬P y :=
        mem_nhdsWithin_of_mem_nhds ((isClosed_eq cu cv).isOpen_compl.mem_nhds he)
      exact hn.mono fun y l => iff_of_false he l
  have sub : U ⊆ {y | radial u y = radial v y} := by
    intro y hy
    exact (hc.induction₂ (fun x y => P x ↔ P y) loc
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ e => e.symm) ha hy).mp h
  exact fun y => closure_minimal sub (isClosed_eq cu cv) (hd y)

private lemma alongRay {u v : E d → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hr : ∀ y, radial u y = radial v y) (x : E d) : u x - v x = u 0 - v 0 := by
  let g := fun t : ℝ => u (t • x) - v (t • x)
  have cg : Continuous g :=
    (hu.continuous.comp (continuous_id.smul continuous_const)).sub
      (hv.continuous.comp (continuous_id.smul continuous_const))
  have dg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have m : HasDerivAt (fun r : ℝ => r • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    have h := hr (t • x)
    simp only [radial, map_smul, smul_eq_mul] at h
    have e := (mul_left_cancel₀ (ne_of_gt ht.1) h)
    have h₁ := ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t m
    have h₂ := ((hv.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t m
    have j := h₁.sub h₂
    rw [e, sub_self] at j
    exact j
  obtain ⟨_, _, e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) zero_lt_one cg.continuousOn dg
  simpa [g, sub_eq_zero] using e.symm

theorem OMA.solution : type_of% @OMA.S_mo_446616.main := by
  intro d H
  constructor
  · intro U hd hc hs a ha k b hb
    constructor
    · choose idx hidx using fun v : Normalized H => hb _ (v.property.1.2 a)
      refine ⟨⟨idx, ?_⟩⟩
      intro u v e
      have r : radial u.val a = radial v.val a := by
        unfold radial
        rw [hidx u, hidx v, e]
      have l := propagate hd hc hs u.property.1 v.property.1 ha r
      apply Subtype.ext
      funext x
      have h := alongRay u.property.1.1 v.property.1.1 l x
      simpa [u.property.2, v.property.2, sub_eq_zero] using h
    · intro u
      constructor
      · intro h
        have s : Solution H (fun x => u x - u 0) :=
          ⟨h.1.sub contDiff_const, fun x => by rw [fderiv_sub_const]; exact h.2 x⟩
        exact ⟨⟨_, s, sub_self _⟩, u 0, fun x => (sub_add_cancel (u x) (u 0)).symm⟩
      · rintro ⟨v, c, h⟩
        rw [show u = fun x => v.val x + c from funext h]
        exact ⟨v.property.1.1.add contDiff_const,
          fun x => by rw [fderiv_add_const]; exact v.property.1.2 x⟩
  · intro w hw infw zero
    let T : Polynomial ℝ →ₗ[ℝ] (E d → ℝ) :=
      { toFun := fun p x => p.eval (w x)
        map_add' := by intro p q; funext x; simp
        map_smul' := by intro c p; funext x; simp }
    refine ⟨T, ?_, ?_⟩
    · intro p q h
      apply Polynomial.eq_of_infinite_eval_eq
      apply infw.mono
      rintro _ ⟨x, rfl⟩
      exact congrFun h x
    · intro p
      have smooth : ContDiff ℝ 1 (fun t : ℝ => p.eval t) := by
        simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) p 1)
      refine ⟨smooth.comp hw, ?_⟩
      intro x
      have ev := ((smooth.differentiable one_ne_zero (w x)).hasDerivAt).comp_hasFDerivAt x
        (hw.differentiable one_ne_zero x).hasFDerivAt
      change H x (fderiv ℝ ((fun t : ℝ => p.eval t) ∘ w) x) = 0
      rw [ev.fderiv]
      exact zero x _
