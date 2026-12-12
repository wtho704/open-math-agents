import OMAStatements.S_mo_394468
open OMA.S_mo_394468 Complex
open scoped ComplexConjugate Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-278736.lean#L29-L34 (via LTS Wiki)
private theorem log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p : X) (f : X → ℂ) (hc : Continuous f)
    (hn : ∀ x, f x ≠ 0) (z : ℂ) (hz : exp z = f p) :
    ∃! g : C(X, ℂ), g p = z ∧ ∀ x, exp (g x) = f x := by
  simpa [funext_iff, Function.comp_apply] using
    (isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hc⟩ hz (by simpa using hn))

private lemma winding (f : ℂ → ℂ) (hf : Continuous f)
    (law : ∀ z : ℂ, ‖z‖ = 1 → f z = conj z / z * f 1) :
    ∃ z, f z = 0 := by
  by_contra! hn
  obtain ⟨L, ⟨_, hL⟩, _⟩ := log_lift 1 f hf hn _ (exp_log (hn 1))
  let A : ℝ → ℂ := fun t => L (exp (t * I))
  let B : ℝ → ℂ := fun t => -(t * I) - t * I + L 1
  have eq : A = B := by
    refine isCoveringMap_exp.eq_of_comp_eq (by unfold A; fun_prop)
      (by unfold B; fun_prop) ?_ 0 (by simp [A, B])
    funext t
    apply Subtype.ext
    change exp (L (exp (t * I))) = exp (-(t * I) - t * I + L 1)
    rw [hL, law _ (norm_exp_ofReal_mul_I t), exp_add, exp_sub, hL,
      ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have h := congrFun eq (2 * π)
  simp only [A, B, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I] at h
  have e : (2 : ℂ) * π * I = 0 := by linear_combination h / 2
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) e

private noncomputable def liftFrame (z : ℂ) : Frame := (z, 1 - (‖z‖ : ℂ))

private lemma independentFrame (v : Frame) (hv : v ≠ 0) :
    (v, orth v) ∈ OffDiagonal := by
  change v.1 * conj v.1 - v.2 * (-conj v.2) ≠ 0
  rw [mul_neg, sub_neg_eq_add, mul_conj, mul_conj, ← ofReal_add]
  intro h
  have hz := ofReal_eq_zero.mp h
  apply hv
  exact Prod.ext (normSq_eq_zero.mp (by linarith [normSq_nonneg v.1, normSq_nonneg v.2]))
    (normSq_eq_zero.mp (by linarith [normSq_nonneg v.1, normSq_nonneg v.2]))

private lemma liftMem (z : ℂ) : (liftFrame z, orth (liftFrame z)) ∈ OffDiagonal := by
  apply independentFrame
  intro h
  have h₁ : z = 0 := congrArg Prod.fst h
  subst z
  simp [liftFrame, Prod.mk_eq_zero] at h
theorem OMA.solution : type_of% @OMA.S_mo_394468.main := by
  intro K hK
  let f := fun z => K (liftFrame z, orth (liftFrame z))
  have hc : Continuous f := hK.1.comp_continuous
    (show Continuous (fun z => (liftFrame z, orth (liftFrame z))) by
      unfold orth liftFrame
      fun_prop) liftMem
  have law (z : ℂ) (hz : ‖z‖ = 1) : f z = conj z / z * f 1 := by
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have e : liftFrame z = z • liftFrame 1 := by
      ext <;> simp [liftFrame, hz]
    have e' : orth (liftFrame z) = conj z • orth (liftFrame 1) := by
      ext <;> simp [liftFrame, orth, hz]
    unfold f
    rw [e', e]
    exact hK.2 _ _ (liftMem 1) z (conj z) hn ((map_ne_zero (starRingEnd ℂ)).mpr hn)
  obtain ⟨z, hz⟩ := winding f hc law
  exact ⟨liftFrame z, liftMem z, hz⟩
