import research.bsd.GoodModels
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.ComputeDegree

/-! Computation of the registered split multiplicative factor from a specified
semistable Weierstrass equation. -/
namespace BSDGoodModels

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private theorem maximal_disc (E : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R E] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K E.Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (E.minimal R).Δ := by
  let C := (E.exists_isMinimal R).choose
  let M := E.minimal R
  have back : C⁻¹ • M = E := inv_smul_smul C E
  have hi : WeierstrassCurve.IsIntegral R (C⁻¹ • M) := back ▸ inferInstanceAs (WeierstrassCurve.IsIntegral R E)
  have comp : valuation_Δ_aux R (C⁻¹ • M) ≤ valuation_Δ_aux R ((1 : VariableChange K) • M) := by
    rcases le_total (valuation_Δ_aux R (C⁻¹ • M)) (valuation_Δ_aux R ((1 : VariableChange K) • M)) with le | le
    · exact le
    · exact (IsMinimal.val_Δ_maximal (R := R) (W := M)).2 hi le
  change (valuation_Δ_aux R (C⁻¹ • M)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • M)).val at comp
  simpa only [back,one_smul,valuation_Δ_aux_eq_of_isIntegral] using comp

private theorem unit_of_val_one (x : Kˣ)
    (hx : (IsDiscreteValuationRing.maximalIdeal R).valuation K (x:K) = 1) :
    ∃ u : Rˣ, algebraMap R K (u:R) = (x:K) := by
  let p := IsDiscreteValuationRing.maximalIdeal R
  obtain ⟨n,d,hd⟩ := p.exists_primeCompl_mul_eq_of_integer (x:K) hx.le
  have u : IsUnit (d:R) := IsLocalRing.notMem_maximalIdeal.mp d.2
  let y := n*(↑u.unit⁻¹:R)
  have hy : algebraMap R K y = (x:K) := by
    change algebraMap R K (n*(↑u.unit⁻¹:R)) = _
    have dinv : (d:R)*(↑u.unit⁻¹:R) = 1 := by
      calc _ = (↑u.unit:R)*(↑u.unit⁻¹:R) := congrArg (· * (↑u.unit⁻¹:R)) u.unit_spec.symm
           _ = 1 := Units.mul_inv _
    rw [map_mul,← hd,mul_assoc,← map_mul,dinv,map_one,mul_one]
  have uy : IsUnit y := IsLocalRing.notMem_maximalIdeal.mp <| (valuation_eq_one_iff_notMem _).mp (hy ▸ hx)
  exact ⟨uy.unit,by rw [uy.unit_spec,hy]⟩

/-- Unit c₄ prevents further minimization. The chosen minimal model is an
integral change of this equation even over ramified DVRs. -/
theorem chosen_model_of_unit_c4 (W : WeierstrassCurve R) (hd : W.Δ ≠ 0) (h4 : IsUnit W.c₄) :
    ∃ c : VariableChange R, ((W.baseChange K).minimal R).integralModel R = c • W := by
  let E := W.baseChange K
  let C := (E.exists_isMinimal R).choose
  let M := E.minimal R
  let p := IsDiscreteValuationRing.maximalIdeal R
  let v := p.valuation K
  have : WeierstrassCurve.IsIntegral R E := ⟨W,rfl⟩
  have eqΔ : (C.u:K)^12*M.Δ = E.Δ := by
    change (C.u:K)^12*(C • E).Δ = _
    rw [variableChange_Δ,Units.val_inv_eq_inv_val,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ C.u.ne_zero),one_mul]
  have eq4 : (C.u:K)^4*M.c₄ = E.c₄ := by
    change (C.u:K)^4*(C • E).c₄ = _
    rw [variableChange_c₄,Units.val_inv_eq_inv_val,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ C.u.ne_zero),one_mul]
  have d0 : E.Δ ≠ 0 := by
    change (W.map (algebraMap R K)).Δ ≠ 0
    rw [map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd
  have dm : M.Δ ≠ 0 := fun h => d0 (by simpa [h] using eqΔ.symm)
  have hi : v (C.u:K) ≤ 1 := by
    by_contra! g
    have m : v E.Δ ≤ v M.Δ := maximal_disc E
    rw [← eqΔ,map_mul,map_pow] at m
    exact (not_lt_of_ge m) (lt_mul_of_one_lt_left
      (by simpa [v] using (show 0 < p.valuation K M.Δ from pos_iff_ne_zero.mpr (by simpa using dm)))
      (one_lt_pow₀ g (by decide)))
  have l4 : v M.c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R M]
    exact valuation_le_one _ _
  have e4 : v E.c₄ = 1 := by
    change v (W.map (algebraMap R K)).c₄ = 1
    rw [map_c₄]
    exact (valuation_eq_one_iff_notMem _).mpr (IsLocalRing.notMem_maximalIdeal.mpr h4)
  have lo : 1 ≤ v (C.u:K) := by
    by_contra! g
    rw [← eq4,map_mul,map_pow] at e4
    have l := mul_le_mul_of_nonneg_left l4 (show 0 ≤ (v (C.u:K))^4 from zero_le)
    rw [mul_one,e4] at l
    exact (not_lt_of_ge l) (pow_lt_one₀ zero_le g (by decide))
  obtain ⟨u,hu⟩ := unit_of_val_one C.u (le_antisymm hi lo)
  let V := M.integralModel R
  have eq : C • W.baseChange K = V.baseChange K := (baseChange_integralModel_eq R M).symm
  obtain ⟨c,hc⟩ := lift_change_of_scale eq u hu
  refine ⟨c, (WeierstrassCurve.map_injective (IsFractionRing.injective R K)) ?_⟩
  change V.map (algebraMap R K) = (c • W).map (algebraMap R K)
  rw [← map_variableChange,hc]
  exact eq.symm

open Polynomial in
private theorem splits_quad {F : Type*} [Field F] (A B D z : F) (hA : A ≠ 0) (h2 : (2:F)≠0)
    (hz : z^2 = B^2+4*A*D) :
    (Polynomial.C A*X^2+Polynomial.C B*X-Polynomial.C D).Splits := by
  apply Splits.of_natDegree_eq_two (x:=(-B+z)/(2*A))
  · compute_degree!
  · simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    field_simp
    linear_combination hz

private theorem tangent_disc {A : Type*} [CommRing A] (W : WeierstrassCurve A) :
    (W.a₁*W.c₄)^2+4*W.c₄*(54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄) = -W.c₄*W.c₆ := by
  unfold WeierstrassCurve.c₄ WeierstrassCurve.c₆ WeierstrassCurve.b₂
  ring

/-- At odd multiplicative places a square root of −c₄c₆ in the residue field
certifies the split local polynomial for the registered L-function. -/
theorem split_localPolynomial (W : WeierstrassCurve R) (hd : W.Δ ≠ 0)
    (hbad : ¬ IsUnit W.Δ) (h4 : IsUnit W.c₄) (h2 : IsUnit (2:R))
    (hs : ∃ z : IsLocalRing.ResidueField R, z^2 = IsLocalRing.residue R (-W.c₄*W.c₆)) :
    (W.baseChange K).localPolynomial R = 1 - Polynomial.X := by
  classical
  let E := W.baseChange K
  let M := E.minimal R
  let V := M.integralModel R
  let ρ := IsLocalRing.residue R
  obtain ⟨c,eq⟩ := chosen_model_of_unit_c4 (K:=K) W hd h4
  change V = c • W at eq
  have vb : ¬ IsUnit V.Δ := by simpa only [eq, variableChange_Δ, IsUnit.mul_iff, Units.isUnit, IsUnit.pow, true_and] using hbad
  have vu : IsUnit V.c₄ := by
    rw [eq,variableChange_c₄]
    exact ((c.u⁻¹.isUnit).pow _).mul h4
  have hm : M.HasMultiplicativeReduction R := by
    refine { badReduction := ?_, multiplicativeReduction := ?_ }
    · rw [← integralModel_Δ_eq R M, valuation_lt_one_iff_mem]
      exact not_not.mp (fun h => vb (IsLocalRing.notMem_maximalIdeal.mp h))
    · rw [← integralModel_c₄_eq R M, valuation_eq_one_iff_notMem]
      exact IsLocalRing.notMem_maximalIdeal.mpr vu
  have hsplit : M.HasSplitMultiplicativeReduction R := by
    refine { hm with splitMultiplicativeReduction := ?_ }
    obtain ⟨z,hz⟩ := hs
    change z^2 = ρ (-W.c₄*W.c₆) at hz
    have sd : (ρ (↑c.u⁻¹:R)^5*z)^2 = ρ (-V.c₄*V.c₆) := by
      rw [mul_pow,hz,eq,variableChange_c₄,variableChange_c₆]
      simp only [map_neg,map_mul,map_pow]
      ring
    rw [← tangent_disc V] at sd
    change (Polynomial.map ρ _).Splits
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C]
    apply splits_quad _ _ _ (ρ (↑c.u⁻¹:R)^5*z) (vu.map ρ).ne_zero
      (by simpa only [map_ofNat] using (h2.map ρ).ne_zero)
    simpa only [map_add,map_pow,map_mul,map_ofNat] using sd
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg hm.not_hasGoodReduction,if_pos hsplit]

end BSDGoodModels
