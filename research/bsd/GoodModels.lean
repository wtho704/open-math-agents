import research.bsd.TwoIsogenyTrace
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Basic

/-!
Comparison between a specified integral equation and the minimal model chosen
in the definition of Mathlib's local Euler polynomial at an odd place.
-/
/- The finite-field coordinate equivalence in this section is adapted from
https://github.com/facebookresearch/atlas-lean at 805f71dcbadd5ebf8f380f156391fc82ded8979a, MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean,
as included by @carterleffen in the merged weakBSD.R1.H3.R1.H1 proof (blob
d2a2e046bc82bc8631d395689dc17d3f73e690a9). Credited source authors are Adam
Kiezun, Muse Spark 1.3, @toskua, Avocado and Codex. ATLAS license: Apache 2.0, prefaced by
“Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models”. -/
namespace BSDGoodModels.ModelChange
open WeierstrassCurve WeierstrassCurve.VariableChange
variable {F : Type*} [Field F]

def mapAffineCoordinates (C : VariableChange F) (xy : F × F) : F × F :=
  (C.u ^ 2 * xy.1 + C.r,
    C.u ^ 3 * xy.2 + C.u ^ 2 * C.s * xy.1 + C.t)

@[simp]
theorem mapAffineCoordinates_one (xy : F × F) :
    mapAffineCoordinates (1 : VariableChange F) xy = xy := by
  ext <;> simp [mapAffineCoordinates, one_def]

theorem mapAffineCoordinates_mul (C C' : VariableChange F) (xy : F × F) :
    mapAffineCoordinates (C * C') xy =
      mapAffineCoordinates C' (mapAffineCoordinates C xy) := by
  ext <;> simp only [mapAffineCoordinates, mul_def, Units.val_mul]
  · ring
  · ring

@[simp]
theorem mapAffineCoordinates_inv_apply (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C⁻¹ (mapAffineCoordinates C xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

@[simp]
theorem mapAffineCoordinates_apply_inv (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C (mapAffineCoordinates C⁻¹ xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

/-- Affine coordinates form an equivalence under an admissible Weierstrass variable change. -/
def affineCoordinatesEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun := mapAffineCoordinates C
  invFun := mapAffineCoordinates C⁻¹
  left_inv := mapAffineCoordinates_inv_apply C
  right_inv := mapAffineCoordinates_apply_inv C

/-- The affine-coordinate map carries the changed Weierstrass equation to the original one. -/
theorem equation_mapAffineCoordinates_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (mapAffineCoordinates C xy).1
        (mapAffineCoordinates C xy).2 := by
  rcases xy with ⟨x, y⟩
  change (C • W).toAffine.Equation x y ↔
    W.toAffine.Equation
      (C.u ^ 2 * x + C.r)
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
  rw [(C • W).toAffine.equation_iff_variableChange,
    W.toAffine.equation_iff_variableChange]
  rw [← mul_smul]
  simp only [Affine.equation_zero, variableChange_a₆]
  simp only [mul_def, one_mul, mul_zero, zero_add, Units.val_inv_eq_inv_val,
    inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
    Units.val_one, one_pow]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

/-- Affine solutions of Weierstrass equations are equivalent under a variable change. -/
def affineEquationEquiv (C : VariableChange F) (W : WeierstrassCurve F) :
    {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun xy :=
    ⟨mapAffineCoordinates C xy.1,
      (equation_mapAffineCoordinates_iff C W xy.1).mp xy.2⟩
  invFun xy :=
    ⟨mapAffineCoordinates C⁻¹ xy.1, by
      rw [equation_mapAffineCoordinates_iff]
      simpa using xy.2⟩
  left_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_inv_apply C xy.1
  right_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_apply_inv C xy.1

/-- Rational points of elliptic Weierstrass equations are equivalent under a variable change. -/
noncomputable def pointEquiv (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv |>.trans
    ((affineEquationEquiv C W).optionCongr.trans W.toAffine.pointEquiv.symm)

/-- An admissible variable change preserves the number of rational points of an elliptic
Weierstrass equation over a finite field. -/
theorem natCard_point_eq [Finite F] (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card ((C • W).toAffine.Point) = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquiv C W)

end BSDGoodModels.ModelChange

namespace BSDGoodModels
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- A unit-discriminant integral model forces the chosen minimal model to have good reduction. -/
theorem chosen_good (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ) :
    ((W.baseChange K).minimal R).HasGoodReduction R := by
  let V := W.baseChange K
  let C := (V.exists_isMinimal R).choose
  let M := V.minimal R
  have hV : WeierstrassCurve.IsIntegral R V := ⟨W,rfl⟩
  have back : C⁻¹ • M = V := inv_smul_smul C V
  have orig : (IsDiscreteValuationRing.maximalIdeal R).valuation K V.Δ = 1 := by
    change (IsDiscreteValuationRing.maximalIdeal R).valuation K ((W.map (algebraMap R K)).Δ) = 1
    rw [WeierstrassCurve.map_Δ]
    exact (valuation_eq_one_iff_notMem _).mpr (IsLocalRing.notMem_maximalIdeal.mpr hΔ)
  have one : (valuation_Δ_aux R (C⁻¹ • M)).val = 1 := by
    rw [back, valuation_Δ_aux_eq_of_isIntegral, orig]
  have upper : valuation_Δ_aux R ((1 : VariableChange K) • M) ≤ valuation_Δ_aux R (C⁻¹ • M) := by
    change (valuation_Δ_aux R _).val ≤ (valuation_Δ_aux R _).val
    rw [one]
    exact (valuation_Δ_aux R _).property
  have intBack : WeierstrassCurve.IsIntegral R (C⁻¹ • M) := back ▸ hV
  have lower := (IsMinimal.val_Δ_maximal (R := R) (W := M)).2 intBack upper
  change (valuation_Δ_aux R (C⁻¹ • M)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • M)).val at lower
  rw [one, one_smul] at lower
  have equal := le_antisymm (valuation_Δ_aux R M).property lower
  rw [valuation_Δ_aux_eq_of_isIntegral] at equal
  exact ⟨equal⟩

/-- A unit in the fraction field with integral unit twelfth power lifts to a unit in the DVR. -/
private theorem lift_unit_power (u : Kˣ) (d : Rˣ)
    (hd : (u : K)^12 = algebraMap R K (d : R)) :
    ∃ v : Rˣ, algebraMap R K (v : R) = (u : K) := by
  have f := IsFractionRing.injective R K
  obtain ⟨v,hv⟩ : ∃ v : R, algebraMap R K v = (u : K) :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 12)
      (hd ▸ isIntegral_algebraMap)
  have hd' : ((↑u⁻¹ : K)^12) = algebraMap R K (↑d⁻¹ : R) := by
    rw [Units.val_inv_eq_inv_val,inv_pow,hd]
    exact (Units.val_inv_eq_inv_val (Units.map (algebraMap R K).toMonoidHom d)).symm
  obtain ⟨vi,hvi⟩ : ∃ vi : R, algebraMap R K vi = (↑u⁻¹ : K) :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 12)
      (hd' ▸ isIntegral_algebraMap)
  have pair : v*vi=1 := f <| by rw [map_mul,hv,hvi,map_one,Units.mul_inv]
  exact ⟨⟨v,vi,pair,(mul_comm _ _).trans pair⟩,hv⟩

private theorem scale_lift {W V : WeierstrassCurve R} {C : VariableChange K}
    (h : C • W.baseChange K = V.baseChange K) (hw : IsUnit W.Δ) (hv : IsUnit V.Δ) :
    ∃ v : Rˣ, algebraMap R K (v : R) = (C.u : K) := by
  apply lift_unit_power C.u (hw.unit / hv.unit)
  have rel := congrArg WeierstrassCurve.Δ h
  change (C • W.map (algebraMap R K)).Δ = (V.map (algebraMap R K)).Δ at rel
  rw [variableChange_Δ, map_Δ, map_Δ, Units.val_inv_eq_inv_val, inv_pow] at rel
  have nz : (C.u : K)^12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  have eq : (C.u : K)^12 * algebraMap R K V.Δ = algebraMap R K W.Δ := by
    rw [← rel, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  have vunit : algebraMap R K (↑hv.unit⁻¹ : R) * algebraMap R K V.Δ = 1 := by
    calc
      _ = algebraMap R K ((↑hv.unit⁻¹ : R)*(↑hv.unit : R)) := by rw [map_mul,hv.unit_spec]
      _ = 1 := by rw [Units.inv_mul,map_one]
  rw [div_eq_mul_inv,Units.val_mul,map_mul,hw.unit_spec]
  calc
    _ = (C.u : K)^12 * (algebraMap R K (↑hv.unit⁻¹ : R) * algebraMap R K V.Δ) := by rw [vunit,mul_one]
    _ = ((C.u:K)^12 * algebraMap R K V.Δ) * algebraMap R K (↑hv.unit⁻¹ : R) := by ac_rfl
    _ = _ := by rw [eq]


/-- Over an odd-residue-characteristic DVR, the coordinate change between any
two integral unit-discriminant models is itself defined over the DVR. -/
theorem lift_change {W V : WeierstrassCurve R} {C : VariableChange K}
    (h : C • W.baseChange K = V.baseChange K) (hw : IsUnit W.Δ) (hv : IsUnit V.Δ)
    (h2 : IsUnit (2 : R)) : ∃ c : VariableChange R, c.map (algebraMap R K) = C := by
  let φ := algebraMap R K
  obtain ⟨v,hv'⟩ := scale_lift h hw hv
  let k : R := ↑h2.unit⁻¹
  have fk : φ k * (2 : K) = 1 := by
    calc _ = φ (k * (↑h2.unit : R)) := by rw [map_mul,h2.unit_spec,map_ofNat]
         _ = 1 := by change φ ((↑h2.unit⁻¹ : R) * ↑h2.unit) = 1; rw [Units.inv_mul,map_one]
  have fk4 : (φ k)^2 * 4 = 1 := by
    calc _ = (φ k * 2)^2 := by ring
         _ = _ := by rw [fk, one_pow]
  have b6 : (C.u : K)^6 * φ V.b₆ =
      φ W.b₆ + 2*C.r*φ W.b₄ + C.r^2*φ W.b₂ + 4*C.r^3 := by
    have h6 := congrArg WeierstrassCurve.b₆ h
    change (C • W.map φ).b₆ = (V.map φ).b₆ at h6
    rw [variableChange_b₆,map_b₆,map_b₄,map_b₂,map_b₆] at h6
    rw [← h6, Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ C.u.ne_zero), one_mul]
  let P : Polynomial R := Polynomial.X^3 + Polynomial.C (k^2*W.b₂)*Polynomial.X^2 +
    Polynomial.C (k^2*(2*W.b₄))*Polynomial.X + Polynomial.C (k^2*(W.b₆-(v:R)^6*V.b₆))
  have root : _root_.IsIntegral R C.r := by
    refine ⟨P, ?_, ?_⟩
    · dsimp [P]
      monicity <;> norm_num
    · simp only [P,Polynomial.eval₂_add,Polynomial.eval₂_mul,
        Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
      simp only [map_mul,map_pow,map_sub,map_ofNat]
      change C.r^3 + (φ k)^2 * φ W.b₂ * C.r^2 + (φ k)^2*(2*φ W.b₄)*C.r +
        (φ k)^2*(φ W.b₆-(φ (v:R))^6*φ V.b₆) = 0
      rw [show φ (v:R) = (C.u:K) from hv']
      linear_combination -(φ k)^2*b6-C.r^3*fk4
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp root
  change φ r = C.r at hr
  have a1 : (C.u:K)*φ V.a₁ = φ W.a₁ + 2*C.s := by
    change (C.u:K)*(V.baseChange K).a₁ = (W.baseChange K).a₁ + 2*C.s
    rw [← h,variableChange_a₁,← mul_assoc,Units.mul_inv,one_mul]
  have a3 : (C.u:K)^3*φ V.a₃ = φ W.a₃ + C.r*φ W.a₁ + 2*C.t := by
    change (C.u:K)^3*(V.baseChange K).a₃ = (W.baseChange K).a₃+C.r*(W.baseChange K).a₁+2*C.t
    rw [← h,variableChange_a₃,Units.val_inv_eq_inv_val,inv_pow,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ C.u.ne_zero),one_mul]
  refine ⟨⟨v,r,k*((v:R)*V.a₁-W.a₁),k*((v:R)^3*V.a₃-W.a₃-r*W.a₁)⟩, ?_⟩
  apply VariableChange.ext
  · exact Units.ext hv'
  · exact hr
  · change φ (k*((v:R)*V.a₁-W.a₁)) = C.s
    rw [map_mul,map_sub,map_mul,show φ (v:R) = (C.u:K) from hv',a1]
    linear_combination C.s*fk
  · change φ (k*((v:R)^3*V.a₃-W.a₃-r*W.a₁)) = C.t
    rw [map_mul,map_sub,map_sub,map_mul,map_pow,map_mul,hr,show φ (v:R) = (C.u:K) from hv',a3]
    linear_combination C.t*fk


/-- The reduction used by the registered local factor is related by an
admissible change of coordinates to the coefficientwise reduction of W. -/
theorem chosen_reduction (W : WeierstrassCurve R) (hw : IsUnit W.Δ) (h2 : IsUnit (2 : R)) :
    ∃ c : VariableChange (IsLocalRing.ResidueField R),
      ((W.baseChange K).minimal R).reduction R = c • W.map (IsLocalRing.residue R) := by
  let E := W.baseChange K
  let C := (E.exists_isMinimal R).choose
  let M := E.minimal R
  let V := M.integralModel R
  have eq : C • W.baseChange K = V.baseChange K := (baseChange_integralModel_eq R M).symm
  have good := chosen_good (K:=K) W hw
  have val : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K V.Δ) = 1 := by
    rw [show algebraMap R K V.Δ = M.Δ from integralModel_Δ_eq R M]
    exact good.goodReduction
  have hv : IsUnit V.Δ := IsLocalRing.notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp val)
  obtain ⟨c,hc⟩ := lift_change eq hw hv h2
  have iv : c • W = V := by
    have eq' : (c • W).map (algebraMap R K) = V.map (algebraMap R K) := by
      rw [← map_variableChange, hc]
      exact eq
    ext <;> apply IsFractionRing.injective R K
    all_goals first | exact congrArg WeierstrassCurve.a₁ eq' | exact congrArg WeierstrassCurve.a₂ eq'
                    | exact congrArg WeierstrassCurve.a₃ eq' | exact congrArg WeierstrassCurve.a₄ eq'
                    | exact congrArg WeierstrassCurve.a₆ eq'
  exact ⟨c.map (IsLocalRing.residue R), by change V.map _ = _; rw [← iv, map_variableChange]⟩

/-- Explicit local Euler polynomial at an odd place with a unit-discriminant model. -/
theorem localPolynomial_of_unit (W : WeierstrassCurve R) (hw : IsUnit W.Δ) (h2 : IsUnit (2:R))
    [Finite (IsLocalRing.ResidueField R)] :
    (W.baseChange K).localPolynomial R =
      1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R):ℤ) + 1 -
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point) * Polynomial.X +
        Polynomial.C (Nat.card (IsLocalRing.ResidueField R):ℤ) * Polynomial.X^2 := by
  classical
  obtain ⟨c,hc⟩ := chosen_reduction (K:=K) W hw h2
  have hred : (W.map (IsLocalRing.residue R)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, map_Δ]
    exact hw.map _
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos (chosen_good (K:=K) W hw), hc, ModelChange.natCard_point_eq]

end BSDGoodModels
