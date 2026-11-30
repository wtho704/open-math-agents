import research.bsd.TwoIsogenyTrace
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Basic

/-!
Comparison between a specified integral equation and the minimal model chosen
in the definition of Mathlib's local Euler polynomial in every residue characteristic.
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


/-- Over any integrally closed domain, an admissible change between integral
equations is integral as soon as its scale is a unit of the domain. Combining
the b₆ and b₈ transformations gives a monic quartic for r with no division.
This includes residue characteristics two and three and singular equations. -/
theorem lift_change_of_scale {A L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field L] [Algebra A L] [IsFractionRing A L] {W V : WeierstrassCurve A}
    {C : VariableChange L} (h : C • W.baseChange L = V.baseChange L)
    (v : Aˣ) (hv : algebraMap A L (v:A) = (C.u:L)) :
    ∃ c : VariableChange A, c.map (algebraMap A L) = C := by
  let φ := algebraMap A L
  change C • W.map φ = V.map φ at h
  have clear (n : ℕ) {x y : L} (e : (↑C.u⁻¹:L)^n*x=y) : (C.u:L)^n*y=x := by
    rw [← e,Units.val_inv_eq_inv_val,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ C.u.ne_zero),one_mul]
  have b6 : (C.u:L)^6 * φ V.b₆ =
      φ W.b₆+2*C.r*φ W.b₄+C.r^2*φ W.b₂+4*C.r^3 := by
    apply clear
    simpa only [variableChange_b₆,map_b₆,map_b₄,map_b₂] using congrArg WeierstrassCurve.b₆ h
  have b8 : (C.u:L)^8 * φ V.b₈ =
      φ W.b₈+3*C.r*φ W.b₆+3*C.r^2*φ W.b₄+C.r^3*φ W.b₂+3*C.r^4 := by
    apply clear
    simpa only [variableChange_b₈,map_b₈,map_b₆,map_b₄,map_b₂] using congrArg WeierstrassCurve.b₈ h
  have ir : _root_.IsIntegral A C.r := by
    let P : Polynomial A := Polynomial.X^4 + Polynomial.C (-W.b₄)*Polynomial.X^2 +
      Polynomial.C (-(2*W.b₆+(v:A)^6*V.b₆))*Polynomial.X + Polynomial.C ((v:A)^8*V.b₈-W.b₈)
    refine ⟨P, ?_, ?_⟩
    · dsimp [P]
      monicity <;> norm_num
    · simp only [P,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
        Polynomial.eval₂_X,Polynomial.eval₂_C]
      simp only [map_neg,map_pow,map_add,map_sub,map_mul,map_ofNat]
      change C.r^4 + (-φ W.b₄)*C.r^2 + (-(2*φ W.b₆+(φ (v:A))^6*φ V.b₆))*C.r +
        ((φ (v:A))^8*φ V.b₈-φ W.b₈) = 0
      rw [show φ (v:A) = (C.u:L) from hv]
      linear_combination b8-C.r*b6
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
  change φ r = C.r at hr
  have quad (x : L) (a b : A) (eq : x^2+φ a*x+φ b=0) : ∃ z, φ z=x := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine ⟨Polynomial.X^2+Polynomial.C a*Polynomial.X+Polynomial.C b, ?_, ?_⟩
    · monicity <;> norm_num
    · simpa only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
        Polynomial.eval₂_X,Polynomial.eval₂_C] using eq
  have a2 : (C.u:L)^2*φ V.a₂ = φ W.a₂-C.s*φ W.a₁+3*C.r-C.s^2 := by
    apply clear
    exact congrArg WeierstrassCurve.a₂ h
  have a6 : (C.u:L)^6*φ V.a₆ = φ W.a₆+C.r*φ W.a₄+C.r^2*φ W.a₂+C.r^3 -
      C.t*φ W.a₃-C.t^2-C.r*C.t*φ W.a₁ := by
    apply clear
    exact congrArg WeierstrassCurve.a₆ h
  obtain ⟨s,hs⟩ := quad C.s W.a₁ ((v:A)^2*V.a₂-W.a₂-3*r) (by
    simp only [map_sub,map_mul,map_pow,map_ofNat,hr,show φ (v:A) = (C.u:L) from hv]
    linear_combination a2)
  obtain ⟨t,ht⟩ := quad C.t (W.a₃+r*W.a₁) ((v:A)^6*V.a₆-W.a₆-r*W.a₄-r^2*W.a₂-r^3) (by
    simp only [map_add,map_sub,map_mul,map_pow,hr,show φ (v:A) = (C.u:L) from hv]
    linear_combination a6)
  exact ⟨⟨v,r,s,t⟩,VariableChange.ext (Units.ext hv) hr hs ht⟩

/-- A change between two smooth integral models descends over the DVR. -/
theorem lift_change_all {W V : WeierstrassCurve R} {C : VariableChange K}
    (h : C • W.baseChange K = V.baseChange K) (hw : IsUnit W.Δ) (hv : IsUnit V.Δ) :
    ∃ c : VariableChange R, c.map (algebraMap R K) = C := by
  obtain ⟨v,hu⟩ := scale_lift h hw hv
  exact lift_change_of_scale h v hu

theorem lift_change {W V : WeierstrassCurve R} {C : VariableChange K}
    (h : C • W.baseChange K = V.baseChange K) (hw : IsUnit W.Δ) (hv : IsUnit V.Δ)
    (_h2 : IsUnit (2:R)) : ∃ c : VariableChange R, c.map (algebraMap R K) = C :=
  lift_change_all h hw hv

/-- The reduction used by the registered local factor is related by an
admissible change of coordinates to the coefficientwise reduction of W. -/
theorem chosen_reduction_all (W : WeierstrassCurve R) (hw : IsUnit W.Δ) :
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
  obtain ⟨c,hc⟩ := lift_change_all eq hw hv
  have iv : c • W = V := by
    have eq' : (c • W).map (algebraMap R K) = V.map (algebraMap R K) := by
      rw [← map_variableChange, hc]
      exact eq
    ext <;> apply IsFractionRing.injective R K
    all_goals first | exact congrArg WeierstrassCurve.a₁ eq' | exact congrArg WeierstrassCurve.a₂ eq'
                    | exact congrArg WeierstrassCurve.a₃ eq' | exact congrArg WeierstrassCurve.a₄ eq'
                    | exact congrArg WeierstrassCurve.a₆ eq'
  exact ⟨c.map (IsLocalRing.residue R), by change V.map _ = _; rw [← iv, map_variableChange]⟩

theorem chosen_reduction (W : WeierstrassCurve R) (hw : IsUnit W.Δ) (_h2 : IsUnit (2:R)) :
    ∃ c : VariableChange (IsLocalRing.ResidueField R),
      ((W.baseChange K).minimal R).reduction R = c • W.map (IsLocalRing.residue R) :=
  chosen_reduction_all W hw

/-- The registered local polynomial from any smooth integral equation, in every residue characteristic. -/
theorem localPolynomial_of_unit_all (W : WeierstrassCurve R) (hw : IsUnit W.Δ)
    [Finite (IsLocalRing.ResidueField R)] :
    (W.baseChange K).localPolynomial R =
      1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R):ℤ) + 1 -
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point) * Polynomial.X +
        Polynomial.C (Nat.card (IsLocalRing.ResidueField R):ℤ) * Polynomial.X^2 := by
  classical
  obtain ⟨c,hc⟩ := chosen_reduction_all (K:=K) W hw
  have hred : (W.map (IsLocalRing.residue R)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, map_Δ]
    exact hw.map _
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos (chosen_good (K:=K) W hw), hc, ModelChange.natCard_point_eq]

theorem localPolynomial_of_unit (W : WeierstrassCurve R) (hw : IsUnit W.Δ) (_h2 : IsUnit (2:R))
    [Finite (IsLocalRing.ResidueField R)] :
    (W.baseChange K).localPolynomial R =
      1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R):ℤ) + 1 -
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point) * Polynomial.X +
        Polynomial.C (Nat.card (IsLocalRing.ResidueField R):ℤ) * Polynomial.X^2 :=
  localPolynomial_of_unit_all W hw

end BSDGoodModels
