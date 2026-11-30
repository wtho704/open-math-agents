import research.bsd.GoodModels

/-!
Good Euler factors for the standard degree-two isogeny. The first result
applies to any DVR with finite residue field and with 2, b and a²−4b units.
-/
namespace BSDTwoIsogeny

open WeierstrassCurve

def integralEquation {A : Type*} [CommRing A] (a b : A) : WeierstrassCurve A :=
  ⟨0,a,0,b,0⟩

theorem integralEquation_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a b : A) :
    (integralEquation a b).map f = integralEquation (f a) (f b) := by
  ext <;> simp [integralEquation, WeierstrassCurve.map]

theorem integralEquation_discriminant {A : Type*} [CommRing A] (a b : A) :
    (integralEquation a b).Δ = 16*b^2*(a^2-4*b) := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈ integralEquation
  ring

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Finite (IsLocalRing.ResidueField R)]

/-- Equality for precisely the local polynomials used by the global L-function,
including residue characteristic three. -/
theorem localPolynomial_eq (a b : R) (h2 : IsUnit (2:R)) (hb : IsUnit b) (hd : IsUnit (a^2-4*b)) :
    ((integralEquation a b).baseChange K).localPolynomial R =
      ((integralEquation (-2*a) (a^2-4*b)).baseChange K).localPolynomial R := by
  classical
  let k := IsLocalRing.ResidueField R
  let _ : Fintype k := Fintype.ofFinite k
  let ρ := IsLocalRing.residue R
  have u16 : IsUnit (16 : R) := by
    convert! h2.pow 4 using 1
    norm_num
  have u1 : IsUnit (integralEquation a b).Δ := by
    rw [integralEquation_discriminant]
    exact (u16.mul (hb.pow 2)).mul hd
  have u2 : IsUnit (integralEquation (-2*a) (a^2-4*b)).Δ := by
    rw [integralEquation_discriminant, show (-2*a)^2-4*(a^2-4*b) = 16*b by ring]
    exact (u16.mul (hd.pow 2)).mul (u16.mul hb)
  have two : (2:k) ≠ 0 := by simpa only [map_ofNat] using (h2.map ρ).ne_zero
  have hc : ringChar k ≠ 2 := fun h => two (by simpa [h] using (ringChar.Nat.cast_ringChar (R := k)))
  have bd : ρ a ^ 2 - 4*ρ b ≠ 0 := by simpa only [map_sub,map_pow,map_mul,map_ofNat] using (hd.map ρ).ne_zero
  have points := point_count_eq hc (ρ a) (ρ b) (hb.map ρ).ne_zero bd
  rw [BSDGoodModels.localPolynomial_of_unit _ u1 h2, BSDGoodModels.localPolynomial_of_unit _ u2 h2]
  simp only [integralEquation_map,map_mul,map_neg,map_pow,map_ofNat,map_sub]
  change Nat.card (integralEquation (ρ a) (ρ b)).toAffine.Point =
    Nat.card (integralEquation (-2*ρ a) (ρ a^2-4*ρ b)).toAffine.Point at points
  rw [points]

/-- Equality of formal local Dirichlet factors in Mathlib. -/
theorem localEulerFactor_eq (a b : R) (h2 : IsUnit (2:R)) (hb : IsUnit b) (hd : IsUnit (a^2-4*b)) :
    ((integralEquation a b).baseChange K).localEulerFactor R =
      ((integralEquation (-2*a) (a^2-4*b)).baseChange K).localEulerFactor R := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [localPolynomial_eq a b h2 hb hd]

end BSDTwoIsogeny
