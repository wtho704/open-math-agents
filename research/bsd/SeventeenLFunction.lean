import research.bsd.SplitModels
import research.bsd.TwoIsogenyGlobal

/-!
An explicit pair in the conductor-17 isogeny class. Its complete registered
L-functions agree over every number field, including after ramified base change.
The exceptional computations use an integral isomorphism after reduction
above 2 and the split multiplicative tangent square above 17.
-/
namespace BSDSeventeen

open WeierstrassCurve NumberField BSDTwoIsogeny BSDGoodModels

def first (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,-4,0,-1,0⟩
def second (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,8,0,22,5⟩

theorem first_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (first A).map f = first B := by ext <;> simp [first, WeierstrassCurve.map,map_ofNat]
theorem second_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (second A).map f = second B := by ext <;> simp [second, WeierstrassCurve.map,map_ofNat]

theorem invariants (A : Type*) [CommRing A] :
    (first A).Δ=17^2 ∧ (second A).Δ=-(17^4) ∧
    (first A).c₄=16*17+1 ∧ (second A).c₄=2*17-1 ∧
    (first A).c₆=262*17+1 ∧ (second A).c₆=707*17-4 := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.c₄ WeierstrassCurve.c₆
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈ first second
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

private theorem elliptic_first {F : Type*} [Field F] (h : (17:F) ≠ 0) : (first F).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,(invariants F).1,isUnit_iff_ne_zero]
  exact pow_ne_zero _ h

private theorem elliptic_second {F : Type*} [Field F] (h : (17:F) ≠ 0) : (second F).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,(invariants F).2.1,isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (pow_ne_zero _ h)

private def transform {F : Type*} [Field F] (h : (2:F) ≠ 0) (r : F) : VariableChange F :=
  ⟨Units.mk0 2 h,r,1,0⟩

/-- After inverting 2 these are integral models for the pair with parameters
(-15,-16) and (30,289), respectively. -/
private theorem odd_models {F : Type*} [Field F] (h : (2:F) ≠ 0) :
    transform h 0 • model (-15) (-16) = first F ∧
    transform h 1 • model 30 289 = second F := by
  constructor <;> ext <;>
    simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
      variableChange_a₆,transform,model,first,second,Units.val_inv_eq_inv_val,Units.val_mk0] <;>
    field_simp <;> ring

/-- Over every field of characteristic two, translation of y by 1 identifies
the two reductions, including after arbitrary residue-field extensions. -/
theorem char_two_models {F : Type*} [Field F] (h : (2:F)=0) :
    (⟨1,0,0,1⟩ : VariableChange F) • first F = second F := by
  ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,first,second,inv_one,Units.val_one,one_pow,one_mul,zero_mul,mul_zero,
    zero_add,add_zero,sub_zero,mul_one] <;>
    first | rfl | linear_combination -6*h | linear_combination h | linear_combination -12*h |
      linear_combination -3*h

theorem good_point_count {F : Type*} [Field F] [Finite F] (h17 : (17:F)≠0) :
    Nat.card (first F).toAffine.Point = Nat.card (second F).toAffine.Point := by
  classical
  let _ := Fintype.ofFinite F
  by_cases h2 : (2:F)=0
  · let _ := elliptic_first h17
    rw [← char_two_models h2, ModelChange.natCard_point_eq]
  have hc : ringChar F ≠ 2 := fun e => h2 <| by simpa [e] using (ringChar.Nat.cast_ringChar (R:=F))
  have n16 : (-16:F) ≠ 0 := by
    rw [show (-16:F) = -(2^4) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero _ h2)
  have d : (-15:F)^2 - 4*(-16) = 17^2 := by norm_num
  have dn : (-15:F)^2-4*(-16) ≠ 0 := d ▸ pow_ne_zero _ h17
  have hE := model_elliptic hc n16 dn
  obtain ⟨e1,e2⟩ := odd_models h2
  have th : (-2:F)*(-15) = 30 := by norm_num
  have bh : (-15:F)^2-4*(-16) = 289 := by norm_num
  have du : (-2*(-15:F))^2-4*((-15:F)^2-4*(-16)) = -2^8 := by norm_num
  have dual := model_elliptic hc dn (du ▸ neg_ne_zero.mpr (pow_ne_zero _ h2))
  rw [th,bh] at dual
  rw [← e1,← e2,ModelChange.natCard_point_eq,ModelChange.natCard_point_eq]
  simpa only [th,bh] using point_count_eq hc (-15:F) (-16) n16 dn

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [CharZero R] in
private theorem unit_res (x : R) : IsUnit x ↔ IsLocalRing.residue R x ≠ 0 := by
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff]
  exact IsLocalRing.notMem_maximalIdeal.symm

private theorem polys_at_seventeen (h17 : (17:IsLocalRing.ResidueField R)=0) :
    ((first R).baseChange K).localPolynomial R = 1-Polynomial.X ∧
      ((second R).baseChange K).localPolynomial R = 1-Polynomial.X := by
  let k := IsLocalRing.ResidueField R
  let ρ := IsLocalRing.residue R
  obtain ⟨d1,d2,c1,c2,s1,s2⟩ := invariants R
  have two : IsUnit (2:R) := (unit_res _).mpr (by
    rw [map_ofNat]
    intro z
    have : (1:k) = 0 := by linear_combination h17-8*z
    exact one_ne_zero this)
  constructor
  · refine split_localPolynomial _ (by rw [d1]; norm_num) ?_ ?_ two ?_
    · rw [unit_res,d1,map_pow,map_ofNat,h17]
      simp
    · rw [unit_res,c1,map_add,map_mul,map_ofNat,map_ofNat,map_one,h17]
      simp
    · refine ⟨4,?_⟩
      simp only [c1,s1,map_neg,map_mul,map_add,map_one,map_ofNat,h17,mul_zero,zero_add]
      linear_combination h17
  · refine split_localPolynomial _ (by rw [d2]; norm_num) ?_ ?_ two ?_
    · rw [unit_res,d2,map_neg,map_pow,map_ofNat,h17]
      simp
    · rw [unit_res,c2,map_sub,map_mul,map_ofNat,map_ofNat,map_one,h17]
      simp
    · refine ⟨8,?_⟩
      simp only [c2,s2,map_neg,map_mul,map_sub,map_one,map_ofNat,h17,mul_zero,zero_sub]
      linear_combination 4*h17

/-- Every finite-residue DVR of characteristic zero gives identical registered
Euler polynomials for this pair, including places over 2 and 17. -/
theorem every_localPolynomial [Finite (IsLocalRing.ResidueField R)] :
    ((first R).baseChange K).localPolynomial R = ((second R).baseChange K).localPolynomial R := by
  by_cases bad : (17:IsLocalRing.ResidueField R)=0
  · obtain ⟨l,r⟩ := polys_at_seventeen (K:=K) bad
    exact l.trans r.symm
  have unit : IsUnit (17:R) := (unit_res _).mpr (by simpa only [map_ofNat] using bad)
  have h1 : IsUnit (first R).Δ := (invariants R).1 ▸ unit.pow _
  have h2 : IsUnit (second R).Δ := (invariants R).2.1 ▸ (unit.pow 4).neg
  rw [localPolynomial_of_unit_all _ h1,localPolynomial_of_unit_all _ h2,
    first_map,second_map,good_point_count bad]

/-- Exact identity of complete formal Dirichlet L-functions over every number
field; there is no exceptional finite Euler factor. -/
theorem complete_LFunction (K : Type*) [Field K] [NumberField K] :
    (first K).LFunction = (second K).LFunction := by
  classical
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (BSDTwoIsogeny.Residue.residueFieldEquivAdicCompletionIntegers v (K:=K)).toEquiv
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  let _ : CharZero (v.adicCompletionIntegers K) := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (𝓞 K) (v.adicCompletionIntegers K))
  have eq := every_localPolynomial (R:=v.adicCompletionIntegers K) (K:=v.adicCompletion K)
  simpa only [WeierstrassCurve.baseChange,first_map,second_map] using
    congrArg (fun p : Polynomial ℤ => ArithmeticFunction.ofPowerSeries
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) (PowerSeries.invOfUnit (p:PowerSeries ℤ) 1)) eq

/-- The actual L-series in the BSD statement agree as functions of s. -/
theorem complete_LSeries (K : Type*) [Field K] [NumberField K] :
    (first K).LSeries = (second K).LSeries := by
  funext s
  unfold WeierstrassCurve.LSeries
  rw [complete_LFunction K]

end BSDSeventeen
