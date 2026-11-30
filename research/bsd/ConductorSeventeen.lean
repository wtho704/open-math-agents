import research.bsd.SeventeenLFunction

/-! Complete L-function comparison for the four exact Cremona equations in
John Cremona’s ecdata, allcurves/allcurves.00000-09999, conductor 17 class a,
at revision 6fedd3ab463a70e52061ebc0b04832ad19fd2e01.
All comparisons include the ramified places after base change to any number field. -/
namespace BSDSeventeen.Class

open WeierstrassCurve BSDTwoIsogeny BSDGoodModels NumberField

inductive Label | a1 | a2 | a3 | a4 deriving DecidableEq

def equation : Label → WeierstrassCurve ℤ
  | .a1 => ⟨1,-1,1,-1,-14⟩
  | .a2 => ⟨1,-1,1,-6,-4⟩
  | .a3 => ⟨1,-1,1,-91,-310⟩
  | .a4 => ⟨1,-1,1,-1,0⟩

def curve (A : Type*) [CommRing A] (i : Label) := (equation i).map (Int.castRingHom A)

theorem curve_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (i : Label) :
    (curve A i).map g = curve B i := by
  unfold curve
  rw [WeierstrassCurve.map_map, RingHom.ext_int (g.comp (Int.castRingHom A)) (Int.castRingHom B)]

private def sign4 : Label → ℤ | .a1 | .a4 => -1 | _ => 1
private def tangentRoot : Label → ℤ | .a1 => 8 | .a4 => 2 | _ => 4
private def exponent : Label → ℕ | .a1 => 4 | .a2 => 2 | _ => 1
private def signΔ : Label → ℤ | .a1 => -1 | _ => 1

/-- Integer certificates at 17: discriminant, unit c₄ and a square root of the node discriminant. -/
theorem certificates (i : Label) :
    (equation i).Δ = signΔ i * 17^(exponent i) ∧ 0 < exponent i ∧
    (signΔ i = 1 ∨ signΔ i = -1) ∧
    17 ∣ ((equation i).c₄ * sign4 i - 1) ∧
    17 ∣ ((tangentRoot i)^2 + (equation i).c₄*(equation i).c₆) := by
  cases i <;> decide

private noncomputable def raw {F : Type*} [Field F] (W : WeierstrassCurve F) :=
  Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2}

private theorem raw_smul {F : Type*} [Field F] (c : VariableChange F) (W : WeierstrassCurve F) :
    raw (c • W) = raw W := Nat.card_congr (ModelChange.affineEquationEquiv c W)

def chart {F : Type*} [Field F] (k : Fˣ) (r s t : F) : VariableChange F := ⟨k,r,s,t⟩

/-- The six coordinate identities relating the Cremona equations to their degree-two models. -/
theorem charts {F : Type*} [Field F] (u v : Fˣ) (hu : (u:F)=2) (hv : (v:F)=4) :
      chart u 4 1 4 • model (-15) (-16) = curve F .a2 ∧
      chart u (-11) 1 4 • model 30 289 = curve F .a1 ∧
      chart u 21 1 4 • model (-66) 1 = curve F .a3 ∧
      chart v (-16) 2 32 • model 36 256 = curve F .a4 ∧
      chart (F:=F) 1 16 0 0 • model (F:=F) (-15) (-16) = model (F:=F) 33 272 ∧
      chart (F:=F) 1 (-1) 0 0 • model (F:=F) (-15) (-16) = model (F:=F) (-18) 17 := by
    have h2 : (2:F) ≠ 0 := hu ▸ u.ne_zero
    have h4 : (4:F) ≠ 0 := hv ▸ v.ne_zero
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ext <;>
      simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
        variableChange_a₆,chart,model,curve,equation,WeierstrassCurve.map,Int.coe_castRingHom,
        Int.cast_neg,Int.cast_ofNat,Units.val_inv_eq_inv_val,hu,hv,Units.val_one] <;>
      (try field_simp) <;> ring

private theorem raw_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F ≠ 2) (i : Label) : raw (curve F .a2) = raw (curve F i) := by
  have h2 := Ring.two_ne_zero hc
  have h4 : (4:F) ≠ 0 := by convert! pow_ne_zero 2 h2 using 1; norm_num
  let u := Units.mk0 (2:F) h2
  let v := Units.mk0 (4:F) h4
  obtain ⟨c2,c1,c3,c4,s3,s4⟩ := charts u v rfl rfl
  have pair (a b : F) : raw (model a b) = raw (model (-2*a) (a^2-4*b)) :=
    affine_equation_count_eq hc a b
  cases i with
  | a2 => rfl
  | a1 =>
    rw [← c2,← c1,raw_smul,raw_smul]
    convert! pair (-15:F) (-16) using 2
    norm_num [model]
  | a3 =>
    rw [← c2,← c3,raw_smul,raw_smul,← raw_smul (chart (F:=F) 1 16 0 0) (model (-15) (-16)),s3]
    convert! pair (33:F) 272 using 2
    norm_num [model]
  | a4 =>
    rw [← c2,← c4,raw_smul,raw_smul,← raw_smul (chart (F:=F) 1 (-1) 0 0) (model (-15) (-16)),s4]
    convert! pair (-18:F) 17 using 2
    norm_num [model]

private theorem raw_two {F : Type*} [Field F] (h : (2:F)=0) (i : Label) :
    raw (curve F .a2) = raw (curve F i) := by
  let t : F := if i = .a2 then 0 else 1
  let c : VariableChange F := ⟨1,0,0,t⟩
  have same : c • curve F .a2 = curve F i := by
    cases i <;> ext <;>
      simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
        variableChange_a₆,c,t,curve,equation,WeierstrassCurve.map,Int.coe_castRingHom,Int.cast_neg,
        Int.cast_ofNat,reduceCtorEq,ite_false,ite_true,inv_one,Units.val_one,one_pow,one_mul,
        mul_one,zero_mul,mul_zero,add_zero,sub_zero] <;>
      first | rfl | linear_combination h | linear_combination -3*h | linear_combination 4*h |
        linear_combination 42*h | linear_combination 152*h | ring
  rw [← same,raw_smul]

private theorem good_disc {A : Type*} [CommRing A] (i : Label) (u : IsUnit (17:A)) :
    IsUnit (curve A i).Δ := by
  obtain ⟨d,_,sg,_,_⟩ := certificates i
  simp only [curve,map_Δ,d,map_mul,map_pow,map_ofNat]
  rcases sg with h|h <;> simp [h,u.pow]

/-- Equal point counts everywhere away from 17, including residue characteristic 2. -/
theorem point_counts {F : Type*} [Field F] [Finite F] (h : (17:F) ≠ 0) (i : Label) :
    Nat.card (curve F .a2).toAffine.Point = Nat.card (curve F i).toAffine.Point := by
  classical
  let _ := Fintype.ofFinite F
  have e (j : Label) : (curve F j).IsElliptic := (curve F j).isElliptic_iff.mpr (good_disc j h.isUnit)
  have := e .a2
  have := e i
  rw [count_with_infinity,count_with_infinity]
  apply congrArg (·+1)
  by_cases hc : ringChar F = 2
  · exact raw_two (by simpa [hc] using ringChar.Nat.cast_ringChar (R:=F)) i
  · exact raw_odd hc i

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]

private theorem split_at_seventeen (i : Label) (h17 : (17:IsLocalRing.ResidueField R)=0) :
    ((curve R i).baseChange K).localPolynomial R = 1-Polynomial.X := by
  let ρ := IsLocalRing.residue R
  let f := ρ.comp (Int.castRingHom R)
  have kill {x : ℤ} (h : 17 ∣ x) : f x = 0 := by
    obtain ⟨n,rfl⟩ := h
    rw [map_mul,show f 17 = 0 by simpa only [f,RingHom.comp_apply,map_ofNat] using h17,zero_mul]
  have unit (x : R) : IsUnit x ↔ ρ x ≠ 0 := by
    change IsUnit x ↔ IsLocalRing.residue R x ≠ 0
    rw [ne_eq,IsLocalRing.residue_eq_zero_iff]
    exact IsLocalRing.notMem_maximalIdeal.symm
  obtain ⟨de,pos,sg,u4,sq⟩ := certificates i
  have d0 : (curve R i).Δ ≠ 0 := by
    simp only [curve,map_Δ,de,map_mul,map_pow,map_ofNat,Int.coe_castRingHom]
    rcases sg with h|h <;> rw [h] <;> norm_num
  have dn : 17 ∣ (equation i).Δ := by
    rw [de]
    exact dvd_mul_of_dvd_right (dvd_pow_self 17 pos.ne') _
  have two : IsUnit (2:R) := (unit _).mpr (by
    rw [show ρ 2 = 2 from map_ofNat ρ 2]
    intro z
    exact one_ne_zero (show (1:IsLocalRing.ResidueField R)=0 by linear_combination h17-8*z))
  refine split_localPolynomial _ d0 ?_ ?_ two ?_
  · rw [unit,not_not]
    exact (congrArg ρ ((equation i).map_Δ (Int.castRingHom R))).trans (kill dn)
  · rw [unit]
    have h := kill u4
    simp only [map_sub,map_one,map_mul] at h
    have eq : ρ (curve R i).c₄ = f (equation i).c₄ := congrArg ρ ((equation i).map_c₄ _)
    intro z
    rw [eq] at z
    simp [z] at h
  · refine ⟨f (tangentRoot i),?_⟩
    have h := kill sq
    simp only [map_add,map_pow,map_mul] at h
    simp only [curve,map_c₄,map_c₆,map_neg,map_mul]
    change f (tangentRoot i)^2 = -(f (equation i).c₄)*f (equation i).c₆
    linear_combination h

/-- Full local polynomials agree over every characteristic-zero DVR with finite residue field. -/
theorem local_eq [Finite (IsLocalRing.ResidueField R)] (i j : Label) :
    ((curve R i).baseChange K).localPolynomial R = ((curve R j).baseChange K).localPolynomial R := by
  by_cases bad : (17:IsLocalRing.ResidueField R)=0
  · rw [split_at_seventeen i bad,split_at_seventeen j bad]
  have unit : IsUnit (17:R) := IsLocalRing.notMem_maximalIdeal.mp (fun h =>
    bad (by simpa only [map_ofNat] using (IsLocalRing.residue_eq_zero_iff _).mpr h))
  rw [localPolynomial_of_unit_all _ (good_disc i unit),localPolynomial_of_unit_all _ (good_disc j unit),
    curve_map,curve_map,← point_counts bad i,← point_counts bad j]

/-- Complete, pairwise equality for the four published equations after every number-field base change. -/
theorem complete_LFunction (K : Type*) [Field K] [NumberField K] (i j : Label) :
    (curve K i).LFunction = (curve K j).LFunction := by
  classical
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (BSDTwoIsogeny.Residue.residueFieldEquivAdicCompletionIntegers v (K:=K)).toEquiv
  let _ : CharZero (v.adicCompletionIntegers K) := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (𝓞 K) (v.adicCompletionIntegers K))
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  have eq := local_eq (R:=v.adicCompletionIntegers K) (K:=v.adicCompletion K) i j
  simpa only [WeierstrassCurve.baseChange,curve_map] using
    congrArg (fun p : Polynomial ℤ => ArithmeticFunction.ofPowerSeries
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) (PowerSeries.invOfUnit (p:PowerSeries ℤ) 1)) eq

theorem complete_LSeries (K : Type*) [Field K] [NumberField K] (i j : Label) :
    (curve K i).LSeries = (curve K j).LSeries := by
  funext s
  unfold WeierstrassCurve.LSeries
  rw [complete_LFunction K i j]

/-- The matched-coefficient hypothesis in the event's modular-form step can
be checked on any one member of this class, for the same form and level. -/
theorem match_coefficients_iff (i j : Label) (b : ℕ → ℂ) :
    (∀ n : ℕ, 1 ≤ n → b n = ((curve ℚ i).LFunction n : ℂ)) ↔
      (∀ n : ℕ, 1 ≤ n → b n = ((curve ℚ j).LFunction n : ℂ)) := by
  rw [complete_LFunction ℚ i j]

/-- The same candidate meromorphic continuation agrees on the required
half-plane for both curves. Its central order is consequently unchanged. -/
theorem continuation_agreement_iff (K : Type*) [Field K] [NumberField K] (i j : Label) (L : ℂ → ℂ) :
    (∀ s : ℂ, 3/2 < s.re → L s = (curve K i).LSeries s) ↔
      (∀ s : ℂ, 3/2 < s.re → L s = (curve K j).LSeries s) := by
  rw [complete_LSeries K i j]

end BSDSeventeen.Class

