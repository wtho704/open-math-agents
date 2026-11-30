import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Point counts of the standard degree-two quotient and its source. The
double count works for every parameter pair, including singular cubics.
-/
namespace BSDTwoIsogeny

variable {F : Type*} [Field F]

def model (a b : F) : WeierstrassCurve F := ⟨0, a, 0, b, 0⟩

def cubic (a b x : F) : F := x * (x^2 + a*x + b)

variable [Fintype F] [DecidableEq F]

private def rootsEquiv (a b t : F) (h : (2 : F) ≠ 0) :
    {x : F // x^2 + (a-t)*x + b = 0} ≃ {z : F // z^2 = (t-a)^2 - 4*b} where
  toFun x := ⟨2*x.val+a-t, by linear_combination 4*x.property⟩
  invFun z := ⟨(z.val-a+t)/2, by
    field_simp
    linear_combination z.property⟩
  left_inv x := by apply Subtype.ext; dsimp; field_simp; ring
  right_inv z := by apply Subtype.ext; dsimp; field_simp; ring

private theorem fiber_card (hc : ringChar F ≠ 2) (a b t : F) :
    (Fintype.card {x : F // x^2+(a-t)*x+b=0} : ℤ) =
      quadraticChar F ((t-a)^2-4*b) + 1 := by
  rw [Fintype.card_congr (rootsEquiv a b t (Ring.two_ne_zero hc))]
  rw [Fintype.card_subtype]
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hc ((t-a)^2-4*b)

private theorem row (hc : ringChar F ≠ 2) (a b x : F) :
    (∑ t : F, if x^2+(a-t)*x+b = 0 then quadraticChar F t else 0) =
    quadraticChar F (cubic a b x) := by
  by_cases hx : x = 0
  · subst x
    by_cases hb : b = 0 <;> simp [hb,cubic]
    exact quadraticChar_sum_zero hc
  let v := x+a+b/x
  have test (t : F) : x^2+(a-t)*x+b=0 ↔ t=v := by
    dsimp [v]
    constructor
    · intro h
      field_simp
      linear_combination -h
    · rintro rfl
      field_simp
      ring
  simp_rw [test]
  rw [Finset.sum_ite_eq' _ _ _, if_pos (Finset.mem_univ _)]
  have eq : cubic a b x = x^2 * v := by unfold cubic v; field_simp
  rw [eq, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- Equality of quadratic character traces. No smoothness restriction is needed. -/
theorem character_trace (hc : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (cubic a b x) =
      ∑ t : F, quadraticChar F (cubic (-2*a) (a^2-4*b) t) := by
  classical
  calc
    _ = ∑ x : F, ∑ t : F, if x^2+(a-t)*x+b=0 then quadraticChar F t else 0 :=
      Finset.sum_congr rfl fun x _ => (row hc a b x).symm
    _ = ∑ t : F, ∑ x : F, if x^2+(a-t)*x+b=0 then quadraticChar F t else 0 := Finset.sum_comm
    _ = ∑ t : F, (quadraticChar F ((t-a)^2-4*b)+1) * quadraticChar F t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← fiber_card hc a b t, Fintype.card_subtype, ← Finset.sum_filter]
      simp
    _ = (∑ t : F, quadraticChar F (cubic (-2*a) (a^2-4*b) t)) + ∑ t : F, quadraticChar F t := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      have eq : cubic (-2*a) (a^2-4*b) t = ((t-a)^2-4*b)*t := by unfold cubic; ring
      rw [eq,map_mul,add_mul,one_mul]
    _ = _ := by rw [quadraticChar_sum_zero hc,add_zero]


omit [Fintype F] [DecidableEq F] in
theorem model_equation (a b x y : F) : (model a b).toAffine.Equation x y ↔ y^2 = cubic a b x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [model, WeierstrassCurve.toAffine, zero_mul, add_zero]
  unfold cubic
  constructor <;> intro e <;> linear_combination e

private theorem roots_count (hc : ringChar F ≠ 2) (u : F) :
    (Fintype.card {y : F // y^2=u} : ℤ) = quadraticChar F u + 1 := by
  rw [Fintype.card_subtype]
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hc u

/-- The affine equation count, including any singular points. -/
theorem affine_equation_count (hc : ringChar F ≠ 2) (a b : F) :
    (Nat.card {xy : F × F // (model a b).toAffine.Equation xy.1 xy.2} : ℤ) =
      Fintype.card F + ∑ x : F, quadraticChar F (cubic a b x) := by
  classical
  let e := (Equiv.subtypeEquivRight (fun xy : F × F => model_equation a b xy.1 xy.2)).trans
    (Equiv.subtypeProdEquivSigmaSubtype (fun x y : F => y^2=cubic a b x))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [roots_count hc]
  rw [Finset.sum_add_distrib, add_comm]
  simp

/-- Equality also holds for the full affine equations of singular reductions. -/
theorem affine_equation_count_eq (hc : ringChar F ≠ 2) (a b : F) :
    Nat.card {xy : F × F // (model a b).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // (model (-2*a) (a^2-4*b)).toAffine.Equation xy.1 xy.2} := by
  apply Nat.cast_injective (R := ℤ)
  rw [affine_equation_count hc, affine_equation_count hc, character_trace hc a b]

omit [Fintype F] [DecidableEq F] in
theorem model_discriminant (a b : F) : (model a b).Δ = 16 * b^2 * (a^2-4*b) := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈ model
  ring

omit [Fintype F] [DecidableEq F] in
theorem model_elliptic (hc : ringChar F ≠ 2) {a b : F} (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (model a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, model_discriminant, isUnit_iff_ne_zero]
  have two := Ring.two_ne_zero hc
  have sixteen : (16 : F) ≠ 0 := by
    convert! pow_ne_zero 4 two using 1; norm_num
  exact mul_ne_zero (mul_ne_zero sixteen (pow_ne_zero _ hb)) hd

omit [DecidableEq F] in
theorem count_with_infinity (E : WeierstrassCurve F) [E.IsElliptic] :
    Nat.card E.toAffine.Point = Nat.card {xy : F × F // E.toAffine.Equation xy.1 xy.2} + 1 := by
  classical
  rw [Nat.card_congr E.toAffine.pointEquiv]
  change Nat.card (Option _) = _
  simp [Nat.card_eq_fintype_card, Fintype.card_option]

/-- Over every finite field of odd characteristic, the nonsingular pair has
the same number of rational points. Applying this to an extension field gives
equality over each finite extension as well. -/
theorem point_count_eq (hc : ringChar F ≠ 2) (a b : F) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    Nat.card (model a b).toAffine.Point = Nat.card (model (-2*a) (a^2-4*b)).toAffine.Point := by
  have := model_elliptic hc hb hd
  have two := Ring.two_ne_zero hc
  have sixteen : (16 : F) ≠ 0 := by convert! pow_ne_zero 4 two using 1; norm_num
  have hdd : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b) = 16*b by ring]
    exact mul_ne_zero sixteen hb
  have := model_elliptic hc hd hdd
  rw [count_with_infinity, count_with_infinity, affine_equation_count_eq hc]

end BSDTwoIsogeny
