import research.bsd.TwoIsogenyMaps
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The rational-image test for a degree-two quotient. Away from the kernel
a square root of the target x-coordinate gives an explicit preimage. At the
target two-torsion point the test uses its b coefficient. -/
namespace BSDTwoIsogeny.Maps.Arrow
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {A B : Params F} (f : Arrow A B)

/-- Two points have the same image exactly when they differ by a kernel point. -/
theorem same_fiber (P Q : Pt A) : f.hom P=f.hom Q ↔ P=Q ∨ P=Q+A.T := by
  rw [← sub_eq_zero,← map_sub,f.kernel_points]
  constructor
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by rw [← h]; abel)
  · rintro (rfl|rfl)
    · exact Or.inl (sub_self _)
    · exact Or.inr (by abel)

private theorem lift_nonzero {v w r : F} (e : w^2=v*(v^2+B.a*v+B.b)) (hv : v≠0) (hr : r^2=v) :
    point B v w e ∈ f.hom.range := by
  let t := r/f.u
  have ht : t≠0 := div_ne_zero (fun h => hv (by simpa [h] using hr.symm)) f.hu
  have vt : v=f.u^2*t^2 := by rw [← hr]; unfold t; field_simp [f.hu]
  let s := w/(f.u^3*t)
  have sd : s^2=(t^2-A.a)^2-4*A.b := by
    unfold s
    rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 f.hu) ht)),e,vt,f.ha,f.hb]
    ring
  let x := (t^2-A.a+s)/2
  have root : x^2+(A.a-t^2)*x+A.b=0 := by unfold x; linear_combination sd/4
  have hx : x≠0 := fun h => A.hb (by simpa [h] using root)
  have p : (t*x)^2=x*(x^2+A.a*x+A.b) := by linear_combination -x*root
  refine ⟨point A x (t*x) p,?_⟩
  change f.value (point A x (t*x) p)=_
  rw [f.value_mk _ hx,mk_inj]
  constructor
  · rw [f.X_eq p hx,vt]; field_simp
  · have divb : A.b/x=t^2-A.a-x := (div_eq_iff hx).mpr (by linear_combination root)
    calc f.Y x (t*x) = f.u^3*t*(x-A.b/x) := by unfold Y; field_simp
         _ = f.u^3*t*s := by rw [divb]; unfold x; ring
         _ = w := by unfold s; field_simp [f.hu,ht]

theorem nonzero_image {v w : F} (e : w^2=v*(v^2+B.a*v+B.b)) (hv : v≠0) :
    point B v w e ∈ f.hom.range ↔ ∃ r : F, r^2=v := by
  constructor
  · rintro ⟨P,h⟩
    cases P with
    | zero => contradiction
    | some x y hP =>
      have p := equation_of hP
      change f.value (point A x y p)=point B v w e at h
      by_cases hx : x=0
      · subst x; simp [value,point,Point.mk] at h
      rw [f.value_mk p hx,mk_inj] at h
      refine ⟨f.u*y/x,?_⟩
      rw [← h.1,f.X_eq p hx]; ring
  · rintro ⟨r,hr⟩
    exact f.lift_nonzero e hv hr

theorem kernel_point_image : B.T ∈ f.hom.range ↔ ∃ r : F, r^2=B.b := by
  constructor
  · rintro ⟨P,h⟩
    cases P with
    | zero => contradiction
    | some x y hP =>
      have p := equation_of hP
      change f.value (point A x y p)=point B 0 0 _ at h
      by_cases hx : x=0
      · subst x; simp [value,point,Point.mk] at h
      rw [f.value_mk p hx,mk_inj] at h
      have yy : y=0 := by
        have z := h.1
        rw [f.X_eq p hx,div_eq_zero_iff] at z
        simp [f.hu,hx] at z
        exact z
      have root : x^2+A.a*x+A.b=0 := (mul_eq_zero.mp (by simpa [yy] using p.symm)).resolve_left hx
      refine ⟨f.u^2*(2*x+A.a),?_⟩
      rw [f.hb]; linear_combination 4*f.u^4*root
  · rintro ⟨r,hr⟩
    let s := r/f.u^2
    have sd : s^2=A.a^2-4*A.b := by unfold s; rw [div_pow,hr,f.hb]; field_simp [f.hu]
    let x := (s-A.a)/2
    have root : x^2+A.a*x+A.b=0 := by unfold x; linear_combination sd/4
    have hx : x≠0 := fun h => A.hb (by simpa [h] using root)
    have p : (0:F)^2=x*(x^2+A.a*x+A.b) := by rw [root]; ring
    refine ⟨point A x 0 p,?_⟩
    change f.value (point A x 0 p)=point B 0 0 _
    rw [f.value_mk p hx,mk_inj,f.X_eq p hx]
    simp [Y]

/-- Surjectivity holds on actual geometric points, with the two-point fibers
described by same_fiber. -/
theorem surjective [IsAlgClosed F] : Function.Surjective f.hom := by
  intro Q
  cases Q with
  | zero => exact ⟨0,f.value_zero⟩
  | some x y h =>
    have e := equation_of h
    by_cases hx : x=0
    · subst x
      have yy : y=0 := by simpa using e
      subst y
      exact f.kernel_point_image.mpr (IsAlgClosed.exists_pow_nat_eq B.b zero_lt_two)
    exact (f.nonzero_image e hx).mpr (IsAlgClosed.exists_pow_nat_eq x zero_lt_two)

end BSDTwoIsogeny.Maps.Arrow

