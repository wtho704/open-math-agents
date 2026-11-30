import research.bsd.TwoIsogenyTrace

/-! The classical degree-two isogeny on actual affine Weierstrass points.
The scale parameter lets the dual map land on the original equation. -/
namespace BSDTwoIsogeny.Maps

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F]
structure Params (F : Type*) [Field F] where
  a : F
  b : F
  hb : b ≠ 0
  hd : a^2-4*b ≠ 0
abbrev Params.curve (A : Params F) := model A.a A.b
open Params
abbrev Pt (A : Params F) := A.curve.toAffine.Point

instance (A : Params F) : A.curve.IsElliptic := model_elliptic (by simp) A.hb A.hd

def point (A : Params F) (x y : F) (e : y^2=x*(x^2+A.a*x+A.b)) : Pt A :=
  .mk ((model_equation ..).mpr e)

theorem mk_inj {A : Params F} {x y u v : F} {h k} :
    point A x y h = point A u v k ↔ x=u ∧ y=v := by simp only [point,Point.mk,Point.some.injEq]

omit [CharZero F] in
theorem equation_of {A : Params F} {x y : F} (h : A.curve.toAffine.Nonsingular x y) :
    y^2=x*(x^2+A.a*x+A.b) := (model_equation ..).mp h.1

def Params.T (A : Params F) : Pt A := point A 0 0 (by ring)

@[ext] structure Arrow (A B : Params F) where
  u : F
  hu : u ≠ 0
  ha : B.a = -2*u^2*A.a
  hb : B.b = u^4*(A.a^2-4*A.b)

namespace Arrow
variable {A B : Params F} (f : Arrow A B)
def dual : Arrow B A where
  u := 1/(2*f.u)
  hu := by simp [f.hu]
  ha := by rw [f.ha]; field_simp [f.hu]
  hb := by rw [f.ha,f.hb]; field_simp [f.hu]; ring

def X (x : F) := f.u^2*(x+A.a+A.b/x)
def Y (x y : F) := f.u^3*y*(1-A.b/x^2)

omit [CharZero F] in
theorem X_eq {x y : F} (e : y^2=x*(x^2+A.a*x+A.b)) (hx : x ≠ 0) :
    f.X x = f.u^2*y^2/x^2 := by
  unfold X
  field_simp
  linear_combination -f.u^2*e

omit [CharZero F] in
theorem on_curve {x y : F} (e : y^2=x*(x^2+A.a*x+A.b)) (hx : x ≠ 0) :
    (f.Y x y)^2 = f.X x*((f.X x)^2+B.a*f.X x+B.b) := by
  unfold X Y
  rw [f.ha,f.hb]
  field_simp
  linear_combination f.u^6*(x^2-A.b)^2*e

def value [DecidableEq F] : Pt A → Pt B
  | .zero => .zero
  | .some x y h => if hx : x=0 then 0 else point B (f.X x) (f.Y x y) (f.on_curve (equation_of h) hx)

variable [DecidableEq F]
theorem value_zero : f.value 0 = 0 := rfl
theorem value_T : f.value A.T = 0 := by simp [value,T,point,Point.mk]
theorem value_mk {x y : F} (e : y^2=x*(x^2+A.a*x+A.b)) (hx : x ≠ 0) :
    f.value (point A x y e) = point B (f.X x) (f.Y x y) (f.on_curve e hx) := by
  simp only [value,point,Point.mk,dif_neg hx]

omit [DecidableEq F] in
theorem neg_mk {C : Params F} {x y : F} {h} :
    -point C x y h = point C x (-y) (by linear_combination h) := by
  change Point.some x (C.curve.toAffine.negY x y) _ = Point.some x (-y) _
  simp [negY,curve,model]

theorem value_neg (P : Pt A) : f.value (-P) = -f.value P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change f.value (-point A x y (equation_of h)) = -f.value (point A x y (equation_of h))
    by_cases hx : x=0
    · subst x
      rw [neg_mk]
      simp [value,point,Point.mk]
    · rw [neg_mk,value_mk _ _ hx,value_mk _ _ hx,neg_mk,mk_inj]
      exact ⟨rfl,by unfold Y; ring⟩

/-- A secant or tangent with known slope, expressed in coordinates of this family. -/
theorem add_line {C : Params F} {x v y t m z w : F}
    (e : y^2=x*(x^2+C.a*x+C.b)) (g : t^2=v*(v^2+C.a*v+C.b))
    (nonvert : ¬ (x=v ∧ y= -t)) (slope : C.curve.toAffine.slope x v y t = m)
    (xz : m^2-C.a-x-v=z) (yz : -(m*(z-x)+y)=w) :
    ∃ h, point C x y e + point C v t g = point C z w h := by
  have he := (C.curve.toAffine.equation_iff_nonsingular).mp ((model_equation ..).mpr e)
  have hg := (C.curve.toAffine.equation_iff_nonsingular).mp ((model_equation ..).mpr g)
  have hn : ¬ (x=v ∧ y=C.curve.toAffine.negY v t) := by simpa [negY,curve,model] using nonvert
  have hs := nonsingular_add he hg hn
  have xeq : C.curve.toAffine.addX x v (C.curve.toAffine.slope x v y t) = z := by
    rw [slope]
    simpa [addX,curve,model] using xz
  have yeq : C.curve.toAffine.addY x v y (C.curve.toAffine.slope x v y t) = w := by
    unfold addY negAddY negY
    rw [xeq,slope]
    simpa [curve,model] using yz
  have hz := equation_of hs
  rw [xeq,yeq] at hz
  refine ⟨hz,?_⟩
  change Point.some x y he + Point.some v t hg = Point.some z w _
  rw [Point.add_some hn,Point.some.injEq]
  exact ⟨xeq,yeq⟩

theorem add_T {x y : F} (e : y^2=x*(x^2+A.a*x+A.b)) (hx : x≠0) :
    ∃ h, point A x y e + A.T = point A (A.b/x) (-A.b*y/x^2) h := by
  apply add_line (m:=y/x) e (by ring) (fun h => hx h.1)
  · simp [slope_of_X_ne hx]
  · field_simp
    linear_combination e
  · field_simp
    ring

theorem translate (P : Pt A) : f.value (P+A.T) = f.value P := by
  cases P with
  | zero => exact (congrArg f.value (zero_add A.T)).trans f.value_T
  | some x y h =>
    have e := equation_of h
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa using e
      subst y
      have twoT : A.T+A.T=0 := by
        apply Point.add_self_of_Y_eq
        simp [negY,curve,model]
      change f.value (A.T+A.T) = f.value A.T
      rw [twoT,value_zero,value_T]
    · obtain ⟨eh,eq⟩ := add_T e hx
      change f.value (point A x y e+A.T)=f.value (point A x y e)
      rw [eq,value_mk _ _ (div_ne_zero A.hb hx),value_mk _ _ hx,mk_inj]
      constructor
      · unfold X; field_simp [A.hb]; ring
      · unfold Y; field_simp [A.hb]; ring

omit [DecidableEq F] in
/-- The dual on coordinates is again of the same form. -/
theorem dual_dual : f.dual.dual = f := by
  ext
  change 1/(2*(1/(2*f.u)))=f.u
  field_simp [f.hu]

omit [DecidableEq F] in
private theorem comp_x {x y : F} (e : y^2=x*(x^2+A.a*x+A.b)) (hx : x≠0) (hy : y≠0)
    (hX : f.X x≠0) :
    f.dual.X (f.X x) = (x^2-A.b)^2/(4*y^2) := by
  rw [f.dual.X_eq (f.on_curve e hx) hX,f.X_eq e hx]
  simp only [dual,Y]
  field_simp [f.hu]
  ring

/-- Both compositions of the classical maps on actual points are doubling,
including the kernel, the other two-torsion points, and infinity. -/
theorem compose (P : Pt A) : f.dual.value (f.value P) = P+P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have e := equation_of h
    change f.dual.value (f.value (point A x y e)) = point A x y e + point A x y e
    by_cases hy : y=0
    · subst y
      have dbl : point A x 0 e + point A x 0 e=0 := by
        apply Point.add_self_of_Y_eq
        simp [negY,curve,model]
      rw [dbl]
      by_cases hx : x=0
      · subst x
        exact congrArg f.dual.value f.value_T
      · have hX : f.X x = 0 := by rw [f.X_eq e hx]; simp
        rw [f.value_mk e hx]
        simp [value,point,Point.mk,hX]
    · have hx : x≠0 := by rintro rfl; apply hy; simpa using e
      have hX : f.X x ≠ 0 := by rw [f.X_eq e hx]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ f.hu) (pow_ne_zero _ hy)) (pow_ne_zero _ hx)
      let m := (3*x^2+2*A.a*x+A.b)/(2*y)
      have nv : ¬(x=x ∧ y= -y) := fun z => hy (by linear_combination z.2/2)
      have sl : A.curve.toAffine.slope x x y y=m := by
        rw [slope_of_Y_ne rfl (by simpa [negY,curve,model] using fun eq => nv ⟨rfl,eq⟩)]
        unfold m
        simp [curve,model,negY]
        ring
      obtain ⟨hz,db⟩ := add_line e e nv sl (z:=f.dual.X (f.X x)) (w:=f.dual.Y (f.X x) (f.Y x y)) (by
        rw [f.comp_x e hx hy hX]
        unfold m
        field_simp
        grobner) (by
        rw [f.comp_x e hx hy hX]
        unfold m
        simp only [Y,dual,f.hb]
        rw [f.X_eq e hx]
        field_simp [f.hu]
        grobner)
      rw [db,f.value_mk e hx,f.dual.value_mk (f.on_curve e hx) hX]

theorem value_double (P : Pt A) : f.value (P+P) = f.value P + f.value P := by
  calc
    _ = f.value (f.dual.value (f.value P)) := congrArg f.value (f.compose P).symm
    _ = _ := by simpa only [f.dual_dual] using f.dual.compose (f.value P)

omit [DecidableEq F] [CharZero F] in
/-- A line y=m x+c with c≠0 maps to another line at the three intersection
points. The formula uses the original Weierstrass equation only. -/
private theorem image_line {x m c : F} (e : (m*x+c)^2=x*(x^2+A.a*x+A.b)) (hx : x≠0) (hc : c≠0) :
    f.Y x (m*x+c) = f.u*(m-A.b/c)*f.X x + f.u^3*(c-m*A.a+A.b*m^2/c) := by
  unfold X Y
  field_simp
  grobner

private theorem secant {x v y t : F}
    (e : y^2=x*(x^2+A.a*x+A.b)) (g : t^2=v*(v^2+A.a*v+A.b))
    (hx : x≠0) (hv : v≠0) (nx : x≠v) (np : x*v≠A.b) :
    f.value (point A x y e + point A v t g) = f.value (point A x y e) + f.value (point A v t g) := by
  let m := (y-t)/(x-v)
  let c := y-m*x
  let z := m^2-A.a-x-v
  have hdiff := sub_ne_zero.mpr nx
  have line1 : m*x+c=y := by unfold c; ring
  have line2 : m*v+c=t := by unfold c m; field_simp; ring
  have elem1 : x^3+(A.a-m^2)*x^2+(A.b-2*m*c)*x-c^2=0 := by
    rw [← line1] at e
    linear_combination -e
  have elem2 : v^3+(A.a-m^2)*v^2+(A.b-2*m*c)*v-c^2=0 := by
    rw [← line2] at g
    linear_combination -g
  have diff : x^2+x*v+v^2+(A.a-m^2)*(x+v)+(A.b-2*m*c)=0 := by
    apply (mul_eq_zero.mp (show (x-v)*(x^2+x*v+v^2+(A.a-m^2)*(x+v)+(A.b-2*m*c))=0 by
      linear_combination elem1-elem2)).resolve_left hdiff
  have s2 : x*v+x*z+v*z=A.b-2*m*c := by dsimp [z]; linear_combination -diff
  have s3 : x*v*z=c^2 := by dsimp [z]; linear_combination elem1-x*diff
  have hc : c≠0 := by
    intro h
    have fold : z=0 := (mul_eq_zero.mp (by simpa [h] using s3)).resolve_left (mul_ne_zero hx hv)
    exact np (by simpa [h,fold] using s2)
  have hz : z≠0 := fun h => (pow_ne_zero 2 hc) (by simpa [h] using s3.symm)
  have hXX : f.X x ≠ f.X v := by
    intro h
    unfold X at h
    have h' := mul_left_cancel₀ (pow_ne_zero _ f.hu) h
    field_simp at h'
    apply np
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-v)*(x*v-A.b)=0 by linear_combination h')).resolve_left hdiff
  let M := f.u*(m-A.b/c)
  let C := f.u^3*(c-m*A.a+A.b*m^2/c)
  have linx : f.Y x y=M*f.X x+C := line1 ▸ f.image_line (line1.symm ▸ e) hx hc
  have linv : f.Y v t=M*f.X v+C := line2 ▸ f.image_line (line2.symm ▸ g) hv hc
  have sl : A.curve.toAffine.slope x v y t=m := slope_of_X_ne nx
  obtain ⟨k,src⟩ := add_line e g (fun h => nx h.1) sl (z:=z) (w:=-(m*z+c)) rfl (by linear_combination line1)
  have linez : f.Y z (m*z+c)=M*f.X z+C := f.image_line (by linear_combination k) hz hc
  have tsl : B.curve.toAffine.slope (f.X x) (f.X v) (f.Y x y) (f.Y v t)=M := by
    rw [slope_of_X_ne hXX,linx,linv]
    apply (div_eq_iff (sub_ne_zero.mpr hXX)).2
    ring
  have xsum : M^2-B.a-f.X x-f.X v=f.X z := by
    have s1 : x+v+z=m^2-A.a := by unfold z; ring
    have recip : A.b/x+A.b/v+A.b/z = A.b*(A.b-2*m*c)/c^2 := by
      calc _ = A.b*(x*v+x*z+v*z)/(x*v*z) := by field_simp; ring
           _ = _ := by rw [s2,s3]
    have fact : (m-A.b/c)^2 = m^2+A.b*(A.b-2*m*c)/c^2 := by field_simp; ring
    unfold M X
    rw [mul_pow,f.ha,fact,← recip]
    linear_combination -f.u^2*s1
  have ysum : -(M*(f.X z-f.X x)+f.Y x y)=f.Y z (-(m*z+c)) := by
    have odd : f.Y z (-(m*z+c)) = -f.Y z (m*z+c) := by unfold Y; ring
    rw [odd,linx,linez]
    ring
  obtain ⟨_,dst⟩ := add_line (f.on_curve e hx) (f.on_curve g hv) (fun h => hXX h.1) tsl xsum ysum
  rw [src,f.value_mk _ hz,f.value_mk _ hx,f.value_mk _ hv,dst]

/-- Additivity on all points. Equal x-coordinates are handled by negation and
doubling, while x₁x₂=b is exactly a translate by the kernel two-torsion point
or its negative. -/
theorem value_add (P Q : Pt A) : f.value (P+Q) = f.value P+f.value Q := by
  cases P with
  | zero => change f.value (0+Q)=f.value 0+f.value Q; rw [zero_add,f.value_zero,zero_add]
  | some x y h =>
    cases Q with
    | zero => change f.value (_+0)=_+f.value 0; rw [add_zero,f.value_zero,add_zero]
    | some v t j =>
      have e := equation_of h
      have g := equation_of j
      change f.value (point A x y e + point A v t g) = f.value (point A x y e) + f.value (point A v t g)
      by_cases hx : x=0
      · subst x
        have yy : y=0 := by simpa using e
        subst y
        change f.value (A.T + _) = f.value A.T+_
        rw [add_comm,f.translate,f.value_T,zero_add]
      by_cases hv : v=0
      · subst v
        have tt : t=0 := by simpa using g
        subst t
        change f.value (_ + A.T) = _+f.value A.T
        rw [f.translate,f.value_T,add_zero]
      by_cases nx : x=v
      · subst v
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (g.trans e.symm) with eq|eq
        · subst t; exact f.value_double _
        · have neg : point A x t g = -point A x y e := by rw [neg_mk,mk_inj]; exact ⟨rfl,eq⟩
          rw [neg,add_neg_cancel,f.value_zero,f.value_neg,add_neg_cancel]
      by_cases np : x*v=A.b
      · obtain ⟨eh,trans⟩ := add_T e hx
        have vx : v=A.b/x := (eq_div_iff hx).mpr ((mul_comm v x).trans np)
        have ys : t^2=(-A.b*y/x^2)^2 := g.trans (vx ▸ eh.symm)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ys with yg|yg
        · have q : point A v t g = point A x y e+A.T := by rw [trans,mk_inj]; exact ⟨vx,yg⟩
          rw [q,← add_assoc,f.translate,f.translate,f.value_double]
        · have q : point A v t g = -(point A x y e+A.T) := by rw [trans,neg_mk,mk_inj]; exact ⟨vx,yg⟩
          rw [q,f.value_neg (point A x y e+A.T),f.translate,add_neg_cancel,
            show point A x y e + -(point A x y e+A.T) = -A.T by abel,
            f.value_neg,f.value_T,neg_zero]
      exact f.secant e g hx hv nx np

def hom : Pt A →+ Pt B where
  toFun := f.value
  map_zero' := f.value_zero
  map_add' := f.value_add

theorem dual_hom (P : Pt A) : f.dual.hom (f.hom P)=2 • P := by
  rw [two_nsmul]
  exact f.compose P

/-- The two kernel points over the ground field, including all exceptional coordinates. -/
theorem kernel_points (P : Pt A) : f.hom P=0 ↔ P=0 ∨ P=A.T := by
  constructor
  · intro h
    cases P with
    | zero => exact Or.inl rfl
    | some x y hp =>
      have e := equation_of hp
      by_cases hx : x=0
      · subst x
        have hy : y=0 := by simpa using e
        subst y
        exact Or.inr rfl
      · change f.value (point A x y e)=0 at h
        rw [f.value_mk _ hx] at h
        contradiction
  · rintro (rfl|rfl)
    · exact f.value_zero
    · exact f.value_T

/-- Every double lies in the image, over the ground field itself. -/
theorem double_mem_range (Q : Pt B) : 2 • Q ∈ f.hom.range := by
  refine ⟨f.dual.hom Q,?_⟩
  simpa only [dual_dual] using f.dual.dual_hom Q

end Arrow
end BSDTwoIsogeny.Maps

