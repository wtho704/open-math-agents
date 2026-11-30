import research.bsd.ConductorSeventeenRank

/-! The explicit degree-two maps as morphisms of the geometric point
representations. Compatibility with the absolute Galois action is proved on
coordinates. These maps then act on the actual Tate–Shafarevich groups at all
infinite and finite places through the checked cohomology construction. -/

open CategoryTheory TopRep WeierstrassCurve WeierstrassCurve.Affine
open BSDTwoIsogeny BSDTwoIsogeny.Maps

namespace BSDGeometricIsogeny
noncomputable section
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
local instance (W : WeierstrassCurve.Affine K) : TopologicalSpace (W⁄(AlgebraicClosure K)).Point := ⊥
local instance (W : WeierstrassCurve.Affine K) : DiscreteTopology (W⁄(AlgebraicClosure K)).Point := ⟨rfl⟩
variable {E D : WeierstrassCurve.Affine K}

def repHom (h : E.galoisRepresentation →+ D.galoisRepresentation)
    (eqv : ∀ (σ : Field.absoluteGaloisGroup K) P,
      h (E.galoisRepresentation.ρ σ P) = D.galoisRepresentation.ρ σ (h P)) :
    E.galoisRepresentation ⟶ D.galoisRepresentation := by
  let : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  exact TopRep.ofHom (ρ:=E.galoisRepresentation.ρ) (σ:=D.galoisRepresentation.ρ) {
    toContinuousLinearMap := ⟨h.toIntLinearMap,continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (eqv σ) }

omit [CharZero K] in
theorem repHom_apply (h : E.galoisRepresentation →+ D.galoisRepresentation) (eqv) (P) :
    (repHom h eqv).hom P = h P := rfl

/-- Extend the normalized coefficients and scale to any field extension. -/
def overParams (A : Params K) (L : Type*) [Field L] [Algebra K L] : Params L where
  a := algebraMap K L A.a
  b := algebraMap K L A.b
  hb := (map_ne_zero (algebraMap K L)).mpr A.hb
  hd := by simpa only [map_sub,map_pow,map_mul,map_ofNat] using (map_ne_zero (algebraMap K L)).mpr A.hd

def overArrow {A B : Params K} (f : Arrow A B) (L : Type*) [Field L] [Algebra K L] :
    Arrow (overParams A L) (overParams B L) where
  u := algebraMap K L f.u
  hu := (map_ne_zero (algebraMap K L)).mpr f.hu
  ha := by simpa only [overParams,map_neg,map_ofNat,map_mul,map_pow] using congrArg (algebraMap K L) f.ha
  hb := by simpa only [overParams,map_ofNat,map_mul,map_pow,map_sub] using congrArg (algebraMap K L) f.hb

omit [CharZero K] in
theorem over_curve (A : Params K) (L : Type*) [Field L] [Algebra K L] :
    A.curve.baseChange L = (overParams A L).curve := by
  ext <;> simp [overParams,Params.curve,model,WeierstrassCurve.baseChange,WeierstrassCurve.map]

theorem over_dual {A B : Params K} (f : Arrow A B) (L : Type*) [Field L] [CharZero L] [Algebra K L] :
    overArrow f.dual L = (overArrow f L).dual := by
  ext
  change algebraMap K L (1/(2*f.u)) = 1/(2*algebraMap K L f.u)
  simp only [map_div₀,map_one,map_mul,map_ofNat]

variable {A B : Params K}
private abbrev AlgC (K : Type*) [Field K] := AlgebraicClosure K

def identify (A : Params K) :
    A.curve.toAffine.galoisRepresentation ≃+ Pt (overParams A (AlgC K)) :=
  Point.equivOfEq (over_curve A (AlgC K))

/-- Closure-valued points, with source and target the registered Galois modules. -/
def geom (f : Arrow A B) :
    A.curve.toAffine.galoisRepresentation →+ B.curve.toAffine.galoisRepresentation :=
  (identify B).symm.toAddMonoidHom.comp
    ((overArrow f (AlgC K)).hom.comp (identify A).toAddMonoidHom)

omit [CharZero K] in
private theorem identify_symm_some (D : Params K) {x y : AlgC K} (h : (overParams D (AlgC K)).curve.toAffine.Nonsingular x y) :
    (identify D).symm (.some x y h) = .some x y (by change (D.curve.baseChange (AlgC K)).toAffine.Nonsingular x y; rw [over_curve]; exact h) := by
  apply (identify D).injective
  rw [AddEquiv.apply_symm_apply]
  exact (Point.equivOfEq_some (over_curve D (AlgC K)) _).symm

private theorem geom_some (f : Arrow A B) {x y : AlgC K}
    (h : (A.curve.baseChange (AlgC K)).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ h', geom f (.some x y h) =
      .some ((overArrow f (AlgC K)).X x) ((overArrow f (AlgC K)).Y x y) h' := by
  let g := overArrow f (AlgC K)
  have k := (over_curve A (AlgC K)) ▸ h
  have e := equation_of (A:=overParams A (AlgC K)) k
  change ∃ _, (identify B).symm (g.value ((identify A) (.some x y h))) = _
  rw [show identify A (.some x y h) = .some x y k from Point.equivOfEq_some _ _]
  change ∃ _, (identify B).symm (g.value (point _ x y e)) = _
  rw [g.value_mk _ hx]
  exact ⟨_,identify_symm_some B _⟩

private theorem geom_zero_x (f : Arrow A B) {y : AlgC K}
    (h : (A.curve.baseChange (AlgC K)).toAffine.Nonsingular 0 y) : geom f (.some 0 y h)=0 := by
  change (identify B).symm ((overArrow f _).value ((identify A) (.some 0 y h)))=0
  rw [show identify A (.some 0 y h) = .some 0 y ((over_curve A (AlgC K)) ▸ h) from Point.equivOfEq_some _ _]
  simp [Arrow.value]

theorem geom_equivariant (f : Arrow A B) (σ : Field.absoluteGaloisGroup K)
    (P : A.curve.toAffine.galoisRepresentation) :
    geom f (A.curve.toAffine.galoisRepresentation.ρ σ P) =
      B.curve.toAffine.galoisRepresentation.ρ σ (geom f P) := by
  let τ : (AlgC K) ≃ₐ[K] (AlgC K) := σ
  change (A.curve.baseChange (AlgC K)).toAffine.Point at P
  change geom f (Point.map (W':=A.curve) τ.toAlgHom P) =
      Point.map (W':=B.curve) τ.toAlgHom (geom f P)
  cases P with
  | zero => change geom f 0 = Point.map (W':=B.curve) τ.toAlgHom (geom f 0); rw [(geom f).map_zero]; rfl
  | some x y h =>
    rw [Point.map_some]
    by_cases hx : x=0
    · subst x
      simp only [map_zero]
      rw [geom_zero_x,geom_zero_x]; rfl
    obtain ⟨h1,e1⟩ := geom_some f h hx
    obtain ⟨h2,e2⟩ := geom_some f ((A.curve.toAffine.baseChange_nonsingular τ.toAlgHom.injective ..).mpr h)
      ((map_ne_zero τ.toAlgHom).mpr hx)
    rw [e1,e2,Point.map_some]
    change @Eq (B.curve.baseChange (AlgC K)).toAffine.Point _ _
    rw [Point.some.injEq]
    constructor <;> simp [Arrow.X,Arrow.Y,overArrow,overParams]

def geometricMap (f : Arrow A B) :
    A.curve.toAffine.galoisRepresentation ⟶ B.curve.toAffine.galoisRepresentation :=
  repHom (geom f) (geom_equivariant f)

theorem geom_dual (f : Arrow A B) (P : A.curve.toAffine.galoisRepresentation) :
    geom f.dual (geom f P)=2 • P := by
  apply (identify A).injective
  simp only [geom,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,
    map_nsmul,over_dual,Arrow.dual_hom]

theorem geometric_dual (f : Arrow A B) :
    geometricMap f ≫ geometricMap f.dual = 2 • 𝟙 _ := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro P
  rw [two_nsmul]
  change geom f.dual (geom f P) = P+P
  exact (geom_dual f P).trans (two_nsmul P)

end
end BSDGeometricIsogeny

