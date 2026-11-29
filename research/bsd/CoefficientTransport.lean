import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import research.bsd.DescentTransport

/-! Coefficient maps in continuous cohomology commute with restriction,
are additive in the coefficient map, and carry scalar duals to scalar duals. -/
open CategoryTheory TopRep ContinuousCohomology

namespace BSDCohomologyTransport

universe v
variable {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X Y Z : TopRep.{v} ℤ G}

noncomputable abbrev coeff (f : X ⟶ Y) (n : ℕ) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id G) f n

theorem coeff_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    coeff (f ≫ g) n = coeff f n ≫ coeff g n := by
  exact ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n

/-- Naturality of restriction for arbitrary continuous group homomorphisms. -/
theorem coeff_restrict (φ : H →ₜ* G) (f : X ⟶ Y) (n : ℕ) :
    coeff f n ≫ ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) Y)) n =
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) n ≫ coeff ((resFunctor (φ : H →* G)).map f) n := by
  unfold coeff
  erw [← ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) φ f (𝟙 (res (φ : H →* G) Y)) n,
    ← ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id H) (𝟙 (res (φ : H →* G) X)) ((resFunctor (φ : H →* G)).map f) n]
  rfl

theorem coeff_restrict_apply (φ : H →ₜ* G) (f : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X) :
    (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) Y)) n).hom ((coeff f n).hom x) =
    (coeff ((resFunctor (φ : H →* G)).map f) n).hom
      ((ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) n).hom x) :=
  congrArg (fun a => a.hom x) (coeff_restrict φ f n)

private theorem resolution_add (f g : X ⟶ Y) (i : ℕ) :
    resolutionMap (ContinuousMonoidHom.id G) (f+g) i =
      resolutionMap (ContinuousMonoidHom.id G) f i + resolutionMap (ContinuousMonoidHom.id G) g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    erw [resolutionMap_succ (ContinuousMonoidHom.id G) (f+g) i,
      resolutionMap_succ (ContinuousMonoidHom.id G) f i, resolutionMap_succ (ContinuousMonoidHom.id G) g i, ih]
    rfl

private theorem cochains_add (f g : X ⟶ Y) :
    cochainsMap (ContinuousMonoidHom.id G) (f+g) =
      cochainsMap (ContinuousMonoidHom.id G) f + cochainsMap (ContinuousMonoidHom.id G) g := by
  ext i : 1
  erw [cochainsMap_f (ContinuousMonoidHom.id G) (f+g) i, resolution_add]
  rfl

theorem coeff_add (f g : X ⟶ Y) (n : ℕ) :
    coeff (f+g) n = coeff f n + coeff g n := by
  unfold coeff ContinuousCohomology.map
  rw [cochains_add, HomologicalComplex.homologyMap_add]

private theorem coeff_zero (n : ℕ) : coeff (0 : X ⟶ Y) n = 0 := by
  have h := coeff_add (0 : X ⟶ Y) 0 n
  apply add_left_cancel (a := coeff (0 : X ⟶ Y) n)
  simpa only [add_zero,zero_add] using h.symm

theorem coeff_nsmul (m : ℕ) (f : X ⟶ Y) (n : ℕ) : coeff (m • f) n = m • coeff f n := by
  induction m with
  | zero => simp [coeff_zero]
  | succ m ih => rw [succ_nsmul, coeff_add, ih, succ_nsmul]

/-- A scalar dual relation on coefficients holds on cohomology in every degree. -/
theorem coeff_dual (m n : ℕ) (f : X ⟶ Y) (g : Y ⟶ X)
    (gf : f ≫ g = m • 𝟙 X) (x : continuousCohomology n X) :
    (coeff g n).hom ((coeff f n).hom x) = m • x := by
  change (coeff f n ≫ coeff g n).hom x = m • x
  rw [← coeff_comp, gf, coeff_nsmul, show coeff (𝟙 X) n = 𝟙 _ from ContinuousCohomology.map_id X n]
  induction m with
  | zero => simp
  | succ m ih => simp_all [succ_nsmul]

end BSDCohomologyTransport
