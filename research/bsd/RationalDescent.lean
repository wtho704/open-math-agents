import research.bsd.EllipticTransport
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
Descent on rational points. Over a number field the geometric points fixed
by the absolute Galois group are exactly the base-field points. Thus one pair
of equivariant geometric maps supplies both pairs of arithmetic maps required
by the fixed-witness comparison.
-/
open CategoryTheory TopRep WeierstrassCurve WeierstrassCurve.Affine
open BSDDescentTransport BSDEllipticTransport

namespace BSDRationalDescent

variable {K : Type*} [Field K] [DecidableEq K]
variable (E : WeierstrassCurve.Affine K)

open scoped Classical in
noncomputable def inclusion : E.Point →+ E.galoisRepresentation :=
  Point.baseChange (W' := E) K (AlgebraicClosure K)

theorem inclusion_injective : Function.Injective (inclusion E) := by
  classical
  exact Point.map_injective (W' := E) (Algebra.ofId K (AlgebraicClosure K))

theorem inclusion_fixed (P : E.Point) : inclusion E P ∈ E.galoisRepresentation.ρ.invariants := by
  classical
  intro σ
  exact Point.map_baseChange (W' := E) σ.toAlgHom P

variable [NumberField K]

/-- Over K, every Galois-fixed affine point has both coordinates in K. -/
theorem range_eq_fixed : (inclusion E).range = E.galoisRepresentation.ρ.invariants.toAddSubgroup := by
  classical
  apply le_antisymm
  · rintro _ ⟨P,rfl⟩
    exact inclusion_fixed E P
  · intro P fixed
    change (E⁄(AlgebraicClosure K)).Point at P
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      have coords (σ : Field.absoluteGaloisGroup K) : σ.toAlgHom x = x ∧ σ.toAlgHom y = y := by
        exact Point.some.inj (fixed σ)
      obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).mpr (fun σ => (coords σ).1)
      obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).mpr (fun σ => (coords σ).2)
      subst x
      subst y
      exact ⟨.some a b ((E.map_nonsingular (algebraMap K (AlgebraicClosure K)).injective a b).mp h),rfl⟩

/-- Rational points are the invariant submodule of the geometric representation. -/
noncomputable def pointsEquivFixed : E.Point ≃+ E.galoisRepresentation.ρ.invariants :=
  AddEquiv.ofBijective ((inclusion E).codRestrict E.galoisRepresentation.ρ.invariants.toAddSubgroup
    (inclusion_fixed E)) ⟨fun _ _ h => inclusion_injective E (congrArg Subtype.val h), by
      intro P
      have mem : (P : E.galoisRepresentation) ∈ (inclusion E).range := by
        rw [range_eq_fixed]
        exact P.property
      obtain ⟨Q,hQ⟩ := mem
      exact ⟨Q,Subtype.ext hQ⟩⟩

variable {E} {D : WeierstrassCurve.Affine K}

noncomputable def pointMap (f : E.galoisRepresentation ⟶ D.galoisRepresentation) : E.Point →+ D.Point :=
  (pointsEquivFixed D).symm.toAddMonoidHom.comp
    (f.hom.mapInvariants.toLinearMap.toAddMonoidHom.comp (pointsEquivFixed E).toAddMonoidHom)

theorem inclusion_pointMap (f : E.galoisRepresentation ⟶ D.galoisRepresentation) (P : E.Point) :
    inclusion D (pointMap f P) = f.hom (inclusion E P) :=
  congrArg Subtype.val ((pointsEquivFixed D).apply_symm_apply (f.hom.mapInvariants (pointsEquivFixed E P)))

omit [DecidableEq K] [NumberField K] in
private theorem scalar_id (m : ℕ) (x : E.galoisRepresentation) :
    (m • (𝟙 E.galoisRepresentation)).hom x = m • x := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [succ_nsmul,TopRep.hom_add,ContIntertwiningMap.add_apply,ih,succ_nsmul]; rfl

noncomputable def pointDual (m : ℕ) (f : E.galoisRepresentation ⟶ D.galoisRepresentation)
    (g : D.galoisRepresentation ⟶ E.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _) : DualMaps E.Point D.Point m where
  f := pointMap f
  g := pointMap g
  gf P := by
    apply inclusion_injective E
    rw [inclusion_pointMap,inclusion_pointMap,map_nsmul]
    exact (congrArg (fun h => h.hom (inclusion E P)) fg).trans (scalar_id m _)
  fg P := by
    apply inclusion_injective D
    rw [inclusion_pointMap,inclusion_pointMap,map_nsmul]
    exact (congrArg (fun h => h.hom (inclusion D P)) gf).trans (scalar_id m _)

/-- The fixed witness to the BSD descent target transfers from geometric Galois
maps alone on the algebraic side, for any positive degree including even degree. -/
theorem curveWitness_iff_of_geometric_duals {C D : WeierstrassCurve.Affine ℚ} {m : ℕ} (hm : m ≠ 0)
    (f : C.galoisRepresentation ⟶ D.galoisRepresentation)
    (g : D.galoisRepresentation ⟶ C.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _)
    [Finite (BSDDescentTransport.Quot C.Point 2)] [Finite (BSDDescentTransport.Quot D.Point 2)]
    [Finite (Tors C.tateShafarevich 2)] [Finite (Tors D.tateShafarevich 2)]
    (sameSeries : ∀ s : ℂ, 3/2 < s.re → C.LSeries s = D.LSeries s) (L : ℂ → ℂ) (a : ℕ) :
    curveWitness C L a ↔ curveWitness D L a :=
  curveWitness_iff hm (pointDual _ f g fg gf) f g fg gf sameSeries L a

section Rank
universe u
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {m : ℕ}

private theorem rank_le_of_dual (P : DualMaps A B m) (hm : m ≠ 0) :
    Module.rank ℤ A ≤ Module.rank ℤ B := by
  let F := P.f.toIntLinearMap
  have killed : LinearMap.ker F ≤ Submodule.torsion ℤ A := by
    intro x hx
    refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hm)⟩, ?_⟩
    change (m : ℤ) • x = 0
    rw [natCast_zsmul, ← P.gf, show P.f x = 0 from hx, map_zero]
  calc
    Module.rank ℤ A = Module.rank ℤ (A ⧸ LinearMap.ker F) := (rank_quotient_eq_of_le_torsion killed).symm
    _ = Module.rank ℤ (LinearMap.range F) := F.quotKerEquivRange.rank_eq
    _ ≤ Module.rank ℤ B := Submodule.rank_le _

/-- A positive scalar dual preserves the integral rank, including infinite rank. -/
theorem rank_eq_of_dual (P : DualMaps A B m) (hm : m ≠ 0) : Module.rank ℤ A = Module.rank ℤ B :=
  le_antisymm (rank_le_of_dual P hm) (rank_le_of_dual P.symm hm)

end Rank

/-- The original weak BSD statement for one number-field curve, with the
definition of HasMeromorphicContinuation unfolded. -/
def weakFor (C : WeierstrassCurve.Affine K) : Prop :=
  ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = C.LSeries s) ∧
    meromorphicOrderAt L 1 = (Module.finrank ℤ C.Point : WithTop ℤ)

/-- The original weak BSD property transfers over any number field. The rank
comparison does not require finite generation or a Sha-finiteness assumption. -/
theorem weak_iff_of_geometric_duals {C D : WeierstrassCurve.Affine K} {m : ℕ} (hm : m ≠ 0)
    (f : C.galoisRepresentation ⟶ D.galoisRepresentation)
    (g : D.galoisRepresentation ⟶ C.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _)
    (sameSeries : ∀ s : ℂ, 3/2 < s.re → C.LSeries s = D.LSeries s) :
    weakFor C ↔ weakFor D := by
  have ranks : Module.finrank ℤ C.Point = Module.finrank ℤ D.Point :=
    congrArg Cardinal.toNat (rank_eq_of_dual (pointDual _ f g fg gf) hm)
  have valid (L : ℂ → ℂ) : (∀ s : ℂ, 3/2 < s.re → L s = C.LSeries s) ↔
      (∀ s : ℂ, 3/2 < s.re → L s = D.LSeries s) :=
    ⟨fun h s hs => (h s hs).trans (sameSeries s hs),
      fun h s hs => (h s hs).trans (sameSeries s hs).symm⟩
  simp only [weakFor, valid, ranks]

end BSDRationalDescent
