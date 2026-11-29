import research.bsd.CoefficientTransport
import research.bsd.DescentMultipliers
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Data.Nat.Factorization.Basic

/-!
Prime descent and the Tate–Shafarevich group defined in Formal Conjectures.
Maps on Sha are constructed from equivariant coefficient maps, by naturality
at every infinite and finite completion. For the BSD application the analytic
predicate is the definition of HasseWeil.HasMeromorphicContinuation unfolded.
-/
open CategoryTheory TopRep ContinuousCohomology BSDCohomologyTransport
open BSDDescentTransport BSDDescentSlope

namespace BSDEllipticTransport
universe u v
variable {K : Type u} [Field K] {V : Type v}
  (places : V → Type u) [∀ v, Field (places v)] [∀ v, Algebra K (places v)]
  {X Y : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)}

/-- The global coefficient map preserves the kernel of every local restriction. -/
theorem preserves_sha (f : X ⟶ Y) (n : ℕ) {x : continuousCohomology n X}
    (hx : x ∈ ContinuousCohomology.tateShafarevich places X n) :
    (coeff f n).hom x ∈ ContinuousCohomology.tateShafarevich places Y n := by
  apply (mem_tateShafarevich _ _ _ _).mpr
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (places v))
  let idX := 𝟙 (res (φ : Field.absoluteGaloisGroup (places v) →* Field.absoluteGaloisGroup K) X)
  have local_zero : (ContinuousCohomology.map φ idX n).hom x = 0 :=
    (mem_tateShafarevich places X n x).mp hx v
  exact (coeff_restrict_apply φ f n x).trans
    ((congrArg (fun z => (coeff ((resFunctor (φ : Field.absoluteGaloisGroup (places v) →* Field.absoluteGaloisGroup K)).map f) n).hom z) local_zero).trans (map_zero _))

variable [NumberField K] {E E' : WeierstrassCurve.Affine K}

/-- The induced map for the actual elliptic Sha (the intersection over both kinds of places). -/
noncomputable def shaMap (f : E.galoisRepresentation ⟶ E'.galoisRepresentation) :
    E.tateShafarevich →+ E'.tateShafarevich :=
  (((coeff f 1).hom.toAddMonoidHom).comp E.tateShafarevich.subtype).codRestrict _ fun x =>
    ⟨preserves_sha _ f 1 x.property.1, preserves_sha _ f 1 x.property.2⟩

/-- Duals on the geometric representation induce scalar duals directly on elliptic Sha. -/
noncomputable def shaDual (m : ℕ) (f : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (g : E'.galoisRepresentation ⟶ E.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _) :
    DualMaps E.tateShafarevich E'.tateShafarevich m :=
  ⟨shaMap f,shaMap g,fun x => Subtype.ext (coeff_dual m 1 f g fg x),fun x => Subtype.ext (coeff_dual m 1 g f gf x)⟩

/-- The exact H3 witness for one curve, with the continuation and groups unfolded. -/
def curveWitness (C : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ) (a : ℕ) : Prop :=
  (Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = C.LSeries s) ∧
  meromorphicOrderAt L 1 = (a : WithTop ℤ) ∧
  Grows 2 a (count C.Point C.tateShafarevich 2)

/-- A fixed meromorphic continuation and its order transfer in either direction.
The inputs are maps on points and on Galois representations, and equality of
the two Dirichlet series on the convergence half-plane. No map on Sha,
growth exponent, continuation or rank formula is assumed. -/
theorem curveWitness_iff {C D : WeierstrassCurve.Affine ℚ} {m : ℕ} (hm : m ≠ 0)
    (P : DualMaps C.Point D.Point m)
    (f : C.galoisRepresentation ⟶ D.galoisRepresentation)
    (g : D.galoisRepresentation ⟶ C.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _)
    [Finite (BSDDescentTransport.Quot C.Point 2)] [Finite (BSDDescentTransport.Quot D.Point 2)]
    [Finite (Tors C.tateShafarevich 2)] [Finite (Tors D.tateShafarevich 2)]
    (sameSeries : ∀ s : ℂ, 3/2 < s.re → C.LSeries s = D.LSeries s) (L : ℂ → ℂ) (a : ℕ) :
    curveWitness C L a ↔ curveWitness D L a := by
  obtain ⟨k,u,nu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 2 (by decide)
  rw [Nat.mul_comm] at eq
  subst m
  have cop : u.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr nu).symm
  let valid (E : WeierstrassCurve.Affine ℚ) (F : ℂ → ℂ) (b : ℕ) :=
    (Meromorphic F ∧ ∀ s : ℂ, 3/2 < s.re → F s = E.LSeries s) ∧
    meromorphicOrderAt F 1 = (b : WithTop ℤ)
  have common (F : ℂ → ℂ) (b : ℕ) : valid C F b ↔ valid D F b := by
    suffices he : (∀ s : ℂ, 3/2 < s.re → F s = C.LSeries s) ↔
        (∀ s : ℂ, 3/2 < s.re → F s = D.LSeries s) by
      simp only [valid,he]
    exact ⟨fun h s hs => (h s hs).trans (sameSeries s hs),
      fun h s hs => (h s hs).trans (sameSeries s hs).symm⟩
  simpa only [curveWitness, valid, and_assoc] using
    (transport_witness Nat.prime_two cop P (shaDual _ f g fg gf) common L a)

end BSDEllipticTransport
