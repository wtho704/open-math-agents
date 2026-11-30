import research.bsd.ConductorSeventeenDescent
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Join the two accepted project results (#9131 and #3742) to the
conductor-17 dyadic comparison. The proof types are checked against both
merged reductions by verify.py. Credit @nijv and Michael Stoll for
Mordell–Weil, @carterleffen for Sha[2], and @kulltc for the finite-quotient
argument. @mforgacs7 recorded the compatibility of the shared libraries. -/

namespace BSDSeventeen.Descent
open WeierstrassCurve BSDDescentTransport

theorem elliptic (F : Type*) [Field F] [CharZero F] (i : Class.Label) : (Class.curve F i).IsElliptic := by
  obtain ⟨de,_,sg,_,_⟩ := Class.certificates i
  apply (Class.curve F i).isElliptic_iff.mpr
  simp only [Class.curve,map_Δ,de,map_mul,map_pow,map_ofNat]
  rcases sg with h|h <;> rw [h] <;> simp [isUnit_iff_ne_zero]

private theorem finite_doubles (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Finite (BSDDescentTransport.Quot A 2) := by
  let : Module.Finite ℤ (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) :=
    Module.Finite.of_surjective
      (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) 2).range).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  refine Module.finite_of_fg_torsion _ ?_
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulAddMonoidHom (α := A) 2).range y
  refine ⟨⟨2,mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩,?_⟩
  show (2 : ℤ) • (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) 2).range x) = 0
  rw [← map_zsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  exact ⟨x,by simp [two_smul]⟩

/-- The registered propositions proved by the two already-merged upstream files. -/
def MordellWeilInput : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

def ShaInput : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite {x : E.tateShafarevich // 2 • x = 0}

private abbrev Points (i : Class.Label) := (Class.curve ℚ i).toAffine.Point
private noncomputable abbrev Sha (i : Class.Label) := (Class.curve ℚ i).toAffine.tateShafarevich

private theorem first_finite (mw : MordellWeilInput) (sha : ShaInput) (i : Class.Label) :
    Finite (BSDDescentTransport.Quot (Points i) 2) ∧ Finite (Tors (Sha i) 2) := by
  let : (Class.curve ℚ i).IsElliptic := elliptic ℚ i
  let : Module.Finite ℤ (Points i) := mw _
  exact ⟨finite_doubles _,sha _⟩

/-- Applying the two accepted global theorems removes every finiteness
hypothesis from the conductor-17 fixed-witness equivalence. -/
theorem rational_from_project (mw : MordellWeilInput) (sha : ShaInput) (i j : Class.Label)
    (L : ℂ → ℂ) (a : ℕ) :
    BSDEllipticTransport.curveWitness (Class.curve ℚ i) L a ↔
      BSDEllipticTransport.curveWitness (Class.curve ℚ j) L a := by
  obtain ⟨_,_⟩ := first_finite mw sha i
  obtain ⟨_,_⟩ := first_finite mw sha j
  exact rational_descent_iff i j L a

/-- The exact project descent count at the dyadic level n. -/
noncomputable def dyadic (i : Class.Label) (n : ℕ) := count (Points i) (Sha i) 2 n

/-- Each dyadic count divides the other curve's count times its own level-two
count. The factor is independent of n, including before stabilization. -/
theorem dyadic_divisibility (mw : MordellWeilInput) (sha : ShaInput) (i j : Class.Label) (n : ℕ) :
    dyadic i n ∣ dyadic j n * dyadic i 2 := by
  obtain ⟨_,_⟩ := first_finite mw sha i
  have := BSDDescentSlope.quotient_finite (Points i) 2 n
  let X := (class_pair (K:=ℚ) i j).some
  exact count_dvd (u:=1) (k:=2) (p:=2)
    (BSDRationalDescent.pointDual 4 X.f X.g X.comp X.symm.comp) (class_sha i j) (by decide) n

/-- All four actual dyadic descents eventually multiply by the same power
of two from one level to the next, with a common threshold. This statement
about their arithmetic groups is independent of analytic continuation and BSD. -/
theorem dyadic_growth (mw : MordellWeilInput) (sha : ShaInput) :
    ∃ a N : ℕ, ∀ (i : Class.Label) (n : ℕ), N ≤ n →
      dyadic i n ≠ 0 ∧ dyadic i (n+1) = 2^a*dyadic i n := by
  let a := BSDDescentSlope.exponent (Sha .a2) 2 (Points .a2)
  have grow (k : Class.Label) : Grows 2 a (dyadic k) := by
    obtain ⟨_,_⟩ := first_finite mw sha .a2
    obtain ⟨_,_⟩ := first_finite mw sha k
    let X := (class_pair (K:=ℚ) .a2 k).some
    have same := BSDDescentSlope.exponent_eq_of_duals (u:=1) (k:=2) Nat.prime_two (by decide)
      (BSDRationalDescent.pointDual 4 X.f X.g X.comp X.symm.comp) (class_sha (K:=ℚ) .a2 k)
    change Grows 2 (BSDDescentSlope.exponent (Sha .a2) 2 (Points .a2)) _
    rw [same]
    exact BSDDescentSlope.count_growth (Sha k) 2 (Points k) Nat.prime_two
  obtain ⟨a1,h1⟩ := grow .a1
  obtain ⟨a2,h2⟩ := grow .a2
  obtain ⟨a3,h3⟩ := grow .a3
  obtain ⟨a4,h4⟩ := grow .a4
  refine ⟨a,max (max a1 a2) (max a3 a4),?_⟩
  intro i n hn
  cases i with
  | a1 => exact h1 n (by omega)
  | a2 => exact h2 n (by omega)
  | a3 => exact h3 n (by omega)
  | a4 => exact h4 n (by omega)

end BSDSeventeen.Descent


