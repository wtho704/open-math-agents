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

/-- Applying the two accepted global theorems removes every finiteness
hypothesis from the conductor-17 fixed-witness equivalence. -/
theorem rational_from_project (mw : MordellWeilInput) (sha : ShaInput) (i j : Class.Label)
    (L : ℂ → ℂ) (a : ℕ) :
    BSDEllipticTransport.curveWitness (Class.curve ℚ i) L a ↔
      BSDEllipticTransport.curveWitness (Class.curve ℚ j) L a := by
  let : (Class.curve ℚ i).IsElliptic := elliptic ℚ i
  let : (Class.curve ℚ j).IsElliptic := elliptic ℚ j
  let : Module.Finite ℤ (Class.curve ℚ i).toAffine.Point := mw _
  let : Module.Finite ℤ (Class.curve ℚ j).toAffine.Point := mw _
  let : Finite (BSDDescentTransport.Quot (Class.curve ℚ i).toAffine.Point 2) := finite_doubles _
  let : Finite (BSDDescentTransport.Quot (Class.curve ℚ j).toAffine.Point 2) := finite_doubles _
  let : Finite (Tors (Class.curve ℚ i).toAffine.tateShafarevich 2) := sha _
  let : Finite (Tors (Class.curve ℚ j).toAffine.tateShafarevich 2) := sha _
  exact rational_descent_iff i j L a

end BSDSeventeen.Descent

