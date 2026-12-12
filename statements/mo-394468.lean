import Mathlib

/-!
# A topological obstruction to negative-definite bundle Green functions

Source: Vamsi, MathOverflow 394468 (CC BY-SA)
https://mathoverflow.net/questions/394468
Credit: @wtho704

The question asks for a negative-definite Green function in general.
As pointed out in a comment, the two fibers differ. Strict pointwise
negative definiteness would at least require invertibility at distinct
points, even if one chose identifications to compare the fibers. We
refute this necessary condition. This does not concern negativity of
an integral operator, or a merely nonpositive bound allowing zeros.

Take the tautological Hermitian holomorphic line over CP¹. Use nonzero
vectors v,w in ℂ² as frames at [v],[w]. Distinct base points correspond
exactly to nonzero determinant. Write K(v,w) for the coefficient of
the homomorphism from the second line to the first, sending w to
K(v,w) v. Frame changes therefore act by the ratio of the two scalars.
Every Green kernel smooth off the diagonal has the continuity required
here. No choice of the differential operator or of the normalization
can remove the obstruction. There is a zero even on the locus of pairs
of orthogonal lines.
-/

namespace OMA.S_mo_394468

open scoped ComplexConjugate

abbrev Frame := ℂ × ℂ

def OffDiagonal : Set (Frame × Frame) :=
  {u | u.1.1 * u.2.2 - u.1.2 * u.2.1 ≠ 0}

def IsKernel (K : Frame × Frame → ℂ) : Prop :=
  ContinuousOn K OffDiagonal ∧
  ∀ v w : Frame, (v,w) ∈ OffDiagonal → ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    K (a • v, b • w) = (b/a) * K (v,w)

noncomputable def orth (v : Frame) : Frame := (-conj v.2, conj v.1)

theorem main : ∀ K : Frame × Frame → ℂ, IsKernel K →
    ∃ v : Frame, (v, orth v) ∈ OffDiagonal ∧ K (v, orth v) = 0 := by
  sorry

end OMA.S_mo_394468
