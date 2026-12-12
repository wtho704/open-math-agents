import Mathlib

/-!
# Computing the best radial Sobolev constant of an annulus

Source: Sgas, MathOverflow 321526 (CC BY-SA)
https://mathoverflow.net/questions/321526
Credit: @wtho704

Interpret H¹_{0,r} as the radial zero-trace space and put q = p+1.
We give a finite-dimensional formula with a certified error tending to
zero. The main convention is the Dirichlet norm. The comparison works
also for the full H¹ norm with its own Green matrix.

Here is the one-dimensional Hilbert space model used below. For an annulus
0 < a < |x| < b in dimension n put A(r) = |S^{n-1}| r^(n-1) and use the
coordinate t = ∫_a^r 1/A(ρ) dρ, of total length B. The radial volume
measure becomes μ = A(r(t))² dt and the Dirichlet energy is exactly
∫_0^B |u'(t)|² dt. Thus identify a radial function with its derivative
v in the mean-zero subspace of L²[0,B]. Its value at t is ⟪v,K(t)⟫,
where K(t) = 1_[0,t] - t/B. The matrix needed in the answer is explicit,
G(i,j) = min(z_i,z_j) - z_i z_j/B. In the full norm model take the Riesz
vectors of evaluation instead, so G is the Dirichlet Green matrix of
-d²/dt² + A(r(t))². In both cases K(0) = 0 and
‖K(s)-K(t)‖ ≤ √|s-t| by Cauchy-Schwarz applied to ∫_s^t u'.
We state the result for every realization satisfying these conditions.

On a grid z, tag sends each t to a node within h of t. For instance take
equal intervals and their left endpoints, so h = B/m. The finite problem
uses just G and the masses μ(tag⁻¹{i}) of the shells. Maximize the
weighted ℓ^q norm of Gᵀc subject to cᵀGc ≤ 1. Its difference from the sharp
constant is at most √h times the L^q norm of 1, in either direction.
The two inequalities use extended nonnegative norms to avoid truncation.
-/

namespace OMA.S_mo_321526

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

abbrev Segment (B : ℝ) := Icc (0:ℝ) B

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ} {m : ℕ}

noncomputable def sharp (μ : Measure (Segment B)) (q : ℝ≥0∞)
    (K : Segment B → H) : ℝ≥0∞ :=
  ⨆ (v : H) (_ : ‖v‖ ≤ 1), eLpNorm (fun t => ⟪v, K t⟫) q μ

noncomputable def gram (K : Segment B → H) (z : Fin m → Segment B)
    (i j : Fin m) : ℝ := ⟪K (z i), K (z j)⟫

noncomputable def gridValues (G : Fin m → Fin m → ℝ) (c : Fin m → ℝ)
    (j : Fin m) : ℝ := ∑ i, c i * G i j

noncomputable def discrete (μ : Measure (Segment B)) (q : ℝ≥0∞)
    (G : Fin m → Fin m → ℝ) (tag : Segment B → Fin m) : ℝ≥0∞ :=
  ⨆ (c : Fin m → ℝ) (_ : ∑ i, c i * gridValues G c i ≤ 1),
    eLpNorm (fun t => gridValues G c (tag t)) q μ

theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ} (hB : 0 < B) (μ : Measure (Segment B)) [IsFiniteMeasure μ]
    (q : ℝ≥0∞), 1 ≤ q → ∀ K : Segment B → H, Continuous K →
    K ⟨0, le_rfl, hB.le⟩ = 0 → (∀ s t, ‖K s - K t‖ ≤ Real.sqrt |s.val-t.val|) →
    sharp μ q K < ⊤ ∧ ∀ {m : ℕ} (z : Fin m → Segment B) (tag : Segment B → Fin m),
      Measurable tag → ∀ h : ℝ, 0 ≤ h → (∀ t, |t.val - (z (tag t)).val| ≤ h) →
      let D := discrete μ q (gram K z) tag
      let E := eLpNorm (fun _ : Segment B => Real.sqrt h) q μ
      sharp μ q K ≤ D + E ∧ D ≤ sharp μ q K + E := by
  sorry

end OMA.S_mo_321526
