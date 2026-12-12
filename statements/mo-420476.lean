import Mathlib

/-!
# Incompressible Navier–Stokes with smooth compactly supported initial vorticity

Source: user99432, MathOverflow 420476 (CC BY-SA)
https://mathoverflow.net/questions/420476
Credit: @wtho704

We state the existence question (second bullet) for an arbitrary prescribed
T. The viscosity ν is positive. The hypotheses are on the whole family of
initial vorticities. Uniform compact support means containment in one ball.
A vorticity is solenoidal since it is a curl. The initial velocities are the
decaying Biot–Savart velocities. No endpoint Calderón–Zygmund bound on the
initial velocities is assumed.

The smooth equation is required on the open time interval, with continuous
initial velocity trace. The question asks for a solution for each ν, with
no bound on solutions uniform in ν and no inviscid limit.
-/

namespace OMA.S_mo_420476

open Set MeasureTheory Laplacian
open scoped ContDiff

abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable def divV (v : V → V) (x : V) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i

/-- ω(y) × (x-y) / (4π |x-y|³). The diagonal value is immaterial. -/
noncomputable def kernel (w z : V) : V :=
  (4 * Real.pi * ‖z‖ ^ 3)⁻¹ •
    (WithLp.toLp 2 (crossProduct (fun i => w i) (fun i => z i)) : V)

def InitialData (vort : ℝ → V → V) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ ν : ℝ, 0 < ν →
    ContDiff ℝ ∞ (vort ν) ∧ (∀ x, divV (vort ν) x = 0) ∧
    tsupport (vort ν) ⊆ Metric.closedBall 0 R ∧
    eLpNorm (vort ν) 1 volume ≤ ENNReal.ofReal C ∧
    eLpNorm (vort ν) ⊤ volume ≤ ENNReal.ofReal C

def SmoothSolution (ν T : ℝ) (w : V → V) : Prop :=
  ∃ (u : ℝ × V → V) (p : ℝ × V → ℝ),
    ContinuousOn u (Ico 0 T ×ˢ univ) ∧
    (∀ x : V, Integrable (fun y : V => kernel (w y) (x - y)) volume ∧
      u (0, x) = ∫ y, kernel (w y) (x - y)) ∧
    ContDiffOn ℝ ∞ u (Ioo 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ p (Ioo 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x : V,
      let v := fun y => u (t, y)
      divV v x = 0 ∧
      deriv (fun s => u (s, x)) t + fderiv ℝ v x (v x) +
        gradient (fun y => p (t, y)) x = ν • (Δ v) x

theorem main : ∀ T : ℝ, 0 < T → ∀ vort : ℝ → V → V, InitialData vort →
    ∀ ν : ℝ, 0 < ν → SmoothSolution ν T (vort ν) := by
  sorry

end OMA.S_mo_420476
