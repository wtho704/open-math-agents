import Mathlib

/-!
# Minimality of geodesics on incomplete manifolds

Source: Brian Clarke, MathOverflow 67684 (CC BY-SA)
https://mathoverflow.net/questions/67684
Credit: @wtho704

The post explicitly asks for at least a partial characterization. Here
is an intrinsic version for arbitrary incomplete Riemannian manifolds.
At a positive minimizing time T with a further geodesic extension,
the cut occurs exactly when at least one of the following holds.

* Each extension, however short, admits shortening by arbitrarily
  small uniform variations (the local variational alternative).
* There is a second minimizing segment in the sense of limits of
  paths. It can pass outside the original space. More precisely, there
  are paths of speed at most one from the same start whose endpoints
  approach c(T) at time T but which stay a fixed distance from c at
  some fixed time. Their distances between any two fixed parameters
  tend to the parameter difference by the triangle inequality. Thus
  they give a second geodesic in a constant ultralimit, as suggested
  in the discussion. No convergence in the completion is presumed.

We use only intrinsic metric data. Travel is the arc length formulation
of a length metric (reparametrize a shorter path, then extend constantly).
Normal is the local geometry along a compact geodesic arc. Small closed
balls there are compact, and a short minimizing segment has a unique
backward continuation of specified length. Indeed take relatively compact
convex normal neighborhoods along the arc, use a uniform small radius
by compactness, and use that a broken geodesic with a corner cannot
minimize. This needs no completeness or global minimizing connectors.
The conclusion is a partial analogue and does not identify local
shortening with a Jacobi field condition.
-/

namespace OMA.S_mo_67684

open Set Metric
variable {X : Type*} [MetricSpace X]

def Speed (f : ℝ → X) (k : ℝ) : Prop :=
  ∀ s t : ℝ, dist (f s) (f t) ≤ k * |s - t|

def Faster (x y : X) (S : ℝ) (f : ℝ → X) : Prop :=
  f 0 = x ∧ f S = y ∧ ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ Speed f k

def Travel (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ S : ℝ, dist x y < S → ∃ f, Faster x y S f

def Normal (c : ℝ → X) (T L : ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, dist (c s) (c t) ≤ |s - t|) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0 : ℝ) T,
    IsCompact (closedBall (c t) r) ∧
    ∀ v : ℝ, 0 < v → v < r → t + v ≤ L →
      dist (c t) (c (t + v)) = v ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ t → t - s < r → ∀ x : X,
        dist x (c t) ≤ t - s → t + v - s ≤ dist x (c (t + v)) → x = c s

def LocalCut (c : ℝ → X) (T L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S ∈ Ioc T L, S < T + ε ∧
    ∃ f, Faster (c 0) (c S) S f ∧ ∀ s ∈ Icc (0 : ℝ) S, dist (f s) (c s) < ε

def OtherSegment (c : ℝ → X) (T : ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ f : ℝ → X, f 0 = c 0 ∧ Speed f 1 ∧ dist (f T) (c T) < δ ∧ ε ≤ dist (f t) (c t)

theorem main : ∀ {X : Type*} [MetricSpace X], Travel X →
    ∀ (c : ℝ → X) (T L : ℝ), 0 < T → T < L → Normal c T L →
    dist (c 0) (c T) = T →
    ((∀ S ∈ Ioc T L, dist (c 0) (c S) < S) ↔ LocalCut c T L ∨ OtherSegment c T) := by
  sorry

end OMA.S_mo_67684
