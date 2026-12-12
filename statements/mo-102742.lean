import Mathlib

/-!
# Weak Hopf question for a vector bundle of rank larger than the base dimension

Source: Xiaoyang Chen, MathOverflow 102742 (CC BY-SA)
https://mathoverflow.net/questions/102742
Credit: @wtho704

This is the general question in the post, with exactly the stated dimension
condition k > dim B. The base is compact and connected without boundary.
"No positive sectional curvature for all sufficiently small r" is read as
excluding eventual strict positivity.

We use smooth isometric embeddings in a common, arbitrarily large Euclidean
space. This model covers complete metrics by the closed isometric embedding
theorem (O. Müller, "A note on closed isometric embeddings"). A closed
embedded submanifold is complete for its induced Riemannian metric.
The projection and local trivializations need not be isometries.

A soul is a compact, totally convex, boundaryless submanifold. It is totally
geodesic, hence has nonnegative curvature, and has the dimension of the
compact base since both are deformation retracts of the total space
(use mod 2 homology). For small r its normal exponential image is embedded.
-/

namespace OMA.S_mo_102742

open Set Filter
open scoped ContDiff Topology InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A smooth d-submanifold on which every sectional curvature satisfies P.
Locally write it as a regular zero set. Along lines at p, A and H are
the first and second directional derivatives of the defining function.
For tangent u, Q u is the normal vector II(u,u), determined by differentiating
the constraint twice. Use polarization and the Gauss equation on orthonormal
pairs. Local defining functions can be smoothly cut off outside the chart. -/
def Sectional (d : ℕ) (X : Set (E n)) (P : ℝ → Prop) : Prop :=
  ∀ p ∈ X, ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : FiniteDimensional ℝ Z) (f A H : E n → Z) (Q : E n → E n),
    Module.finrank ℝ Z + d = n ∧ ContDiff ℝ ∞ f ∧
    (∀ᶠ x in 𝓝 p, x ∈ X ↔ f x = 0) ∧ Function.Surjective A ∧
    (∀ u : E n, ∃ g : ℝ → Z, (∀ t : ℝ, HasDerivAt (fun s : ℝ => f (p + s • u)) (g t) t) ∧
      g 0 = A u ∧ HasDerivAt g (H u) 0) ∧
    (∀ u, A u = 0 → A (Q u) = -H u ∧ ∀ w, A w = 0 → ⟪Q u, w⟫_ℝ = 0) ∧
    (∀ u v, A u = 0 → A v = 0 → ⟪u, u⟫_ℝ = 1 → ⟪v, v⟫_ℝ = 1 → ⟪u, v⟫_ℝ = 0 →
      P (⟪Q u, Q v⟫_ℝ - ‖Q (u + v) - Q u - Q v‖ ^ 2 / 4))

/-- Smooth bundle atlas with fiberwise linear transitions, written in ambient coordinates.
U i covers the base, V i gives fiber coordinates and W i is the inverse chart. -/
def VectorBundleOver (k : ℕ) (B X : Set (E n)) : Prop :=
  ∃ (π : E n → E n) (U : E n → Set (E n)) (V : E n → E n → E k)
      (W : E n → E n → E k → E n),
    MapsTo π X B ∧ ContDiffOn ℝ ∞ π X ∧
    (∀ i ∈ B, IsOpen (U i) ∧ i ∈ U i ∧
      ContDiffOn ℝ ∞ (V i) (X ∩ π ⁻¹' U i) ∧
      ContDiffOn ℝ ∞ (fun z : E n × E k => W i z.1 z.2) ((B ∩ U i) ×ˢ univ) ∧
      (∀ x ∈ X, π x ∈ U i → W i (π x) (V i x) = x) ∧
      (∀ b ∈ B ∩ U i, ∀ v, W i b v ∈ X ∧ π (W i b v) = b ∧ V i (W i b v) = v)) ∧
    (∀ i ∈ B, ∀ j ∈ B, ∀ b ∈ (B ∩ U i) ∩ U j,
      ∀ (t : ℝ) (v w : E k), V j (W i b (t • v + w)) = t • V j (W i b v) + V j (W i b w))

def Normal (X : Set (E n)) (p a : E n) : Prop :=
  ∀ (c : ℝ → E n) (u : E n), c 0 = p → (∀ t, c t ∈ X) →
    HasDerivAt c u 0 → ⟪a, u⟫_ℝ = 0

/-- Geodesics in the induced metric have normal ambient acceleration.
Completeness gives extension of any geodesic segment to the whole line. -/
def Geodesic (X : Set (E n)) (c v : ℝ → E n) : Prop :=
  ∀ t, c t ∈ X ∧ HasDerivAt c (v t) t ∧ ∃ a, HasDerivAt v a t ∧ Normal X (c t) a

def Soul (d : ℕ) (X N : Set (E n)) : Prop :=
  N ⊆ X ∧ IsCompact N ∧ IsConnected N ∧ Sectional d N (0 ≤ ·) ∧
    ∀ c v, Geodesic X c v → c 0 ∈ N → c 1 ∈ N → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ N

def normalSphere (X N : Set (E n)) (r : ℝ) : Set (E n) :=
  {x | ∃ c v, Geodesic X c v ∧ c 0 ∈ N ∧ Normal N (c 0) (v 0) ∧ ‖v 0‖ = r ∧ c 1 = x}

theorem main : ∀ (b k n : ℕ) (B X N : Set (E n)), b < k →
    IsCompact B → IsConnected B → Sectional b B (0 ≤ ·) →
    IsClosed X → IsConnected X → Sectional (b + k) X (0 ≤ ·) →
    VectorBundleOver k B X → Soul b X N →
    ¬ (∀ᶠ r in 𝓝[>] (0 : ℝ), Sectional (b + k - 1) (normalSphere X N r) (0 < ·)) := by
  sorry

end OMA.S_mo_102742
