import Mathlib

/-!
# The space of positive scalar curvature metrics on the four-sphere

Source: Tyrone, MathOverflow 346396 (CC BY-SA)
https://mathoverflow.net/questions/346396
Credit: @wtho704

We state the concrete non-path-connectedness conjecture discussed in
the post (in connection with M. Walsh). This concerns the space of
metrics itself, before quotienting by diffeomorphisms.

All metrics are complete by compactness. By Nash isometric embedding
each smooth metric can be presented separately by a smooth Euclidean
embedding F, extended smoothly as a vector-valued map off the sphere.
The normal component Q of the image acceleration of a great circle is
the diagonal second fundamental form. Scalar curvature is the full
contraction of the Gauss equation in any induced orthonormal frame.

We evaluate metric coefficients on the tangent projections of ambient
vectors and extend radially to a neighborhood of the sphere. The usual
smooth topology on metrics is expressed by joint continuity of every
spatial derivative in position and path parameter. No continuous choice
of embeddings is required.
-/

namespace OMA.S_mo_346396

open Set Metric
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def S (n : ℕ) := sphere (0 : E n) 1


variable {n m : ℕ}

def SphereEmbedding (F : E n → E m) : Prop :=
  ContDiff ℝ ∞ F ∧ InjOn F (S n) ∧
    ∀ x ∈ S n, ∀ u, ⟪x, u⟫_ℝ = 0 → fderiv ℝ F x u = 0 → u = 0

def acceleration (F : E n → E m) (x u : E n) : E m :=
  fderiv ℝ (fun y => fderiv ℝ F y u) x u - ‖u‖ ^ 2 • fderiv ℝ F x x

def PositiveScalar (F : E 5 → E m) : Prop :=
  ∀ x ∈ S 5, ∃ Q : E 5 → E m,
    (∀ u, ⟪x, u⟫_ℝ = 0 →
      (∃ w, ⟪x, w⟫_ℝ = 0 ∧ acceleration F x u = Q u + fderiv ℝ F x w) ∧
      (∀ v, ⟪x, v⟫_ℝ = 0 → ⟪Q u, fderiv ℝ F x v⟫_ℝ = 0)) ∧
    ∀ e : Fin 4 → E 5, (∀ i, ⟪x, e i⟫_ℝ = 0) →
      Orthonormal ℝ (fun i => fderiv ℝ F x (e i)) →
      0 < ∑ i, ∑ j, (⟪Q (e i), Q (e j)⟫_ℝ -
        ‖Q (e i + e j) - Q (e i) - Q (e j)‖ ^ 2 / 4)

abbrev Coefficients (n : ℕ) := E n → E n → E n → ℝ

def proj (x u : E n) := u - ⟪x, u⟫_ℝ • x

def PositiveMetric (g : Coefficients 5) : Prop :=
  ∃ (m : ℕ) (F : E 5 → E m), SphereEmbedding F ∧ PositiveScalar F ∧
    ∀ x ∈ S 5, ∀ u v, g x u v =
      ⟪fderiv ℝ F x (proj x u), fderiv ℝ F x (proj x v)⟫_ℝ

def ContinuousFamily (g : ℝ → Coefficients n) : Prop :=
  ∀ (u v : E n) (j : ℕ),
    ContinuousOn (fun z : ℝ × E n =>
      iteratedFDeriv ℝ j (fun y : E n => g z.1 (‖y‖⁻¹ • y) u v) z.2)
      (Icc (0 : ℝ) 1 ×ˢ S n)

theorem main : ∃ g₀ g₁ : Coefficients 5, PositiveMetric g₀ ∧ PositiveMetric g₁ ∧
    ¬ ∃ g : ℝ → Coefficients 5, ContinuousFamily g ∧
      EqOn (g 0) g₀ (S 5) ∧ EqOn (g 1) g₁ (S 5) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, PositiveMetric (g t) := by
  sorry

end
end OMA.S_mo_346396
