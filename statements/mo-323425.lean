import Mathlib

/-!
# Joining metrics of positive Ricci curvature

Source: L.F. Cavenaghi, MathOverflow 323425 (CC BY-SA)
https://mathoverflow.net/questions/323425
Credit: @wtho704

We ask whether the hypotheses imply existence of a smooth Ricci-positive
metric on M. The post specifies no agreement with either given metric on
a prescribed subset. Positivity is tested on nonzero tangent vectors.
A closed submanifold is closed in M and has no boundary. Its dimension
is allowed to be zero, as in the last question.

By Nash's smooth isometric embedding theorem we can present each metric
by a separate smooth Euclidean embedding. First present M with the metric
positive off S. The second realization gives the ambient metric inducing
the prescribed metric on S. The desired realization is positive everywhere.
The identifications are diffeomorphisms and need not be isometries.
-/

namespace OMA.S_mo_323425

open Set Filter
open scoped Topology ContDiff InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

/-- Smooth d-manifold X with induced Ricci curvature positive on A.
A regular level chart has tangent space ker L. For tangent u the normal
acceleration Q u = II(u,u) is specified by differentiating f = 0 twice.
The sum is the Gauss equation contracted over an orthonormal tangent basis. -/
def RicciOn (d : ℕ) (X A : Set (E n)) : Prop :=
  d ≤ n ∧ ∀ p ∈ X, ∃ f : E n → E (n - d),
    ContDiff ℝ ∞ f ∧ (∀ᶠ y in 𝓝 p, y ∈ X ↔ f y = 0) ∧
    let L := fderiv ℝ f p
    Function.Surjective L ∧ ∃ Q : E n → E n,
      (∀ u, L u = 0 →
        L (Q u) = -fderiv ℝ (fun x => fderiv ℝ f x u) p u ∧
        ∀ v, L v = 0 → ⟪Q u, v⟫_ℝ = 0) ∧
      (p ∈ A → ∀ u, L u = 0 → u ≠ 0 →
        ∀ e : Fin d → E n, Orthonormal ℝ e → (∀ i, L (e i) = 0) →
          0 < ∑ i, (⟪Q u, Q (e i)⟫_ℝ - ‖Q (u + e i) - Q u - Q (e i)‖ ^ 2 / 4))

/-- A smooth identification of M with the embedded manifold F '' M. -/
def Realization (d : ℕ) (M : Set (E n)) (F : E n → E m) : Prop :=
  ContDiffOn ℝ ∞ F M ∧ RicciOn d (F '' M) ∅ ∧
    ∃ G : E m → E n, ContDiffOn ℝ ∞ G (F '' M) ∧ LeftInvOn G F M

theorem main : ∀ (d k n : ℕ) (M S : Set (E n)),
    S ⊆ M → closure S ∩ M ⊆ S → RicciOn d M (M \ S) →
    ∀ (m : ℕ) (F : E n → E m), Realization d M F → RicciOn k (F '' S) (F '' S) →
    ∃ (l : ℕ) (H : E n → E l), Realization d M H ∧ RicciOn d (H '' M) (H '' M) := by
  sorry

end OMA.S_mo_323425
