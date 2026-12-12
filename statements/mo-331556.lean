import Mathlib

/-!
# Commuting flows below Lipschitz regularity

Source: Liding Yao, MathOverflow 331556 (CC BY-SA)
https://mathoverflow.net/questions/331556
Credit: @wtho704

We state the commuting-flows question in the Hölder setting specified
in the post, on a compact smooth manifold without boundary. The exponent
is strictly between 1/2 and 1. This range includes log-Lipschitz fields
on compact sets. See also Yao, arXiv:2004.07288, Problem 1.14 and
Proposition 3.1 for the log-Lipschitz case. The semigroup calculation
in the last paragraphs is a proposed approach to the question.

Take distributional brackets in smooth coordinates. We test the brackets
of smooth convolutions against compactly supported scalar tests, with
the identity required in all vector components. On each compact test
support the convolutions only use values in the chart for all sufficiently
small positive scales. For α > 1/2 this gives the distributional product
C^α times C^(α−1) used in the question, since the convolutions converge
locally at every slightly smaller Hölder exponent still above 1/2.
-/

namespace OMA.S_mo_331556

open MeasureTheory Set Filter Manifold
open scoped ContDiff Topology NNReal

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

noncomputable def regularize (ρ : V n → ℝ) (ε : ℝ) (f : V n → V n) (z : V n) :=
  ∫ y, ρ y • f (z - ε • y)

noncomputable def bracket (f g : V n → V n) (z : V n) : V n :=
  fderiv ℝ g z (f z) - fderiv ℝ f z (g z)

def CommuteWeakly (U : Set (V n)) (f g : V n → V n) : Prop :=
  ∀ ρ : V n → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) →
    (∫ y, ρ y) = 1 → ∀ φ : V n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U →
    Tendsto (fun ε : ℝ => ∫ z, φ z • bracket (regularize ρ ε f) (regularize ρ ε g) z)
      (𝓝[>] 0) (𝓝 0)

abbrev FieldOn (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (V n) M] :=
  (x : M) → TangentSpace 𝓘(ℝ, V n) x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (V n) M]

noncomputable def localField (p : M) (X : FieldOn n M) (z : V n) : V n :=
  let c := chartAt (V n) p
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z))
    (mfderiv 𝓘(ℝ, V n) 𝓘(ℝ, V n) c (c.symm z) (X (c.symm z)))

def Rough (α : ℝ≥0) (X : FieldOn n M) : Prop :=
  ∀ (p : M) (K : Set (V n)), IsCompact K → K ⊆ (chartAt (V n) p).target →
    ∃ C, HolderOnWith C α (localField p X) K

def UniqueFlow (X : FieldOn n M) (F : ℝ → M → M) : Prop :=
  ∀ p, F 0 p = p ∧ IsMIntegralCurve (I := 𝓘(ℝ, V n)) (fun t => F t p) X ∧
    ∀ γ : ℝ → M, γ 0 = p → IsMIntegralCurve (I := 𝓘(ℝ, V n)) γ X →
      ∀ t, γ t = F t p

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (V n) M] [IsManifold 𝓘(ℝ, V n) ∞ M]
      (α : ℝ≥0), 1/2 < (α : ℝ) → α < 1 →
    ∀ (X Y : FieldOn n M) (F G : ℝ → M → M),
      Rough α X → Rough α Y → UniqueFlow X F → UniqueFlow Y G →
      (∀ p : M, CommuteWeakly (chartAt (V n) p).target (localField p X) (localField p Y)) →
      ∀ (t s : ℝ) (p : M), F t (G s p) = G s (F t p) := by
  sorry

end OMA.S_mo_331556
