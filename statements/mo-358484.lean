import Mathlib

/-!
# Bounds on convergence of two orbits in the limit set of a Schottky group

Source: user6419, MathOverflow 358484 (CC BY-SA)
https://mathoverflow.net/questions/358484
Credit: @wtho704

The question asks about the rate in n along a sequence in a primitive
subset. It specifies no ordering or length restriction on the words.
There is no such rate, even up to a multiplicative constant. For any
positive proposed rate tending to zero, even one chosen using the whole
group, the points and the sequence, a permutation violates the bound
and a subsequence beats it. Both sequences still converge in distance.

Write Γ for the Schottky group and Λ for its limit set with the given
Euclidean metric. We only need the induced group action on this metric
space. In particular, the argument works irrespective of which points
are attracting. A permutation keeps all elements and their multiplicities,
so it also preserves distinctness if required. Passing to a subsequence
likewise keeps membership in the given primitive subset. The group and
its limit set, hence its Hausdorff dimension, never change. We treat the
case of distinct points since equal points give identically zero.
-/

namespace OMA.S_mo_358484

open Filter Topology

def Primitive {Γ : Type*} [Group Γ] (P : Set Γ) : Prop :=
  1 ∉ P ∧ ∀ g ∈ P, g⁻¹ ∉ P

def separation {Γ Λ : Type*} [Group Γ] [MetricSpace Λ] [MulAction Γ Λ]
    (x y : Λ) (g : ℕ → Γ) (n : ℕ) : ℝ :=
  dist (g n • x) (g n • y)

theorem main : ∀ {Γ Λ : Type*} [Group Γ] [MetricSpace Λ] [MulAction Γ Λ],
    ∀ (P : Set Γ), Primitive P → ∀ x y : Λ, x ≠ y →
    ∀ g : ℕ → Γ, (∀ n, g n ∈ P) → Tendsto (separation x y g) atTop (𝓝 0) →
    ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      (∃ σ : Equiv.Perm ℕ, (∀ n, (g ∘ σ) n ∈ P) ∧
        Tendsto (separation x y (g ∘ σ)) atTop (𝓝 0) ∧
        ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, C * r n < separation x y (g ∘ σ) n) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, (g ∘ φ) n ∈ P) ∧
        Tendsto (separation x y (g ∘ φ)) atTop (𝓝 0) ∧
        ∀ n, separation x y (g ∘ φ) n < r n) := by
  sorry

end OMA.S_mo_358484
