import Mathlib

/-!
# Evolution of the norm of a curvature derivative on a surface

Source: Matheus Horácio, MathOverflow 376654 (CC BY-SA)
https://mathoverflow.net/questions/376654
Credit: @wtho704

The problem asks to check a deduction from the commutator identities
already obtained in the question and to finish the norm calculation.
Here are the two calculations with the schematic terms kept explicit.

E j is the space of covariant j-tensor fields, D the covariant derivative,
P differentiation in time, L the rough Laplacian, T j = ∇ʲR and
S j = ∇ʲΔR. Use the source's convention for a schematic sum Q j, the
linear span of metric contractions of ∇ⁱR ⊗ ∇ʲ⁻ⁱR. The two factors can
be exchanged. We parameterize by these spaces and their needed rules.
D preserves this grading by the product rule and metric compatibility.
The initial error is R². The time commutator belongs to Q (j+1) since
each term is a contraction of ∂ₜΓ with T j and ∂ₜΓ is linear in ∇R.
The space commutator is precisely the one given in the question.

At a point and time translated to 0, A evaluates a field in an
orthonormal frame, and R here denotes the point value of the curvature.
Along the two unit geodesics, F i gives tensor components in parallel
frames. Their second derivatives sum to the rough Laplacian. In time
we use the fixed frame, so the squared norm of w has an additional
factor b^k from the inverse metric. Normalized Ricci flow on a surface
gives b(0)=1, b'(0)=R-r. The post's proposed last equality is included
with its exact condition of validity. The kR term contributes to the
j=0 contraction in the evolution equation.
-/

namespace OMA.S_mo_376654

open scoped RealInnerProductSpace

abbrev Components (k : ℕ) := EuclideanSpace ℝ (Fin k → Fin 2)

variable {k : ℕ}

noncomputable def lap (F : Fin 2 → ℝ → Components k) :=
  ∑ i, deriv (deriv (F i)) 0

noncomputable def lapSq (F : Fin 2 → ℝ → Components k) : ℝ :=
  ∑ i, deriv (deriv (fun x => ‖F i x‖^2)) 0

noncomputable def gradSq (F : Fin 2 → ℝ → Components k) : ℝ :=
  ∑ i, ‖deriv (F i) 0‖^2

def NormEvolution (k : ℕ) (r R : ℝ) (T P L Q : Components k) : Prop :=
  ∀ (F : Fin 2 → ℝ → Components k) (b : ℝ → ℝ) (w : ℝ → Components k),
    (∀ i, ContDiff ℝ 2 (F i) ∧ F i 0 = T) → lap F = L →
    b 0 = 1 → HasDerivAt b (R-r) 0 → w 0 = T → HasDerivAt w P 0 →
    (2 * ⟪T, L⟫ = lapSq F - 2 * gradSq F) ∧
    ((2 * ⟪T, L⟫ = -(k : ℝ)*R*‖T‖^2 + lapSq F - 2 * gradSq F) ↔
      (k : ℝ)*R*‖T‖^2 = 0) ∧
    HasDerivAt (fun t => b t ^ k * ‖w t‖^2)
      (lapSq F - 2 * gradSq F - ((k : ℝ)+2)*r*‖T‖^2 +
        ⟪T, (2 : ℝ) • Q + ((k : ℝ)*R) • T⟫) 0

theorem main :
    ∀ (E : ℕ → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
      (D : ∀ i, E i →ₗ[ℝ] E (i+1)) (P L : ∀ i, E i →ₗ[ℝ] E i)
      (T S : ∀ i, E i) (Q : ∀ i, Submodule ℝ (E i)) (r : ℝ),
    S 0 = L 0 (T 0) →
    (∀ i, T (i+1) = D i (T i)) → (∀ i, S (i+1) = D i (S i)) →
    (∀ i, ∀ v ∈ Q i, D i v ∈ Q (i+1)) →
    P 0 (T 0) - L 0 (T 0) + r • T 0 ∈ Q 0 →
    (∀ i, P (i+1) (T (i+1)) - D i (P i (T i)) ∈ Q (i+1)) →
    (∀ i, S i - L i (T i) ∈ Q i) →
    ∀ j, ∃ q ∈ Q j, P j (T j) = L j (T j) - r • T j + q ∧
      ∀ (A : E j →ₗ[ℝ] Components j) (R : ℝ),
        NormEvolution j r R (A (T j)) (A (P j (T j))) (A (L j (T j))) (A q) := by
  sorry

end OMA.S_mo_376654
