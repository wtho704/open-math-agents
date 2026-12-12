import Mathlib

/-!
# Lipschitz-free spaces over products with the maximum distance

Source: Edgaragar, MathOverflow question 270151 (CC BY-SA)
https://mathoverflow.net/questions/270151
Credit: @wtho704

We state all three specific questions in the post. The product metric
instance is the maximum of the two distances. Free spaces are real
Banach spaces specified by their pointed universal property. The
extension of each Lipschitz map has the same Lipschitz bound.

We use the sequential characterization of the Dunford-Pettis property.
The sequences of functionals are weakly null in the dual, so the tests
on these sequences range over the whole bidual.
-/

namespace OMA.S_mo_270151

open Filter
open scoped Topology NNReal

def Free {X : Type} [MetricSpace X] (o : X) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : Prop :=
  ∃ δ : X → E, Isometry δ ∧ δ o = 0 ∧
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
    ∀ (f : X → B) (K : ℝ≥0), f o = 0 → LipschitzWith K f →
      ∃! T : E →L[ℝ] B, (∀ x, T (δ x) = f x) ∧ ‖T‖ ≤ (K : ℝ)

def AP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ T : E →L[ℝ] E,
    FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧ ∀ x ∈ K, ‖T x - x‖ < ε

def WeakNull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) : Prop :=
  ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0)

def Schur (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : ℕ → E, WeakNull x → Tendsto x atTop (𝓝 0)

def DunfordPettis (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (x : ℕ → E) (f : ℕ → E →L[ℝ] ℝ), WeakNull x → WeakNull f →
    Tendsto (fun n => f n (x n)) atTop (𝓝 0)

theorem main : ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (o : X) (p : Y),
    ∀ (E F G : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
      Free o E → Free p F → Free (o, p) G →
        (AP E → AP F → AP G) ∧
        (Schur E → Schur F → Schur G) ∧
        (DunfordPettis E → DunfordPettis F → DunfordPettis G) := by
  sorry

end OMA.S_mo_270151
