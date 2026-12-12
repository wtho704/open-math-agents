import Mathlib

/-!
# Isotopy classes and embeddability of products in the plane

Source: John Samples, MathOverflow 383063 (CC BY-SA)
https://mathoverflow.net/questions/383063
Credit: @wtho704

A continuum is a nonempty compact connected metric space. Isotopy is
through embeddings of this same space, with joint continuity in point
and time. The existence of an isotopy for each slice makes no demand
on the dependence of those isotopies on the slice parameter.

We state the two alternatives in the main question, followed by the
more elaborate sequence version. In the latter the original product
embedding has one-dimensional image and can have different isotopy
classes on different slices. The requested lift uses a single isotopy
class throughout. No particular representative on a slice is prescribed.
-/

namespace OMA.S_mo_383063

open Set Topology MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def seqSet : Set ℝ := insert 0 (range fun n : ℕ => ((n : ℝ) + 1)⁻¹)

variable {X : Type} [MetricSpace X]

def Isotopic (f g : X → Plane) : Prop :=
  ∃ H : X × unitInterval → Plane, Continuous H ∧
    (∀ t, IsEmbedding (fun x => H (x, t))) ∧
    (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = g x)

def HasLift (K : Set ℝ) (f : X → Plane) : Prop :=
  ∃ F : X × K → Plane, IsEmbedding F ∧ ∀ t : K, Isotopic f (fun x => F (x, t))

def Transfers (K : Set ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ f g : X → Plane, IsEmbedding f → IsEmbedding g →
    dimH (range f) = 1 → dimH (range g) = 1 → HasLift K f → HasLift K g

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X],
    Transfers cantorSet X ∧ Transfers seqSet X ∧
      ∀ F : X × seqSet → Plane, IsEmbedding F → dimH (range F) = 1 →
        ∀ g : X → Plane, IsEmbedding g → dimH (range g) = 1 → HasLift seqSet g := by
  sorry

end OMA.S_mo_383063
