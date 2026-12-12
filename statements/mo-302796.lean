import Mathlib

/-!
# The boundary of the cotangent bundle and the one-jet space

Source: John Sung, MathOverflow 302796 and the author's clarifying comments
https://mathoverflow.net/questions/302796 (CC BY-SA)
Credit: @wtho704

We give the structure in adapted coordinates, at every boundary point and
in every dimension n = m+1. Use an outward collar coordinate r ≤ 0. In
T* M write (q,r,p,a), with p the restriction to the boundary directions
and a the value on ∂ᵣ. The pair (p,a) at r = 0 is intrinsic once the collar
normal has been fixed. The formulas therefore apply in every boundary chart.
For the metric assertions use orthonormal frames with last vector ν, identify
covectors by the metric and take the horizontal/vertical splitting from the
Levi-Civita connection. The question does not specify a metric on T* M.
We use the Sasaki metric. A lift along a section has vertical part ∇_ν s.

The full product in the question models a two-sided collar. M only supplies
the half with r ≤ 0. We give the splitting of the tautological form and the
local differential obstruction to a smooth identification across the boundary.
The one-jet contact form is da - p dq. In odd dimension contact at a point
is equivalent to trivial common kernel of the form and its exterior derivative.

The last assertion concerns the ambient Kähler structure, ω(u,v) = g(Ju,v).
For a Lagrangian tangent plane L the ambient normal is JL. In particular
Jν corresponds under ω(·,Jν) to the metric conormal of the boundary in L.
The intrinsic formulas do not require a contact-type assumption on ∂W.
-/

namespace OMA.S_mo_302796
open Set Filter Topology Module
open scoped RealInnerProductSpace

noncomputable section

abbrev H (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Base (m : ℕ) := H m × ℝ
abbrev Phase (m : ℕ) := Base m × Base m
abbrev Jet (m : ℕ) := H m × H m × ℝ
variable {m : ℕ}

def collar (m : ℕ) : Set (Phase m) := {x | x.1.2 ≤ 0}
def includeJet (x : Jet m) : Phase m := ((x.1, 0), x.2)
def projectJet (x : Phase m) : Jet m := (x.1.1, x.2)
def nu (m : ℕ) : Base m := (0, 1)
def conormal (v : Phase m) : ℝ := v.1.2
def metric (v w : Base m) : ℝ := ⟪v.1, w.1⟫ + v.2 * w.2
def sasaki (v w : Phase m) : ℝ := metric v.1 w.1 + metric v.2 w.2

def tautological (x v : Phase m) : ℝ := metric x.2 v.1
def liouville (x v : Jet m) : ℝ := ⟪x.2.1, v.1⟫
def contact (x v : Jet m) : ℝ := v.2.2 - liouville x v

/-- Σ dpᵢ ∧ dqᵢ in the one-jet chart. The derivative of contact is its negative. -/
def dLiouville (v w : Jet m) : ℝ := ⟪v.2.1, w.1⟫ - ⟪w.2.1, v.1⟫

def contactAt (α : Jet m → ℝ) (dα : Jet m → Jet m → ℝ) : Prop :=
  ∀ v, α v = 0 → (∀ w, dα v w = 0) → v = 0

def BoundaryChart (m : ℕ) : Prop :=
  frontier (collar m) = range (includeJet (m := m)) ∧
  Function.LeftInverse (projectJet (m := m)) includeJet ∧
  (∀ x v : Phase m, tautological x v =
    liouville (projectJet x) (projectJet v) + x.2.2 * conormal v) ∧
  (∀ x v : Jet m, tautological (includeJet x) (includeJet v) = liouville x v) ∧
  (∀ (F : Phase m → Phase m) (x : Phase m) (A : Phase m →L[ℝ] Phase m),
    HasFDerivAt F A x → (∀ᶠ y in 𝓝 x, F y ∈ collar m) → (F x).1.2 = 0 →
    ¬ Function.Surjective A)

def BoundaryNormal (m : ℕ) : Prop :=
  (∀ L : Phase m →ₗ[ℝ] ℝ, (∀ v, L (includeJet v) = 0) ↔
    ∃ c : ℝ, ∀ w, L w = c * conormal w) ∧
  (∀ w : Phase m, sasaki (nu m, 0) w = conormal w) ∧
  (∀ a : Base m, (∀ v, sasaki (nu m, a) (includeJet v) = 0) ↔ a = 0)

def JetForms (m : ℕ) : Prop :=
  (∀ v : Jet m, (∀ w, dLiouville v w = 0) ↔ v.1 = 0 ∧ v.2.1 = 0) ∧
  ∀ x : Jet m, ¬ contactAt (liouville x) dLiouville ∧
    contactAt (contact x) (fun v w => -dLiouville v w)

theorem main :
    ∀ m : ℕ, BoundaryChart m ∧ BoundaryNormal m ∧ JetForms m ∧
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ (J : W ≃ₗᵢ[ℝ] W) (L : Submodule ℝ W),
      finrank ℝ W = 2 * (m + 1) → finrank ℝ L = m + 1 → (∀ u, J (J u) = -u) →
      (∀ u ∈ L, ∀ v ∈ L, ⟪J u, v⟫ = 0) →
      L.map J.toLinearEquiv.toLinearMap = Lᗮ ∧
      ∀ u ∈ L, J u ∈ Lᗮ ∧ ∀ v ∈ L, ⟪J v, J u⟫ = ⟪v, u⟫ := by
  sorry

end
end OMA.S_mo_302796
