import Mathlib

/-!
# Mixed Dirichlet and Robin data of class L²

Source: monotone operator, MathOverflow 443944 (CC BY-SA)
https://mathoverflow.net/questions/443944
Credit: @wtho704

Use the variational and spectral coordinates of a smooth bounded annulus
in dimension n ≥ 2. The two boundary components are Γ₀ (Dirichlet) and
Γ₁ (Robin, with surface measure σ and outer normal ν). The K = identity
case is the Laplacian. We answer both questions with f = 0, so that
div(K grad u) = u is automatically in L² for the weak solution.

H is the Hilbert space H¹_{Γ₀} in the energy inner product. I is inclusion
in L²(Ω) and T is the trace on Γ₁, in a real orthonormal eigenbasis eᵢ
of the boundary Laplacian, with eigenvalues λᵢ. Their joint range is dense
in the product (interior tests and arbitrary smooth boundary traces).
A and B on smooth functions are the interior and Robin terms of Green's
formula. The theorem works for any realization of these data with the
displayed identities, without further restrictions on the geometry.

For H² use H¹-convergent, H²-bounded smooth approximations preserving
the zero Dirichlet trace. Smooth density gives such approximations, and
weak compactness in H² gives the converse.
We include the L² limits of the operator and Robin data, and the H¹ norm
of the Robin field u + ν·K∇u in a fixed inward collar of width δ. These
are continuous components of the usual H² graph norm by smoothness of
the coefficients, the L² trace theorem and smooth change of coordinates.
In product coordinates the squared H¹ norm of a scalar field is the sum
of the modal energies below by Parseval, using t in [0,1] and the fixed
metric of Γ₁. No fractional regularity of the boundary data is assumed.
-/

namespace OMA.S_mo_443944

open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Boundary := lp (fun _ : ℕ => ℝ) 2

variable {n : ℕ}

structure Annulus (n : ℕ) where
  Ω : Set (V n)
  Γ₀ : Set (V n)
  Γ₁ : Set (V n)
  σ : Measure (V n)
  ν : V n → V n
  δ : ℝ
  K : V n → V n →L[ℝ] V n
  e : ℕ → V n → ℝ
  lam : ℕ → ℝ
  hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω
  faces : frontier Ω = Γ₀ ∪ Γ₁ ∧ Disjoint Γ₀ Γ₁ ∧ IsClosed Γ₀ ∧ IsClosed Γ₁
  collar : 0 < δ ∧ ∀ x ∈ Γ₁, ‖ν x‖ = 1 ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    x - (δ * t) • ν x ∈ Ω
  smooth : ContDiff ℝ ∞ K
  symm : ∀ x ∈ Ω, ∀ v w, ⟪K x v, w⟫_ℝ = ⟪v, K x w⟫_ℝ
  elliptic : ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ Ω, ∀ v,
    a * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫_ℝ ∧ ⟪K x v, v⟫_ℝ ≤ b * ‖v‖ ^ 2
  spectrum : (∀ i, 0 ≤ lam i) ∧ Tendsto lam atTop atTop

variable (D : Annulus n)

noncomputable abbrev Bulk := Lp ℝ 2 (volume.restrict D.Ω)
abbrev Trial := {f : V n → ℝ // ContDiff ℝ ∞ f ∧ ∀ x ∈ D.Γ₀, f x = 0}

noncomputable def mode (f : Trial D) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x in D.Γ₁, let y := x - (D.δ * t) • D.ν x
               (f.val y + ⟪D.K y (gradient f.val y), D.ν x⟫_ℝ) * D.e i x ∂D.σ

noncomputable def energy (l : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 + l) * (a t) ^ 2 + (deriv a t) ^ 2

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Realization where
  lift : Trial D → H
  I : H →L[ℝ] Bulk D
  T : H →L[ℝ] Boundary
  A : Trial D → Bulk D
  B : Trial D → Boundary
  dense : DenseRange lift
  joint : DenseRange (fun v => (I v, T v))
  incl : ∀ f, I (lift f) =ᵐ[volume.restrict D.Ω] f.val
  tr : ∀ f i, T (lift f) i = ∫ x in D.Γ₁, f.val x * D.e i x ∂D.σ
  form : ∀ f g, ⟪lift f, lift g⟫_ℝ =
    (∫ x in D.Ω, ⟪D.K x (gradient f.val x), gradient g.val x⟫_ℝ + f.val x * g.val x) +
    ⟪T (lift f), T (lift g)⟫_ℝ
  green : ∀ f v, ⟪lift f, v⟫_ℝ = ⟪A f, I v⟫_ℝ + ⟪B f, T v⟫_ℝ
  robin : ∀ f i, B f i = mode D f i 0
  regular : ∀ f i, ContDiff ℝ 1 (mode D f i)

variable {D H}

def H2 (P : Realization D H) (u : H) : Prop :=
  ∃ (f : ℕ → Trial D) (a : Bulk D) (b : Boundary) (C : ℝ),
    Tendsto (fun m => P.lift (f m)) atTop (𝓝 u) ∧
    Tendsto (fun m => P.A (f m)) atTop (𝓝 a) ∧
    Tendsto (fun m => P.B (f m)) atTop (𝓝 b) ∧
    (∀ m, eLpNorm (fderiv ℝ (fderiv ℝ (f m).val)) 2
      (volume.restrict D.Ω) ≤ ENNReal.ofReal C) ∧
    ∀ m (S : Finset ℕ), ∑ i ∈ S, energy (D.lam i) (mode D (f m) i) ≤ C

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ (D : Annulus n) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Realization D H), ∃ (g : Boundary) (u : H),
    (∀ v : H, ⟪u, v⟫_ℝ = ⟪g, P.T v⟫_ℝ) ∧ ¬ H2 P u := by
  sorry

end OMA.S_mo_443944
