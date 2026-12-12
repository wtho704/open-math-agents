import Mathlib

/-!
# Kunita–Watanabe with different Hilbert space martingales

Source: 0xbadf00d, MathOverflow 286972 (CC BY-SA)
https://mathoverflow.net/questions/286972
Credit: @wtho704

Use the tensor quadratic variation formula given in the question on
the joint martingale (M,N) and the block integrand diag(Φ,id).
The transformed martingale is (Φ·M,N). Work pathwise at arbitrary
terminal time t. Let μ be the joint scalar bracket measure up to t
and Q its operator density, written as a symmetric positive bilinear
form on U × V. Let P be the tensor quadratic variation of the transformed
martingale at t, in the same bilinear notation. Joint records exactly
the diagonal tests of the supplied tensor formula and symmetry/positivity.
Products below are used for pairs of vectors, with bilinear forms in
place of any choice of identification with the dual.

The desired tensor covariation is the off-diagonal block of P.
Writing C for the off-diagonal block of Q gives its density as
(h,v) ↦ C(Φ* h,v). The two spaces can differ. For the scalar
covariation one needs a common output space, so take N in H and
trace the cross block in a countable orthonormal basis. We include
absolute integrability of the series of diagonal terms in the result.
The marginal trace bounds are the finite quadratic variations.

This deduction from the quoted identity uses no continuity of the
martingales. With jumps use the same bracket convention throughout.
For continuous martingales see also S. Holl, arXiv:2611.36750, Thm 2.1.
-/

namespace OMA.S_mo_286972

open MeasureTheory

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

variable {U H V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def pull (Φ : ℝ → U →L[ℝ] H) (s : ℝ) (z : H × V) : U × V :=
  (ContinuousLinearMap.adjoint (Φ s) z.1, z.2)

def Joint (μ : Measure ℝ) (Φ : ℝ → U →L[ℝ] H)
    (Q : ℝ → Form (U × V)) (P : Form (H × V)) : Prop :=
  (∀ᵐ s ∂μ, (∀ x y, Q s x y = Q s y x) ∧ (∀ x, 0 ≤ Q s x x)) ∧
  (∀ x y, P x y = P y x) ∧
  ∀ z, Integrable (fun s => Q s (pull Φ s z) (pull Φ s z)) μ ∧
    P z z = ∫ s, Q s (pull Φ s z) (pull Φ s z) ∂μ

noncomputable def density (Φ : ℝ → U →L[ℝ] H) (Q : ℝ → Form (U × V))
    (h : H) (v : V) (s : ℝ) : ℝ :=
  Q s (ContinuousLinearMap.adjoint (Φ s) h, 0) (0, v)

theorem main :
    (∀ (U H V : Type)
      [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (μ : Measure ℝ) (Φ : ℝ → U →L[ℝ] H) (Q : ℝ → Form (U × V)) (P : Form (H × V)),
      Joint μ Φ Q P → ∀ h v, Integrable (density Φ Q h v) μ ∧
        P (h,0) (0,v) = ∫ s, density Φ Q h v s ∂μ) ∧
    (∀ (U H : Type)
      [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (μ : Measure ℝ) (Φ : ℝ → U →L[ℝ] H) (Q : ℝ → Form (U × H)) (P : Form (H × H)),
      Joint μ Φ Q P → ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H),
      Summable (fun i => P (e i,0) (e i,0)) → Summable (fun i => P (0,e i) (0,e i)) →
      Summable (fun i => ∫ s, ‖density Φ Q (e i) (e i) s‖ ∂μ) ∧
      HasSum (fun i => P (e i,0) (0,e i))
        (∫ s, ∑' i, density Φ Q (e i) (e i) s ∂μ)) := by
  sorry

end OMA.S_mo_286972
