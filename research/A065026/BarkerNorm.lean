import BarkerFinite

namespace Barker065026
open Polynomial

theorem real_factorization (g : Roots) :
    P.map (Int.castRingHom ℝ)=(X-C g.L)*(X-C g.M)*(X-C g.N) := by
  obtain ⟨s1,s2⟩ := trace_initial g
  simp [traceP] at s1 s2
  have s12 : g.L*g.M+g.L*g.N+g.M*g.N= -4 := by
    linear_combination (g.L+g.M+g.N+2)/2*s1-s2/2
  have h := g.rootL; unfold poly at h
  have s3 : g.L*g.M*g.N= -2 := by linear_combination h-g.L^2*s1+g.L*s12
  apply Polynomial.funext
  intro t
  change (P.map (algebraMap ℤ ℝ)).eval t=_
  rw [eval_map_algebraMap,aeval_P]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  unfold poly
  linear_combination t^2*s1-t*s12+s3

theorem conjugate_norm (g : Roots) (f : ℤ[X]) : ∃ z : ℤ,
    (z:ℝ)=aeval g.L f*aeval g.M f*aeval g.N f := by
  let Q := Int.castRingHom ℝ
  let h := f.map Q
  have hd : h.natDegree ≤ f.natDegree := natDegree_map_le
  refine ⟨P.resultant f 3 f.natDegree,?_⟩
  change Q (P.resultant f 3 f.natDegree)=_
  rw [← resultant_map_map,real_factorization]
  change ((X-C g.L)*(X-C g.M)*(X-C g.N)).resultant h 3 f.natDegree=_
  have left := resultant_mul_left (X-C g.L) (X-C g.M) h f.natDegree hd
  have right := resultant_mul_left ((X-C g.L)*(X-C g.M)) (X-C g.N) h f.natDegree hd
  have ld : ((X-C g.L)*(X-C g.M)).natDegree=2 := by compute_degree!
  simp [ld,hd] at left right
  rw [right,left]
  simp only [h,Q,show Int.castRingHom ℝ=algebraMap ℤ ℝ by rfl,eval_map_algebraMap]

/-- An elementary consequence of the integral resultant gives a lower bound
for the product of the three absolute values of a nonzero evaluation. -/
theorem integer_gap (g : Roots) (f : ℤ[X]) (h : aeval g.L f≠0) :
    1 ≤ |aeval g.L f| * |aeval g.M f| * |aeval g.N f| := by
  obtain ⟨z,hz⟩ := conjugate_norm g f
  have hm : aeval g.M f≠0 := fun e => h (transfer_root g.rootM e g.L g.rootL)
  have hn : aeval g.N f≠0 := fun e => h (transfer_root g.rootN e g.L g.rootL)
  have nz : z≠0 := by
    intro eq; rw [eq,Int.cast_zero] at hz
    exact (mul_ne_zero (mul_ne_zero h hm) hn) hz.symm
  have oz : (1:ℤ) ≤ |z| := by have := abs_pos.mpr nz; omega
  rw [← abs_mul,← abs_mul,← hz]
  exact_mod_cast oz

end Barker065026
