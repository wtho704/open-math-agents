import OMAStatements.S_mo_251256

open OMA.S_mo_251256 Filter
open scoped Topology

namespace PolePair

private noncomputable def spectrumD (i : Idx) := Real.exp ((i.1 : ℝ) + i.2)

private theorem diagonal : Diagonal spectrumD := by
  refine ⟨fun i => Real.exp_pos _, fun R => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine (Set.finite_Iic (N,N)).subset ?_
  intro i hi
  change Real.exp ((i.1 : ℝ) + i.2) ≤ R at hi
  have hb := Real.add_one_le_exp ((i.1 : ℝ) + i.2)
  change i.1 ≤ N ∧ i.2 ≤ N
  constructor <;> apply (Nat.cast_le (α := ℝ)).mp <;>
    linarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) i.2]

private noncomputable def den (s : ℂ) := 1 - Complex.exp (-s)

private noncomputable def zetaD : ℂ → ℂ := (den ^ 2)⁻¹

private theorem ana (s : ℂ) : AnalyticAt ℂ den s := by
  unfold den
  fun_prop

private theorem traceD : TraceZeta spectrumD zetaD 0 := by
  refine ⟨fun z => ((ana z).meromorphicAt.pow 2).inv, fun s hs => ?_⟩
  have h : ‖Complex.exp (-s)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]
    exact neg_lt_zero.mpr hs
  have hn : den s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [← he, norm_one] at h
    exact (lt_irrefl _ h)
  refine ⟨((ana s).pow 2).inv (pow_ne_zero 2 hn), ?_⟩
  have g := hasSum_geometric_of_norm_lt_one h
  have g2 := g.mul g (summable_mul_of_summable_norm g.summable.norm g.summable.norm)
  have he : zetaD s = (1 - Complex.exp (-s))⁻¹ * (1 - Complex.exp (-s))⁻¹ := by
    simp [zetaD, den, pow_two]
  rw [he]
  apply g2.congr_fun
  intro i
  simp only [spectrumD, Real.log_exp, Complex.ofReal_add, Complex.ofReal_natCast,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

private theorem doublePole : ∃ z : ℂ, z.im ≠ 0 ∧ meromorphicOrderAt zetaD z = -2 := by
  let z := 2 * (Real.pi : ℂ) * Complex.I
  refine ⟨z, by simp [z, Complex.mul_im, Real.pi_ne_zero], ?_⟩
  have he : Complex.exp (-z) = 1 := by
    rw [Complex.exp_neg, show Complex.exp z = 1 from Complex.exp_two_pi_mul_I, inv_one]
  have hz : den z = 0 := by simp [den, he]
  have hd : HasDerivAt den (0 - Complex.exp (-z) * (-1)) z :=
    (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id' z).neg.cexp)
  have hn : deriv den z ≠ 0 := by rw [hd.deriv, he]; norm_num
  rw [zetaD, meromorphicOrderAt_inv, meromorphicOrderAt_pow (ana z).meromorphicAt,
    (ana z).meromorphicOrderAt_eq, (ana z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hn]
  norm_num

end PolePair

open PolePair

theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  refine ⟨⟨spectrumD, diagonal, zetaD, traceD, doublePole⟩, ?_⟩
  intro Z a hm ha
  constructor
  · intro s hs
    by_contra! h
    exact (not_lt_of_ge (ha s h).meromorphicOrderAt_nonneg) hs
  · intro z
    filter_upwards [(hm z).eventually_analyticAt] with s hs
    exact hs.meromorphicOrderAt_nonneg
