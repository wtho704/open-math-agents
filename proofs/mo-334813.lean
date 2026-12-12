import OMAStatements.S_mo_334813

open OMA.S_mo_334813 MeasureTheory Set

namespace ConformalGreen

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {e : ℕ} {G H R : X → X → ℝ} {V : ℝ} {a b : X → ℝ}
  {J : X → X → X → ℝ}

omit [MetricSpace X] in
private theorem compare (h : GreenTests μ V a b G H R J)
    (p q : X) (hpq : p ≠ q) :
    a p * H q p = G p q - mean μ b (G p) +
      ∫ z, errorKernel V a b R p z * H q z ∂μ := by
  have hd (z : X) : errorKernel V a b R p z * H q z =
      (R p z * H q z + a z / V * H q z) - a p * (b z * H q z) := by
    unfold errorKernel
    ring
  have hold := h.oldTest p q hpq
  rw [integral_add (h.finitePair p q hpq) (h.finiteGrad p q hpq), h.newTest p q hpq] at hold
  have hz := h.centered q
  unfold mean at hz
  simp_rw [hd]
  have hint : Integrable (fun z => R p z * H q z + a z / V * H q z) μ :=
    (h.finiteGrad p q hpq).add (h.finiteMass q)
  rw [integral_sub hint
      ((h.finiteNew q).const_mul (a p)),
    integral_add (h.finiteGrad p q hpq) (h.finiteMass q), integral_const_mul, hz]
  linarith

omit [MetricSpace X] [MeasurableSpace X] in
private theorem changeDistance {d d' F : X → X → ℝ} {A c : ℝ}
    (hc : 0 ≤ c) (h : Bound e d F A)
    (hn : ∀ x y, 0 ≤ d' x y) (hd : ∀ x y, d' x y ≤ c * d x y) :
    Bound e d' F (A * c ^ e) := by
  intro x y hxy
  calc
    _ ≤ |F x y| * (c * d x y)^e := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn x y) (hd x y) e) (abs_nonneg _)
    _ = (|F x y| * d x y ^ e) * c ^ e := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h x y hxy) (pow_nonneg hc _)

private theorem action [NullSingletonClass μ] {D : X → X → ℝ} {M K : ℝ}
    (hM : Bound e dist H M) (hm : 0 ≤ M) (hk : Perturbation μ e D K)
    (p q : X) (hpq : p ≠ q) :
    |∫ z, D p z * H q z ∂μ| * dist p q ^ e ≤ M * K := by
  obtain ⟨hi,hl⟩ := hk p q hpq
  have hne : ∀ᵐ z ∂μ, z ≠ q := by simp [ae_iff]
  have he : |∫ z, D p z * H q z ∂μ| ≤ ∫ z, M * (|D p z| / dist q z ^ e) ∂μ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hi.const_mul M)
    filter_upwards [hne] with z hz
    rw [Real.norm_eq_abs, abs_mul, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos (dist_pos.mpr (Ne.symm hz)) e)).2
    rw [mul_assoc, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM q z (Ne.symm hz)) (abs_nonneg _)
  rw [integral_const_mul] at he
  calc
    _ ≤ (M * ∫ z, |D p z| / dist q z ^ e ∂μ) * dist p q ^ e :=
        mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hm

private theorem improve [NullSingletonClass μ] (h : GreenTests μ V a b G H R J)
    {A B K m M : ℝ} (hA : Bound e dist G A) (hH : Bound e dist H M) (hM : 0 ≤ M)
    (hb : ∀ p q, p ≠ q → |mean μ b (G p)| * dist p q ^ e ≤ B)
    (ha : ∀ p, m ≤ a p) (hm : 0 < m)
    (hk : Perturbation μ e (errorKernel V a b R) K) :
    Bound e dist H ((A + B + M * K) / m) := by
  intro q p hqp
  let D := errorKernel V a b R
  let T := ∫ z, D p z * H q z ∂μ
  have hpq := hqp.symm
  have hT : |T| * dist p q ^ e ≤ M * K := action hH hM hk p q hpq
  have hpt : |a p * H q p| ≤ |G p q| + |mean μ b (G p)| + |T| := by
    rw [compare h p q hpq]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  rw [dist_comm q p]
  apply (le_div_iff₀ hm).2
  calc
    _ ≤ (|H q p| * dist p q ^ e) * a p := mul_le_mul_of_nonneg_left (ha p) (by positivity)
    _ = |a p * H q p| * dist p q ^ e := by
      rw [abs_mul, abs_of_pos (hm.trans_le (ha p))]
      ring
    _ ≤ (|G p q| + |mean μ b (G p)| + |T|) * dist p q ^ e :=
      mul_le_mul_of_nonneg_right hpt (by positivity)
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add (hA p q hpq) (hb p q hpq)) hT

end ConformalGreen

open ConformalGreen

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro X _ _ μ _ e _ G
  constructor
  · intro p q hpq T
    refine ⟨(T + 1) / dist p q ^ e - G p q, ?_, ?_⟩
    · rw [add_sub_cancel]
      have hpos := pow_pos (dist_pos.mpr hpq) e
      calc
        T < T + 1 := by linarith
        _ = ((T + 1) / dist p q ^ e) * dist p q ^ e :=
          (div_mul_cancel₀ _ hpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
    · intro x L hL hG hzero
      simp_rw [add_mul (G x _)]
      rw [integral_add hG (hL.const_mul _), integral_const_mul, hzero, mul_zero, add_zero]
  intro V a b H R J h
  refine ⟨compare h, ?_⟩
  intro d' C A B K m hC hd hA hH hb ha hK hKm hk
  have hc : 0 < C := by linarith
  obtain ⟨M,hM⟩ := hH
  have hi : Bound e dist H (M * C ^ e) :=
    changeDistance hc.le hM (fun _ _ => dist_nonneg) (fun p q => by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp (hd p q).1)
  apply changeDistance hc.le _
    (fun p q => (div_nonneg dist_nonneg hc.le).trans (hd p q).1) (fun p q => (hd p q).2)
  intro p q hpq
  let S := {v : ℝ | ∃ i j, i ≠ j ∧ v = |H i j| * dist i j ^ e}
  have hmem : |H p q| * dist p q ^ e ∈ S := ⟨p,q,hpq,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨M * C ^ e, ?_⟩
    rintro _ ⟨i,j,hij,rfl⟩
    exact hi i j hij
  have hsup : Bound e dist H (sSup S) :=
    fun i j hij => le_csSup hbd ⟨i,j,hij,rfl⟩
  have hn : 0 ≤ sSup S := le_trans (by positivity) (le_csSup hbd hmem)
  have hm := hK.trans_lt hKm
  have hnext : sSup S ≤ (A + B + sSup S * K) / m := by
    apply csSup_le ⟨_,hmem⟩
    rintro _ ⟨i,j,hij,rfl⟩
    exact improve h hA hsup hn hb ha hm hk i j hij
  apply (hsup p q hpq).trans
  apply (le_div_iff₀ (sub_pos.mpr hKm)).2
  linarith [(le_div_iff₀ hm).mp hnext]
