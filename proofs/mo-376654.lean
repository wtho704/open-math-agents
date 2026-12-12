import OMAStatements.S_mo_376654

open OMA.S_mo_376654
open scoped RealInnerProductSpace

private theorem square_second {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ℝ → V) (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun x => ‖f x‖ ^ 2)) 0 =
      2 * (⟪f 0, deriv (deriv f) 0⟫ + ‖deriv f 0‖ ^ 2) := by
  have hd := hf.differentiable (by norm_num)
  have h₂ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1) (f := f)).mp (hf.of_le (by norm_num)) |>.2.2
  have first : deriv (fun x => ‖f x‖ ^ 2) = fun t => 2 * ⟪f t, deriv f t⟫ :=
    funext fun t => (hd t).hasDerivAt.norm_sq.deriv
  rw [first]
  have h := ((hd 0).hasDerivAt.inner ℝ
    (h₂.differentiable (by norm_num) 0).hasDerivAt).const_mul 2
  simpa only [real_inner_self_eq_norm_sq] using h.deriv

private theorem square_lap {k : ℕ} (F : Fin 2 → ℝ → Components k)
    (T : Components k) (hf : ∀ i, ContDiff ℝ 2 (F i) ∧ F i 0 = T) :
    2 * ⟪T, lap F⟫ = lapSq F - 2 * gradSq F := by
  unfold lap lapSq gradSq
  rw [inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [square_second (F i) (hf i).1, (hf i).2]
  ring

private theorem norm_step {k : ℕ} (r R : ℝ) (T P L q : Components k)
    (he : P = L - r • T + q) : NormEvolution k r R T P L q := by
  intro F b w hf hl hb hdb hw hdw
  have h := square_lap F T hf
  rw [hl] at h
  refine ⟨h, ⟨fun e => by linarith only [h, e], fun e => by linarith only [h, e]⟩, ?_⟩
  have ht := (hdb.pow k).mul hdw.norm_sq
  simp only [Pi.pow_apply, hb, hw, one_pow, mul_one, one_mul] at ht
  have eq : lapSq F - 2 * gradSq F - ((k : ℝ)+2)*r*‖T‖^2 +
      ⟪T, (2 : ℝ) • q + ((k : ℝ)*R) • T⟫ =
      (k : ℝ) * (R - r) * ‖T‖^2 + 2 * ⟪T, P⟫ := by
    simp only [he, inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [h]
  rw [eq]
  exact ht

-- Work first with ∇ʲΔR. This way the space commutator is used just once.
private theorem time_error
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (D : ∀ i, E i →ₗ[ℝ] E (i+1)) (P : ∀ i, E i →ₗ[ℝ] E i)
    (T S : ∀ i, E i) (Q : ∀ i, Submodule ℝ (E i)) (r : ℝ)
    (hT : ∀ i, T (i+1) = D i (T i)) (hS : ∀ i, S (i+1) = D i (S i))
    (hD : ∀ i, ∀ v ∈ Q i, D i v ∈ Q (i+1))
    (h0 : P 0 (T 0) - S 0 + r • T 0 ∈ Q 0)
    (hp : ∀ i, P (i+1) (T (i+1)) - D i (P i (T i)) ∈ Q (i+1)) :
    ∀ i, P i (T i) - S i + r • T i ∈ Q i := by
  intro i
  induction i with
  | zero => exact h0
  | succ j ih =>
    have he := (Q (j+1)).add_mem (hp j) (hD j _ ih)
    rw [map_add, map_sub, map_smul, ← hT j, ← hS j] at he
    convert he using 1
    abel

theorem OMA.solution : type_of% @OMA.S_mo_376654.main := by
  intro E _ _ D P L T S Q r hS0 hT hS hD h0 hp hL j
  rw [← hS0] at h0
  have he := time_error D P T S Q r hT hS hD h0 hp j
  refine ⟨_, (Q j).add_mem he (hL j), by abel, ?_⟩
  intro A R
  apply norm_step
  simp only [map_add, map_sub, map_smul]
  abel
