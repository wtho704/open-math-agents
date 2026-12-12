import OMAStatements.S_mo_312273

open OMA.S_mo_312273 Set Filter Topology

-- Follow a line in the direction of increasing absolute value.
private lemma rising {O : Set ℝ} {f g h : ℝ → ℝ} {U A : ℝ}
    (op : IsOpen O) (z : (0 : ℝ) ∈ O) (cf : Continuous f) (f₀ : 0 ≤ f 0)
    (outside : ∀ t ∉ O, f t = 0) (bound : ∀ t ∈ O, f t ≤ U)
    (df : ∀ t ∈ O, HasDerivAt f (g t) t) (dg : ∀ t ∈ O, HasDerivAt g (h t) t)
    (lo : ∀ t ∈ O, -A ≤ h t) (p : 0 < g 0) (ha : 0 < A) :
    (g 0) ^ 2 ≤ 2 * U * A := by
  have grow : ∀ s : ℝ, 0 < s → Ico 0 s ⊆ O →
      g 0 * s - A / 2 * s ^ 2 ≤ f s := by
    intro s hs inside
    have der : ∀ t ∈ Ioo (0 : ℝ) s, 0 ≤ g t - g 0 + A * t := by
      intro t ht
      have sub : Icc 0 t ⊆ O :=
        fun _ hx => inside ⟨hx.1, hx.2.trans_lt ht.2⟩
      obtain ⟨w, hw, e⟩ := exists_hasDerivAt_eq_slope g h ht.1
        (fun x hx => (dg x (sub hx)).continuousAt.continuousWithinAt)
        (fun x hx => dg x (sub (Ioo_subset_Icc_self hx)))
      rw [sub_zero, eq_div_iff ht.1.ne'] at e
      linarith only [e, mul_le_mul_of_nonneg_right (lo w (sub (Ioo_subset_Icc_self hw))) ht.1.le]
    let q := fun t : ℝ => f t - g 0 * t + A / 2 * (t * t)
    have cq : Continuous q := by unfold q; fun_prop
    have dq : ∀ t ∈ Ioo (0 : ℝ) s, HasDerivAt q (g t - g 0 + A * t) t := by
      intro t ht
      have idt : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id _
      have d := ((df t (inside ⟨ht.1.le, ht.2⟩)).fun_sub (idt.const_mul (g 0))).fun_add
        ((idt.fun_mul idt).const_mul (A / 2))
      rw [show g t - g 0 + A * t = g t - g 0 * 1 + (A / 2) * (1 * t + t * 1) by ring]
      exact d
    obtain ⟨w, hw, e⟩ := exists_hasDerivAt_eq_slope q (fun t => g t - g 0 + A*t)
      hs cq.continuousOn dq
    rw [sub_zero, eq_div_iff hs.ne'] at e
    have l := mul_nonneg (der w hw) hs.le
    rw [e] at l
    unfold q at l
    linarith only [l, f₀]
  let r := g 0 / A
  have hr : 0 < r := div_pos p ha
  have ar : r * A = g 0 := div_mul_cancel₀ _ ha.ne'
  have all : Icc 0 r ⊆ O := by
    intro y hy
    by_contra bad
    obtain ⟨s, ⟨⟨a, b⟩, no⟩, low⟩ :=
      (isCompact_Icc.inter_right op.isClosed_compl).exists_isLeast
        (show (Icc 0 r ∩ Oᶜ).Nonempty from ⟨y, hy, bad⟩)
    have pos : 0 < s := a.lt_of_ne (by intro e; exact no (e ▸ z))
    have prior : Ico 0 s ⊆ O := by
      intro t ht
      by_contra nt
      exact ht.2.not_ge (low ⟨⟨ht.1, ht.2.le.trans b⟩, nt⟩)
    have l := grow s pos prior
    rw [outside s no] at l
    have a' : s * A ≤ g 0 := (mul_le_mul_of_nonneg_right b ha.le).trans_eq ar
    linarith only [l, mul_le_mul_of_nonneg_right a' pos.le, mul_pos p pos]
  have l := (grow r hr (Ico_subset_Icc_self.trans all)).trans (bound r (all ⟨hr.le, le_rfl⟩))
  calc
    (g 0) ^ 2 = 2 * (g 0 * r - A / 2 * r ^ 2) * A := by rw [← ar]; ring
    _ ≤ 2 * U * A := by gcongr


private lemma pickSign (a : ℝ) : ∃ c : ℝ, |c| = 1 ∧ c * a = |a| := by
  rcases le_total 0 a with l | l
  · exact ⟨1, abs_one, by simp [abs_of_nonneg l]⟩
  · exact ⟨-1, by simp, by simp [abs_of_nonpos l]⟩

private lemma axis {Ω : Set E} {w : Scalar} {U A : ℝ} (op : IsOpen Ω)
    (cw : Continuous w) (z : ∀ x ∉ Ω, w x = 0) (hu : 0 ≤ U) (ha : 0 < A)
    (ub : ∀ y ∈ Ω, |w y| ≤ U) (j : I)
    (dw : ∀ y ∈ Ω, DifferentiableAt ℝ w y)
    (dd : ∀ y ∈ Ω, DifferentiableAt ℝ (D j w) y)
    (ab : ∀ y ∈ Ω, |D j (D j w) y| ≤ A) (x : E) (hx : x ∈ Ω) :
    |D j w x| ^ 2 ≤ 2 * U * A := by
  by_cases eq : D j w x = 0
  · simp only [eq, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  obtain ⟨c, hc, ec⟩ := pickSign (w x)
  obtain ⟨d, hd, ed⟩ := pickSign (c * D j w x)
  let v : E := d • Pi.single j (1 : ℝ)
  let L := fun t : ℝ => x + t • v
  have lz : L 0 = x := by simp [L]
  have l : Continuous L := by unfold L; fun_prop
  have dl (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  let f := fun t => c * w (L t)
  let g := fun t => c * (d * D j w (L t))
  let h := fun t => c * (d * (d * D j (D j w) (L t)))
  have dg₀ : g 0 = |D j w x| := by
    unfold g
    rw [lz, mul_left_comm, ed, abs_mul, hc, one_mul]
  rw [← dg₀]
  apply rising (O := L ⁻¹' Ω) (f := f) (h := h) (op.preimage l)
    (by simpa [lz] using hx) (continuous_const.mul (cw.comp l)) _ _ _ _ _ _
    (dg₀.symm ▸ abs_pos.mpr eq) ha
  · unfold f
    rw [lz, ec]
    exact abs_nonneg _
  · intro t ht
    simp only [f, z _ ht, mul_zero]
  · intro t ht
    apply (le_abs_self _).trans
    unfold f
    rw [abs_mul, hc, one_mul]
    exact ub _ ht
  · intro t ht
    have m := ((dw _ ht).hasFDerivAt.comp_hasDerivAt t (dl t)).const_mul c
    simpa only [v, map_smul, smul_eq_mul, D, Function.comp_def, f, g] using m
  · intro t ht
    have m := (((dd _ ht).hasFDerivAt.comp_hasDerivAt t (dl t)).const_mul d).const_mul c
    simpa only [v, map_smul, smul_eq_mul, Function.comp_def, D, g, h] using m
  · intro t ht
    have l' : |h t| ≤ A := by
      simp only [h, abs_mul, hc, hd, one_mul]
      exact ab _ ht
    exact (abs_le.mp l').1

-- Differentiate divergence in the interior. Each component has one
-- pure second derivative equal to a mixed derivative up to sign.
private lemma pureBound {Ω : Set E} {u f : Field} {p : ℝ → Scalar} {t : ℝ}
    (op : IsOpen Ω) (flow : Flow Ω u f p t) {U B R K : ℝ}
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hk : 0 ≤ K)
    (ub : ∀ i, ∀ x ∈ Ω, |u i t x| ≤ U)
    (mix : ∀ i j k, j ≠ k → ∀ x ∈ Ω, |D j (D k (u i t)) x| ≤ B)
    (res : ∀ i, ∀ x ∈ Ω, |residual u f p t i x| ≤ R)
    (grad : ∀ i j, ∀ x ∈ Ω, |D j (u i t) x| ≤ K) :
    ∀ i j, ∀ x ∈ Ω, |D j (D j (u i t)) x| ≤ B + R + 2 * U * K := by
  intro i j x hx
  have div : ∀ l, D l (D 0 (u 0 t)) x + D l (D 1 (u 1 t)) x = 0 := by
    have eq : (fun y => D 0 (u 0 t) y + D 1 (u 1 t) y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [op.mem_nhds hx] with y hy
      exact flow.2.2.1 y hy
    have e := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_add ((flow.2.1 x hx 0).2.1 0) ((flow.2.1 x hx 1).2.1 1)] at e
    intro l
    have m := congrArg (fun F : E →L[ℝ] ℝ => F (Pi.single l 1)) e
    simpa [D] using m
  have diag : |D i (D i (u i t)) x| ≤ B := by
    fin_cases i
    · have a := div 0
      change |D 0 (D 0 (u 0 t)) x| ≤ B
      rw [eq_neg_of_add_eq_zero_left a, abs_neg]
      exact mix 1 0 1 (by decide) x hx
    · have a := (add_comm _ _).trans (div 1)
      change |D 1 (D 1 (u 1 t)) x| ≤ B
      rw [eq_neg_of_add_eq_zero_left a, abs_neg]
      exact mix 0 1 0 (by decide) x hx
  have adv (k : I) : |u k t x * D k (u i t) x| ≤ U * K := by
    rw [abs_mul]
    exact mul_le_mul (ub k x hx) (grad i k x hx) (abs_nonneg _) hu
  have lap : |D 0 (D 0 (u i t)) x + D 1 (D 1 (u i t)) x| ≤ R + 2 * U * K := by
    rw [flow.2.2.2 x hx i]
    refine (abs_add_le _ _).trans ?_
    have c := (abs_add_le _ _).trans (add_le_add (res i x hx) (adv 0))
    linarith only [c, adv 1]
  have both (a b : ℝ) (l : |a + b| ≤ R + 2 * U * K) (d : |a| ≤ B) :
      |a| ≤ B + R + 2 * U * K ∧ |b| ≤ B + R + 2 * U * K := by
    constructor
    · linarith [mul_nonneg hu hk]
    · rw [abs_le] at l d ⊢
      constructor <;> linarith only [l, d]
  fin_cases i <;> fin_cases j
  · exact (both _ _ lap diag).1
  · exact (both _ _ lap diag).2
  · rw [add_comm] at lap
    exact (both _ _ lap diag).2
  · rw [add_comm] at lap
    exact (both _ _ lap diag).1

theorem OMA.solution : type_of% @OMA.S_mo_312273.main := by
  intro Ω op _ ne u f p t flow U hu ub
  have landau : ∀ A : ℝ, 0 < A → (∀ i j, ∀ x ∈ Ω, |D j (D j (u i t)) x| ≤ A) →
      ∀ a ∈ Values Ω u t, a ^ 2 ≤ 2 * U * A := by
    rintro A ha ab _ ⟨i, j, x, hx, rfl⟩
    exact axis op (flow.1 i).1 (flow.1 i).2 hu ha (ub i) j
      (fun y hy => (flow.2.1 y hy i).1) (fun y hy => (flow.2.1 y hy i).2.1 j) (ab i j) x hx
  refine ⟨landau, ?_⟩
  intro bd B R hb hr mix res
  let K := sSup (Values Ω u t)
  have grad : ∀ i j, ∀ x ∈ Ω, |D j (u i t) x| ≤ K :=
    fun i j x hx => le_csSup bd ⟨i, j, x, hx, rfl⟩
  obtain ⟨y, hy⟩ := ne
  have hk := (abs_nonneg _).trans (grad 0 0 y hy)
  let A := B + R + 2 * U * K
  have ha : 0 < A := by unfold A; positivity
  have c := landau A ha (pureBound op flow hu hr hk ub mix res grad)
  have k : K ≤ Real.sqrt (2 * U * A) :=
    csSup_le ⟨_, 0, 0, y, hy, rfl⟩ (fun a h => Real.le_sqrt_of_sq_le (c a h))
  have sq := (pow_le_pow_left₀ hk k 2).trans_eq (Real.sq_sqrt (by positivity : 0 ≤ 2 * U * A))
  change K ≤ _
  rw [← sub_le_iff_le_add']
  apply Real.le_sqrt_of_sq_le
  unfold A at sq
  linarith only [sq]
