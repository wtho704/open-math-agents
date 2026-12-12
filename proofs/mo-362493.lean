import OMAStatements.S_mo_362493

open OMA.S_mo_362493 MeasureTheory Filter Set
open scoped ContDiff

-- Realize infinitely many disjoint copies of one fixed smooth function.
private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

private noncomputable def pktCenter (i : ℕ) : ℝ := (i : ℝ) + 1/2
private noncomputable def wave (i : ℕ) (x : ℝ) : ℝ := bump (x - pktCenter i)

private theorem waveSmooth (i : ℕ) : ContDiff ℝ ∞ (wave i) :=
  bump.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem waveSupp (i : ℕ) : HasCompactSupport (wave i) :=
  bump.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (pktCenter i))

private theorem waveDeriv (i : ℕ) (x : ℝ) :
    deriv (wave i) x = deriv bump (x - pktCenter i) := by
  have hd : Differentiable ℝ bump :=
    (show ContDiff ℝ ∞ bump from bump.contDiff).differentiable (by simp)
  have K := (hd (x - pktCenter i)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (pktCenter i))
  change deriv (fun t => bump (t - pktCenter i)) x = _
  simpa only [Function.comp_def, mul_one] using K.deriv

private noncomputable def packet (i : ℕ) : W :=
  let hf : MemLp (wave i) 1 volume :=
    (waveSmooth i).continuous.memLp_of_hasCompactSupport (waveSupp i)
  let hd : MemLp (deriv (wave i)) 1 volume :=
    ((waveSmooth i).continuous_deriv (by simp)).memLp_of_hasCompactSupport (waveSupp i).deriv
  ⟨(hf.toLp _ , hd.toLp _), by
    apply (Submodule.le_topologicalClosure (Submodule.span ℝ testGraph))
    apply Submodule.subset_span
    exact ⟨wave i, waveSmooth i, waveSupp i, hf.coeFn_toLp, hd.coeFn_toLp⟩⟩

private theorem pkt (i : ℕ) : ((packet i).val.1 : ℝ → ℝ) =ᵐ[volume] wave i :=
  MemLp.coeFn_toLp ((waveSmooth i).continuous.memLp_of_hasCompactSupport (waveSupp i))

private theorem pktD (i : ℕ) :
    ((packet i).val.2 : ℝ → ℝ) =ᵐ[volume] deriv (wave i) :=
  MemLp.coeFn_toLp (((waveSmooth i).continuous_deriv (by simp)).memLp_of_hasCompactSupport (waveSupp i).deriv)

private theorem shiftNorm (f g : L) (s : ℝ) (h : ∀ᵐ x, f x = g (x-s)) :
    ‖f‖ = ‖g‖ := by
  have mp := measurePreserving_sub_right (volume : Measure ℝ) s
  have e : f = Lp.compMeasurePreserving _ mp g :=
    Lp.ext (EventuallyEq.trans (f := (f : ℝ → ℝ)) (g := (g : ℝ → ℝ) ∘ fun x => x - s) h
      (Lp.coeFn_compMeasurePreserving g mp).symm)
  rw [e, Lp.norm_compMeasurePreserving]

private theorem pktMass (i : ℕ) : ‖(packet i).val.1‖ = ‖(packet 0).val.1‖ := by
  apply shiftNorm _ _ (i : ℝ)
  have mp := measurePreserving_sub_right (volume : Measure ℝ) (i : ℝ)
  filter_upwards [pkt i, mp.quasiMeasurePreserving.ae (pkt 0)] with x hx he
  change (packet 0).val.1 (x - (i : ℝ)) = _ at he
  rw [hx, he]
  simp only [wave, pktCenter, Nat.cast_zero, zero_add, sub_add_eq_sub_sub]

private theorem pktNorm (i : ℕ) : ‖packet i‖ = ‖packet 0‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, Prod.norm_def, Prod.norm_def, pktMass i]
  congr 1
  apply shiftNorm _ _ (i : ℝ)
  have mp := measurePreserving_sub_right (volume : Measure ℝ) (i : ℝ)
  filter_upwards [pktD i, mp.quasiMeasurePreserving.ae (pktD 0)] with x hx he
  change (packet 0).val.2 (x - (i : ℝ)) = _ at he
  rw [hx, he, waveDeriv, waveDeriv]
  simp only [pktCenter, Nat.cast_zero, zero_add, sub_add_eq_sub_sub]

private theorem wavePeak (i : ℕ) : wave i (pktCenter i) = 1 := by
  apply bump.one_of_mem_closedBall
  simp only [sub_self, Metric.mem_closedBall, dist_self]
  exact bump.rIn_pos.le

private theorem massPos : 0 < ‖(packet 0).val.1‖ := by
  rw [norm_pos_iff]
  intro h
  have q : wave 0 =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    apply (pkt 0).symm.trans
    rw [h]
    exact Lp.coeFn_zero ℝ 1 volume
  have e := ((waveSmooth 0).continuous.ae_eq_iff_eq volume continuous_const).mp q
  have he := congrFun e (pktCenter 0)
  simp [wavePeak] at he

private theorem outside (i : ℕ) (x : ℝ)
    (hx : x ≤ (i : ℝ) ∨ (i : ℝ) + 1 ≤ x) : wave i x = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  change (1:ℝ) / 4 ≤ |x - pktCenter i|
  unfold pktCenter
  rcases hx with h|h
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

-- The first two test functions span a plane. Its punctured parabolic
-- arc from -packet 0 to packet 0 yields an antipodal coincidence.
private noncomputable def arcW (t : ℝ) : W :=
  t • packet 0 + (1-t^2) • packet 1

private theorem arcNonzero (t : ℝ) : arcW t ≠ 0 := by
  intro he
  have z : t • (packet 0).val.1 + (1-t^2) • (packet 1).val.1 = 0 :=
    congrArg (fun u : W => u.val.1) he
  have eq : (fun x => t * wave 0 x + (1-t^2) * wave 1 x) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    have hx := Lp.coeFn_add (t • (packet 0).val.1) ((1-t^2) • (packet 1).val.1)
    rw [z] at hx
    filter_upwards [hx, Lp.coeFn_smul t (packet 0).val.1,
      Lp.coeFn_smul (1-t^2) (packet 1).val.1, pkt 0, pkt 1, Lp.coeFn_zero ℝ 1 volume]
      with x h h₀ h₁ h₂ h₃ h₄
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
    rw [h₄, h₀, h₁, h₂, h₃] at h
    exact h.symm
  have hcont : Continuous (fun x => t * wave 0 x + (1-t^2) * wave 1 x) :=
    (continuous_const.mul (waveSmooth 0).continuous).add
      (continuous_const.mul (waveSmooth 1).continuous)
  have q := (hcont.ae_eq_iff_eq volume continuous_const).mp eq
  have ht := congrFun q (pktCenter 0)
  have hu := congrFun q (pktCenter 1)
  have h₀ : wave 1 (pktCenter 0) = 0 := outside _ _ (Or.inl (by norm_num [pktCenter]))
  have h₁ : wave 0 (pktCenter 1) = 0 := outside _ _ (Or.inr (by norm_num [pktCenter]))
  simp [wavePeak, h₀] at ht
  simp [wavePeak, h₁, ht] at hu

private theorem noRealInjection (F : W → ℝ) (hf : Continuous F) (hi : Function.Injective F) :
    False := by
  let d : ℝ → ℝ := fun t => F (arcW t) - F (-arcW t)
  have hc : Continuous arcW := by unfold arcW; fun_prop
  have hd : Continuous d := (hf.comp hc).sub (hf.comp hc.neg)
  have left : arcW (-1) = -packet 0 := by
    unfold arcW
    rw [neg_one_smul ℝ (packet 0)]
    simp
  have right : arcW 1 = packet 0 := by simp [arcW]
  have he : d (-1) = -d 1 := by simp only [d, left, right, neg_neg, neg_sub]
  have hzero : (0 : ℝ) ∈ d '' Icc (-1) 1 := by
    rcases le_total 0 (d 1) with h | h
    · exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hd.continuousOn
        ⟨by linarith, h⟩
    · exact intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hd.continuousOn
        ⟨h, by linarith⟩
  obtain ⟨t, _, ht⟩ := hzero
  have hh : arcW t = -arcW t := hi (sub_eq_zero.mp ht)
  have ht' : (2 : ℝ) • arcW t = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hh
  exact arcNonzero t ((smul_eq_zero.mp ht').resolve_left (by norm_num))

private theorem noDirac : ¬∃ f : W → H (Measure.dirac 0),
    Continuous f ∧ Function.Injective f := by
  rintro ⟨f, hf, hi⟩
  have iso : Isometry (fun u : H (Measure.dirac 0) => u 0) := by
    apply isometry_iff_dist_eq.mpr
    intro u v
    rw [Lp.dist_def, eLpNorm_dirac _ _ (by norm_num), Pi.sub_apply, dist_eq_norm_sub]
    simp
  exact noRealInjection _ (iso.continuous.comp hf) (iso.injective.comp hi)

-- Opposite corners in a cube with n coordinates have L¹ difference
-- n times the mass. Keep track of the support for the next coordinate.
private def Opp (n : ℕ) (x y : W) : Prop :=
  ‖x.val.1 - y.val.1‖ = (n : ℝ) * ‖(packet 0).val.1‖ ∧
  ∀ᵐ t, (n : ℝ) ≤ t → x.val.1 t = y.val.1 t

private theorem revOpp {n : ℕ} {x y : W} (h : Opp n x y) : Opp n y x := by
  refine ⟨by rw [norm_sub_rev]; exact h.1, ?_⟩
  filter_upwards [h.2] with t ht
  exact fun hh => (ht hh).symm

private theorem extendOpp {n : ℕ} {x y : W} (h : Opp n x y) :
    Opp (n+1) (x + packet n) y := by
  let u := x.val.1 - y.val.1
  let v := (packet n).val.1
  have plus : ‖u + v‖ = ‖u‖ + ‖v‖ := by
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
      ← integral_add (L1.integrable_coeFn u).norm (L1.integrable_coeFn v).norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub x.val.1 y.val.1, h.2, pkt n]
      with t hu hv ht hw
    rw [hu, Pi.add_apply]
    rcases le_total (n : ℝ) t with e | e
    · have hz : u t = 0 := by
        change (x.val.1 - y.val.1) t = 0
        rw [hv, Pi.sub_apply, ht e, sub_self]
      simp [hz]
    · have hz : v t = 0 := hw.trans (outside n t (.inl e))
      simp [hz]
  constructor
  · change ‖x.val.1 + v - y.val.1‖ = _
    rw [show x.val.1 + v - y.val.1 = u + v by unfold u; abel, plus]
    change ‖x.val.1 - y.val.1‖ + ‖(packet n).val.1‖ = _
    rw [h.1, pktMass n, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · filter_upwards [Lp.coeFn_add x.val.1 (packet n).val.1, h.2, pkt n] with t hh ht hw
    intro he
    rw [Nat.cast_add, Nat.cast_one] at he
    change (x.val.1 + (packet n).val.1) t = _
    rw [hh, Pi.add_apply, hw, outside n t (.inr he), add_zero]
    exact ht (by linarith)

-- Induct on the dimension, allowing a sum of translated costs.
-- This avoids any assumptions about a linear extension of an embedding.
private def Quad (q : W → W → ℝ) : Prop :=
  ∀ a b c d, q a d + q c b ≤ q a b + q c d + q a c + q b d

private theorem smallDiag (n : ℕ) (q : W → W → ℝ) (C : ℝ)
    (h0 : ∀ x, q x x = 0) (hq : Quad q)
    (hC : ∀ i, ∀ x, q x (x + packet i) ≤ C) :
    ∃ x y, Opp n x y ∧ q x y ≤ (n : ℝ) * C := by
  induction n generalizing q C with
  | zero =>
    refine ⟨0, 0, ⟨by simp, Eventually.of_forall fun _ _ => rfl⟩, by simp [h0]⟩
  | succ n ih =>
    let v := packet n
    let Q : W → W → ℝ := fun x y => q x y + q (x+v) (y+v)
    have hQ : Quad Q := by
      intro a b c d
      unfold Q
      linarith only [hq a b c d, hq (a+v) (b+v) (c+v) (d+v)]
    have hE : ∀ i, ∀ x, Q x (x + packet i) ≤ C + C := by
      intro i x
      unfold Q
      rw [add_right_comm x (packet i) v]
      exact add_le_add (hC i x) (hC i (x+v))
    obtain ⟨x, y, hd, hs⟩ := ih Q (C + C) (fun z => by simp [Q, h0]) hQ hE
    unfold Q at hs
    have hsum := hq x y (x+v) (y+v)
    have hx : q x (x+v) ≤ C := hC n x
    have hy : q y (y+v) ≤ C := hC n y
    rw [Nat.cast_succ]
    by_cases h : q (x+v) y ≤ (n+1 : ℝ) * C
    · exact ⟨x+v, y, extendOpp hd, h⟩
    · exact ⟨x, y+v, revOpp (extendOpp (revOpp hd)), by linarith only [hs, hsum, hx, hy, h]⟩

private theorem hilbertQuad {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (f : W → K) : Quad (fun x y => ‖f x - f y‖^2) := by
  intro a b c d
  have h := sq_nonneg ‖(f a - f b) - (f c - f d)‖
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right] at h ⊢
  linarith only [h, real_inner_comm (f b) (f c)]

private theorem noEmbedding {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (f : W → K) (a b : ℝ) (ha : 0 < a) (_hb : 0 < b)
    (h : ∀ x y, a * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ b * ‖x - y‖) :
    False := by
  let C := (b * ‖packet 0‖)^2
  have hEdge : ∀ i, ∀ x : W, ‖f x - f (x + packet i)‖ ^ 2 ≤ C := by
    intro i x
    have he := (h x (x + packet i)).2
    rw [show x - (x + packet i) = -packet i by abel, norm_neg, pktNorm] at he
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  let A := a * ‖(packet 0).val.1‖
  have hA : 0 < A := mul_pos ha massPos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / A^2)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by unfold C; positivity) hn
  have hc : C < (n : ℝ) * A^2 := (div_lt_iff₀ (sq_pos_of_pos hA)).mp hn
  obtain ⟨x, y, hd, hs⟩ := smallDiag n _ C (fun z => by simp) (hilbertQuad f) hEdge
  have hv : ‖x.val.1 - y.val.1‖ ≤ ‖x - y‖ := by
    rw [← Submodule.norm_coe, Prod.norm_def]
    exact le_max_left _ _
  rw [hd.1] at hv
  have hh : (n : ℝ) * A ≤ ‖f x - f y‖ := by
    rw [show (n : ℝ) * A = a * ((n : ℝ) * ‖(packet 0).val.1‖) by unfold A; ring]
    exact le_trans (mul_le_mul_of_nonneg_left hv ha.le) (h x y).1
  have hz := (pow_le_pow_left₀ (mul_nonneg hn0.le hA.le) hh 2).trans hs
  nlinarith only [hz, mul_lt_mul_of_pos_left hc hn0]
theorem OMA.solution : type_of% @OMA.S_mo_362493.main := by
  refine ⟨noDirac, ?_⟩
  rintro μ _ ⟨f, a, b, ha, hb, h⟩
  exact noEmbedding f a b ha hb h
