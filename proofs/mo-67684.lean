import OMAStatements.S_mo_67684

open OMA.S_mo_67684 Set Metric Filter Topology

variable {X : Type*} [MetricSpace X] {c : ℝ → X} {T L : ℝ}

private def Stable (c : ℝ → X) (T t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ → X, f 0 = c 0 →
    Speed f 1 → dist (f T) (c T) < δ → dist (f t) (c t) < ε

private lemma speedOne {f : ℝ → X} (h : Speed f 1) (s t : ℝ) :
    dist (f s) (f t) ≤ |s - t| := by
  simpa only [one_mul] using h s t

private lemma uniformStability (ht : T < L) (hc : Normal c T L)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, Stable c T t) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ → X, f 0 = c 0 → Speed f 1 →
      dist (f T) (c T) < δ → ∀ t ∈ Icc (0 : ℝ) T, dist (f t) (c t) < ε := by
  let P := fun A : Set ℝ => ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ → X, f 0 = c 0 → Speed f 1 →
    dist (f T) (c T) < δ → ∀ t ∈ A, dist (f t) (c t) < ε
  refine (isCompact_Icc (a := (0 : ℝ)) (b := T)).induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ _ _ _ _ h => h.elim⟩
  · rintro A B h ⟨δ, hd, k⟩
    exact ⟨δ, hd, fun f a b d t ht' => k f a b d t (h ht')⟩
  · rintro A B ⟨δ, hd, k⟩ ⟨η, hi, m⟩
    refine ⟨min δ η, lt_min hd hi, ?_⟩
    intro f a b d t h
    rcases h with e | e
    · exact k f a b (lt_min_iff.mp d).1 t e
    · exact m f a b (lt_min_iff.mp d).2 t e
  · intro t h
    obtain ⟨δ, hd, k⟩ := hs t h (ε/3) (by linarith)
    refine ⟨ball t (ε/3) ∩ Icc 0 T, by rw [inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds t (by linarith)),
      δ, hd, ?_⟩
    intro f a b d s h'
    have g := mem_ball.mp h'.1
    rw [Real.dist_eq] at g
    have j := hc.1 s ⟨h'.2.1, h'.2.2.trans ht.le⟩ t ⟨h.1, h.2.trans ht.le⟩
    linarith only [g, k f a b d, j, speedOne b s t, dist_triangle4_right (f s) (c s) (f t) (c t)]

private lemma forwardCut (tr : Travel X) (hp : 0 < T) (ht : T < L) (hc : Normal c T L)
    (cut : ∀ S ∈ Ioc T L, dist (c 0) (c S) < S) :
    LocalCut c T L ∨ OtherSegment c T := by
  by_cases alt : OtherSegment c T
  · exact Or.inr alt
  have hs : ∀ t ∈ Icc (0 : ℝ) T, Stable c T t := by
    unfold OtherSegment at alt
    push Not at alt
    intro t h ε he
    obtain ⟨δ, hd, k⟩ := alt t h ε he
    exact ⟨δ, hd, k⟩
  left
  intro ε he
  obtain ⟨δ, hd, k⟩ := uniformStability ht hc hs ε he
  obtain ⟨S, hS, hu⟩ := exists_between (show T < min L (min (T+ε/2) (T+δ/2)) by
    exact lt_min ht (lt_min (by linarith) (by linarith)))
  obtain ⟨sl, se, sd⟩ := (show S < L ∧ S < T+ε/2 ∧ S < T+δ/2 by
    simpa only [lt_min_iff] using hu)
  obtain ⟨f, hf⟩ := tr _ _ S (cut S ⟨hS, sl.le⟩)
  have hf1 : Speed f 1 := by
    obtain ⟨l, _, hl, h⟩ := hf.2.2
    intro s t
    exact (h s t).trans (mul_le_mul_of_nonneg_right hl.le (abs_nonneg _))
  have bound : ∀ t ∈ Icc (0 : ℝ) S, dist (f t) (c t) ≤ 2 * (S - t) := by
    intro t h
    have b := speedOne hf1 t S
    rw [hf.2.1, abs_of_nonpos (sub_nonpos.mpr h.2)] at b
    have g := hc.1 S ⟨by linarith, sl.le⟩ t ⟨h.1, h.2.trans sl.le⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)] at g
    linarith only [dist_triangle (f t) (c S) (c t), b, g]
  refine ⟨S, ⟨hS, sl.le⟩, by linarith, f, hf, ?_⟩
  intro s h
  by_cases hst : s ≤ T
  · exact k f hf.1 hf1 (by linarith [bound T ⟨hp.le, hS.le⟩]) s ⟨h.1, hst⟩
  · linarith [bound s h]

-- A quantitative form of uniqueness, using just one compact normal ball.
private lemma localGap (a b z : X) (u w r ε : ℝ) (hu : u < r) (he : 0 < ε)
    (cp : IsCompact (closedBall a r))
    (unique : ∀ x, dist x a ≤ u → w ≤ dist x b → x = z) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, dist x a < u + η → w ≤ dist x b → dist x z < ε := by
  let K := closedBall a r ∩ {x | w ≤ dist x b} ∩ {x | ε ≤ dist x z}
  have compact : IsCompact K :=
    (cp.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases ne : K.Nonempty
  · obtain ⟨y, hy, hm⟩ := compact.exists_isMinOn ne
      (show ContinuousOn (fun x => dist x a) K from
        (continuous_id.dist continuous_const).continuousOn)
    have d : u < dist y a := by
      by_contra! bad
      have e : ε ≤ dist y z := hy.2
      rw [unique y bad hy.1.2, dist_self] at e
      exact (not_le.mpr he) e
    refine ⟨min (r - u) (dist y a - u), lt_min (by linarith) (by linarith), ?_⟩
    intro x h₁ h₂
    by_contra! h₃
    have hxr := min_le_left (r - u) (dist y a - u)
    have hx : x ∈ K := ⟨⟨mem_closedBall.mpr (by linarith), h₂⟩, h₃⟩
    have l : dist y a ≤ dist x a := hm hx
    linarith [min_le_right (r - u) (dist y a - u)]
  · refine ⟨r - u, by linarith, ?_⟩
    intro x h₁ h₂
    by_contra! h₃
    exact ne ⟨x, ⟨mem_closedBall.mpr (by linarith), h₂⟩, h₃⟩

private lemma stabilityOfExtension (hp : 0 < T) (hc : Normal c T L) {S : ℝ}
    (hs : S ∈ Ioc T L) (hm : S ≤ dist (c 0) (c S)) :
    ∀ t ∈ Icc (0 : ℝ) T, Stable c T t := by
  obtain ⟨hL, r, hr, normal⟩ := hc
  obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hr (sub_pos.mpr hs.1))
  obtain ⟨vr, vs⟩ := lt_min_iff.mp hv'
  have last : Stable c T T := fun ε he => ⟨ε, he, fun _ _ _ e => e⟩
  have step : ∀ t ∈ Icc (0 : ℝ) T, Stable c T t →
      ∀ s ∈ Icc (0 : ℝ) t, t - s ≤ v → Stable c T s := by
    intro t ht stable s h g ε he
    have tv : t + v ≤ S := by linarith [ht.2]
    have hn := ((normal t ht).2 v hv vr (tv.trans hs.2)).2 s h.1 h.2 (g.trans_lt vr)
    obtain ⟨η, heη, gap⟩ := localGap (c t) (c (t + v)) (c s) (t - s) (t + v - s)
      r ε (g.trans_lt vr) he (normal t ht).1 hn
    obtain ⟨δ, hd, k⟩ := stable η heη
    refine ⟨δ, hd, ?_⟩
    intro f h0 h1 hT
    apply gap
    · have a := speedOne h1 s t
      rw [abs_of_nonpos (sub_nonpos.mpr h.2)] at a
      linarith only [dist_triangle (f s) (f t) (c t), k f h0 h1 hT, a]
    · have a := speedOne h1 0 s
      rw [h0, zero_sub, abs_neg, abs_of_nonneg h.1] at a
      have b := hL (t + v) ⟨by linarith [ht.1], tv.trans hs.2⟩ S ⟨by linarith [hs.1], hs.2⟩
      rw [abs_of_nonpos (sub_nonpos.mpr tv)] at b
      linarith only [hm, a, b, dist_triangle4 (c 0) (f s) (c (t + v)) (c S)]
  have many : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T, T - s ≤ (n : ℝ) * v → Stable c T s := by
    intro n
    induction n with
    | zero =>
      intro s h d
      have e : s = T := by simp only [Nat.cast_zero, zero_mul] at d; linarith [h.2]
      exact e.symm ▸ last
    | succ n ih =>
      intro s h d
      rw [Nat.cast_succ, add_mul, one_mul] at d
      by_cases near : T - s ≤ v
      · exact step T ⟨hp.le, le_rfl⟩ last s h near
      · have h' : s + v ∈ Icc (0 : ℝ) T := ⟨by linarith [h.1], by linarith⟩
        exact step (s + v) h' (ih _ h' (by linarith)) s ⟨h.1, by linarith⟩ (by linarith)
  obtain ⟨n, h⟩ := exists_nat_gt (T / v)
  intro t ht
  exact many n t ht (by linarith [ht.1, (div_lt_iff₀ hv).mp h])

theorem OMA.solution : type_of% @OMA.S_mo_67684.main := by
  intro X inst tr c T L hp ht hc _
  refine ⟨forwardCut tr hp ht hc, ?_⟩
  intro alt S hs
  by_contra! hm
  rcases alt with short | ⟨t, h, ε, he, far⟩
  · obtain ⟨U, hu, hus, f, ⟨h0, hU, k, _, hk, h⟩, _⟩ := short (S - T) (sub_pos.mpr hs.1)
    have pos : 0 < U := hp.trans hu.1
    have a := h 0 U
    rw [h0, hU, zero_sub, abs_neg, abs_of_pos pos] at a
    have b := hc.1 U ⟨pos.le, hu.2⟩ S ⟨hp.le.trans hs.1.le, hs.2⟩
    rw [abs_of_nonpos (show U - S ≤ 0 by linarith)] at b
    linarith only [hm, a, b, dist_triangle (c 0) (c U) (c S), mul_lt_mul_of_pos_right hk pos]
  · obtain ⟨δ, hd, k⟩ := stabilityOfExtension hp hc hs hm t h ε he
    obtain ⟨f, a, b, d, e⟩ := far δ hd
    exact e.not_gt (k f a b d)
