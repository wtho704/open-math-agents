import OMAStatements.S_mo_88844

open OMA.S_mo_88844 Metric Set

variable {S M : Type*} [MetricSpace S] [MetricSpace M]

private lemma chooseScale {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    (f : X → Y) (h : Continuous f) :
    ∃ r : Scale → ℝ, (∀ e, 0 < r e) ∧ ∀ e : Scale, ∀ x y,
      dist x y < r e → dist (f x) (f y) ≤ e.val := by
  have un := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h)
  choose r hr H using fun e : Scale => un e.val e.property
  exact ⟨r, hr, fun e x y l => (H e l).le⟩

private lemma closedPass (a b : S → M) (r : Scale → ℝ) (t : Test S M) :
    IsClosed {p | Pass a b r p t} := by
  have src : ∀ i : Label S M, Continuous (fun p : Partners S M => sourcePt p i) := by
    rintro (x | y | z | w)
    · exact continuous_const
    · exact (continuous_apply y).comp continuous_snd
    · exact continuous_const
    · exact continuous_const
  have tgt : ∀ i : Label S M, Continuous (fun p : Partners S M => targetPt a b p i) := by
    rintro (x | y | z | w)
    · exact (continuous_apply x).comp continuous_fst
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have d := (src t.1).dist (src t.2.1)
  have e := (tgt t.1).dist (tgt t.2.1)
  unfold Pass
  simp only [ofPred_and, ofPred_or]
  exact ((isClosed_le continuous_const d).union (isClosed_le e continuous_const)).inter
    ((isClosed_le continuous_const e).union (isClosed_le d continuous_const))

private lemma matched {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    {r : Scale → ℝ} (hr : ∀ e, 0 < r e)
    (h : ∀ x y, ∀ e : Scale, r e ≤ dist x y ∨ dist (f x) (f y) ≤ e.val) :
    Continuous f := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let e : Scale := ⟨ε/2, by linarith⟩
  refine ⟨r e, hr e, ?_⟩
  intro x y l
  exact ((h x y e).resolve_left l.not_ge).trans_lt (show ε/2 < ε by linarith)

private lemma coincide {X : Type*} [MetricSpace X] {x y : X} {r : Scale → ℝ}
    (hr : ∀ e, 0 < r e) (h : ∀ e : Scale, r e ≤ 0 ∨ dist x y ≤ e.val) : x = y := by
  by_contra hn
  have d := dist_pos.mpr hn
  let e : Scale := ⟨dist x y / 2, by linarith⟩
  have l : dist x y ≤ dist x y / 2 := (h e).resolve_left (hr e).not_ge
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_88844.main := by
  intro S M _ _ _ _ a b
  constructor
  · rintro ⟨H, h⟩
    obtain ⟨u, hu, f⟩ := chooseScale H H.continuous
    obtain ⟨v, hv, g⟩ := chooseScale H.symm H.symm.continuous
    let p : Partners S M := (H, H.symm)
    have comm : ∀ i : Label S M, H (sourcePt p i) = targetPt a b p i := by
      rintro (x | y | z | w)
      · rfl
      · exact H.apply_symm_apply y
      · exact (h z).1
      · exact (h w).2
    refine ⟨fun e => min (u e) (v e), fun e => lt_min (hu e) (hv e), ?_⟩
    intro D
    refine ⟨p, ?_⟩
    rintro ⟨i, j, e⟩ _
    unfold Pass
    dsimp only
    rw [← comm i, ← comm j]
    constructor
    · apply or_iff_not_imp_left.mpr
      intro l
      exact f e _ _ ((lt_of_not_ge l).trans_le (min_le_left _ _))
    · apply or_iff_not_imp_left.mpr
      intro l
      simpa only [H.symm_apply_apply] using
        g e (H (sourcePt p i)) (H (sourcePt p j)) ((lt_of_not_ge l).trans_le (min_le_right _ _))
  · rintro ⟨r, hr, test⟩
    have all : ∃ p : Partners S M, ∀ t, Pass a b r p t := by
      let K := fun t => {p | Pass a b r p t}
      have fin : ∀ D : Finset (Test S M), (univ ∩ ⋂ t ∈ D, K t).Nonempty := by
        intro D
        obtain ⟨p, h⟩ := test D
        exact ⟨p, mem_univ p, mem_iInter₂.mpr h⟩
      obtain ⟨p, _, hp⟩ := isCompact_univ.inter_iInter_nonempty K (closedPass a b r) fin
      exact ⟨p, mem_iInter.mp hp⟩
    obtain ⟨p, h⟩ := all
    have F : Continuous p.1 := matched hr (fun x y e => (h (.inl x, .inl y, e)).1)
    have G : Continuous p.2 := matched hr
      (fun x y e => (h (.inr (.inl x), .inr (.inl y), e)).2)
    have A : ∀ i, p.1 (sourcePt p i) = targetPt a b p i := by
      intro i
      apply coincide hr
      intro e
      simpa only [sourcePt, targetPt, dist_self] using (h (.inl (sourcePt p i), i, e)).1
    have B : ∀ i, p.2 (targetPt a b p i) = sourcePt p i := by
      intro i
      apply coincide hr
      intro e
      simpa only [sourcePt, targetPt, dist_self] using (h (.inr (.inl (targetPt a b p i)), i, e)).2
    exact ⟨⟨⟨p.1, p.2, fun x => B (.inl x), fun y => A (.inr (.inl y))⟩, F, G⟩,
      fun z => ⟨A (.inr (.inr (.inl z))), A (.inr (.inr (.inr z)))⟩⟩
