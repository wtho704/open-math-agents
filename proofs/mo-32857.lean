import OMAStatements.S_mo_32857

open OMA.S_mo_32857 Set MeasureTheory Filter Topology

private def negPatch : Set Plane := Ioo (-1 : ℝ) 0 ×ˢ Ioo (0 : ℝ) 1
private def posPatch : Set Plane := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
private def Ω : Set Plane := negPatch ∪ posPatch

private noncomputable def emb (p : Plane) : Space :=
  if p.1 < 0 then (p.1, p.2, 0) else (p.1, 0, p.2)

private noncomputable def normal (p : Plane) : Space :=
  if p.1 < 0 then (0, 0, 1) else (0, 1, 0)

private lemma patchArea : volume Ω = 2 := by
  have dis : Disjoint negPatch posPatch := disjoint_left.mpr
    fun _ h k => h.1.2.not_ge k.1.1.le
  have meas : MeasurableSet posPatch := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  unfold Ω
  rw [measure_union dis meas, Measure.volume_eq_prod]
  unfold negPatch posPatch
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Ioo]

private lemma negForm (a : Plane) (h : a.1 < 0) (t : ℝ) :
    emb a + t • normal a = (a.1, a.2, t) := by
  ext <;> simp [emb, normal, h]

private lemma posForm (a : Plane) (h : 0 ≤ a.1) (t : ℝ) :
    emb a + t • normal a = (a.1, t, a.2) := by
  ext <;> simp [emb, normal, not_lt.mpr h]

private lemma coords : RigidCharts Ω emb normal := by
  intro a ha
  rcases ha with h | h
  · refine ⟨LinearEquiv.refl ℝ _, fun _ => rfl, ?_⟩
    filter_upwards [(show IsOpen negPatch from isOpen_Ioo.prod isOpen_Ioo).mem_nhds h]
      with b hb
    exact negForm _ hb.1.2
  · let Q : Space ≃ₗ[ℝ] Space :=
      (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
    refine ⟨Q, ?_, ?_⟩
    · intro v
      change v.1 ^ 2 + v.2.2 ^ 2 + v.2.1 ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
      ring
    · filter_upwards [(show IsOpen posPatch from isOpen_Ioo.prod isOpen_Ioo).mem_nhds h]
        with b hb
      exact posForm _ hb.1.1.le

private lemma tubeFree : Tube Ω emb normal 1 := by
  intro a _ b _ s t _ _ e
  have left : ∀ (p : Plane) (u : ℝ), (emb p + u • normal p).1 = p.1 := by
    intro p u
    by_cases hp : p.1 < 0
    · rw [negForm p hp]
    · rw [posForm p (le_of_not_gt hp)]
  have same : a.1 = b.1 := (left a s).symm.trans ((congrArg Prod.fst e).trans (left b t))
  rcases lt_or_ge a.1 0 with h | h
  · rw [negForm a h, negForm b (same ▸ h)] at e
    exact ⟨Prod.ext same (congrArg (fun v : Space => v.2.1) e), congrArg (fun v : Space => v.2.2) e⟩
  · rw [posForm a h, posForm b (same ▸ h)] at e
    exact ⟨Prod.ext same (congrArg (fun v : Space => v.2.2) e), congrArg (fun v : Space => v.2.1) e⟩

theorem OMA.solution : type_of% @OMA.S_mo_32857.main := by
  refine ⟨Ω, emb, normal, (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo),
    patchArea, coords, tubeFree, ?_⟩
  rintro L hl ⟨w, unit, lip⟩
  let t := 1 / (2 * (L + 1))
  have ht : 0 < t := by unfold t; positivity
  have et : t * (2 * (L + 1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have st : 0 ≤ t * L := mul_nonneg ht.le hl
  have h₁ : t < 1 := by linarith
  let a : Plane := (-t, t)
  let b : Plane := (t, t)
  have ha : a ∈ Ω := Or.inl ⟨⟨neg_lt_neg h₁, neg_neg_of_pos ht⟩, ht, h₁⟩
  have hb : b ∈ Ω := Or.inr ⟨⟨ht, h₁⟩, ht, h₁⟩
  have delta : OMA.S_mo_32857.sq (w a - w b) = 2 := by
    rcases unit a ha with u | u <;> rcases unit b hb with v | v <;>
      rw [u, v] <;> norm_num [OMA.S_mo_32857.sq, normal, a, b, ht, not_lt.mpr ht.le]
  have small : OMA.S_mo_32857.sq (emb a - emb b) = 6 * t ^ 2 := by
    simp [OMA.S_mo_32857.sq, emb, a, b, ht, not_lt.mpr ht.le]
    ring
  have l := lip a ha b hb
  rw [delta, small] at l
  have le : t * L ≤ 1/2 := by linarith
  have e := mul_le_mul le le st (by norm_num)
  linarith only [l, e]
