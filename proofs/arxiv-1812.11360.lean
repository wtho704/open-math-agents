import OMAStatements.S_arxiv_1812_11360

/-!
The square parities determine the lower cycle signs once the rung and upper cycle
signs are chosen. Each early pair of squares needs at most one negative edge.
The last three squares need at most two, including the parity of the upper cycle.
-/

namespace OMA.OddPrism

abbrev Col (k : ℕ) := Fin (2 * k + 3)
abbrev Bit := ZMod 2

private abbrev nextCol {k : ℕ} (i : Col k) : Col k := i + (1 : Col k)

private def early {k : ℕ} (j : Fin k) (i : Fin 2) : Col k :=
  Fin.castAdd 3 (finCongr (Nat.mul_comm k 2) (finProdFinEquiv (j, i)))

private def finalCol (k : ℕ) (i : Fin 3) : Col k :=
  Fin.natAdd (2 * k) i

private lemma early_val {k : ℕ} (j : Fin k) (i : Fin 2) :
    (early j i).val = j.val * 2 + i.val := by
  change i.val + 2 * j.val = j.val * 2 + i.val
  omega

private lemma finalCol_val (k : ℕ) (i : Fin 3) :
    (finalCol k i).val = 2 * k + i.val := rfl

private lemma next_val {k : ℕ} (i : Col k) (hi : i.val + 1 < 2 * k + 3) :
    (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hi]

private lemma sum_blocks {k : ℕ} (f : Col k → ℕ) :
    (∑ i, f i) = (∑ j : Fin k, (f (early j 0) + f (early j 1))) +
      (f (finalCol k 0) + f (finalCol k 1) + f (finalCol k 2)) := by
  let e : (Fin k × Fin 2) ⊕ Fin 3 ≃ Col k :=
    (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2)))
      (Equiv.refl (Fin 3))).trans finSumFinEquiv
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [e, early, finalCol, Fin.sum_univ_two, Fin.sum_univ_three, add_assoc]

private def pairRung (a b : Bit) : Bit := if a = 1 ∧ b = 1 then 1 else 0

private def tripleRung (a b c : Bit) : Bit := if a = 1 ∧ b = 1 ∧ c = 1 then 1 else 0

private def triplePivot (a b c : Bit) : Fin 3 :=
  if a + tripleRung a b c = 1 then 0 else if b + tripleRung a b c = 1 then 1 else 2

private lemma pair_cost : ∀ a b : Bit,
    (a + pairRung a b).val + ((pairRung a b).val + (b + pairRung a b).val) ≤ 1 := by
  decide

private lemma triple_cost : ∀ a b c parity : Bit,
    let r := tripleRung a b c
    let t (i : Fin 3) := if i = triplePivot a b c then parity else 0
    ((t 0).val + (t 0 + a + r).val) +
      (r.val + (t 1).val + (t 1 + b + r).val) +
      ((t 2).val + (t 2 + c).val) ≤ 2 := by
  decide

private def signCount {k : ℕ} (rung top mismatch : Col k → Bit) (i : Col k) : ℕ :=
  (rung i).val + (top i).val + (top i + mismatch i + rung i + rung (nextCol (k := k) i)).val

/-- Use one negative edge per early pair and at most two in the final block. -/
private lemma exists_bounded_signs (k : ℕ) (mismatch : Col k → Bit) (parity : Bit) :
    ∃ (rung top : Col k → Bit), (∑ i : Col k, top i) = parity ∧
      (∑ i : Col k, signCount (k := k) rung top mismatch i) ≤ k + 2 := by
  let a := mismatch (finalCol k 0)
  let b := mismatch (finalCol k 1)
  let c := mismatch (finalCol k 2)
  let r := tripleRung a b c
  let p := triplePivot a b c
  let rung (i : Col k) : Bit :=
    if i.val % 2 = 0 then 0
    else if h : i.val / 2 < k then
      pairRung (mismatch (early ⟨i.val / 2, h⟩ 0)) (mismatch (early ⟨i.val / 2, h⟩ 1))
    else r
  let top (i : Col k) : Bit := if i = finalCol k p then parity else 0
  refine ⟨rung, top, by simp [top], ?_⟩
  have wr_even (i : Col k) (hi : i.val % 2 = 0) : rung i = 0 := by simp [rung, hi]
  have wr0 (j : Fin k) : rung (early j 0) = 0 := wr_even _ (by simp [early_val])
  have wr1 (j : Fin k) :
      rung (early j 1) = pairRung (mismatch (early j 0)) (mismatch (early j 1)) := by
    have he : (early j 1).val / 2 = j.val := by simp [early_val]; omega
    have ho : (early j 1).val % 2 ≠ 0 := by simp [early_val]
    simp only [rung, if_neg ho]
    have h : (early j 1).val / 2 < k := he ▸ j.isLt
    rw [dif_pos h]
    have hj : (⟨(early j 1).val / 2, h⟩ : Fin k) = j := Fin.ext he
    rw [hj]
  have wrR0 : rung (finalCol k 0) = 0 := wr_even _ (by simp [finalCol_val])
  have wrR1 : rung (finalCol k 1) = r := by
    have ho : (finalCol k 1).val % 2 ≠ 0 := by simp [finalCol_val]
    have he : ¬ (finalCol k 1).val / 2 < k := by simp [finalCol_val]; omega
    simp only [rung, if_neg ho, dif_neg he]
  have wrR2 : rung (finalCol k 2) = 0 := wr_even _ (by simp [finalCol_val])
  have nextE0 (j : Fin k) : early j 0 + 1 = early j 1 := by
    apply Fin.ext
    rw [next_val _ (by simp [early_val]; omega)]
    simp [early_val]
  have wrNextE1 (j : Fin k) : rung (early j 1 + 1) = 0 := by
    apply wr_even
    rw [next_val _ (by simp [early_val]; omega)]
    simp only [early_val, Fin.val_one]
    omega
  have nextR0 : finalCol k 0 + 1 = finalCol k 1 := by
    apply Fin.ext
    rw [next_val _ (by simp [finalCol_val])]
    simp [finalCol_val]
  have nextR1 : finalCol k 1 + 1 = finalCol k 2 := by
    apply Fin.ext
    rw [next_val _ (by simp [finalCol_val])]
    simp [finalCol_val]
  have wrNextR2 : rung (finalCol k 2 + 1) = 0 := by
    apply wr_even
    simp [Fin.val_add, finalCol_val, Nat.add_assoc]
  have topE (j : Fin k) (i : Fin 2) : top (early j i) = 0 := by
    apply if_neg
    intro he
    have hv := congrArg Fin.val he
    simp only [early_val, finalCol_val] at hv
    have := j.isLt
    have := i.isLt
    omega
  have topR (i : Fin 3) : top (finalCol k i) = (if i = p then parity else 0) := by
    simp [top, Fin.ext_iff, finalCol_val]
  let cost := signCount (k := k) rung top mismatch
  have hpair (j : Fin k) : cost (early j 0) + cost (early j 1) ≤ 1 := by
    simpa only [cost, signCount, nextCol, wr0, wr1, nextE0, wrNextE1, topE,
      zero_add, add_zero, ZMod.val_zero]
      using pair_cost (mismatch (early j 0)) (mismatch (early j 1))
  have htriple : cost (finalCol k 0) + cost (finalCol k 1) + cost (finalCol k 2) ≤ 2 := by
    simpa only [cost, signCount, nextCol, wrR0, wrR1, wrR2, wrNextR2, nextR0, nextR1, topR,
      zero_add, add_zero, ZMod.val_zero, a, b, c, r, p] using triple_cost a b c parity
  change (∑ i, cost i) ≤ k + 2
  rw [sum_blocks]
  refine Nat.add_le_add ?_ htriple
  calc
    (∑ j : Fin k, (cost (early j 0) + cost (early j 1))) ≤ ∑ _ : Fin k, (1 : ℕ) :=
      Finset.sum_le_sum (fun j _ => hpair j)
    _ = k := by simp


private lemma bit_double : ∀ a : Bit, a + a = 0 := by decide

private lemma bit_count : ∀ a : Bit, (if a = 1 then (1 : ℕ) else 0) = a.val := by decide

private lemma bit_switch : ∀ old a b : Bit,
    old + a + b = 1 ↔ (old = 1 ↔ (a = 1 ↔ b = 1)) := by decide

/-- An even total edge parity is the change of vertex bits around the cycle. -/
private lemma vertex_bits (k : ℕ) (δ : Col k → Bit) (hδ : (∑ i, δ i) = 0) :
    ∃ x : Col k → Bit, ∀ i : Col k, x i + x (i + 1) = δ i := by
  let partialSum (t : ℕ) : Bit := ∑ j ∈ (Finset.univ.filter (fun j : Col k => j.val < t)), δ j
  have hstep (i : Col k) : partialSum (i.val + 1) = partialSum i.val + δ i := by
    have he : (Finset.univ.filter (fun j : Col k => j.val < i.val + 1)) =
        insert i (Finset.univ.filter (fun j : Col k => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    dsimp [partialSum]
    rw [he, Finset.sum_insert (by simp), add_comm (δ i)]
  have hfull : partialSum (2 * k + 3) = 0 := by
    simpa [partialSum, Finset.filter_true_of_mem (fun _ _ => Fin.isLt _)] using hδ
  have hzero : partialSum 0 = 0 := by simp [partialSum]
  refine ⟨fun i => partialSum i.val, fun i => ?_⟩
  change partialSum i.val + partialSum (i + 1).val = δ i
  by_cases h : i.val + 1 < 2 * k + 3
  · rw [next_val _ h, hstep, ← add_assoc, bit_double, zero_add]
  · have he : i.val + 1 = 2 * k + 3 := by have := i.isLt; omega
    have hi : (i + 1).val = 0 := by
      rw [Fin.val_add, Fin.val_one, he, Nat.mod_self]
    have hs := hstep i
    rw [he, hfull] at hs
    rw [hi, hzero, add_zero]
    calc
      partialSum i.val = (partialSum i.val + δ i) + δ i := by rw [add_assoc, bit_double, add_zero]
      _ = δ i := by rw [← hs, zero_add]

open SimpleGraph OMA.S_arxiv_1812_11360

private def horizontal {k : ℕ} (i : Col k) (l : Fin 2) : Sym2 (Col k × Fin 2) :=
  s((i, l), (i + 1, l))

private def spoke {k : ℕ} (i : Col k) : Sym2 (Col k × Fin 2) :=
  s((i, 0), (i, 1))

private lemma layer_cases (l : Fin 2) : l = 0 ∨ l = 1 := by fin_cases l <;> decide

private theorem switch_bound (k : ℕ) (S : Set (Sym2 (Col k × Fin 2))) :
    ∃ X : Set (Col k × Fin 2), (switch (prism (2 * k + 3)) S X).ncard ≤ k + 2 := by
  classical
  let neg (e : Sym2 (Col k × Fin 2)) : Bit := if e ∈ S then 1 else 0
  let a (i : Col k) := neg (horizontal i 0)
  let b (i : Col k) := neg (horizontal i 1)
  let c (i : Col k) := neg (spoke i)
  let χ (i : Col k) := a i + b i + c i + c (i + 1)
  obtain ⟨w, u, hu, hbound⟩ := exists_bounded_signs k χ (∑ i, a i)
  let delta (i : Col k) := a i + u i
  have hdelta : (∑ i, delta i) = 0 := by
    simp only [delta, Finset.sum_add_distrib, hu, bit_double]
  obtain ⟨x, hx⟩ := vertex_bits k delta hdelta
  let τ (v : Col k × Fin 2) := if v.2 = 0 then x v.1 else x v.1 + c v.1 + w v.1
  let X : Set (Col k × Fin 2) := {v | τ v = 1}
  let lower (i : Col k) := u i + χ i + w i + w (i + 1)
  have top_sign (i : Col k) : neg (horizontal i 0) + τ (i, 0) + τ (i + 1, 0) = u i := by
    change a i + x i + x (i + 1) = u i
    rw [add_assoc, hx]
    simp only [delta, ← add_assoc, bit_double, zero_add]
  have lower_sign (i : Col k) : neg (horizontal i 1) + τ (i, 1) + τ (i + 1, 1) = lower i := by
    simp only [τ, show (1 : Fin 2) ≠ 0 by decide, if_false]
    change b i + (x i + c i + w i) + (x (i + 1) + c (i + 1) + w (i + 1)) = lower i
    calc
      _ = (x i + x (i + 1)) + (b i + c i + c (i + 1)) + w i + w (i + 1) := by ring
      _ = _ := by rw [hx]; dsimp [delta, lower, χ]; ring
  have rung_sign (i : Col k) : neg (spoke i) + τ (i, 0) + τ (i, 1) = w i := by
    simp only [τ, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    change c i + x i + (x i + c i + w i) = w i
    calc
      _ = (c i + c i) + (x i + x i) + w i := by ring
      _ = _ := by simp only [bit_double, zero_add]

  let label (p : Col k × Fin 3) : Sym2 (Col k × Fin 2) :=
    if p.2 = 0 then spoke p.1 else if p.2 = 1 then horizontal p.1 0 else horizontal p.1 1
  let sign (p : Col k × Fin 3) : Bit :=
    if p.2 = 0 then w p.1 else if p.2 = 1 then u p.1 else lower p.1
  let I := Finset.univ.filter (fun p : Col k × Fin 3 => sign p = 1)
  let F := I.image label
  have mem_spoke (i : Col k) (h : neg (spoke i) + τ (i, 0) + τ (i, 1) = 1) :
      spoke i ∈ F := by
    rw [rung_sign] at h
    exact Finset.mem_image.mpr ⟨(i, 0), by simp [I, sign, h], by simp [label]⟩
  have mem_horizontal (i : Col k) (l : Fin 2)
      (h : neg (horizontal i l) + τ (i, l) + τ (i + 1, l) = 1) :
      horizontal i l ∈ F := by
    rcases layer_cases l with rfl | rfl
    · rw [top_sign] at h
      refine Finset.mem_image.mpr ⟨(i, 1), ?_, ?_⟩
      · simp [I, sign, h]
      · simp [label]
    · rw [lower_sign] at h
      refine Finset.mem_image.mpr ⟨(i, 2), ?_, ?_⟩
      · simp [I, sign, h, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]
      · simp [label, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]
  have reversed (p q : Col k × Fin 2) (h : neg s(p, q) + τ p + τ q = 1) :
      neg s(q, p) + τ q + τ p = 1 := by
    rw [Sym2.eq_swap]
    rwa [add_right_comm]
  have cover : switch (prism (2 * k + 3)) S X ⊆ (F : Set (Sym2 (Col k × Fin 2))) := by
    rintro e ⟨he, ⟨i, l⟩, ⟨j, r⟩, rfl, htruth⟩
    change s((i, l), (j, r)) ∈ F
    have hbit : neg s((i, l), (j, r)) + τ (i, l) + τ (j, r) = 1 := by
      apply (bit_switch _ _ _).mpr
      simpa [neg, X, show (0 : Bit) ≠ 1 by decide] using htruth
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj] at he
    rcases he with ⟨hcycle, hl⟩ | ⟨hspoke, hij⟩
    · change l = r at hl
      subst r
      rcases cycleGraph_adj.mp hcycle with hji | hij
      · have hval : i = j + 1 := by
          simpa only [add_comm] using sub_eq_iff_eq_add.mp hji
        subst i
        rw [Sym2.eq_swap]
        exact mem_horizontal j l (reversed _ _ hbit)
      · have hval : j = i + 1 := by
          simpa only [add_comm] using sub_eq_iff_eq_add.mp hij
        subst j
        exact mem_horizontal i l hbit
    · change i = j at hij
      subst j
      have hl : l ≠ r := by simpa only [top_adj] using hspoke
      rcases layer_cases l with rfl | rfl
      · rcases layer_cases r with rfl | rfl
        · exact (hl rfl).elim
        · exact mem_spoke i hbit
      · rcases layer_cases r with rfl | rfl
        · rw [Sym2.eq_swap]
          exact mem_spoke i (reversed _ _ hbit)
        · exact (hl rfl).elim

  refine ⟨X, ?_⟩
  calc
    (switch (prism (2 * k + 3)) S X).ncard ≤ (F : Set (Sym2 (Col k × Fin 2))).ncard :=
      Set.ncard_le_ncard cover (Finset.finite_toSet F)
    _ = F.card := Set.ncard_coe_finset _
    _ ≤ I.card := Finset.card_image_le
    _ = (∑ i : Col k, ((w i).val + (u i).val + (lower i).val)) := by
      rw [Finset.card_filter]
      simp [bit_count, Fintype.sum_prod_type, Fin.sum_univ_three, sign,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    _ ≤ k + 2 := hbound


end OMA.OddPrism


theorem OMA.solution : type_of% @OMA.S_arxiv_1812_11360.main := by
  intro n hn S _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact OMA.OddPrism.switch_bound k S
