import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-426398.lean#L1144-L1149 (via LTS Wiki)
private lemma forall₂_append_aux {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- The only available prime in [1203, 1215) is 1213. If present,
move its prime power into the fixed prefix, preserving the product. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2.H1 := by
  intro branches xs ys data
  rcases data with ⟨fixed, tail, len⟩
  rcases ys with _ | ⟨⟨p, e⟩, ys⟩
  · contradiction
  simp only [List.foldr_cons] at tail
  obtain ⟨low, two, hp, odd, he, rest⟩ := tail
  change 1203 ≤ p at low
  change Nat.Prime p at hp
  by_cases later : 1215 ≤ p
  · exact branches.2 xs ((p,e) :: ys) ⟨fixed, ⟨later, two, hp, odd, he, rest⟩, len⟩
  have check : ∀ i : Fin 12, Nat.Prime (i.val + 1203) → i.val + 1203 = 1213 := by
    decide +kernel
  have ep : p = 1213 := by
    have test := check ⟨p - 1203, by omega⟩
    simp only [Nat.sub_add_cancel low] at test
    exact test hp
  subst p
  have extended := forall₂_append_aux fixed (l₂ := [(1213,1,false)]) (r₂ := [(1213,e)])
    (.cons ⟨hp, rfl, he, by simp⟩ .nil)
  have shorter : ys.length = 2 := by simpa using len
  have result := branches.1 (xs ++ [(1213,e)]) ys ⟨extended, rest, shorter⟩
  simp only [List.append_assoc, List.singleton_append] at result
  exact result
