import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1

/- A vertex has at most four neighbours, the two images and their preimages.
   Extend a colouring on a finite set by avoiding those four colours. -/
namespace BinaryObstructions

private lemma avoidFour (a b c d : Fin 9) :
    ∃ k : Fin 9, a ≠ k ∧ b ≠ k ∧ c ≠ k ∧ d ≠ k := by
  let f : Fin 4 → Fin 9 := ![a,b,c,d]
  have hn : ¬ Function.Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    simp at this
  simp only [Function.Surjective, not_forall, not_exists] at hn
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, hk 0, hk 1, hk 2, hk 3⟩

private lemma color {K : Type} [Field K] (r s : K) (hr : r ≠ 0) (hs : s ≠ 0)
    (hr1 : r ≠ 1) (hs1 : s ≠ 1) (S : Finset K) :
    ∃ c : K → Fin 9, ∀ x ∈ S, ∀ y ∈ S, x ≠ 0 → c x = c y →
      y ≠ r * x ∧ y ≠ s * x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨k, h₁, h₂, h₃, h₄⟩ :=
      avoidFour (c (r*a)) (c (s*a)) (c (r⁻¹*a)) (c (s⁻¹*a))
    refine ⟨fun z => if z = a then k else c z, ?_⟩
    intro x hx y hy hx0 hxy
    rcases Finset.mem_insert.mp hx with ex | hxS <;>
      rcases Finset.mem_insert.mp hy with ey | hyS
    · subst x y
      exact ⟨fun h => hr1 (mul_right_cancel₀ hx0 (h.symm.trans (one_mul a).symm)),
             fun h => hs1 (mul_right_cancel₀ hx0 (h.symm.trans (one_mul a).symm))⟩
    · subst x
      have hya : y ≠ a := fun h => ha (h ▸ hyS)
      simp only [if_neg hya] at hxy
      exact ⟨fun h => h₁ ((congrArg c h.symm).trans hxy.symm),
             fun h => h₂ ((congrArg c h.symm).trans hxy.symm)⟩
    · subst y
      have hxa : x ≠ a := fun h => ha (h ▸ hxS)
      simp only [if_neg hxa] at hxy
      constructor
      · intro h
        apply h₃
        rw [h, inv_mul_cancel_left₀ hr]
        exact hxy
      · intro h
        apply h₄
        rw [h, inv_mul_cancel_left₀ hs]
        exact hxy
    · have hxa : x ≠ a := fun h => ha (h ▸ hxS)
      have hya : y ≠ a := fun h => ha (h ▸ hyS)
      exact hc x hxS y hyS hx0 (by simpa only [if_neg hxa, if_neg hya] using hxy)

end BinaryObstructions

theorem OMA.solution : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1.H1 := by
  intro p hp hlarge u h0 h1 _hu hsum _hheight
  let : Fact p.Prime := ⟨hp⟩
  let t : ZMod p := u 2
  have ht : t ≠ 0 := (u 2).ne_zero
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h := hsum {0, 1} (by simp)
    simpa [h0, h1, one_add_one_eq_two] using h
  have ht1 : 1 + t ≠ 0 := by
    have h := hsum {0, 2} (by simp)
    simpa [t, h0] using h
  have ht2 : 2 + t ≠ 0 := by
    have h := hsum Finset.univ (by simp)
    simpa [Fin.sum_univ_succ, h0, h1, t, ← add_assoc, one_add_one_eq_two] using h
  have hr : -(2 : ZMod p) / t ≠ 1 := by
    intro h
    have he := (div_eq_iff ht).mp h
    apply ht2
    linear_combination -he
  have hs : -(1 + t) ≠ 1 := by
    intro h
    apply ht2
    linear_combination -h
  obtain ⟨c, hc⟩ := BinaryObstructions.color (-2 / t) (-(1 + t))
    (div_ne_zero (neg_ne_zero.mpr htwo) ht) (neg_ne_zero.mpr ht1) hr hs Finset.univ
  refine ⟨fun a => c a, ?_⟩
  intro a b h
  obtain ⟨h₁, h₂⟩ := hc a (Finset.mem_univ _) b (Finset.mem_univ _) a.ne_zero h
  change (a : ZMod p) + a + t * b ≠ 0 ∧ (a : ZMod p) + b + t * a ≠ 0
  constructor
  · intro he
    apply h₁
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination he
  · intro he
    apply h₂
    linear_combination he
