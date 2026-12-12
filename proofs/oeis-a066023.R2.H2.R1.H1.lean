import OMAReductions.R_oeis_a066023_R2_H2_R1

open Subgroup

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-209953.R1.lean#L104-L123 (via LTS Wiki)
private theorem cyclic_mem_zpowers {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {x y : C} (r : ℕ) (hr : 0 < r) (hy : orderOf y = r) (hx : x ^ r = 1) :
    x ∈ zpowers y := by
  classical
  let _ := Fintype.ofFinite C
  let A := (zpowers y : Set C).toFinset
  let B := Finset.univ.filter fun z : C => z ^ r = 1
  have hAB : A ⊆ B := by
    intro z hz
    have hz' : z ∈ zpowers y := Set.mem_toFinset.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderOf_dvd_iff_pow_eq_one.mp
      (hy ▸ orderOf_dvd_of_mem_zpowers hz')⟩
  have hAc : A.card = r := by
    dsimp only [A]
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_zpowers y).trans hy
  have hBc : B.card ≤ r := IsCyclic.card_pow_eq_one_le hr
  have hEq := Finset.eq_of_subset_of_card_le hAB (hAc.symm ▸ hBc)
  have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact Set.mem_toFinset.mp (hEq ▸ hxB : x ∈ A)

private lemma negative_seventh {q n : ℕ} (h : q ∣ n ^ 7 + 1) :
    (-(n : ZMod q)) ^ 7 = 1 := by
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hzero
  rw [(by decide : Odd 7).neg_pow]
  exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hzero)

theorem OMA.solution : OMA.R_oeis_a066023_R2_H2_R1.H1 := by
  intro p e n m hp hn hm
  by_cases h : p ^ e ∣ n + 1
  · exact Or.inl (dvd_mul_of_dvd_right h 7)
  right
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hn7 := negative_seventh hn
  have hm7 := negative_seventh hm
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one hn7 (by decide)
  obtain ⟨v, hv⟩ := IsUnit.of_pow_eq_one hm7 (by decide)
  have hu7 : u ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hn7]; rfl)
  have hv7 : v ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hv, hm7]; rfl)
  have hne : u ≠ 1 := by
    intro he
    rw [he, Units.val_one] at hu
    apply h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, hu, add_neg_cancel]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ord : orderOf u = 7 := orderOf_eq_prime hu7 hne
  have hp2 : p ≠ 2 := by
    intro he
    have hd : 7 ∣ (p ^ e).totient := by
      rw [← ZMod.card_units_eq_totient, ← ord]
      exact orderOf_dvd_card
    rw [he] at hd
    cases e with
    | zero => simp at hd
    | succ k =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two, show (2 : ℕ) - 1 = 1 by rfl, mul_one] at hd
      exact (by decide : ¬ 7 ∣ 2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow hd)
  have := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  have hvu := mem_zpowers_iff_mem_range_orderOf.mp
    (cyclic_mem_zpowers 7 (by decide) ord hv7)
  obtain ⟨i, hi, hpow⟩ := Finset.mem_image.mp hvu
  refine ⟨i, ord ▸ Finset.mem_range.mp hi, ?_⟩
  rw [← hv, ← hpow, Units.val_pow_eq_pow_val, hu]
