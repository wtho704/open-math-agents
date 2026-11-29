import research.ArithmeticFolkmanNineteen

/-! # The exact two-color cost in the project reduction -/

namespace ArithmeticFolkman
open Finset Erdos142

private theorem prefix_count {w : ℕ} (m : BitVec w) (j : ℕ) :
    m.cpopNatRec j 0 = ((range j).filter fun i => m.getLsbD i).card := by
  induction j with
  | zero => simp [BitVec.cpopNatRec]
  | succ j ih =>
    rw [BitVec.cpopNatRec_succ,BitVec.cpopNatRec_eq,ih,range_add_one,filter_insert]
    have h : j ∉ (range j).filter (fun i => m.getLsbD i) := by simp
    cases bit : m.getLsbD j <;> simp [h]

theorem card_decode {w : ℕ} (m : BitVec w) : (decode m).card = m.cpop.toNat := by
  let I := (range w).filter fun i => m.getLsbD i
  have e : I.image Nat.succ = decode m := by
    ext a
    cases a with
    | zero => simp [I,decode]
    | succ i => simpa [I,decode_succ,mem_filter,mem_range] using
          (and_iff_right_of_imp (BitVec.lt_of_getLsbD (x:=m) (i:=i)))
  rw [← e,card_image_of_injective _ Nat.succ_injective,BitVec.toNat_cpop,prefix_count]

private theorem max_four_le_width (N : ℕ) : r 4 N ≤ N := by
  apply csSup_le'
  rintro _ ⟨X,inside,_,rfl⟩
  simpa using Finset.card_le_card inside

def charge (q K : ℕ) : Prop :=
  ∀ L, bad q L → (∀ j<L, ¬bad q j) → ∀ Z : Finset ℕ, Z ⊆ Icc 1 (4*L) →
    (Z : Set ℕ).IsAPOfLengthFree 4 → r 4 (4*L) ≤ 4*Z.card → 4*L < Z.card^2 →
    ¬paint q Z → q^2 * Z.card ≤ K*L

def densePattern : BitVec 76 := 64151291449184568689591

theorem dense_pattern :
    (decode densePattern).card=35 ∧ (decode densePattern : Set ℕ).IsAPOfLengthFree 4 ∧
    ¬paint 2 (decode densePattern) := by
  refine ⟨by decide +kernel,(clean_iff _ (by decide)).mp (by decide +kernel),?_⟩
  intro p
  have covered : decode firstPattern ⊆ decode densePattern := by decide +kernel
  exact ((classify_nineteen _ (decode_subset firstPattern)).mpr (Or.inl rfl)).2 (paint_subset covered p)

/-- The two-color case already forces eight on the coefficient of any
uniform estimate in the reviewed problem. -/
theorem charge_at_least_eight (K : ℕ) (h : charge 2 K) : 8≤K := by
  obtain ⟨size,free,fail⟩ := dense_pattern
  have cost := h 19 first_obstruction_two.1 first_obstruction_two.2 (decode densePattern)
    (decode_subset _) free (by change r 4 76 ≤ _; rw [size]; exact (max_four_le_width 76).trans (by decide))
    (by rw [size]; decide) fail
  rw [size] at cost
  omega

/-- The finite extremal inequality on 76 positions suffices for the matching
upper coefficient. This declaration makes the extra finite input explicit. -/
theorem sharp_of_extremal_bound (upper : r 4 76 ≤ 38) (K : ℕ) : charge 2 K ↔ 8≤K := by
  refine ⟨charge_at_least_eight K,?_⟩
  intro bound L large first Z inside free _ _ _
  have le := (bad_two_iff L).mp large
  have eq : L=19 := by
    by_contra ne
    exact first 19 (by omega) first_obstruction_two.1
  subst L
  have count := (OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard inside free).trans upper
  norm_num at count ⊢
  omega

theorem reviewed_price_iff :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2 ↔
      ∃ K, ∀ q, 0<q → charge q K := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨K,fun q hq L => h q L hq⟩
  · rintro ⟨K,h⟩
    exact ⟨K,fun q L hq => h q hq L⟩

end ArithmeticFolkman
