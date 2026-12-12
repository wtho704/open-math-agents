import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos142.erdos_142.variants.lower.R12.H2.R4.lean#L61-L128 (via LTS Wiki)
namespace LongerProgressions
open Erdos142
open scoped Classical Topology BigOperators
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

end LongerProgressions
open Erdos142 Finset LongerProgressions
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1.H1 := by
  classical
  intro k j hk
  let M := 2 ^ j
  let m := 2 ^ (j + 1)
  have hm : m = 2 * M := by simp [M, m, pow_succ, Nat.mul_comm]
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨S,hS,hf,hc⟩ := exists_maximizer (by omega : 1 < k) M
  have hb {x : ℕ} (hx : x ∈ S) : 1 ≤ x ∧ x ≤ M := mem_Icc.mp (hS hx)
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod m)) (↑S : Set ℕ) := by
    intro x hx y hy he
    have := hb hx
    have := hb hy
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt (by omega) (by omega)
  refine ⟨_, (card_image_of_injOn hinj).trans hc.symm |>.ge, ?_⟩
  rintro ⟨a,d,hd,h⟩
  have hwin (i : ℕ) (hi : i < k) :
      ∃ x ∈ S, (x : ZMod m) = a + i • d := mem_image.mp (h ⟨i,hi⟩)
  choose! f hmem he using hwin
  have b (i : ℕ) (hi : i < k) := hb (hmem i hi)
  have e0 : (f 0 : ZMod m) = a := by simpa using he 0 (by omega)
  have e1 : (f 1 : ZMod m) = a + d := by simpa using he 1 (by omega)
  have hne : f 0 ≠ f 1 := by
    intro h01
    rw [h01, e1] at e0
    apply hd
    exact add_left_cancel (show a + d = a + 0 by rw [add_zero, e0])
  have step (i : ℕ) (hi : i + 1 < k) : f (i+1) + f 0 = f i + f 1 := by
    have b0 := b 0 (by omega)
    have b1 := b 1 (by omega)
    have bi := b i (by omega)
    have bs := b (i+1) hi
    have hs : f (i+1) + (f 0 - 1) = f i + (f 1 - 1) := by
      refine Nat.ModEq.eq_of_lt_of_lt (m := m) ?_ (by omega) (by omega)
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_add,
        Nat.cast_sub b0.1, Nat.cast_sub b1.1, he (i+1) hi, he i (by omega), e0, e1,
        add_smul, one_smul]
      abel
    omega
  apply (apFree_iff (by omega : 1 < k)).mp hf
  rcases lt_or_gt_of_ne hne with hl | hl
  · let e := f 1 - f 0
    refine ⟨f 0, e, Nat.sub_pos_of_lt hl, ?_⟩
    intro i hi
    have hfi : f i = f 0 + i * e := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hs := step i hi
        rw [ih (by omega)] at hs
        rw [Nat.succ_mul]
        dsimp [e] at *
        omega
    rw [← hfi]
    exact hmem i hi
  · let e := f 0 - f 1
    have fall (i : ℕ) (hi : i < k) : f i + i * e = f 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hs := step i hi
        have hprev := ih (by omega)
        rw [Nat.succ_mul]
        dsimp [e] at *
        omega
    refine ⟨f (k-1), e, Nat.sub_pos_of_lt hl, ?_⟩
    intro i hi
    have ht := fall (k-1) (by omega)
    have hi' := fall (k-1-i) (by omega)
    have hmul : (k-1-i) * e + i * e = (k-1) * e := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [show f (k-1) + i * e = f (k-1-i) by omega]
    exact hmem _ (by omega)
