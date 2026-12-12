import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H1_R1.H1 := by
  intro N hN
  obtain ⟨S,hS,hf,hc⟩ := exists_maximizer (by decide : 1 < 4) N
  have hb {x : ℕ} (hx : x ∈ S) : x ≤ N := (mem_Icc.mp (hS hx)).2
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod (4*N))) (↑S : Set ℕ) := by
    intro x hx y hy h
    have := hb hx
    have := hb hy
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
  refine ⟨_, (card_image_of_injOn hinj).trans hc.symm, ?_⟩
  rintro ⟨a,d,hd,h⟩
  obtain ⟨w,hw,hw'⟩ := mem_image.mp (h 0 (by decide))
  obtain ⟨x,hx,hx'⟩ := mem_image.mp (h 1 (by decide))
  obtain ⟨y,hy,hy'⟩ := mem_image.mp (h 2 (by decide))
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (h 3 (by decide))
  simp only [zero_smul,add_zero,one_smul] at hw' hx'
  have hwx : w ≠ x := by
    rintro rfl
    have hh : a = a+d := hw'.symm.trans hx'
    exact hd (add_left_cancel (show a+d = a+0 by rw [add_zero, ← hh]))
  have hb1 := hb hw
  have hb2 := hb hx
  have hb3 := hb hy
  have hb4 := hb hz
  have h1 : w + y = x + x := by
    refine Nat.ModEq.eq_of_lt_of_lt (m := 4*N) ?_ (by omega) (by omega)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_add, hw',hy',hx',two_smul]
    abel
  have h2 : x + z = y + y := by
    refine Nat.ModEq.eq_of_lt_of_lt (m := 4*N) ?_ (by omega) (by omega)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_add, hx',hz',hy']
    simp only [show (3:ℕ) = 2+1 by rfl, add_smul, two_smul, one_smul]
    <;> abel
  apply (apFree_iff (by decide : 1 < 4)).mp hf
  rcases lt_or_gt_of_ne hwx with hlt|hlt
  · refine ⟨w,x-w,by omega,?_⟩
    intro i hi
    change w + i * (x - w) ∈ S
    interval_cases i
    · simpa using hw
    · rwa [show w + 1 * (x-w) = x by omega]
    · rwa [show w + 2 * (x-w) = y by omega]
    · rwa [show w + 3 * (x-w) = z by omega]
  · refine ⟨z,w-x,by omega,?_⟩
    intro i hi
    change z + i * (w - x) ∈ S
    interval_cases i
    · simpa using hz
    · rwa [show z + 1 * (w-x) = y by omega]
    · rwa [show z + 2 * (w-x) = x by omega]
    · rwa [show z + 3 * (w-x) = w by omega]
