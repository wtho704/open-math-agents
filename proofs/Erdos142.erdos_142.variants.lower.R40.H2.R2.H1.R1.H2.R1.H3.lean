import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1.H3 := by
  classical
  intro m L G P hm _hl hG h
  choose! i j hij hj hp using h
  let enc (s : ℕ × ℕ) :=
    (((i s, j s), (j s - i s) * s.2 / m),
      ((s.1 + i s * s.2) % m, (s.1 + j s * s.2) % m))
  let C := (((range L ×ˢ range L) ×ˢ range L) ×ˢ P)
  have hcoord (s : ℕ × ℕ) (hs : s ∈ G) : s.1 < m ∧ s.2 < m := by
    simpa using hG hs
  have maps (s : ℕ × ℕ) (hs : s ∈ G) : enc s ∈ C := by
    have hj' := hj s hs
    have hij' := hij s hs
    have hd : (j s - i s) * s.2 / m < L := by
      rw [Nat.div_lt_iff_lt_mul hm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hcoord s hs).2.le)
        (Nat.mul_lt_mul_of_pos_right (by omega) hm)
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (hij'.trans hj'), mem_range.mpr hj'⟩, mem_range.mpr hd⟩, hp s hs⟩
  have hc : C.card = L^3 * P.card := by simp [C, pow_succ]
  rw [← hc]
  apply card_le_card_of_injOn enc maps
  intro s hs t ht he
  simp only [enc, Prod.mk.injEq] at he
  obtain ⟨⟨⟨hi,hj'⟩,hq⟩,hx,hy⟩ := he
  rw [← hi, ← hj'] at hq
  rw [← hi] at hx
  rw [← hj'] at hy
  have hd := Nat.sub_pos_of_lt (hij s hs)
  have hfirst : s.1 + i s * s.2 ≡ t.1 + i s * t.2 [MOD m] := hx
  have hsecond : s.1 + j s * s.2 ≡ t.1 + j s * t.2 [MOD m] := hy
  have split (u : ℕ × ℕ) : u.1 + i s * u.2 + (j s - i s) * u.2 =
      u.1 + j s * u.2 := by
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (hij s hs).le]
  have hr : (j s - i s) * s.2 % m = (j s - i s) * t.2 % m :=
    hfirst.add_left_cancel (by rw [split, split]; exact hsecond)
  have eqd : s.2 = t.2 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    exact (Nat.mod_add_div _ m).symm.trans
      (by rw [hr, hq]; exact Nat.mod_add_div _ m)
  rw [eqd] at hfirst
  exact Prod.ext ((Nat.ModEq.rfl.add_right_cancel hfirst).eq_of_lt_of_lt
    (hcoord s hs).1 (hcoord t ht).1) eqd
