import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset

-- Numbers of a fixed color lie in an interval short enough to prevent
-- wraparound in any of the first k multiples of their difference.
private lemma separated {m k : ℕ} [NeZero m] (x y : ZMod m)
    (hlt : x.val < y.val) (hc : x.val * k / m = y.val * k / m) :
    Function.Injective (fun i : Fin k => i.val • (y - x)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let d := y.val - x.val
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hcast : (d : ZMod m) = y - x := by
    rw [show d = y.val - x.val from rfl, Nat.cast_sub hlt.le,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hsmall : d * k < m := by
    have hx := Nat.mod_add_div (x.val * k) m
    have hy := Nat.mod_add_div (y.val * k) m
    have hr := Nat.mod_lt (y.val * k) hm
    rw [hc] at hx
    dsimp [d]
    rw [Nat.sub_mul]
    omega
  have rep (i : Fin k) : (i.val • (y - x)).val = d * i.val := by
    have hi : d * i.val < m := (Nat.mul_le_mul_left d i.isLt.le).trans_lt hsmall
    rw [nsmul_eq_mul, ← hcast, mul_comm, ← Nat.cast_mul, ZMod.val_natCast_of_lt hi]
  intro i j he
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left hd
  exact (rep i).symm.trans ((congrArg ZMod.val he).trans (rep j))

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro k j hk B
  let m := 2 * 2 ^ j
  have hm : 0 < m := by dsimp [m]; positivity
  have : NeZero m := ⟨hm.ne'⟩
  let color : ZMod m → Fin k := fun x =>
    ⟨x.val * k / m, (Nat.div_lt_iff_lt_mul hm).2 (by
      rw [Nat.mul_comm k m]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) (by omega))⟩
  obtain ⟨c, _, hmax⟩ := exists_max_image univ
    (fun c => (B.filter fun x => color x = c).card)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let A := B.filter fun x => color x = c
  refine ⟨A, filter_subset _ _, ?_, ?_⟩
  · calc
      B.card = ∑ b : Fin k, (B.filter fun x => color x = b).card := by
        rw [sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ ∑ _ : Fin k, A.card := sum_le_sum hmax
      _ = k * A.card := by simp
  · intro x hx y hy hne
    have hc : x.val * k / m = y.val * k / m :=
      congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hv : x.val ≠ y.val := fun he => hne (ZMod.val_injective m he)
    rcases lt_or_gt_of_ne hv with h | h
    · exact separated x y h hc
    · intro i l hil
      apply separated y x h hc.symm
      change i.val • (y - x) = l.val • (y - x) at hil
      change i.val • (x - y) = l.val • (x - y)
      rw [← neg_sub y x, smul_neg, smul_neg, hil]
