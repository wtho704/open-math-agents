import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1.H2 := by
  intro M b p T _ hM hMp hp
  let S := (range T).filter fun t => p ∣ M * t + b
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM hMp)
  have hi : Set.InjOn (fun t => t / p) (↑S : Set ℕ) := by
    intro t ht u hu h
    have htu : M * t + b ≡ M * u + b [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ht).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hu).2).symm
    have he : t % p = u % p :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' b htu)
    change t / p = u / p at h
    have hd := Nat.mod_add_div t p
    rw [he, h, Nat.mod_add_div] at hd
    exact hd.symm
  have hs : S.image (fun t => t / p) ⊆ range (T / p + 1) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le))
  exact (Finset.card_image_of_injOn hi).symm.le.trans ((card_le_card hs).trans_eq (card_range _))
