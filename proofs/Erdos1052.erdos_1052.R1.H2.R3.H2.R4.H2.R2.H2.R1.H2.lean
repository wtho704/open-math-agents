import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1.H2 := by
  intro v k h
  have hv : Set.InjOn v (Set.Iio (2*k)) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h i j hlt hj he).elim
    · exact heq
    · exact (h j i hgt hi he.symm).elim
  let f := fun p => v (Function.invFunOn v (Set.Iio (2*k)) p + 1)
  have hf (i : ℕ) (hi : i < k) : f (v (2*i)) = v (2*i + 1) := by
    have hm : 2*i ∈ Set.Iio (2*k) := by rw [Set.mem_Iio]; omega
    unfold f
    rw [hv.leftInvOn_invFunOn hm]
  let g := fun i => v (2*i)
  have hg : Set.InjOn g (↑(Finset.range k) : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have heq : 2*i = 2*j := hv (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) he
    omega
  refine ⟨(Finset.range k).image g, f, (Finset.card_image_iff.mpr hg).trans (Finset.card_range _), ?_, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_range] at hi hj
    unfold g at he
    rw [hf i hi, hf j hj] at he
    have heq : 2*i + 1 = 2*j + 1 := hv (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) he
    rw [show i = j by omega]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_range] at hi hj
    unfold g at he
    rw [hf j hj] at he
    have heq : 2*j + 1 = 2*i := hv (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) he
    omega
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hi
    exact ⟨2*i, by omega, rfl, (hf i hi).symm⟩
