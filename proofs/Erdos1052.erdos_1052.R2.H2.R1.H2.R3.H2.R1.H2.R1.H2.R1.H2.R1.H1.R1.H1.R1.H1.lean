import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

-- Between B and B*r a proper intermediate divisor cannot occur.
private lemma only_small_divisor {B r z : ℕ} (hB : 0 < B) (hr : r.Prime)
    (h₁ : B ∣ z) (h₂ : z ∣ B * r) (h₃ : z < B * r) : B = z := by
  obtain ⟨u,rfl⟩ := h₁
  have hu : u ∣ r := (Nat.mul_dvd_mul_iff_left hB).mp h₂
  have hlu := Nat.lt_of_mul_lt_mul_left h₃
  rw [(Nat.prime_def_lt.mp hr).2 u hlu hu, mul_one]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x B r m hx hm ho hB he hr
  have hpos : 0 < B := Nat.pos_of_dvd_of_pos hB (Nat.succ_pos _)
  have hstrict : StrictMono fun j : ℕ => x^j+1 := by
    intro a b h
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega : 1 < x) h) _
  have htop : x+1 < B*r := by
    rw [he]
    simpa only [pow_one] using hstrict (show 1 < m by omega)
  have hdiv : x+1 ∣ B*r := by
    rw [he]
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow x 1
  have h := only_small_divisor hpos hr hB hdiv htop
  refine ⟨h,Nat.prime_def_lt.mpr ⟨by omega,?_⟩⟩
  intro a hlt ha
  obtain ⟨b,hb⟩ := ha
  obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp (hb ▸ ho : Odd (a*b))
  have h₁ : B ∣ x^a+1 := by
    rw [h]
    simpa only [one_pow] using hoa.nat_add_dvd_pow_add_pow x 1
  have h₂ : x^a+1 ∣ B*r := by
    rw [he,hb,pow_mul]
    simpa only [one_pow] using hob.nat_add_dvd_pow_add_pow (x^a) 1
  have h₃ : x^a+1 < B*r := by rw [he]; exact hstrict hlt
  have heq := only_small_divisor hpos hr h₁ h₂ h₃
  apply hstrict.injective
  simpa only [pow_one] using heq.symm.trans h
