import research.ArithmeticFolkmanMasks

/-! # Invariance of finite arithmetic Ramsey obstructions under affine embeddings -/

namespace ArithmeticFolkman
open Finset

def copy (a d : ℕ) (X : Finset ℕ) : Finset ℕ := X.image fun t => a+d*t

theorem copy_free {k a d : ℕ} (hk : 1<k) (hd : 0<d) (X : Finset ℕ) :
    (copy a d X : Set ℕ).IsAPOfLengthFree k ↔ (X : Set ℕ).IsAPOfLengthFree k := by
  constructor
  · intro hf
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP hk
    rintro ⟨b,e,he,all⟩
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step hk hf
    refine ⟨a+d*b,d*e,Nat.mul_pos hd he,?_⟩
    intro j hj
    exact mem_image.mpr ⟨b+j*e,all j hj,by ring⟩
  · intro hf
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP hk
    rintro ⟨b,e,he,all⟩
    obtain ⟨y₀,hy₀,eq₀⟩ := mem_image.mp (all 0 (by omega))
    obtain ⟨y₁,_,eq₁⟩ := mem_image.mp (all 1 (by omega))
    simp only [zero_mul,add_zero] at eq₀
    simp only [one_mul] at eq₁
    have grown : y₀ < y₁ := by
      by_contra! neg
      have le := Nat.mul_le_mul_left d neg
      omega
    let r := y₁-y₀
    have dr : d*r=e := by
      dsimp [r]
      rw [Nat.mul_sub]
      omega
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step hk hf
    refine ⟨y₀,r,by dsimp [r]; omega,?_⟩
    intro j hj
    obtain ⟨z,hz,eqz⟩ := mem_image.mp (all j hj)
    have same : d*(y₀+j*r)=d*z := by
      have h : a+d*(y₀+j*r) = b+j*e := by
        rw [← eq₀,←dr]; ring
      omega
    exact (Nat.eq_of_mul_eq_mul_left hd same).symm ▸ hz

theorem copy_paint {q a d : ℕ} (hd : 0<d) (X : Finset ℕ) :
    paint q (copy a d X) ↔ paint q X := by
  classical
  constructor
  · rintro ⟨B,covered,free⟩
    let C := fun i => X.filter (fun v => a+d*v∈B i)
    refine ⟨C,?_,?_⟩
    · intro v hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (covered (mem_image.mpr ⟨v,hv,rfl⟩))
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hv,hi⟩⟩
    · intro i
      apply (copy_free (a:=a) (by decide : 1<3) hd (C i)).mp
      apply free_subset _ (free i)
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
  · rintro ⟨B,covered,free⟩
    refine ⟨fun i => copy a d (B i),?_,fun i => (copy_free (by decide) hd (B i)).mpr (free i)⟩
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (covered hy)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨y,hi,rfl⟩⟩

end ArithmeticFolkman
