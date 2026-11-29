import research.ArithmeticFolkmanCertificates
import research.ArithmeticFolkmanShapes

/-!
# Classification of small obstructions on the integers

For nine points there are 24 primitive ordered types up to positive dilation
and translation. Two of them avoid four-term progressions. Eight points always
admit two progression-free palettes regardless of their spacing.
-/

namespace ArithmeticFolkman.Geometry
open Finset

theorem nine_classification (X : Finset ℕ) (card : X.card=9) :
    ¬paint 2 X ↔ ∃ s∈shapes, ∃ a d : ℕ, 0<d ∧ X=copy a d (vertices s) := by
  constructor
  · intro fail
    let x := X.orderEmbOfFin card
    have e : univ.image x=X := X.image_orderEmbOfFin_univ card
    obtain ⟨s,hs,d,hd,eq⟩ := classified_copy (global_gap_necessity x.strictMono (e ▸ fail))
    exact ⟨s,hs,x 0,d,hd,e.symm.trans eq⟩
  · rintro ⟨s,hs,a,d,hd,rfl⟩ h
    exact (members hs).1 ((copy_paint hd _).mp h)

theorem nine_four_free (X : Finset ℕ) (card : X.card=9) :
    (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬paint 2 X ↔
      ∃ a d : ℕ, 0<d ∧ (X=copy a d (vertices left) ∨ X=copy a d (vertices right)) := by
  constructor
  · rintro ⟨free,fail⟩
    obtain ⟨s,hs,a,d,hd,rfl⟩ := (nine_classification _ card).mp fail
    have isShape := (members hs).2.mp ((copy_free (by decide : 1<4) hd _).mp free)
    rcases isShape with rfl|rfl
    · exact ⟨a,d,hd,Or.inl rfl⟩
    · exact ⟨a,d,hd,Or.inr rfl⟩
  · rintro ⟨a,d,hd,h|h⟩ <;> subst X
    · exact ⟨(copy_free (by decide : 1<4) hd _).mpr ((members both_shapes.1).2.mpr (Or.inl rfl)),
        fun p => (members both_shapes.1).1 ((copy_paint hd _).mp p)⟩
    · exact ⟨(copy_free (by decide : 1<4) hd _).mpr ((members both_shapes.2).2.mpr (Or.inr rfl)),
        fun p => (members both_shapes.2).1 ((copy_paint hd _).mp p)⟩

/-- A remote ninth point would violate the ratio of the last gap to the first
in every normalized obstruction. The original eight points are therefore paintable. -/
theorem eight_paintable (X : Finset ℕ) (h : X.card≤8) : paint 2 X := by
  obtain ⟨Y,incY,card⟩ := Infinite.exists_superset_card_eq X 8 h
  let z := Y.orderEmbOfFin card
  let y : Fin 9 → ℕ := Fin.lastCases (30*(z 7+1)+z 7) z
  have cast_eq (i : Fin 8) : y i.castSucc=z i := by simp [y]
  have last_eq : y 8=30*(z 7+1)+z 7 := by
    exact (Fin.lastCases_last (n:=8) (motive:=fun _ => ℕ) (last:=30*(z 7+1)+z 7) (cast:=(⇑z : Fin 8 → ℕ)))
  have inc : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change y (7:Fin 8).castSucc < y 8
      rw [cast_eq,last_eq]; omega
    · change y j.castSucc.castSucc < y j.succ.castSucc
      rw [cast_eq,cast_eq]
      exact z.strictMono (by simp)
  have included : X ⊆ univ.image y := by
    apply incY.trans
    rw [←Y.image_orderEmbOfFin_univ card]
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨i.castSucc,mem_univ _,cast_eq i⟩
  apply paint_subset included
  by_contra fail
  obtain ⟨s,hs,u,hu,eq⟩ := global_gap_necessity inc fail
  have estimate := mul_le_mul_of_nonneg_right (gap_bound hs) hu.le
  rw [mul_assoc,←eq 0,←eq 7] at estimate
  have e0 : gapsOf y 0 = (z 1 : ℤ)-z 0 := by
    change (y (1:Fin 8).castSucc : ℤ) - y (0:Fin 8).castSucc=_
    rw [cast_eq,cast_eq]
  have e7 : gapsOf y 7 = (30:ℤ)*(z 7+1) := by
    change (y 8 : ℤ)-y (7:Fin 8).castSucc=_
    rw [last_eq,cast_eq]; push_cast; ring
  have small := z.monotone (show (1:Fin 8)≤7 by decide)
  rw [e0,e7] at estimate
  omega

theorem minimum_cardinality :
    (∀ X : Finset ℕ, ¬paint 2 X → 9≤X.card) ∧
    ∃ X : Finset ℕ, X.card=9 ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬paint 2 X := by
  refine ⟨fun X fail => by by_contra! h; exact fail (eight_paintable X (by omega)),?_⟩
  exact ⟨vertices left,by decide +kernel,(members both_shapes.1).2.mpr (Or.inl rfl),(members both_shapes.1).1⟩

/-- Least positive interval length for an obstruction of minimum cardinality. -/
theorem minimum_span (N : ℕ) :
    (∃ X : Finset ℕ, X ⊆ Icc 1 N ∧ X.card=9 ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬paint 2 X) ↔ 29≤N := by
  constructor
  · rintro ⟨X,inside,hcard,free,fail⟩
    obtain ⟨a,d,hd,shapes⟩ := (nine_four_free X hcard).mp ⟨free,fail⟩
    have ends : a∈X ∧ a+28*d∈X := by
      have pair (S : Finset ℕ) (zero : 0∈S) (hi : 28∈S) :
          a∈copy a d S ∧ a+28*d∈copy a d S :=
        ⟨mem_image.mpr ⟨0,zero,by simp⟩,mem_image.mpr ⟨28,hi,by simp [Nat.mul_comm]⟩⟩
      rcases shapes with rfl|rfl <;> exact pair _ (by decide +kernel) (by decide +kernel)
    have low := (mem_Icc.mp (inside ends.1)).1
    have high := (mem_Icc.mp (inside ends.2)).2
    omega
  · intro large
    refine ⟨copy 1 1 (vertices left),(show copy 1 1 (vertices left) ⊆ Icc 1 29 by decide +kernel).trans
      (Icc_subset_Icc_right large),by decide +kernel,?_⟩
    exact (nine_four_free _ (by decide +kernel)).mpr ⟨1,1,by decide,Or.inl rfl⟩

end ArithmeticFolkman.Geometry
