import research.ArithmeticFolkmanGeometry
import research.ArithmeticFolkmanColor
import research.ArithmeticFolkmanAffine

/-!
# The 24 normalized obstructions and their four-progression-free members

The points of a normalized shape are the partial sums of its adjacent gaps,
starting at zero. The single-unit shift puts all of them in the positive
interval used by the checker for arithmetic progressions.
-/

namespace ArithmeticFolkman.Geometry
open Finset

def left : List ℕ := [2,2,4,1,5,2,2,10]
def right : List ℕ := [10,2,2,5,1,4,2,2]
def point (s : List ℕ) (i : Fin 9) : ℕ := (s.take i.val).sum
def vertices (s : List ℕ) : Finset ℕ := univ.image (point s)
def picture (s : List ℕ) : BitVec 29 := encode 29 (copy 1 1 (vertices s))

private def facts (s : List ℕ) : Bool :=
  decide (copy 1 1 (vertices s) ⊆ Icc 1 29 ∧
      (∀ i : Fin 9, coord (component s) i.val = point s i) ∧
      component s 7 ≤ 28*component s 0) &&
    impossible (0 : BitVec 29) 0 (indices (picture s)) &&
    (clean 4 (picture s) == decide (s=left ∨ s=right))

set_option maxHeartbeats 4000000 in
private theorem checked : shapes.all facts=true := by decide +kernel

theorem family_size : shapes.length=24 ∧ shapes.Nodup := by decide +kernel

theorem coordinates {s} (hs : s∈shapes) :
    ∀ i : Fin 9, coord (component s) i.val = point s i := by
  have h := List.all_eq_true.mp checked s hs
  simp only [facts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2.1

theorem gap_bound {s} (hs : s∈shapes) : component s 7 ≤ 28*component s 0 := by
  have h := List.all_eq_true.mp checked s hs
  simp only [facts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2.2

theorem members {s} (hs : s∈shapes) : ¬paint 2 (vertices s) ∧
    ((vertices s : Set ℕ).IsAPOfLengthFree 4 ↔ s=left ∨ s=right) := by
  have h := List.all_eq_true.mp checked s hs
  simp only [facts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have eq : decode (picture s)=copy 1 1 (vertices s) := decode_encode h.1.1.1
  have fail := unpaintable_of_test (picture s) h.1.2
  rw [eq,copy_paint (by decide : 0<1)] at fail
  have cf := clean_iff (picture s) (by decide : 1<4)
  rw [eq,copy_free (by decide : 1<4) (by decide : 0<1)] at cf
  refine ⟨fail,cf.symm.trans ?_⟩
  rw [h.2,decide_eq_true_eq]

theorem left_points : vertices left={0,2,4,8,9,14,16,18,28} := by decide +kernel
theorem right_points : vertices right={0,10,12,14,19,20,24,26,28} := by decide +kernel
theorem both_shapes : left∈shapes ∧ right∈shapes := by decide +kernel

theorem classified_copy {x : Fin 9 → ℕ} (cl : classified (gapsOf x)) :
    ∃ s∈shapes, ∃ d : ℕ, 0<d ∧ univ.image x=copy (x 0) d (vertices s) := by
  obtain ⟨s,hs,u,hu,eq⟩ := cl
  have gu : (u.toNat : ℤ)=u := Int.toNat_of_nonneg hu.le
  refine ⟨s,hs,u.toNat,by omega,?_⟩
  have all (i : Fin 9) : x i=x 0+u.toNat*point s i := by
    have scaled : coord (gapsOf x) i.val = coord (component s) i.val * u := by
      simp only [coord,dot,eq,Finset.sum_mul,mul_assoc]
    rw [coord_gaps,coordinates hs] at scaled
    have eq' : (x i : ℤ)=(x 0 : ℤ)+(u.toNat : ℤ)*(point s i : ℤ) := by
      rw [gu,mul_comm]; omega
    exact_mod_cast eq'
  change univ.image x=(univ.image (point s)).image _
  rw [Finset.image_image]
  apply Finset.image_congr
  exact fun i _ => all i

end ArithmeticFolkman.Geometry
