import research.ArithmeticFolkmanMasks

/-! # Exhaustive coloring of a small prescribed vertex set

The search branches on the color of each actual point. A branch ends as soon
as one palette already contains a nonconstant three-term progression.
-/
namespace ArithmeticFolkman
open Finset

def impossible {w} (red blue : BitVec w) : List ℕ → Bool
  | [] => !(clean 3 red && clean 3 blue)
  | i::is => if clean 3 red && clean 3 blue then
      impossible (red ||| ((1 : BitVec w) <<< i)) blue is && impossible red (blue ||| ((1 : BitVec w) <<< i)) is
    else true

private theorem singleton_sub {w} {x : BitVec w} {i : ℕ} (h : x.getLsbD i=true) :
    decode ((1 : BitVec w) <<< i) ⊆ decode x := by
  intro a ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=a) (by
    have := (Finset.mem_Icc.mp (decode_subset _ ha)).1; omega)
  have vv := decode_succ.mp ha
  simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one] at vv
  have eq : j=i := by omega
  exact decode_succ.mpr (eq ▸ h)

theorem impossible_sound {w} (x y : BitVec w) (hx : clean 3 x=true) (hy : clean 3 y=true)
    (indices : List ℕ) (red blue : BitVec w) (rsub : decode red ⊆ decode x)
    (bsub : decode blue ⊆ decode y)
    (cover : ∀ i∈indices, x.getLsbD i=true ∨ y.getLsbD i=true) :
    impossible red blue indices=false := by
  have cr := (clean_iff red (by decide : 1<3)).mpr (free_subset rsub ((clean_iff x (by decide)).mp hx))
  have cb := (clean_iff blue (by decide : 1<3)).mpr (free_subset bsub ((clean_iff y (by decide)).mp hy))
  induction indices generalizing red blue with
  | nil => simp [impossible,cr,cb]
  | cons i is ih =>
    have tail := fun a (ha : a∈is) => cover a (List.mem_cons_of_mem _ ha)
    rcases cover i (List.mem_cons_self ..) with hit|hit
    · have sub : decode (red ||| ((1 : BitVec w) <<< i)) ⊆ decode x := by
        rw [decode_or]; exact Finset.union_subset rsub (singleton_sub hit)
      have rr := (clean_iff _ (by decide : 1<3)).mpr (free_subset sub ((clean_iff x (by decide)).mp hx))
      simp only [impossible,cr,cb,Bool.and_self,if_true]
      rw [ih _ _ sub bsub tail rr cb,Bool.false_and]
    · have sub : decode (blue ||| ((1 : BitVec w) <<< i)) ⊆ decode y := by
        rw [decode_or]; exact Finset.union_subset bsub (singleton_sub hit)
      have bb := (clean_iff _ (by decide : 1<3)).mpr (free_subset sub ((clean_iff y (by decide)).mp hy))
      simp only [impossible,cr,cb,Bool.and_self,if_true]
      rw [ih _ _ rsub sub tail cr bb,Bool.and_false]

def indices {w} (m : BitVec w) : List ℕ := (List.range w).filter m.getLsbD

theorem unpaintable_of_test {w} (m : BitVec w)
    (verified : impossible (0 : BitVec w) 0 (indices m)=true) : ¬paint 2 (decode m) := by
  intro p
  obtain ⟨x,y,hx,hy,cover⟩ := (paint_two_iff m).mp p
  have empty (c : BitVec w) : decode (0 : BitVec w) ⊆ decode c := by
    apply contained_iff.mp; simp [contained]
  have bad := impossible_sound x y hx hy (indices m) 0 0 (empty x) (empty y) (by
    intro i hi
    have hb : m.getLsbD i=true := (List.mem_filter.mp hi).2
    have out := decode_succ.mp (contained_iff.mp cover (decode_succ.mpr hb))
    simpa using out)
  exact Bool.noConfusion (bad.symm.trans verified)

end ArithmeticFolkman
