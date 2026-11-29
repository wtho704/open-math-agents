import GridCornerBound

namespace GridCorner
open GridProfile OMA.S_oeis_a395110

theorem larger_sub {m n : ℕ} (le : m ≤ n) {f : Field} (v : rectK m m 3 f) : Sub n n f := by
  refine ⟨fun i j out => v.1 i j (by dsimp [inside] at *; omega),?_⟩
  have pos (i j : ℕ) : 0 ≤ f (i,j) := by
    by_cases site : inside m m i j
    · exact (GridCensus.census_bounds v i j (by have := site.2.1; omega) (by have := site.2.2.2; omega)).1
    · rw [v.1 i j site]
  intro i j _
  by_cases site : inside m m i j
  · exact (v.2 _ _ site).2
  · have off := v.1 _ _ site
    have l := pos (i-1) j; have r := pos (i+1) j; have b := pos i (j-1); have t := pos i (j+1)
    dsimp only [lap]; omega

theorem initial_bound {n : ℕ} {f : Field} (s : Sub n n f) (i j : ℕ) (u : ℤ)
    (bound : (if inside n n i j then 2*wall n i else 0) ≤ u) : f (i,j) ≤ u :=
  (sub_bound s i j).trans bound

theorem local_bound {n : ℕ} {f : Field} (s : Sub n n f) (i j : ℕ)
    {l r b t : ℤ} (u : ℤ) (ok : inside n n i j)
    (lo : f (i-1,j) ≤ l) (hi : f (i+1,j) ≤ r) (dn : f (i,j-1) ≤ b) (up : f (i,j+1) ≤ t)
    (sum : l+r+b+t ≤ 4*u) : f (i,j) ≤ u := by
  have rule := s.cap i j ok; dsimp only [lap] at rule; omega

def fromTable (n : ℕ) (data : Array (Array ℤ)) (p : ℕ × ℕ) :=
  if inside n n p.1 p.2 then (data.getD (p.1-1) #[]).getD (p.2-1) 0 else 0

theorem table_valid (n : ℕ) (data : Array (Array ℤ))
    (checked : ∀ i j : Fin n, 0 ≤ lap (fromTable n data) (i.val+1) (j.val+1) ∧
                              lap (fromTable n data) (i.val+1) (j.val+1) ≤ 3) :
    rectK n n 3 (fromTable n data) := by
  refine ⟨fun i j bad => by simp [fromTable,bad],?_⟩
  rintro i j ⟨il,iu,jl,ju⟩
  simpa only [Nat.sub_add_cancel il,Nat.sub_add_cancel jl,Nat.cast_ofNat] using
    checked ⟨i-1,by omega⟩ ⟨j-1,by omega⟩

end GridCorner
