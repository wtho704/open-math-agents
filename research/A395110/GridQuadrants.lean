import GridGluing

namespace GridGluing
open GridProfile OMA.S_oeis_a395110

def coord (m : ℕ) (side : Bool) (i : ℕ) := if side then 2*m+1-i else i
def view (m : ℕ) (f : Field) (x y : Bool) (i j : ℕ) := f (coord m x i,coord m y j)

theorem inside_view (m : ℕ) (x y : Bool) {i j : ℕ} (il : 1 ≤ i) (iu : i ≤ m)
    (jl : 1 ≤ j) (ju : j ≤ m) : inside (2*m) (2*m) (coord m x i) (coord m y j) := by
  cases x <;> cases y <;> dsimp [inside,coord] <;> omega

theorem next_side (m : ℕ) (b : Bool) : coord m b (m+1)=coord m (!b) m := by
  cases b <;> dsimp [coord] <;> omega

theorem view_lap (m : ℕ) (f : Field) (x y : Bool) {i j : ℕ} (il : 1 ≤ i) (iu : i ≤ m)
    (jl : 1 ≤ j) (ju : j ≤ m) :
    lap f (coord m x i) (coord m y j) =
      4*view m f x y i j-view m f x y (i-1) j-view m f x y (i+1) j
      -view m f x y i (j-1)-view m f x y i (j+1) := by
  have neg (z : ℕ) (lo : 1 ≤ z) (hi : z ≤ m) :
      2*m+1-(z-1)=(2*m+1-z)+1 ∧ 2*m+1-(z+1)=(2*m+1-z)-1 := by omega
  cases x <;> cases y <;> dsimp [lap,view,coord] <;>
    simp only [(neg i il iu).1,(neg i il iu).2,(neg j jl ju).1,(neg j jl ju).2] <;> ring

def Pieces (m : ℕ) (f : Field) (p : Corners m) :=
  ∀ x y i j, i ≤ m → j ≤ m → view m f x y i j=profile m (p x y) i j

theorem across_board {m : ℕ} {f : Field} (v : rectvalid (2*m) (2*m) f) {p : Corners m}
    (known : Pieces m f p) (x y : Bool) : Seam (p x (!y)) (p x y) := by
  intro t small
  have mpos : 1 ≤ m := by omega
  have ok := (v.2 _ _ (inside_view m x y (i:=t+1) (j:=m) (by omega) (by omega) mpos le_rfl)).1
  rw [view_lap m f x y (by omega) (by omega) mpos le_rfl,Nat.add_sub_cancel] at ok
  have flip : view m f x y (t+1) (m+1)=view m f x (!y) (t+1) m := by simp only [view,next_side]
  rw [flip,known x y (t+1) m (by omega) le_rfl,known x y t m (by omega) le_rfl,
    known x y (t+1+1) m (by omega) le_rfl,known x y (t+1) (m-1) (by omega) (by omega),
    known x (!y) (t+1) m (by omega) le_rfl] at ok
  dsimp [trace,rise]; change 0 ≤ 4*_ - _ - profile m (p x y) (t+2) m - _ - _ at ok
  linarith

theorem center_board {m : ℕ} {f : Field} (v : rectvalid (2*m) (2*m) f) {p : Corners m}
    (known : Pieces m f p) (mp : 1 ≤ m) (x y : Bool) :
    2*(trace (p x y) m-trace (p x y) (m-1))+(trace (p x y) m-trace (p x (!y)) m)
       +(trace (p x y) m-trace (p (!x) y) m) ≤ 2 := by
  have ok := (v.2 _ _ (inside_view m x y (i:=m) (j:=m) mp le_rfl mp le_rfl)).2
  rw [view_lap m f x y mp le_rfl mp le_rfl] at ok
  have h : view m f x y m (m+1)=view m f x (!y) m m := by simp only [view,next_side]
  have k : view m f x y (m+1) m=view m f (!x) y m m := by simp only [view,next_side]
  rw [h,k,known x y m m le_rfl le_rfl,known x y (m-1) m (by omega) le_rfl,
    known x y m (m-1) le_rfl (by omega),known x (!y) m m le_rfl le_rfl,
    known (!x) y m m le_rfl le_rfl,(profile_good m (p x y)).sym m (m-1)] at ok
  dsimp [trace]; linarith

/-- A valid 2m-square assembled from four independently chosen canonical
quadrants has the same word in all four quadrants. -/
theorem quadrant_rigidity {m : ℕ} {f : Field} (v : rectvalid (2*m) (2*m) f)
    {p : Corners m} (known : Pieces m f p) : ∀ x y, p x y=p false false := by
  cases m with
  | zero => intro x y; funext j; exact Fin.elim0 j
  | succ m =>
    apply rigid_seams m p (across_board v known) _ (fun x y => by simpa using center_board v known (by omega) x y)
    intro x y
    let swapped (x y : Bool) := p y x
    have tr : Pieces (m+1) (turn f) swapped := by
      intro a b i j il jl
      change view (m+1) f b a j i=profile (m+1) (p b a) i j
      rw [known b a j i jl il,(profile_good (m+1) (p b a)).sym]
    exact across_board (turn_valid v) tr y x

theorem even_recognition {m : ℕ} {f : Field} (v : rectvalid (2*m) (2*m) f)
    {p : Corners m} (known : Pieces m f p) :
    f=fun z => profile m (p false false) (depth (2*m) z.1) (depth (2*m) z.2) := by
  have unique := quadrant_rigidity v known
  have coord_at (i : ℕ) (il : 1 ≤ i) (iu : i ≤ 2*m) : ∃ b, coord m b (depth (2*m) i)=i := by
    by_cases l : i ≤ m
    · exact ⟨false,by dsimp [coord,depth]; omega⟩
    · exact ⟨true,by dsimp [coord,depth]; omega⟩
  have cropped (i : ℕ) : depth (2*m) i ≤ m := by dsimp [depth]; omega
  funext ⟨i,j⟩
  by_cases ok : inside (2*m) (2*m) i j
  · obtain ⟨il,iu,jl,ju⟩ := ok
    obtain ⟨x,xx⟩ := coord_at i il iu; obtain ⟨y,yy⟩ := coord_at j jl ju
    have value := known x y _ _ (cropped i) (cropped j)
    dsimp only [view] at value; rw [xx,yy,unique x y] at value; exact value
  · rw [v.1 i j ok]
    have boundary : depth (2*m) i=0 ∨ depth (2*m) j=0 := by dsimp [inside,depth] at *; omega
    have g := profile_good m (p false false)
    rcases boundary with z|z
    · rw [z,g.base]
    · rw [z,g.sym,g.base]

end GridGluing
#print axioms GridGluing.quadrant_rigidity
#print axioms GridGluing.even_recognition
