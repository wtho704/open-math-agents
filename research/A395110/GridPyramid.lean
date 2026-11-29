import GridLayers
import GridSpectrum

/-! All sufficiently wide capped pyramids and the height-three frame are valid. -/
namespace GridProfile
open OMA.S_oeis_a395110

def distance (s i : ℕ) := min i (s+1-i)

theorem pyramid_formula (k h w i j : ℕ) :
    pyramid k h w (i,j)=((min k (min (distance h i) (distance w j)):ℕ):ℤ) := by
  classical
  induction k generalizing h w i j with
  | zero => simp [pyramid]
  | succ k ih =>
    simp only [pyramid,liftLayer]
    split
    · rename_i ok
      obtain ⟨il,iu,jl,ju⟩ := ok
      rw [ih]
      dsimp [distance]; omega
    · rename_i bad
      dsimp [inside] at bad
      dsimp [distance]; omega

theorem tent_direction (s i k : ℕ) (ki : k ≤ s/2) (il : 1 ≤ i) (iu : i ≤ s) :
    bit (2*((min k (distance s i):ℕ):ℤ) - (min k (distance s (i-1)):ℕ) - (min k (distance s (i+1)):ℕ)) := by
  dsimp [bit,distance]; omega

theorem pyramid_valid (k h w : ℕ) (kh : k ≤ h/2) (kw : k ≤ w/2) : rectvalid h w (pyramid k h w) := by
  constructor
  · intro i j out; rw [pyramid_formula]; dsimp [distance,inside] at *; omega
  · intro i j ⟨il,iu,jl,ju⟩
    have x := tent_direction h i (min k (distance w j)) (by omega) il iu
    have y := tent_direction w j (min k (distance h i)) (by omega) jl ju
    unfold lap
    simp only [pyramid_formula]
    have sw (p q r : ℕ) : min (min p q) r=min p (min r q) := by omega
    simp only [min_assoc] at y; simp only [sw k (distance w j)] at x
    unfold bit at x y; omega

theorem pyramid_cap (k h w : ℕ) : Ceiling (k:ℤ) (pyramid k h w) := by
  intro i j; rw [pyramid_formula]; exact_mod_cast min_le_left .. 

def line (s i : ℕ) (a : ℤ) : ℤ := if 1 ≤ i ∧ i ≤ s then a+(if 2 ≤ i ∧ i < s then 1 else 0) else 0

theorem line_direction (s i : ℕ) (a : ℤ) (sa : 4 ≤ s) (il : 1 ≤ i) (iu : i ≤ s) (alo : 1 ≤ a) (ahi : a ≤ 2) :
    bit (2*line s i a-line s (i-1) a-line s (i+1) a) := by
  dsimp [line,bit]; split_ifs <;> omega

theorem frame_valid (h w : ℕ) (hh : 4 ≤ h) (ww : 4 ≤ w) : rectvalid h w (frame h w) := by
  classical
  constructor
  · intro i j out; simp [frame,out]
  · intro i j ⟨il,iu,jl,ju⟩
    let a : ℤ := 1+if core w j then 1 else 0
    let b : ℤ := 1+if core h i then 1 else 0
    have gx (x : ℕ) : frame h w (x,j)=line h x a := by
      dsimp [frame,line,a,inside,core]; split_ifs <;> omega
    have gy (y : ℕ) : frame h w (i,y)=line w y b := by
      dsimp [frame,line,b,inside,core]; split_ifs <;> omega
    have X := line_direction h i a hh il iu (by dsimp [a]; split <;> omega) (by dsimp [a]; split <;> omega)
    have Y := line_direction w j b ww jl ju (by dsimp [b]; split <;> omega) (by dsimp [b]; split <;> omega)
    simp only [←gx] at X; simp only [←gy] at Y; dsimp only [bit] at X Y
    unfold lap; omega

theorem frame_cap (h w : ℕ) : Ceiling 3 (frame h w) := by
  classical intro i j; dsimp [frame]; split_ifs <;> omega

end GridProfile
#print axioms GridProfile.pyramid_valid
#print axioms GridProfile.frame_valid
