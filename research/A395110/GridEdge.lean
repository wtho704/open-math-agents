import GridBox

/-! The four boundary sides are synchronized whenever the maximum is at most three. -/
namespace GridProfile
open OMA.S_oeis_a395110
abbrev Field := ℕ × ℕ → ℤ
def turn (f : Field) (p : ℕ × ℕ) := f (p.2,p.1)
@[simp] theorem turn_apply (f : Field) (i j : ℕ) : turn f (i,j)=f (j,i) := rfl
theorem turn_valid {h w : ℕ} {f : Field} (v : rectvalid h w f) : rectvalid w h (turn f) := by
  constructor
  · intro x y out; exact v.1 y x (by dsimp [inside] at *; tauto)
  · intro x y iH
    have H := v.2 y x ⟨iH.2.2.1,iH.2.2.2,iH.1,iH.2.1⟩
    dsimp [lap,turn] at *; omega

def Positive (h w : ℕ) (f : Field) := ∀ i j, inside h w i j → 1 ≤ f (i,j)
def CoreTwo (h w : ℕ) (f : Field) := ∀ i j, core h i → core w j → 2 ≤ f (i,j)
def Ceiling (K : ℤ) (f : Field) := ∀ i j, f (i,j) ≤ K

theorem Positive.turn {h w : ℕ} {f : Field} (p : Positive h w f) : Positive w h (GridProfile.turn f) :=
  fun _ _ H => p _ _ ⟨H.2.2.1,H.2.2.2,H.1,H.2.1⟩
theorem CoreTwo.turn {h w : ℕ} {f : Field} (p : CoreTwo h w f) : CoreTwo w h (GridProfile.turn f) :=
  fun _ _ y x => p _ _ x y
theorem Ceiling.turn {K : ℤ} {f : Field} (p : Ceiling K f) : Ceiling K (GridProfile.turn f) := fun _ _ => p _ _

theorem side_range {h i : ℕ} (hh : 1 ≤ h) (s : side h i) : 1 ≤ i ∧ i ≤ h := by
  rcases s with e|e <;> omega

theorem inward_core {h i : ℕ} (hh : 4 ≤ h) (s : side h i) : core h (inward h i) := by
  rcases s with e|e <;> dsimp [inward,core] <;> split <;> omega

theorem inward_neighbor {h i : ℕ} (hh : 4 ≤ h) (s : side h i) :
    inward h i-1=i ∨ inward h i+1=i := by
  rcases s with e|e <;> dsimp [inward] <;> split <;> omega

theorem side_lap {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h)
    {i : ℕ} (s : side h i) (j : ℕ) :
    lap f i j=4*f (i,j)-f (inward h i,j)-f (i,j-1)-f (i,j+1) := by
  rcases s with e|e
  · subst i; simp [lap,inward,v.1 0 j (by simp [inside])]
  · subst i
    simp only [lap,inward,if_neg (show h≠1 by omega),v.1 (h+1) j (by dsimp [inside]; omega),sub_zero]

theorem edge_ceiling {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h) (cap : Ceiling 3 f)
    {i j : ℕ} (s : side h i) (jl : 1 ≤ j) (ju : j ≤ w) : f (i,j) ≤ 2 := by
  obtain ⟨il,iu⟩ := side_range (by omega) s
  have l := (v.2 i j ⟨il,iu,jl,ju⟩).2
  rw [side_lap v hh s] at l
  have := cap (inward h i) j; have := cap i (j-1); have := cap i (j+1); omega

theorem corner_lap {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h) (ww : 2 ≤ w)
    {i j : ℕ} (s : side h i) (t : side w j) :
    lap f i j = 4*f (i,j)-f (inward h i,j)-f (i,inward w j) := by
  rw [side_lap v hh s]
  rcases t with e|e
  · subst j; simp [inward,v.1 i 0 (by simp [inside])]
  · subst j; simp [inward,show w≠1 by omega,v.1 i (w+1) (by dsimp [inside]; omega)]

theorem corner_ceiling {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 4 ≤ h) (ww : 4 ≤ w)
    (cap : Ceiling 3 f) {i j : ℕ} (s : side h i) (t : side w j) : f (i,j) ≤ 1 := by
  have ci := inward_core hh s; have cj := inward_core ww t
  have l := edge_ceiling v (by omega) cap s (j:=inward w j) (by have := cj.1; omega) (by have := cj.2; omega)
  have r := edge_ceiling (turn_valid v) (by omega) cap.turn t (j:=inward h i)
    (by have := ci.1; omega) (by have := ci.2; omega)
  have iR := side_range (by omega) s; have jR := side_range (by omega) t
  have lapb := (v.2 i j ⟨iR.1,iR.2,jR.1,jR.2⟩).2
  rw [corner_lap v (by omega) (by omega) s t] at lapb
  dsimp only [turn] at r; omega

theorem edge_one {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 4 ≤ h)
    (p : Positive h w f) (core2 : CoreTwo h w f) {i j : ℕ} (s : side h i) (cj : core w j)
    (one : f (i,j)=1) :
    f (i,j-1)=1 ∧ f (i,j+1)=1 ∧ f (inward h i,j)=2 := by
  have iR := side_range (by omega) s
  obtain ⟨jl,ju⟩ := cj
  have pL := p i (j-1) ⟨iR.1,iR.2,by omega,by omega⟩
  have pR := p i (j+1) ⟨iR.1,iR.2,by omega,by omega⟩
  have inner := core2 (inward h i) j (inward_core hh s) ⟨jl,ju⟩
  have lp := (v.2 i j ⟨iR.1,iR.2,by omega,by omega⟩).1
  rw [side_lap v (by omega) s] at lp; omega

theorem edge_constant {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 4 ≤ h)
    (p : Positive h w f) (core2 : CoreTwo h w f) (cap : Ceiling 3 f)
    {i j : ℕ} (s : side h i) (cj : core w j) : f (i,j)=f (i,2) := by
  have one := walk_iff 2 (w-1) (fun z => f (i,z)=1) (by
    intro x xl xu
    constructor
    · intro e
      simpa using (edge_one v hh p core2 s (show core w (x+1) from ⟨by omega,by omega⟩) e).1
    · intro e
      exact (edge_one v hh p core2 s (show core w x from ⟨by omega,by omega⟩) e).2.1) j cj.1 (by have := cj.2; omega)
  have iR := side_range (by omega) s
  obtain ⟨jl,ju⟩ := cj
  have r₁ := p i j ⟨iR.1,iR.2,by omega,by omega⟩
  have r₂ := p i 2 ⟨iR.1,iR.2,by omega,by omega⟩
  have u₁ := edge_ceiling v (by omega) cap s (j:=j) (by omega) (by omega)
  have u₂ := edge_ceiling v (by omega) cap s (j:=2) (by omega) (by omega)
  change f (i,j)=1 ↔ f (i,2)=1 at one; omega

theorem inner_corner_from_edge {h w : ℕ} {f : Field} (v : rectvalid h w f)
    (hh : 4 ≤ h) (ww : 4 ≤ w) (p : Positive h w f) (core2 : CoreTwo h w f) (cap : Ceiling 3 f)
    {i j : ℕ} (s : side h i) (t : side w j) :
    f (inward h i,inward w j)=f (i,inward w j)+1 := by
  let y := inward w j
  obtain ⟨yl,yu⟩ := inward_core ww t
  have yL : 2 ≤ y := yl; have yU : y < w := yu
  have iR := side_range (by omega) s
  have pE := p i y ⟨iR.1,iR.2,by omega,by omega⟩
  have uE := edge_ceiling v (by omega) cap s (j:=y) (by omega) (by omega)
  change f (inward h i,y)=f (i,y)+1
  by_cases one : f (i,y)=1
  · have d := (edge_one v hh p core2 s (show core w y from ⟨yL,yU⟩) one).2.2
    omega
  have lp := (v.2 i y ⟨iR.1,iR.2,by omega,by omega⟩).2
  rw [side_lap v (by omega) s] at lp
  have l := edge_ceiling v (by omega) cap s (j:=y-1) (by omega) (by omega)
  have r := edge_ceiling v (by omega) cap s (j:=y+1) (by omega) (by omega)
  have corner := corner_ceiling v hh ww cap s t
  have uc := cap (inward h i) y
  have neigh : y-1=j ∨ y+1=j := inward_neighbor ww t
  rcases neigh with eq|eq
  · rw [eq] at lp; omega
  · rw [eq] at lp; omega

theorem coordinated_edges {h w : ℕ} {f : Field} (v : rectvalid h w f)
    (hh : 4 ≤ h) (ww : 4 ≤ w) (p : Positive h w f) (core2 : CoreTwo h w f) (cap : Ceiling 3 f) :
    (∀ i j, side h i → core w j → f (i,j)=f (1,2)) ∧
    (∀ i j, core h i → side w j → f (i,j)=f (1,2)) := by
  have seam {i j : ℕ} (s : side h i) (t : side w j) : f (i,inward w j)=f (inward h i,j) := by
    have a := inner_corner_from_edge v hh ww p core2 cap s t
    have b := inner_corner_from_edge (turn_valid v) ww hh p.turn core2.turn cap.turn t s
    dsimp only [turn] at b; omega
  have xs : side h 1 := Or.inl rfl; have ys : side w 1 := Or.inl rfl
  have mid : f (1,2)=f (2,1) := by simpa [inward] using seam xs ys
  have row {i j : ℕ} (s : side h i) (c : core w j) := edge_constant v hh p core2 cap s c
  have col {i j : ℕ} (c : core h i) (t : side w j) : f (i,j)=f (2,j) :=
    edge_constant (turn_valid v) ww p.turn core2.turn cap.turn t c
  constructor
  · intro i j s c
    have z : f (i,2)=f (inward h i,1) := by simpa [inward] using seam s ys
    exact (row s c).trans (z.trans ((col (inward_core hh s) ys).trans mid.symm))
  · intro i j c t
    have z : f (1,inward w j)=f (2,j) := by simpa [inward] using seam xs t
    exact (col c t).trans (z.symm.trans (row xs (inward_core ww t)))

end GridProfile
#print axioms GridProfile.coordinated_edges
