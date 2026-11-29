import GridLayers

/-! Complete shape classification for every rectangular solution of height at most three. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem flat_sees_edge {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 4 ≤ h) (p : Positive h w f)
    (flat : ∀ i j, core h i → core w j → f (i,j)=1) {i j : ℕ} (s : side h i) (cj : core w j) :
    f (i,j)=1 := by
  let x := inward h i
  obtain ⟨xl,xu⟩ := inward_core hh s
  have xL : 2 ≤ x := xl; have xU : x < h := xu
  obtain ⟨jl,ju⟩ := cj
  have cv := flat x j ⟨xL,xU⟩ ⟨jl,ju⟩
  have nbr := contact cv (v.2 x j ⟨by omega,by omega,by omega,by omega⟩).1
    (p _ _ (by dsimp [inside]; omega)) (p _ _ (by dsimp [inside]; omega))
    (p _ _ (by dsimp [inside]; omega)) (p _ _ (by dsimp [inside]; omega))
  rcases (show x-1=i ∨ x+1=i from inward_neighbor hh s) with e|e
  · simpa [e] using nbr.1
  · simpa [e] using nbr.2.1

theorem bounded_three {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 4 ≤ h) (ww : 4 ≤ w)
    (cap : Ceiling 3 f) : f=(fun _ => 0) ∨ f=pyramid 1 h w ∨ f=pyramid 2 h w ∨ f=pyramid 3 h w ∨ f=frame h w := by
  classical
  rcases zero_or_positive v with z|p
  · exact Or.inl z
  right
  change Positive h w f at p
  have corner {i j : ℕ} (s : side h i) (t : side w j) : f (i,j)=1 := by
    have x := side_range (by omega) s; have y := side_range (by omega) t
    have l := p i j ⟨x.1,x.2,y.1,y.2⟩
    have u := corner_ceiling v hh ww cap s t; omega
  by_cases one : f (2,2)=1
  · left; apply const_one v
    have flat (i j : ℕ) (c : core h i) (d : core w j) := (core_one v p c d).mpr one
    intro i j ok
    rcases side_or_core ok.1 ok.2.1 with s|c <;> rcases side_or_core ok.2.2.1 ok.2.2.2 with t|d
    · exact corner s t
    · exact flat_sees_edge v hh p flat s d
    · exact flat_sees_edge (turn_valid v) ww p.turn (fun y x cy cx => flat x y cx cy) t c
    · exact flat i j c d
  right
  have c2 : CoreTwo h w f := by
    intro i j cx cy
    have ne := mt (core_one v p cx cy).mp one
    have l := p i j ⟨by have := cx.1; omega,by have := cx.2; omega,
      by have := cy.1; omega,by have := cy.2; omega⟩
    omega
  obtain ⟨xs,ys⟩ := coordinated_edges v hh ww p c2 cap
  by_cases low : f (1,2)=1
  · have rim : OneRim h w f := by
      intro i j ok e
      rcases e with s|t
      · rcases side_or_core ok.2.2.1 ok.2.2.2 with t|d
        · exact corner s t
        · exact (xs i j s d).trans low
      · rcases side_or_core ok.1 ok.2.1 with s|c
        · exact corner s t
        · exact (ys i j c t).trans low
    have g := peel_valid v (by omega) (by omega) rim
    have lift := unpeel v (by omega) (by omega) rim
    rcases bounded_two g (by omega) (by omega) (peel_positive (by omega) (by omega) c2) (peel_cap cap) with a|a
    · left; rw [lift,a]; rfl
    · right; left; rw [lift,a]; rfl
  · right; right
    have b₁ := p 1 2 ⟨by omega,by omega,by omega,by omega⟩
    have b₂ := edge_ceiling v (by omega) cap (show side h 1 from Or.inl rfl) (j:=2) (by omega) (by omega)
    have base : f (1,2)=2 := by omega
    have diag := inner_corner_from_edge v hh ww p c2 cap
      (show side h 1 from Or.inl rfl) (show side w 1 from Or.inl rfl)
    have three : f (2,2)=3 := by simpa [inward,base] using diag
    have vertical {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ h) (cj : core w j) : 2 ≤ f (i,j) := by
      rcases side_or_core il ih with s|c
      · rw [xs i j s cj,base]
      · exact c2 i j c cj
    have horizontal {i j : ℕ} (ci : core h i) (jl : 1 ≤ j) (ju : j ≤ w) : 2 ≤ f (i,j) := by
      rcases side_or_core jl ju with t|d
      · rw [ys i j ci t,base]
      · exact c2 i j ci d
    have inside_three {i j : ℕ} (c : core h i) (d : core w j) : f (i,j)=3 := by
      have root := core_contact v 2 (by
        intro x y cx cy
        obtain ⟨xl,xu⟩ := cx; obtain ⟨yl,yu⟩ := cy
        exact ⟨vertical (by omega) (by omega) ⟨yl,yu⟩,vertical (by omega) (by omega) ⟨yl,yu⟩,
          horizontal ⟨xl,xu⟩ (by omega) (by omega),horizontal ⟨xl,xu⟩ (by omega) (by omega)⟩) c d
      have ne : f (i,j)≠2 := by intro e; have := root.mp e; omega
      have l := c2 i j c d; have u := cap i j; omega
    funext ⟨i,j⟩
    by_cases ok : inside h w i j
    · simp only [frame,if_pos ok]
      rcases side_or_core ok.1 ok.2.1 with s|c <;> rcases side_or_core ok.2.2.1 ok.2.2.2 with t|d
      · have a : ¬core h i := fun c => core_not_side c s
        have b : ¬core w j := fun d => core_not_side d t
        simp [a,b,corner s t]
      · have a : ¬core h i := fun c => core_not_side c s
        simp [a,d,xs i j s d,base]
      · have b : ¬core w j := fun d => core_not_side d t
        simp [c,b,ys i j c t,base]
      · simp [c,d,inside_three c d]
    · simp [frame,ok,v.1 i j ok]

end GridProfile
#print axioms GridProfile.bounded_three
