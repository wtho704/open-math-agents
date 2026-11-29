import GridCornerGrowth

/-! Dhar's condition characterizes the greatest zero-boundary integer potential. -/
namespace GridCorner
open GridProfile OMA.S_oeis_a395110 Finset

abbrev Cell := ℕ × ℕ
def mark (S : Finset Cell) (p : Cell) : ℤ := if p∈S then 1 else 0

/-- At a marked point the Laplacian of the indicator is four minus its
number of marked neighbors. -/
def Burns (h w : ℕ) (f : Field) :=
  ∀ S : Finset Cell, S.Nonempty → (∀ p∈S, inside h w p.1 p.2) →
    ∃ p∈S, 4 ≤ lap f p.1 p.2+lap (mark S) p.1 p.2

theorem mark_nonneg (S : Finset Cell) (p : Cell) : 0 ≤ mark S p := by dsimp [mark]; split <;> omega

theorem greatest_burns {h w : ℕ} {f : Field} (v : rectK h w 3 f)
    (top : ∀ g, Sub h w g → ∀ p, g p ≤ f p) : Burns h w f := by
  intro S non sites; by_contra! fail
  let g := f+mark S
  have sub : Sub h w g := by
    refine ⟨?_,?_⟩
    · intro i j out; have ex : (i,j)∉S := fun e => out (sites (i,j) e)
      simp [g,mark,ex,v.1 _ _ out]
    · intro i j ok; have e : lap g i j=lap f i j+lap (mark S) i j := by dsimp [g,lap]; ring
      rw [e]; by_cases member : (i,j)∈S
      · have k := fail (i,j) member; dsimp at k; omega
      · have k := (v.2 _ _ ok).2
        have a := mark_nonneg S (i-1,j); have b := mark_nonneg S (i+1,j)
        have c := mark_nonneg S (i,j-1); have d := mark_nonneg S (i,j+1)
        have z : mark S (i,j)=0 := by simp [mark,member]
        dsimp only [lap] at k ⊢; omega
  obtain ⟨p,mem⟩ := non
  have z := top g sub p
  simpa [g,mark,mem] using z

theorem burns_greatest {h w : ℕ} {f : Field} (v : rectK h w 3 f) (burn : Burns h w f)
    (g : Field) (sub : Sub h w g) (p : Cell) : g p ≤ f p := by
  classical
  by_contra! bad
  let B := Icc 1 h ×ˢ Icc 1 w
  have board (q : Cell) : q∈B ↔ inside h w q.1 q.2 := by simp [B,inside,and_assoc]
  have outside (q : Cell) (out : q∉B) : (g-f) q=0 := by
    have no : ¬inside h w q.1 q.2 := fun ok => out ((board q).mpr ok)
    simp [sub.off _ _ no,v.1 _ _ no]
  have pin : p∈B := by
    by_contra no; have z := outside p no; change g p-f p=0 at z; omega
  obtain ⟨q,qin,maximal⟩ := exists_max_image B (g-f) ⟨p,pin⟩
  let M := (g-f) q
  have pos : 0 < M := by have z := maximal p pin; change g p-f p ≤ M at z; omega
  let S := B.filter (fun t => (g-f) t=M)
  have existsS : S.Nonempty := ⟨q,mem_filter.mpr ⟨qin,rfl⟩⟩
  obtain ⟨⟨i,j⟩,ins,spend⟩ := burn S existsS (fun t hit => (board t).mp (mem_filter.mp hit).1)
  have here := (mem_filter.mp ins).2; change g (i,j)-f (i,j)=M at here
  have ok := (board (i,j)).mp (mem_filter.mp ins).1
  have bound (t : Cell) : g t-f t ≤ M-1+mark S t := by
    by_cases yes : t∈S
    · have eq := (mem_filter.mp yes).2; change g t-f t=M at eq; simp [mark,yes,eq]
    · rw [mark,if_neg yes,add_zero]
      by_cases tB : t∈B
      · have mx := maximal t tB; change g t-f t ≤ M at mx
        have ne : g t-f t≠M := fun e => yes (mem_filter.mpr ⟨tB,e⟩)
        omega
      · have zero := outside t tB; change g t-f t=0 at zero; omega
  have l := bound (i-1,j); have r := bound (i+1,j); have b := bound (i,j-1); have t := bound (i,j+1)
  have ub := sub.cap i j ok; have one : mark S (i,j)=1 := by simp [mark,ins]
  dsimp only [lap] at spend ub; omega

theorem burning_characterization {h w : ℕ} {f : Field} (v : rectK h w 3 f) :
    Burns h w f ↔ ∀ g, Sub h w g → ∀ p, g p ≤ f p := ⟨burns_greatest v,greatest_burns v⟩

/-- The maximal corner bound expressed directly for the lattice potential
whose stable Laplacian passes the burning test. -/
theorem unique_burning_potential (h w : ℕ) : ∃! f : Field, rectK h w 3 f ∧ Burns h w f := by
  obtain ⟨f,v,up⟩ := greatest_field h w
  refine ⟨f,⟨v,greatest_burns v up⟩,?_⟩
  rintro g ⟨ok,fire⟩; funext p
  exact le_antisymm (up g ⟨ok.1,fun i j s => (ok.2 i j s).2⟩ p)
    (burns_greatest ok fire f ⟨v.1,fun i j s => (v.2 i j s).2⟩ p)

end GridCorner
#print axioms GridCorner.burning_characterization
#print axioms GridCorner.unique_burning_potential
