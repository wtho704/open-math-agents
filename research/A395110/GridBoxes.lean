import GridCounts

/-! A kernel-checked interval certificate for finite rectangular counts.
All bounds follow directly from one of the original five-point inequalities. -/
namespace GridBoxes
open GridProfile OMA.S_oeis_a395110

abbrev Cell := ℕ × ℕ
abbrev Bounds := ℤ × ℤ
abbrev Box := Array (Array Bounds)
def contains (b : Bounds) (v : ℤ) := b.1 ≤ v ∧ v ≤ b.2
def tab (h w : ℕ) (g : ℕ → ℕ → Bounds) : Box :=
  Array.ofFn (n:=h+1) (fun i => Array.ofFn (n:=w+1) (fun j => g i.val j.val))
instance inside_dec (h w x y : ℕ) : Decidable (inside h w x y) :=
  inferInstanceAs (Decidable (1 ≤ x ∧ x ≤ h ∧ 1 ≤ y ∧ y ≤ w))
def read (h w : ℕ) (B : Box) (p : Cell) : Bounds :=
  if inside h w p.1 p.2 then (B.getD p.1 #[]).getD p.2 (0,0) else (0,0)
def Holds (h w : ℕ) (B : Box) (f : Field) := ∀ p, contains (read h w B p) (f p)

theorem read_tab {h w : ℕ} (g : ℕ → ℕ → Bounds) {i j : ℕ} (ok : inside h w i j) :
    read h w (tab h w g) (i,j)=g i j := by
  obtain ⟨il,iu,jl,ju⟩ := ok
  simp [read,show inside h w i j from ⟨il,iu,jl,ju⟩,tab,Array.getD,
    show i<h+1 by omega,show j<w+1 by omega]

theorem holds_tab {h w : ℕ} {f : Field} (v : rectvalid h w f) (g : ℕ → ℕ → Bounds)
    (inside_ok : ∀ i j, inside h w i j → contains (g i j) (f (i,j))) : Holds h w (tab h w g) f := by
  rintro ⟨i,j⟩; by_cases ok : inside h w i j
  · rw [read_tab g ok]; exact inside_ok i j ok
  · simp [read,contains,ok,v.1 i j ok]

def initial (h w : ℕ) : Box := tab h w (fun i j => (0,min (ridge h i) (ridge w j)))

theorem initial_sound {h w : ℕ} {f : Field} (v : rectvalid h w f) : Holds h w (initial h w) f := by
  apply holds_tab v
  intro i j ⟨il,iu,jl,ju⟩
  have x := sharp_row_bound v i j (by omega) (by omega)
  have y := sharp_row_bound (turn_valid v) j i (by omega) (by omega)
  exact ⟨everywhere_nonnegative v i j,le_min x y⟩

def meet (a b : Bounds) : Bounds := (max a.1 b.1,min a.2 b.2)
theorem meet_ok {a b : Bounds} {v : ℤ} (x : contains a v) (y : contains b v) : contains (meet a b) v :=
  ⟨max_le x.1 y.1,le_min x.2 y.2⟩

def forward (a b c d : Bounds) : Bounds :=
  ((a.1+b.1+c.1+d.1+3)/4,(a.2+b.2+c.2+d.2+2)/4)
def backward (center a b c : Bounds) : Bounds :=
  (4*center.1-2-a.2-b.2-c.2,4*center.2-a.1-b.1-c.1)

def useNeighbor (h w : ℕ) (B : Box) (p a b c : Cell) (previous : Bounds) : Bounds :=
  if inside h w p.1 p.2 then meet previous
    (backward (read h w B p) (read h w B a) (read h w B b) (read h w B c)) else previous

theorem neighbor_ok {h w : ℕ} {f : Field} (v : rectvalid h w f) {B : Box} (good : Holds h w B f)
    (p a b c t : Cell) (rel : lap f p.1 p.2=4*f p-f t-f a-f b-f c)
    {prev : Bounds} (hp : contains prev (f t)) : contains (useNeighbor h w B p a b c prev) (f t) := by
  dsimp only [useNeighbor]; split
  · rename_i ok
    apply meet_ok hp
    have lp := v.2 p.1 p.2 ok; rw [rel] at lp
    obtain ⟨pl,pu⟩ := good p; obtain ⟨al,au⟩ := good a
    obtain ⟨bl,bu⟩ := good b; obtain ⟨cl,cu⟩ := good c
    dsimp [contains,backward]; omega
  · exact hp

def cellStep (h w : ℕ) (B : Box) (i j : ℕ) : Bounds :=
  let get := read h w B
  let add := useNeighbor h w B
  let s := meet (get (i,j)) (forward (get (i-1,j)) (get (i+1,j)) (get (i,j-1)) (get (i,j+1)))
  let s := add (i-1,j) (i-2,j) (i-1,j-1) (i-1,j+1) s
  let s := add (i+1,j) (i+2,j) (i+1,j-1) (i+1,j+1) s
  let s := add (i,j-1) (i-1,j-1) (i+1,j-1) (i,j-2) s
  add (i,j+1) (i-1,j+1) (i+1,j+1) (i,j+2) s

theorem cellStep_ok {h w : ℕ} {f : Field} (v : rectvalid h w f) {B : Box} (good : Holds h w B f)
    (i j : ℕ) (ok : inside h w i j) : contains (cellStep h w B i j) (f (i,j)) := by
  have il := ok.1; have jl := ok.2.2.1
  dsimp only [cellStep]
  apply neighbor_ok v good _ _ _ _ (i,j) (by simp [lap]; ring)
  apply neighbor_ok v good _ _ _ _ (i,j) (by
    simp only [lap,Nat.sub_add_cancel jl,show j-1-1=j-2 by omega]; ring)
  apply neighbor_ok v good _ _ _ _ (i,j) (by simp [lap])
  apply neighbor_ok v good _ _ _ _ (i,j) (by
    simp only [lap,Nat.sub_add_cancel il,show i-1-1=i-2 by omega]; ring)
  apply meet_ok (good (i,j))
  have lp := v.2 i j ok
  obtain ⟨al,au⟩ := good (i-1,j); obtain ⟨bl,bu⟩ := good (i+1,j)
  obtain ⟨cl,cu⟩ := good (i,j-1); obtain ⟨dl,du⟩ := good (i,j+1)
  dsimp [contains,forward]; dsimp [lap] at lp; omega

def sweep (h w : ℕ) (B : Box) := tab h w (fun i j => if inside h w i j then cellStep h w B i j else (0,0))
def iterate (h w : ℕ) (B : Box) : ℕ → Box
  | 0 => B
  | n+1 => sweep h w (iterate h w B n)

theorem iterate_sound {h w : ℕ} {f : Field} (v : rectvalid h w f) {B : Box} (good : Holds h w B f)
    (n : ℕ) : Holds h w (iterate h w B n) f := by
  induction n with
  | zero => exact good
  | succ n ih =>
    apply holds_tab v
    intro i j ok; simp only [if_pos ok]; exact cellStep_ok v ih i j ok

def cut (h w : ℕ) (B : Box) (p : Cell) (k : ℤ) (left : Bool) : Box :=
  tab h w fun i j =>
    let b := read h w B (i,j)
    if (i,j)=p then (if left then (b.1,min k b.2) else (max (k+1) b.1,b.2)) else b

theorem cut_sound {h w : ℕ} {f : Field} (v : rectvalid h w f) {B : Box} (good : Holds h w B f)
    (p : Cell) (k : ℤ) : Holds h w (cut h w B p k true) f ∨ Holds h w (cut h w B p k false) f := by
  by_cases small : f p≤k
  · left; apply holds_tab v; intro i j _
    have old := good (i,j); by_cases e : (i,j)=p
    · subst p; simp [contains] at old ⊢; omega
    · simpa [e] using old
  · right; apply holds_tab v; intro i j _
    have old := good (i,j); by_cases e : (i,j)=p
    · subst p; simp [contains] at old ⊢; omega
    · simpa [e] using old

def fixed (B : Box) := B.all fun row => row.all fun b => decide (b.1=b.2)

theorem fixed_read {B : Box} (eq : fixed B=true) (h w : ℕ) (p : Cell) :
    (read h w B p).1=(read h w B p).2 := by
  dsimp only [read]; split
  · have all := Array.all_eq_true_iff_forall_mem.mp eq
    by_cases x : p.1<B.size
    · have rr := Array.all_eq_true_iff_forall_mem.mp (all B[p.1] (Array.getElem_mem x))
      by_cases y : p.2<B[p.1].size
      · have ok := rr B[p.1][p.2] (Array.getElem_mem y)
        simpa [Array.getD,x,y] using ok
      · simp [Array.getD,x,y]
    · simp [Array.getD,x]
  · rfl

inductive Tree where
  | empty (rounds : ℕ) (i j : ℕ)
  | one (rounds : ℕ)
  | branch (rounds i j : ℕ) (k : ℤ) (left right : Tree)
  deriving Repr

def capacity : Tree → ℕ
  | .empty .. => 0
  | .one _ => 1
  | .branch _ _ _ _ l r => capacity l+capacity r

def check (h w : ℕ) (B : Box) : Tree → Bool
  | .empty n i j =>
    let b := read h w (iterate h w B n) (i,j)
    decide (b.2<b.1)
  | .one n => fixed (iterate h w B n)
  | .branch n i j k l r =>
    let a := iterate h w B n
    check h w (cut h w a (i,j) k true) l && check h w (cut h w a (i,j) k false) r

theorem covers (h w : ℕ) (B : Box) (t : Tree) (verified : check h w B t=true) :
    ∃ fs : List Field, fs.length=capacity t ∧ ∀ f, rectvalid h w f → Holds h w B f → f∈fs := by
  induction t generalizing B with
  | empty n i j =>
    refine ⟨[],rfl,?_⟩; intro f v good
    have e := iterate_sound v good n (i,j)
    simp only [check,decide_eq_true_eq] at verified; dsimp only [contains] at e; omega
  | one n =>
    let a := iterate h w B n
    let field : Field := fun p => (read h w a p).1
    refine ⟨[field],rfl,?_⟩; intro f v good
    have e : f=field := by
      funext p; have val := iterate_sound v good n p
      have s := fixed_read (B:=a) verified h w p
      change (read h w a p).1 ≤ f p ∧ f p ≤ (read h w a p).2 at val
      dsimp only [field]; omega
    simp [e]
  | branch n i j k l r ih₁ ih₂ =>
    simp only [check,Bool.and_eq_true] at verified
    obtain ⟨ls,ll,lc⟩ := ih₁ _ verified.1
    obtain ⟨rs,rl,rc⟩ := ih₂ _ verified.2
    refine ⟨ls++rs,by simp [capacity,ll,rl],?_⟩
    intro f v good
    rcases cut_sound v (iterate_sound v good n) (i,j) k with x|x
    · exact List.mem_append_left _ (lc f v x)
    · exact List.mem_append_right _ (rc f v x)

theorem count_of_check (h w : ℕ) (t : Tree) (ok : check h w (initial h w) t=true)
    (size : capacity t=2^(min h w/2)) : Nat.card {f : Field // rectvalid h w f}=2^(min h w/2) := by
  obtain ⟨fs,length,cover⟩ := covers h w _ t ok
  apply le_antisymm _ (rect_count_lower ..)
  rw [←size,←length]
  exact listed_upper _ fs (fun f v => cover f v (initial_sound v))

end GridBoxes
#print axioms GridBoxes.count_of_check
