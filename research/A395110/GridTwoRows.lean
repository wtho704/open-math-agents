import GridFibonacci
import GridRidge

/-! The exact two-row count at the critical next Laplacian ceiling. -/
namespace GridFibonacci
open GridProfile OMA.S_oeis_a395110

theorem line_max (w : ℕ) (g : ℕ → ℤ) (c K A : ℤ) (coeff : 2 ≤ c) (force : K ≤ (c-2)*(A+1))
    (l : g 0 ≤ A) (r : g (w+1) ≤ A)
    (rule : ∀ j, 1 ≤ j → j ≤ w → c*g j-g (j-1)-g (j+1) ≤ K) :
    ∀ j, j ≤ w+1 → g j ≤ A := by
  classical
  let f : Field := fun p => g p.2
  let M := rowMax w f 0
  have upper (j : ℕ) (jh : j ≤ w+1) : g j ≤ M := le_rowMax f 0 jh
  have hit : ∃ j, j ≤ w+1 ∧ g j=M := row_realized w f 0
  let k := Nat.find hit
  have chosen : k ≤ w+1 ∧ g k=M := Nat.find_spec hit
  have max_le : M ≤ A := by
    by_contra! large
    have kl : 1 ≤ k := by
      by_contra! no
      have z : k=0 := by omega
      rw [z] at chosen
      omega
    have ku : k ≤ w := by
      by_contra! no
      have z : k=w+1 := by omega
      rw [z] at chosen
      omega
    have absent := Nat.find_min hit (m:=k-1) (by dsimp only [k] at *; omega)
    have ne : g (k-1) ≠ M := fun e => absent ⟨by omega,e⟩
    have lhs := upper (k-1) (by omega); have rhs := upper (k+1) (by omega)
    have b := rule k kl ku; rw [chosen.2] at b
    have higher := mul_le_mul_of_nonneg_left (show A+1 ≤ M by omega) (show 0 ≤ c-2 by omega)
    have strict := lt_of_le_of_ne lhs ne
    linarith
  intro j jh; exact (upper j jh).trans max_le

theorem rows_equal {w : ℕ} {f : Field} (v : rectK 2 w 3 f) (j : ℕ) : f (1,j)=f (2,j) := by
  let g : ℕ → ℤ := fun j => f (1,j)-f (2,j)
  have off (j : ℕ) (out : j=0 ∨ w < j) : g j=0 := by
    dsimp [g]; rw [v.1 1 j (by dsimp [inside]; omega),v.1 2 j (by dsimp [inside]; omega)]; omega
  have rv (j : ℕ) (jl : 1 ≤ j) (ju : j ≤ w) :
      -3 ≤ 5*g j-g (j-1)-g (j+1) ∧ 5*g j-g (j-1)-g (j+1) ≤ 3 := by
    have x := v.2 1 j (by dsimp [inside]; omega); have y := v.2 2 j (by dsimp [inside]; omega)
    simp only [lap,Nat.reduceSub,Nat.reduceAdd,v.1 0 j (by simp [inside]),v.1 3 j (by simp [inside])] at x y
    dsimp [g]; omega
  by_cases jh : j ≤ w+1
  · have a := line_max w g 5 3 0 (by decide) (by decide) (by rw [off 0 (by simp)])
      (by rw [off (w+1) (by omega)]) (fun k kl ku => (rv k kl ku).2) j jh
    have b := line_max w (fun k => -g k) 5 3 0 (by decide) (by decide) (by rw [off 0 (by simp)]; decide)
      (by rw [off (w+1) (by omega)]; decide) (fun k kl ku => by have := (rv k kl ku).1; omega) j jh
    dsimp [g] at a b; omega
  · have := off j (by omega); dsimp [g] at this; omega

structure Line (w : ℕ) (g : ℕ → ℤ) : Prop where
  off : ∀ j, j=0 ∨ w < j → g j=0
  rule : ∀ j, 1 ≤ j → j ≤ w → 0 ≤ 3*g j-g (j-1)-g (j+1) ∧ 3*g j-g (j-1)-g (j+1) ≤ 3

theorem line_of_rows {w : ℕ} {f : Field} (v : rectK 2 w 3 f) : Line w (fun j => f (1,j)) := by
  refine ⟨fun j out => v.1 1 j (by dsimp [inside]; omega),?_⟩
  intro j jl ju; have x := v.2 1 j (by dsimp [inside]; omega)
  simp only [lap,Nat.reduceSub,Nat.reduceAdd,v.1 0 j (by simp [inside]),←rows_equal v] at x
  omega

def rows (g : ℕ → ℤ) (p : ℕ × ℕ) : ℤ := if p.1=1 ∨ p.1=2 then g p.2 else 0

theorem valid_rows {w : ℕ} {g : ℕ → ℤ} (a : Line w g) : rectK 2 w 3 (rows g) := by
  refine ⟨?_,?_⟩
  · intro i j out; dsimp [rows]; split
    · rename_i which; exact a.off j (by dsimp [inside] at out; omega)
    · rfl
  · intro i j ⟨il,iu,jl,ju⟩
    have b := a.rule j jl ju
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp [lap,rows] <;> omega

theorem recover_rows {w : ℕ} {f : Field} (v : rectK 2 w 3 f) : rows (fun j => f (1,j))=f := by
  funext ⟨i,j⟩; by_cases e : i=1 ∨ i=2
  · rcases e with rfl|rfl
    · simp [rows]
    · simpa [rows] using rows_equal v j
  · simp [rows,e,v.1 i j (by dsimp [inside]; omega)]

theorem range_line {w : ℕ} {g : ℕ → ℤ} (a : Line w g) (j : ℕ) : 0 ≤ g j ∧ g j ≤ 2 := by
  by_cases inside : j ≤ w+1
  · have hi := line_max w g 3 3 2 (by decide) (by decide)
      (by rw [a.off 0 (by simp)]; decide) (by rw [a.off (w+1) (by omega)]; decide)
      (fun k kl ku => (a.rule k kl ku).2) j inside
    have lo := line_max w (fun i => -g i) 3 0 0 (by decide) (by decide)
      (by rw [a.off 0 (by simp)]; decide) (by rw [a.off (w+1) (by omega)]; decide)
      (fun k kl ku => by have := (a.rule k kl ku).1; omega) j inside
    omega
  · rw [a.off j (by omega)]; decide

theorem positive_line {w : ℕ} {g : ℕ → ℤ} (a : Line w g) (start : g 1≠0) :
    ∀ i, 1 ≤ i → i ≤ w → 1 ≤ g i := by
  have nbr (i : ℕ) (il : 1 ≤ i) (iu : i ≤ w) (eq : g i=0) : g (i-1)=0 ∧ g (i+1)=0 := by
    have lo := (a.rule i il iu).1; have x := (range_line a (i-1)).1; have y := (range_line a (i+1)).1; omega
  intro i il iu
  have z := walk_iff 1 w (fun k => g k=0) (by
    intro k kl ku; exact ⟨fun e => by simpa using (nbr (k+1) (by omega) (by omega) e).1,
      fun e => (nbr k kl (by omega) e).2⟩) i il iu
  have := (range_line a i).1; by_contra! low; exact start (z.mp (by omega))

theorem zero_line {w : ℕ} {g : ℕ → ℤ} (a : Line w g) (start : g 1=0) : g=fun _ => 0 := by
  funext i; by_cases ii : 1 ≤ i ∧ i ≤ w
  · exact (walk_iff 1 w (fun k => g k=0) (by
      intro k kl ku
      have l := (a.rule k kl (by omega)).1; have r := (a.rule (k+1) (by omega) (by omega)).1
      have x := (range_line a (k-1)).1; have y := (range_line a (k+2)).1
      simp only [Nat.add_sub_cancel,show k+1+1=k+2 by omega] at r; constructor <;> intro e <;> omega) i ii.1 ii.2).mpr start
  · exact a.off i (by omega)

def digit (b : Bool) : ℤ := if b then 2 else 1
def draw (n : ℕ) (s : Stream) (j : ℕ) : ℤ := if 1 ≤ j ∧ j ≤ n+1 then digit (s (j-1)) else 0

theorem flags (a b c : Bool) (ok : a≠b → b=c) :
    0 ≤ 3*digit b-digit a-digit c ∧ 3*digit b-digit a-digit c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> simp_all [digit]

theorem draw_valid (n : ℕ) {s : Stream} (ok : Word n false true s) : Line (n+1) (draw n s) := by
  refine ⟨fun j out => by simp [draw,show ¬(1 ≤ j ∧ j ≤ n+1) by omega],?_⟩
  intro j jl ju
  by_cases e : j=1 ∨ j=n+1
  · have val : draw n s j=1 := by
      rcases e with rfl|rfl
      · simp [draw,ok.first,digit]
      · simp [draw,ok.last n le_rfl,digit]
    have lim (k : ℕ) : 0 ≤ draw n s k ∧ draw n s k ≤ 2 := by dsimp [draw,digit]; split_ifs <;> omega
    have z : draw n s (j-1)=0 ∨ draw n s (j+1)=0 := by
      rcases e with rfl|rfl
      · left; simp [draw]
      · right; simp [draw]
    have := lim (j-1); have := lim (j+1); omega
  · have sub := flags (s (j-2)) (s (j-1)) (s j) (by
      simpa only [show j-2+1=j-1 by omega,show j-2+2=j by omega] using ok.apart (j-2))
    simpa only [draw,if_pos (show 1 ≤ j ∧ j ≤ n+1 from ⟨jl,ju⟩),if_pos (show 1 ≤ j-1 ∧ j-1 ≤ n+1 by omega),
      if_pos (show 1 ≤ j+1 ∧ j+1 ≤ n+1 by omega),Nat.add_sub_cancel,show j-1-1=j-2 by omega] using sub

def decode (g : ℕ → ℤ) (i : ℕ) : Bool := decide (g (i+1)=2)

theorem decode_word {n : ℕ} {g : ℕ → ℤ} (a : Line (n+1) g) (nz : g 1≠0) :
    Word n false true (decode g) := by
  have first : g 1≠2 := by
    have l := (a.rule 1 (by omega) (by omega)).2; have u := (range_line a 2).2
    simp only [Nat.reduceSub,Nat.reduceAdd,a.off 0 (by simp)] at l; omega
  have last : g (n+1)≠2 := by
    have l := (a.rule (n+1) (by omega) le_rfl).2; have u := (range_line a n).2
    rw [Nat.add_sub_cancel,a.off (n+1+1) (by omega)] at l; omega
  refine ⟨by simpa [decode] using first,?_,?_,by simp⟩
  · intro i iu; dsimp [decode]; apply decide_eq_false_iff_not.mpr
    by_cases e : i=n
    · simpa [e] using last
    · rw [a.off _ (by omega)]; decide
  · intro i flip
    by_cases within : i+2 ≤ n
    · have l := a.rule (i+2) (by omega) (by omega)
      have pos := positive_line a nz
      have p₁ := pos (i+1) (by omega) (by omega); have p₂ := pos (i+2) (by omega) (by omega)
      have p₃ := pos (i+3) (by omega) (by omega)
      have u₁ := (range_line a (i+1)).2; have u₂ := (range_line a (i+2)).2; have u₃ := (range_line a (i+3)).2
      simp only [decode,ne_eq,decide_eq_decide] at flip ⊢
      rw [show i+2-1=i+1 by omega,show i+2+1=i+3 by omega] at l
      simp only [show i+1+1=i+2 by omega,show i+2+1=i+3 by omega] at flip ⊢
      omega
    · have a₁ : g (i+2)≠2 := by
        by_cases e : i+2=n+1
        · simpa [e] using last
        · rw [a.off _ (by omega)]; decide
      have a₂ : g (i+3)≠2 := by rw [a.off _ (by omega)]; decide
      simp only [decode,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,decide_eq_false a₁,decide_eq_false a₂]

theorem draw_decode {n : ℕ} {g : ℕ → ℤ} (a : Line (n+1) g) (nz : g 1≠0) :
    draw n (decode g)=g := by
  funext j; by_cases b : 1 ≤ j ∧ j ≤ n+1
  · have l := positive_line a nz j b.1 b.2; have u := (range_line a j).2
    simp only [draw,if_pos b,decode,Nat.sub_add_cancel b.1,digit,decide_eq_true_eq]
    split <;> omega
  · simp [draw,b,a.off j (by omega : j=0 ∨ n+1 < j)]

theorem decode_draw {n : ℕ} {s : Stream} (ok : Word n false true s) : decode (draw n s)=s := by
  funext i; by_cases small : i ≤ n
  · simp only [decode,draw,if_pos (show 1 ≤ i+1 ∧ i+1 ≤ n+1 by omega),Nat.add_sub_cancel]
    cases s i <;> decide
  · simp [decode,draw,small,ok.last i (by omega)]

noncomputable def all_two_rows (n : ℕ) :
    (Unit ⊕ Words n false true) ≃ {f : Field // rectK 2 (n+1) 3 f} := by
  let raw : Unit ⊕ Words n false true → Field
    | .inl _ => 0
    | .inr s => rows (draw n s.val)
  have valid (t) : rectK 2 (n+1) 3 (raw t) := by
    cases t with
    | inl _ => exact ⟨by simp [raw],by simp [raw,lap]⟩
    | inr s => exact valid_rows (draw_valid _ s.property)
  let make (t) : {f : Field // rectK 2 (n+1) 3 f} := ⟨raw t,valid t⟩
  have anchor (s : Words n false true) : raw (.inr s) (1,1)=1 := by simp [raw,rows,draw,s.property.first,digit]
  have inj : Function.Injective make := by
    intro x y eq; have e := congrArg Subtype.val eq
    change raw x=raw y at e
    cases x with
    | inl _ =>
      cases y with
      | inl _ => rfl
      | inr t => have q := congrFun e (1,1); rw [anchor] at q; change (0:ℤ)=1 at q; omega
    | inr s =>
      cases y with
      | inl _ => have q := congrFun e (1,1); rw [anchor] at q; change (1:ℤ)=0 at q; omega
      | inr t =>
        congr 1; apply Subtype.ext
        have k := congrArg (fun g : Field => fun j => g (1,j)) e
        change (fun j => rows (draw n s.val) (1,j))=(fun j => rows (draw n t.val) (1,j)) at k
        simp only [rows,true_or,if_true] at k
        exact (decode_draw s.property).symm.trans ((congrArg decode k).trans (decode_draw t.property))
  have sur : Function.Surjective make := by
    intro f
    let g := fun j => f.val (1,j)
    have a : Line (n+1) g := line_of_rows f.property
    by_cases z : g 1=0
    · refine ⟨.inl (),Subtype.ext ?_⟩
      have r := recover_rows f.property
      change rows g=f.val at r; rw [zero_line a z] at r
      exact (show (0:Field)=rows (fun _ => 0) by funext p; simp [rows]).trans r
    · refine ⟨.inr ⟨decode g,decode_word a z⟩,Subtype.ext ?_⟩
      change rows (draw n (decode g))=f.val
      rw [draw_decode a z]; exact recover_rows f.property
  exact Equiv.ofBijective make ⟨inj,sur⟩

theorem exact_two_rows (n : ℕ) :
    2*((Nat.card {f : Field // rectK 2 (n+1) 3 f}:ℕ):ℤ) =
      2+((Nat.fib (n+2):ℕ):ℤ)+phase n := by
  rw [←Nat.card_congr (all_two_rows n),Nat.card_sum]
  have h := frequencies n
  change 2*((Nat.card Unit+total n false:ℕ):ℤ)=_
  rw [Nat.card_unique]; omega

end GridFibonacci
#print axioms GridFibonacci.rows_equal
#print axioms GridFibonacci.all_two_rows
#print axioms GridFibonacci.exact_two_rows
