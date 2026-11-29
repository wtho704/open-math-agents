import GridThreshold

/-! Words with separated changes and a prescribed terminal letter. -/
namespace GridFibonacci

abbrev Stream := ℕ → Bool

structure Word (n : ℕ) (b free : Bool) (s : Stream) : Prop where
  first : s 0=b
  last : ∀ i, n ≤ i → s i=false
  apart : ∀ i, s i≠s (i+1) → s (i+1)=s (i+2)
  wait : free=false → s 0=s 1

abbrev Words (n : ℕ) (b free : Bool) := {s : Stream // Word n b free s}

instance (n : ℕ) (b free : Bool) : Finite (Words n b free) := by
  let code (s : Words n b free) (i : Fin n) := s.val i.val
  apply Finite.of_injective code
  intro s t eq; apply Subtype.ext; funext i
  by_cases small : i < n
  · exact congrFun eq ⟨i,small⟩
  · exact (s.property.last i (by omega)).trans (t.property.last i (by omega)).symm

def push (b : Bool) (s : Stream) : Stream
  | 0 => b
  | i+1 => s i

def shift (s : Stream) (i : ℕ) := s (i+1)

theorem shift_word {n : ℕ} {b fr : Bool} {s : Stream} (ok : Word (n+1) b fr s) :
    Word n (s 1) (decide (b=s 1)) (shift s) := by
  refine ⟨rfl,fun i hi => ok.last (i+1) (by omega),fun i => ok.apart (i+1),?_⟩
  intro deny
  apply ok.apart 0
  rw [ok.first]; exact decide_eq_false_iff_not.mp deny

theorem push_word {n : ℕ} {b c fr : Bool} {s : Stream} (ok : Word n c (decide (b=c)) s)
    (allowed : fr=false → b=c) : Word (n+1) b fr (push b s) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i hi; obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    exact ok.last i (by omega)
  · rintro (_|i) diff
    · change b≠s 0 at diff; rw [ok.first] at diff
      exact ok.wait (decide_eq_false_iff_not.mpr diff)
    · exact ok.apart i diff
  · intro hf; exact (allowed hf).trans ok.first.symm

theorem push_shift (s : Stream) (b : Bool) (h : s 0=b) : push b (shift s)=s := by
  funext i; cases i <;> simp [push,shift,h]

def waiting (n : ℕ) (b : Bool) : Words (n+1) b false ≃ Words n b true where
  toFun s := ⟨shift s.val,by
    have e : s.val 1=b := (s.property.wait rfl).symm.trans s.property.first
    simpa [e] using shift_word s.property⟩
  invFun t := ⟨push b t.val,push_word (b:=b) (c:=b) (by simpa using t.property) (fun _ => rfl)⟩
  left_inv s := Subtype.ext (push_shift _ _ s.property.first)
  right_inv _ := rfl

def two_options (n : ℕ) (b : Bool) :
    Words (n+1) b true ≃ (Words n b true ⊕ Words n (!b) false) where
  toFun s := if keep : s.val 1=b then
    Sum.inl ⟨shift s.val,by simpa [keep] using shift_word s.property⟩
    else Sum.inr ⟨shift s.val,by
      have flip : s.val 1=(!b) := by cases b <;> cases v : s.val 1 <;> simp_all
      simpa [flip] using shift_word s.property⟩
  invFun t := match t with
    | .inl t => ⟨push b t.val,push_word (b:=b) (c:=b) (by simpa using t.property) (by simp)⟩
    | .inr t => ⟨push b t.val,push_word (b:=b) (c:=!b) (by simpa using t.property) (by simp)⟩
  left_inv s := by
    by_cases keep : s.val 1=b
    · simp only [dif_pos keep]; exact Subtype.ext (push_shift _ _ s.property.first)
    · simp only [dif_neg keep]; exact Subtype.ext (push_shift _ _ s.property.first)
  right_inv := by
    rintro (t|t)
    · dsimp; simp [push,t.property.first]; rfl
    · dsimp; simp [push,t.property.first]; rfl

noncomputable def total (n : ℕ) (b : Bool) := Nat.card (Words n b true)

theorem freq (n : ℕ) (b : Bool) : total (n+2) b=total (n+1) b+total n (!b) := by
  unfold total
  rw [Nat.card_congr (two_options (n+1) b),Nat.card_sum,Nat.card_congr (waiting n (!b))]

theorem empty_count (b fr : Bool) : Nat.card (Words 0 b fr) = if b then 0 else 1 := by
  cases b with
  | true =>
    let _ : IsEmpty (Words 0 true fr) := ⟨fun s => Bool.noConfusion (s.property.first.symm.trans (s.property.last 0 le_rfl))⟩
    simp
  | false =>
    have r (s : Words 0 false fr) : s.val=fun _ => false := funext (fun i => s.property.last i (by omega))
    let z : Words 0 false fr := ⟨fun _ => false,⟨rfl,by simp,by simp,by simp⟩⟩
    let _ : Unique (Words 0 false fr) := ⟨⟨z⟩,fun s => Subtype.ext (r s)⟩
    exact Nat.card_unique

theorem one_count (b : Bool) : total 1 b=1 := by
  unfold total
  rw [Nat.card_congr (two_options 0 b),Nat.card_sum,empty_count,empty_count]
  cases b <;> rfl

def phase (n : ℕ) : ℤ :=
  if n%6=0 ∨ n%6=5 then 1 else if n%6=1 ∨ n%6=4 then 0 else -1

theorem phase_step (n : ℕ) : phase (n+2)=phase (n+1)-phase n := by
  unfold phase; split_ifs <;> omega

theorem frequencies (n : ℕ) :
    total n false+total n true=Nat.fib (n+2) ∧
    (total n false:ℤ)-(total n true:ℤ)=phase n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [total,empty_count,phase,Nat.fib]
  | one => simp [one_count,phase,Nat.fib]
  | more n h₀ h₁ =>
    rw [freq n false,freq n true]; simp only [Bool.not_false,Bool.not_true,Nat.cast_add]
    rw [phase_step,Nat.fib_add_two (n:=n+2),show n+2+1=n+1+2 by omega]
    omega

end GridFibonacci
#print axioms GridFibonacci.frequencies
