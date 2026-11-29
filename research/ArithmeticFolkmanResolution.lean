import research.ArithmeticFolkmanMasks

/-!
# A small resolution checker for finite arithmetic certificates

A clause is a pair of masks for positive and negative literals. Resolution
removes opposite occurrences of its pivot. Each checked line starts from
earlier clauses, resolves along a recorded chain, and may weaken the result.
-/
namespace ArithmeticFolkman.Resolution

structure Clause (w : ℕ) where
  pos : BitVec w
  neg : BitVec w
  deriving Inhabited, DecidableEq

def Holds {w} (c : Clause w) (m : BitVec w) : Prop :=
  ∃ i : Fin w, (c.pos.getLsbD i.val=true ∧ m.getLsbD i.val=true) ∨
    (c.neg.getLsbD i.val=true ∧ m.getLsbD i.val=false)

def merge {w} (a b : Clause w) (k : ℕ) : Clause w :=
  let keep := ~~~((1 : BitVec w) <<< k)
  ⟨(a.pos &&& keep) ||| b.pos, a.neg ||| (b.neg &&& keep)⟩

theorem merge_sound {w} {a b : Clause w} {m : BitVec w} (k : ℕ)
    (ha : Holds a m) (hb : Holds b m) : Holds (merge a b k) m := by
  obtain ⟨i,hai|hai⟩ := ha
  · by_cases h : i.val=k
    · obtain ⟨j,hbj|hbj⟩ := hb
      · exact ⟨j,Or.inl ⟨by simp [merge,hbj.1],hbj.2⟩⟩
      · have ne : j.val ≠ k := by rintro eq; have := hai.2; rw [h,←eq,hbj.2] at this; contradiction
        exact ⟨j,Or.inr ⟨by simp [merge,hbj.1] <;> omega,hbj.2⟩⟩
    · exact ⟨i,Or.inl ⟨by simp [merge,hai.1] <;> omega,hai.2⟩⟩
  · exact ⟨i,Or.inr ⟨by simp [merge,hai.1],hai.2⟩⟩

def included {w} (a b : Clause w) : Bool := contained a.pos b.pos && contained a.neg b.neg

theorem weaken {w} {a b : Clause w} {m : BitVec w} (h : included a b=true)
    (sat : Holds a m) : Holds b m := by
  simp only [included,Bool.and_eq_true] at h
  obtain ⟨hp,hn⟩ := h
  obtain ⟨i,hi|hi⟩ := sat
  · exact ⟨i,Or.inl ⟨decode_succ.mp (contained_iff.mp hp (decode_succ.mpr hi.1)),hi.2⟩⟩
  · exact ⟨i,Or.inr ⟨decode_succ.mp (contained_iff.mp hn (decode_succ.mpr hi.1)),hi.2⟩⟩

abbrev Line := ℕ × List ℕ

def sweep {w} (db : ℕ → Clause w) (i : ℕ) (c : Clause w) (steps : List ℕ) : Bool :=
  match steps with
  | [] => included c (db i)
  | h :: rest =>
    let j := h / 256
    let k := h % 256 / 2
    let d := db j
    decide (j < i) && sweep db i (if h%2=0 then merge c d k else merge d c k) rest

def block {w} (db : ℕ → Clause w) (start : ℕ) : List Line → Bool
  | [] => true
  | (j,hs) :: ls => decide (j<start) && sweep db start (db j) hs && block db (start+1) ls

def Prefix {w} (db : ℕ → Clause w) (m : BitVec w) (n : ℕ) := ∀ j<n, Holds (db j) m

theorem sweep_sound {w} (db : ℕ → Clause w) (m : BitVec w) (i : ℕ)
    (pre : Prefix db m i) (steps : List ℕ) (c : Clause w) (h : Holds c m)
    (checked : sweep db i c steps=true) : Holds (db i) m := by
  induction steps generalizing c with
  | nil => exact weaken checked h
  | cons s rest ih =>
    simp only [sweep,Bool.and_eq_true] at checked
    obtain ⟨lt,ok⟩ := checked
    apply ih _ _ ok
    split <;> first | exact merge_sound _ h (pre _ (of_decide_eq_true lt)) | exact merge_sound _ (pre _ (of_decide_eq_true lt)) h

theorem extend_prefix {w} (db : ℕ → Clause w) (m : BitVec w) (start : ℕ)
    (ls : List Line) (pre : Prefix db m start) (checked : block db start ls=true) :
    Prefix db m (start+ls.length) := by
  induction ls generalizing start with
  | nil => simpa using pre
  | cons l rest ih =>
    obtain ⟨⟨lt,ok⟩,tail⟩ := (by simpa only [block,Bool.and_eq_true] using checked :
        (decide (l.1<start)=true ∧ sweep db start (db l.1) l.2=true) ∧ block db (start+1) rest=true)
    have hs := sweep_sound db m start pre l.2 _ (pre _ (of_decide_eq_true lt)) ok
    have next : Prefix db m (start+1) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact pre _ h
      · exact hs
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1) next tail

end ArithmeticFolkman.Resolution
