import research.ArithmeticFolkmanResolution

/-! Resolution with two 512-bit masks and a packed stream of resolution pivots. -/
namespace FolkResolution
open ArithmeticFolkman.Resolution
abbrev C := Clause 512
abbrev DB := ℕ → C

def readClause (pages : Array (Array Nat)) (i : ℕ) : C :=
  let g := (pages[i/512]?.getD #[])[i/8%64]?.getD 0
  let a := g >>> ((i%8)*1024)
  ⟨BitVec.ofNat 512 a,BitVec.ofNat 512 (a >>> 512)⟩

def chain (db : DB) (i : ℕ) : ℕ → C → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, c, code =>
    if code=0 then included c (db i)
    else
      let h := code % 4294967296 - 1
      let j := h / 1024
      let k := h % 1024 / 2
      let d := db j
      decide (j < i) && chain db i fuel (if h%2=0 then merge c d k else merge d c k) (code/4294967296)

def line (db : DB) (i : ℕ) (row : ℕ) :=
  let j := row%4294967296 - 1
  decide (j < i) && chain db i 500 (db j) (row/4294967296)

def block (db : DB) (start : ℕ) (rows : Array ℕ) :=
  (List.range rows.size).all fun k => line db (start+k) (rows[k]?.getD 0)

theorem chain_sound (db : DB) (m : BitVec 512) (i : ℕ) (pre : Prefix db m i)
    (fuel : ℕ) (c : C) (code : ℕ) (hc : Holds c m)
    (h : chain db i fuel c code=true) : Holds (db i) m := by
  induction fuel generalizing c code with
  | zero => simp [chain] at h
  | succ f ih =>
    simp only [chain] at h
    split at h
    · exact weaken h hc
    · simp only [Bool.and_eq_true] at h
      obtain ⟨lt,nxt⟩ := h
      apply ih _ _ _ nxt
      split
      · exact merge_sound _ hc (pre _ (of_decide_eq_true lt))
      · exact merge_sound _ (pre _ (of_decide_eq_true lt)) hc

def Extension (db : DB) (start finish : ℕ) := ∀ m, Prefix db m start → Prefix db m finish

theorem block_sound {db : DB} {start : ℕ} {rows : Array ℕ}
    (h : block db start rows = true) : Extension db start (start+rows.size) := by
  intro m base i hi
  by_cases small : i<start
  · exact base i small
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let k := i-start
    have ki : k<rows.size := by dsimp [k]; omega
    have eq : start+k=i := by dsimp [k]; omega
    have test := List.all_eq_true.mp h k (List.mem_range.mpr ki)
    rw [eq] at test
    unfold line at test
    simp only [Bool.and_eq_true] at test
    obtain ⟨lt,checked⟩ := test
    have pre : Prefix db m i := by
      intro j hj
      by_cases smallj : j<start
      · exact base j smallj
      · exact ih j hj (by omega) smallj
    exact chain_sound db m i pre _ _ _ (pre _ (of_decide_eq_true lt)) checked

theorem combine {db : DB} {a b c : ℕ} (h : Extension db a b) (g : Extension db b c) : Extension db a c :=
  fun m p => g m (h m p)

theorem absurd_last {db : DB} {beg n : ℕ} (h : Extension db beg (n+1)) (last : db n = ⟨0,0⟩)
    (m : BitVec 512) (p : Prefix db m beg) : False := by
  obtain ⟨i,hh|hh⟩ := h m p n (Nat.lt_succ_self n) <;> simpa [last,BitVec.getLsbD] using hh.1
end FolkResolution
