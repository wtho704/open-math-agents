import FolkResolution

/-! A model of the interval cardinality clauses for a progression-free Boolean word. -/
namespace FolkGeometry
open Finset ArithmeticFolkman.Resolution FolkResolution

def tally (b : ℕ → Bool) (s k : ℕ) : ℕ := ∑ j ∈ range k, if b (s+j) then 1 else 0

theorem tally_split (b : ℕ → Bool) (s l r : ℕ) :
    tally b s (l+r)=tally b s l+tally b (s+l) r := by simp only [tally,sum_range_add,Nat.add_assoc]

theorem tally_le (b : ℕ → Bool) (s k : ℕ) : tally b s k ≤ k := by
  have le : tally b s k ≤ ∑ _ ∈ range k, 1 := by
    apply sum_le_sum
    intro j _
    split <;> decide
  simpa using le

structure Test where
  start : ℕ
  width : ℕ
  count : ℕ
  deriving Inhabited, DecidableEq

def test (b : ℕ → Bool) (t : Test) := decide (t.count ≤ tally b t.start t.width)

def modelAt (w : ℕ) (b : ℕ → Bool) (T : ℕ → Test) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin w => test b (T j))).cast (by simp only [List.length_ofFn])

abbrev model := modelAt 512

theorem model_bit {w i : ℕ} (b : ℕ → Bool) (T : ℕ → Test) (h : i<w) :
    (modelAt w b T).getLsbD i=test b (T i) := by
  simp only [modelAt,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using h)]
  simp only [Option.getD_some,List.getElem_ofFn]

def FourFree (b : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ a d, 0<d → a+3*d<n → ¬(b a=true ∧ b (a+d)=true ∧ b (a+2*d)=true ∧ b (a+3*d)=true)

inductive Source where
  | ap (a d : ℕ)
  | join (s l r i j L R P : ℕ)
  | unit (v : ℕ)
  deriving Inhabited

def posMark (c : C) (v : ℕ) := decide (v<512) && c.pos.getLsbD v

def negMark (c : C) (v : ℕ) := decide (v<512) && c.neg.getLsbD v

def known (c : C) (T : ℕ → Test) (s k i v : ℕ) := decide (i=k) ||
  (posMark c v && decide (T v = ⟨s,k,i+1⟩))

def valid (T : ℕ → Test) (n : ℕ) (req : List Test) (c : C) : Source → Bool
  | .ap a d => decide (0<d ∧ a+3*d<n) &&
      ([a,a+d,a+2*d,a+3*d].all fun x => negMark c x && decide (T x=⟨x,1,1⟩))
  | .join s l r i j L R P => negMark c P && decide (T P=⟨s,l+r,i+j+1⟩) &&
      known c T s l i L && known c T (s+l) r j R
  | .unit v => posMark c v && decide (T v ∈ req)

theorem from_pos {c : C} {b T v} (h : posMark c v=true) (ok : test b (T v)=true) : Holds c (model b T) := by
  simp only [posMark,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨v,h.1⟩,Or.inl ⟨h.2,(model_bit b T h.1).trans ok⟩⟩

theorem from_neg {c : C} {b T v} (h : negMark c v=true) (ok : test b (T v)=false) : Holds c (model b T) := by
  simp only [negMark,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨v,h.1⟩,Or.inr ⟨h.2,(model_bit b T h.1).trans ok⟩⟩

theorem known_bound {b T c s k i v} (h : known c T s k i v=true) (no : ¬Holds c (model b T)) :
    tally b s k ≤ i := by
  simp only [known,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with rfl|⟨mark,e⟩
  · exact tally_le ..
  · by_contra! lt
    apply no (from_pos mark ?_)
    simp only [e,test,decide_eq_true_eq]
    omega

theorem source_sound {T n req c rule} {b : ℕ → Bool} (free : FourFree b n)
    (root : ∀t∈req,test b t=true) (ok : valid T n req c rule = true) : Holds c (model b T) := by
  cases rule with
  | ap a d =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    by_contra no
    have yes : ∀ x∈[a,a+d,a+2*d,a+3*d], b x=true := by
      intro x hx
      by_contra! hx'
      obtain ⟨mark,ev⟩ := ok.2 x hx
      apply no (from_neg mark ?_)
      simp [ev,test,tally,hx']
    exact free a d ok.1.1 ok.1.2 ⟨yes a (by simp),yes _ (by simp),yes _ (by simp),yes _ (by simp)⟩
  | join s l r i j L R P =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨mark,eq⟩,left⟩,right⟩ := ok
    by_contra no
    have hl := known_bound left no
    have hr := known_bound right no
    apply no (from_neg mark ?_)
    simp only [eq,test,decide_eq_false_iff_not,tally_split]
    omega
  | unit v =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact from_pos ok.1 (root _ ok.2)

def verifies (T : ℕ → Test) (n : ℕ) (req : List Test) (db : DB) (rules : Array Source) : Bool :=
  (List.range rules.size).all fun i => valid T n req (db i) (rules[i]?.getD default)

theorem inputs {T n req db rules} {b : ℕ → Bool} (free : FourFree b n) (root : ∀ t∈req,test b t=true)
    (h : verifies T n req db rules = true) : Prefix db (model b T) rules.size := by
  intro i hi
  exact source_sound free root (List.all_eq_true.mp h i (List.mem_range.mpr hi))
end FolkGeometry
