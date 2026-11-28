import OMAStatements.S_oeis_a309221
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.KnightRange

open OMA.S_oeis_a309221

/-- The signed coordinate permutation carrying the reference jump (1,2) to g. -/
def orient (g : Move) (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := if g.1 then p.2 else p.1
  let y := if g.1 then p.1 else p.2
  (if g.2.1 then -x else x, if g.2.2 then -y else y)

/-- The same symmetry acting on the labels of the eight knight jumps. -/
def relabel (g m : Move) : Move :=
  (Bool.xor g.1 m.1,
   Bool.xor g.2.1 (if g.1 then m.2.2 else m.2.1),
   Bool.xor g.2.2 (if g.1 then m.2.1 else m.2.2))

def reference : Move := (false, false, false)

lemma relabel_reference : ∀ g, relabel g reference = g := by decide

lemma relabel_jump : ∀ g m, jump (relabel g m) = orient g (jump m) := by decide

lemma relabel_bijective : ∀ g, Function.Bijective (relabel g) := by decide

lemma orient_injective (g : Move) : Function.Injective (orient g) := by
  rcases g with ⟨s, a, b⟩
  intro ⟨x, y⟩ ⟨z, w⟩ h
  cases s <;> cases a <;> cases b <;> simpa [orient, and_comm] using h

lemma orient_zero (g : Move) : orient g 0 = 0 := by
  rcases g with ⟨s, a, b⟩
  cases s <;> cases a <;> cases b <;> rfl

lemma orient_add (g : Move) (p q : ℤ × ℤ) : orient g (p + q) = orient g p + orient g q := by
  rcases g with ⟨s, a, b⟩
  rcases p with ⟨x, y⟩
  rcases q with ⟨z, w⟩
  cases s <;> cases a <;> cases b <;> simp [orient, Prod.add_def, add_comm]

lemma visited_relabel (g : Move) (w : List Move) :
    visited (w.map (relabel g)) = (visited w).image (orient g) := by
  induction w with
  | nil => simp [visited, orient_zero]
  | cons m ms ih =>
    simp [visited, ih, Finset.image_insert, Finset.image_image, Function.comp_def,
      orient_zero, orient_add, relabel_jump]

lemma range_relabel (g : Move) (w : List Move) :
    (visited (w.map (relabel g))).card = (visited w).card := by
  rw [visited_relabel, Finset.card_image_of_injective _ (orient_injective g)]

/-- Total weight of walks whose first jump is g and whose remaining n jumps are free. -/
def firstSum (weight : ℕ → ℕ) (n : ℕ) (g : Move) : ℕ :=
  ∑ w : Fin n → Move, weight (visited (g :: List.ofFn w)).card

lemma firstSum_eq (weight : ℕ → ℕ) (n : ℕ) (g : Move) :
    firstSum weight n g = firstSum weight n reference := by
  classical
  let e : Move ≃ Move := Equiv.ofBijective (relabel g) (relabel_bijective g)
  let E := Equiv.piCongrRight (fun _ : Fin n => e)
  unfold firstSum
  rw [← E.sum_comp (fun w => weight (visited (g :: List.ofFn w)).card)]
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg weight
  change (visited (g :: List.ofFn (fun i => relabel g (w i)))).card = _
  simpa [List.map_ofFn, relabel_reference, Function.comp_def] using
    range_relabel g (reference :: List.ofFn w)

/-- Every range statistic has eight equal contributions, one per first move. -/
theorem sum_by_first (weight : ℕ → ℕ) (n : ℕ) :
    (∑ w : Fin (n + 1) → Move, weight (visited (List.ofFn w)).card) =
      8 * firstSum weight n reference := by
  classical
  let E := Fin.consEquiv (fun _ : Fin (n + 1) => Move)
  rw [← E.sum_comp (fun w => weight (visited (List.ofFn w)).card), Fintype.sum_prod_type]
  change (∑ g : Move, ∑ w : Fin n → Move, weight (visited (List.ofFn (Fin.cons g w))).card) = _
  simp only [List.ofFn_cons]
  change (∑ g : Move, firstSum weight n g) = _
  simp [firstSum_eq weight n, Fintype.card_prod, Fintype.card_bool]

end OMA.KnightRange

open OMA.S_oeis_a309221 OMA.KnightRange

theorem OMA.solution : type_of% @OMA.S_oeis_a309221.main := by
  intro n
  cases n with
  | zero => exact ⟨1, rfl⟩
  | succ k =>
    refine ⟨(firstSum id k reference : ℤ), ?_⟩
    have h := sum_by_first id k
    simp only [id_eq] at h
    have hexp : 3 * (k + 1) - 3 = 3 * k := by omega
    simp only [a, expectedRange, h, hexp, pow_mul, Nat.cast_mul, Nat.cast_ofNat,
      Int.cast_natCast]
    norm_num
    rw [pow_succ]
    field_simp

namespace OMA.KnightRange

open OMA.S_oeis_a309221

/-- Squares reached after a positive number of moves. -/
def afterStart : List Move → Finset (ℤ × ℤ)
  | [] => ∅
  | m :: ms => (visited ms).image (fun p => jump m + p)

def finish : List Move → ℤ × ℤ
  | [] => 0
  | m :: ms => jump m + finish ms

lemma visited_eq (w : List Move) : visited w = insert 0 (afterStart w) := by
  cases w <;> simp [visited, afterStart]

lemma after_append (w : List Move) (m : Move) :
    afterStart (w ++ [m]) = insert (finish w + jump m) (afterStart w) := by
  induction w with
  | nil => simp [finish, afterStart, visited]
  | cons h t ih =>
    change (visited (t ++ [m])).image (fun p => jump h + p) =
      insert ((jump h + finish t) + jump m) ((visited t).image (fun p => jump h + p))
    rw [visited_eq (t ++ [m]), ih, visited_eq t]
    simp only [Finset.image_insert, add_zero, add_assoc]
    rw [Finset.insert_comm]

/-- The indicator that a walk avoids returning to its starting square. -/
def avoids (w : List Move) : ℕ := if 0 ∈ afterStart w then 0 else 1

lemma range_cons (m : Move) (w : List Move) :
    (visited (m :: w)).card = (visited w).card + avoids (m :: w) := by
  have hc : (afterStart (m :: w)).card = (visited w).card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  rw [visited_eq]
  by_cases h : 0 ∈ afterStart (m :: w)
  · simp [avoids, h, hc]
  · simp [avoids, h, hc]

lemma jump_parity : ∀ m, ((jump m).1 + (jump m).2) % 2 = 1 := by decide

lemma finish_parity (w : List Move) :
    ((finish w).1 + (finish w).2) % 2 = (w.length : ℤ) % 2 := by
  induction w with
  | nil => rfl
  | cons m t ih =>
    have h := jump_parity m
    simp only [finish, Prod.fst_add, Prod.snd_add, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    omega

lemma avoids_append_even (w : List Move) (m : Move) (h : w.length % 2 = 0) :
    avoids (w ++ [m]) = avoids w := by
  have hne : finish w + jump m ≠ 0 := by
    intro hz
    have hx := congrArg Prod.fst hz
    have hy := congrArg Prod.snd hz
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hx hy
    have hp := finish_parity w
    have hm := jump_parity m
    omega
  simp [avoids, after_append, Ne.symm hne]

/-- Total of a statistic over the equiprobable n-step walks. -/
def walkSum (n : ℕ) (f : List Move → ℕ) : ℕ := ∑ w : Fin n → Move, f (List.ofFn w)

lemma sum_cons (n : ℕ) (f : List Move → ℕ) :
    walkSum (n + 1) f = ∑ m : Move, walkSum n (fun w => f (m :: w)) := by
  let E := Fin.consEquiv (fun _ : Fin (n + 1) => Move)
  unfold walkSum
  rw [← E.sum_comp (fun w => f (List.ofFn w)), Fintype.sum_prod_type]
  change (∑ m : Move, ∑ w : Fin n → Move, f (List.ofFn (Fin.cons m w))) = _
  simp only [List.ofFn_cons]

lemma sum_append (n : ℕ) (f : List Move → ℕ) :
    walkSum (n + 1) f = ∑ m : Move, walkSum n (fun w => f (w ++ [m])) := by
  let E := Fin.snocEquiv (fun _ : Fin (n + 1) => Move)
  unfold walkSum
  rw [← E.sum_comp (fun w => f (List.ofFn w)), Fintype.sum_prod_type]
  change (∑ m : Move, ∑ w : Fin n → Move, f (List.ofFn (Fin.snoc w m))) = _
  simp only [List.ofFn_succ' (Fin.snoc _ _), Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append]

def rangeTotal (n : ℕ) : ℕ := walkSum n (fun w => (visited w).card)

lemma rangeTotal_succ (n : ℕ) :
    rangeTotal (n + 1) = 8 * rangeTotal n + walkSum (n + 1) avoids := by
  unfold rangeTotal
  rw [sum_cons, sum_cons n avoids]
  simp only [range_cons, walkSum, Finset.sum_add_distrib]
  simp [Fintype.card_prod, Fintype.card_bool]

lemma avoids_even (k : ℕ) :
    walkSum (2 * k + 1) avoids = 8 * walkSum (2 * k) avoids := by
  rw [sum_append]
  have h (m : Move) : walkSum (2 * k) (fun w => avoids (w ++ [m])) = walkSum (2 * k) avoids := by
    apply Finset.sum_congr rfl
    intro w _
    apply avoids_append_even
    simp
  simp [h, Fintype.card_prod, Fintype.card_bool]

lemma rangeTotal_parity (k : ℕ) :
    rangeTotal (2 * k + 3) + 64 * rangeTotal (2 * k + 1) = 16 * rangeTotal (2 * k + 2) := by
  have h₁ := rangeTotal_succ (2 * k + 1)
  have h₂ := rangeTotal_succ (2 * k + 2)
  have h₃ := avoids_even (k + 1)
  rw [Nat.mul_add, Nat.mul_one] at h₃
  change rangeTotal (2 * k + 2) = 8 * rangeTotal (2 * k + 1) + walkSum (2 * k + 2) avoids at h₁
  change rangeTotal (2 * k + 3) = 8 * rangeTotal (2 * k + 2) + walkSum (2 * k + 3) avoids at h₂
  change walkSum (2 * k + 3) avoids = 8 * walkSum (2 * k + 2) avoids at h₃
  omega

lemma positive_term_eq (n : ℕ) : a (n + 1) = (rangeTotal (n + 1) : ℚ) / 8 := by
  have h : 3 * (n + 1) - 3 = 3 * n := by omega
  simp only [a, expectedRange, rangeTotal, walkSum, h, pow_mul]
  norm_num
  rw [pow_succ]
  field_simp

/-- Each odd-indexed term from index 3 follows from the two preceding terms. -/
theorem odd_recurrence (k : ℕ) :
    a (2 * k + 3) = 16 * a (2 * k + 2) - 64 * a (2 * k + 1) := by
  rw [positive_term_eq (2 * k + 2), positive_term_eq (2 * k + 1), positive_term_eq (2 * k)]
  have h : (rangeTotal (2 * k + 3) : ℚ) + 64 * rangeTotal (2 * k + 1) =
      16 * rangeTotal (2 * k + 2) := by exact_mod_cast rangeTotal_parity k
  linarith

end OMA.KnightRange
