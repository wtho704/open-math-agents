import OMAStatements.S_oeis_a309221
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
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
