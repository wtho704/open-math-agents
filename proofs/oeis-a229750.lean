import OMAStatements.S_oeis_a229750
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting defective four-colorings of the three-column strip

After a row, its equality pattern, the number of colors already introduced,
and the remaining error budget determine the extension counts. The 24
reachable classes include the empty strip. We verify the transition counts
by enumerating the 64 possible next rows for every boundary. The first ten
columns of completion counts certify a sixth-order recurrence after height
three. Linearity of the transfer extends it to every height.

Source: https://oeis.org/A229750
Credit: @wtho704
-/
namespace OMA.A229750Proof
open OMA.S_oeis_a229750

def children (s : Boundary) := rows.filterMap (advance s)

def count (n : ℕ) (s : Boundary) : ℕ := (boards n).countP (accept s)

theorem grow (n : ℕ) (s : Boundary) :
    count (n+1) s = ((children s).map (count n)).sum := by
  unfold count children
  rw [boards, List.countP_flatMap]
  generalize rows = choices
  induction choices with
  | nil => rfl
  | cons r rs ih =>
    cases h : advance s r with
    | none => simpa [List.filterMap_cons, Function.comp_def, accept, h] using ih
    | some t => simpa [List.filterMap_cons, Function.comp_def, accept, h] using ih

/-- The five equality types are AAA, AAB, ABA, ABB and ABC. -/
def shape (r : Row) : ℕ :=
  if r.1 = r.2.1 then (if r.1 = r.2.2 then 0 else 1)
  else if r.1 = r.2.2 then 2 else if r.2.1 = r.2.2 then 3 else 4

/-- Class 0 is the empty board. The sentinel 24 excludes inconsistent and
unreachable states. Each triple below is (row shape, palette size, errors left). -/
def kind (s : Boundary) : ℕ :=
  match s.prev with
  | none => if s.used = 0 ∧ s.left = 2 then 0 else 24
  | some r =>
    if max r.1.val (max r.2.1.val r.2.2.val) < s.used.val then
      match shape r, s.used.val, s.left.val with
      | 0, 1, 0 => 1
      | 1, 2, 1 => 2
      | 2, 2, 2 => 3
      | 3, 2, 1 => 4
      | 4, 3, 2 => 5
      | 2, 3, 0 => 6
      | 4, 4, 0 => 7
      | 4, 3, 0 => 8
      | 3, 3, 0 => 9
      | 4, 4, 1 => 10
      | 1, 4, 0 => 11
      | 2, 4, 1 => 12
      | 3, 4, 0 => 13
      | 2, 3, 1 => 14
      | 1, 3, 0 => 15
      | 0, 3, 0 => 16
      | 1, 4, 1 => 17
      | 2, 4, 2 => 18
      | 3, 4, 1 => 19
      | 2, 4, 0 => 20
      | 4, 3, 1 => 21
      | 4, 4, 2 => 22
      | 0, 4, 0 => 23
      | _, _, _ => 24
    else 24

/-- Children of a representative of each class, with multiplicity. -/
def transfer : ℕ → List ℕ
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [6, 7]
  | 2 => [6, 6, 7, 7, 7, 8, 9, 10, 11, 12, 13]
  | 3 => [6, 6, 6, 7, 8, 8, 8, 8, 9, 9, 10, 10, 10, 10, 10, 14, 15, 15, 16, 17, 18, 19]
  | 4 => [6, 6, 7, 7, 7, 8, 10, 11, 12, 13, 15]
  | 5 => [6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 15, 17, 19, 20, 21, 22, 23]
  | 6 => [20, 20]
  | 7 => [7]
  | 8 => [7]
  | 9 => [7, 7, 20, 20]
  | 10 => [7, 7, 7, 7, 7, 7, 7, 10, 11, 13, 20, 20, 20, 20, 20]
  | 11 => [7, 7, 20, 20]
  | 12 => [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 12, 12, 13, 13, 20, 20]
  | 13 => [7, 7, 20, 20]
  | 14 => [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 12, 12, 13, 13, 20]
  | 15 => [7, 7, 20, 20]
  | 16 => [6, 6, 7, 7, 7, 7, 7, 7, 20, 20, 20, 20]
  | 17 => [7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 11, 11, 12, 12, 13, 13, 13, 13, 20, 20, 20, 20]
  | 18 => [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 17, 17, 18, 18, 19, 19, 20, 20, 20, 20, 20, 20, 23, 23]
  | 19 => [7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 20, 20, 20, 20]
  | 20 => [20, 20]
  | 21 => [7, 7, 7, 7, 7, 7, 8, 10, 11, 13, 20, 20, 20, 20, 20]
  | 22 => [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 17, 19, 20, 20, 20, 20, 20, 22, 23]
  | 23 => [7, 7, 7, 7, 7, 7, 20, 20, 20, 20, 20, 20]
  | _ => []

/-- A completed suffix is counted only if the budget is exhausted. -/
def terminal : ℕ → ℤ
  | 1 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 16 | 20 | 23 => 1
  | _ => 0

/-- Columns 0 through 9 of completion counts, ordered by boundary class.
The certificate below checks each entry from the transfer and its predecessor. -/
def column (j i : ℕ) : ℤ :=
  let values : Array (Array ℤ) := #[
    #[0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1],
    #[1, 2, 9, 13, 9, 27, 2, 1, 1, 4, 14, 4, 16, 4, 16, 4, 12, 18, 26, 18, 2, 14, 27, 12],
    #[60, 3, 50, 187, 50, 308, 4, 1, 1, 6, 39, 6, 62, 6, 62, 6, 18, 100, 374, 100, 4, 39, 308, 18],
    #[598, 5, 131, 890, 131, 1190, 8, 1, 1, 10, 78, 10, 166, 10, 166, 10, 30, 262, 1780, 262, 8, 78, 1190, 30],
    #[2347, 9, 294, 2959, 294, 3253, 16, 1, 1, 18, 145, 18, 398, 18, 398, 18, 54, 588, 5918, 588, 16, 145, 3253, 54],
    #[6809, 17, 633, 8396, 633, 7725, 32, 1, 1, 34, 268, 34, 910, 34, 910, 34, 102, 1266, 16792, 1266, 32, 268, 7725, 102],
    #[17404, 33, 1348, 21913, 1348, 17230, 64, 1, 1, 66, 503, 66, 2030, 66, 2030, 66, 198, 2696, 43826, 2696, 64, 503, 17230, 198],
    #[41872, 65, 2863, 54422, 2863, 37352, 128, 1, 1, 130, 962, 130, 4462, 130, 4462, 130, 390, 5726, 108844, 5726, 128, 962, 37352, 390],
    #[97565, 129, 6074, 130867, 6074, 79931, 256, 1, 1, 258, 1869, 258, 9710, 258, 9710, 258, 774, 12148, 261734, 12148, 256, 1869, 79931, 774],
    #[223075, 257, 12869, 307664, 12869, 169991, 512, 1, 1, 514, 3672, 514, 20974, 514, 20974, 514, 1542, 25738, 615328, 25738, 512, 3672, 169991, 1542]]
  (values[j]?.getD #[])[i]?.getD 0

/-- Check each concrete boundary, including the order in which new colors
appear. A permutation of the child list preserves all multiplicities. -/
def Correct (s : Boundary) : Prop := kind s < 24 →
  ((children s).map kind).Perm (transfer (kind s)) ∧
    (if s.left = 0 then (1:ℤ) else 0) = terminal (kind s)

instance (s : Boundary) : Decidable (Correct s) := by unfold Correct; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem correct (s : Boundary) : Correct s := by
  obtain ⟨p,k,d⟩ := s
  cases p with
  | none => exact (by decide : ∀ k : Fin 5, ∀ d : Fin 3, Correct ⟨none,k,d⟩) k d
  | some r =>
    rcases r with ⟨x,y,z⟩
    have check : ∀ x y z : Fin 4, ∀ k : Fin 5, ∀ d : Fin 3,
        Correct ⟨some (x,y,z),k,d⟩ := by decide
    exact check x y z k d

theorem children_bound (i : ℕ) (hi : i < 24) : ∀ j ∈ transfer i, j < 24 :=
  (by decide : ∀ k : Fin 24, ∀ j ∈ transfer k.val, j < 24) ⟨i,hi⟩


def ways : ℕ → ℕ → ℤ
  | 0, i => terminal i
  | n+1, i => ((transfer i).map (ways n)).sum

theorem count_ways (n : ℕ) (s : Boundary) (hs : kind s < 24) :
    (count n s : ℤ) = ways n (kind s) := by
  induction n generalizing s with
  | zero =>
    have h := (correct s hs).2
    by_cases hz : s.left = 0 <;> simpa [count,boards,accept,ways,hz] using h
  | succ n ih =>
    have perm := (correct s hs).1
    have bound (t : Boundary) (ht : t ∈ children s) : kind t < 24 :=
      children_bound _ hs _ (perm.mem_iff.mp (List.mem_map_of_mem ht))
    rw [grow, Nat.cast_list_sum]
    change (((children s).map (count n)).map Nat.cast).sum = _
    simp only [List.map_map]
    calc
      _ = ((children s).map (ways n ∘ kind)).sum := by
        apply congrArg List.sum
        exact List.map_congr_left fun t ht => ih t (bound t ht)
      _ = ways (n+1) (kind s) := by
        simpa only [ways,List.map_map] using (perm.map (ways n)).sum_eq

theorem from_start (n : ℕ) : (a n : ℤ) = ways n 0 :=
  count_ways n start (by decide)

/-- The sixth-order relation with characteristic polynomial (x−1)³(x−2)³. -/
def recurrence (f : ℕ → ℤ) (n : ℕ) : Prop :=
  f (n+6) - 9*f (n+5) + 33*f (n+4) - 63*f (n+3) +
    66*f (n+2) - 36*f (n+1) + 8*f n = 0

theorem first_columns (n i : ℕ) (hn : n ≤ 9) (hi : i < 24) :
    ways n i = column n i := by
  induction n generalizing i with
  | zero =>
    exact (by decide : ∀ i : Fin 24, terminal i = column 0 i) ⟨i,hi⟩
  | succ n ih =>
    change ((transfer i).map (ways n)).sum = _
    have h := (by decide : ∀ j : Fin 9, ∀ u : Fin 24,
      ((transfer u.val).map (column j.val)).sum = column (j.val+1) u.val) ⟨n,by omega⟩ ⟨i,hi⟩
    exact (congrArg List.sum (List.map_congr_left
      fun k hk => ih k (by omega) (children_bound i hi k hk))).trans h

theorem sum_recurrence (n : ℕ) (l : List ℕ)
    (h : ∀ i ∈ l, recurrence (fun k => ways k i) n) :
    recurrence (fun k => (l.map (ways k)).sum) n := by
  induction l with
  | nil => simp [recurrence]
  | cons i l ih =>
    have head := h i (by simp)
    have tail := ih (fun j hj => h j (by simp [hj]))
    simp only [recurrence,List.map_cons,List.sum_cons] at head tail ⊢
    linear_combination head + tail

theorem all_columns (m i : ℕ) (hi : i < 24) :
    recurrence (fun k => ways k i) (m+3) := by
  induction m generalizing i with
  | zero =>
    unfold recurrence
    simp only [Nat.reduceAdd]
    rw [first_columns 9,first_columns 8,first_columns 7,first_columns 6,
      first_columns 5,first_columns 4,first_columns 3] <;> try omega
    exact (by decide : ∀ i : Fin 24, column 9 i - 9*column 8 i + 33*column 7 i -
      63*column 6 i + 66*column 5 i - 36*column 4 i + 8*column 3 i = 0) ⟨i,hi⟩
  | succ m ih =>
    exact sum_recurrence (m+3) (transfer i) fun j hj => ih j (children_bound i hi j hj)

/-- Hardin's empirical recurrence, proved for its full range n > 8. -/
theorem strip_recurrence (m : ℕ) :
    recurrence (fun n => (a n : ℤ)) (m+3) := by
  simp only [from_start]
  exact all_columns m 0 (by decide)

def polynomial (n : ℕ) : ℤ :=
  2*(1732 + 117*(2:ℤ)^n) + (-4084 + 279*(2:ℤ)^n)*(n:ℤ) +
    (484 + 9*(2:ℤ)^n)*(n:ℤ)^2

theorem polynomial_recurrence (n : ℕ) : recurrence polynomial n := by
  simp only [recurrence,polynomial,Nat.cast_add,Nat.cast_ofNat,pow_add,pow_one]
  push_cast
  ring

theorem closed_arithmetic (k : ℕ) : 8*(a (k+3) : ℤ) = polynomial (k+3) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 6
    · rw [from_start,first_columns (k+3) 0 (by omega) (by decide)]
      exact (by decide : ∀ k : Fin 6, 8*column (k.val+3) 0 = polynomial (k.val+3)) ⟨k,hk⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+6 := ⟨k-6,by omega⟩
      have ca := strip_recurrence m
      have cp := polynomial_recurrence (m+3)
      have h0 := ih m (by omega)
      have h1 := ih (m+1) (by omega)
      have h2 := ih (m+2) (by omega)
      have h3 := ih (m+3) (by omega)
      have h4 := ih (m+4) (by omega)
      have h5 := ih (m+5) (by omega)
      simp only [recurrence] at ca cp
      linear_combination 8*ca - cp + 9*h5 - 33*h4 + 63*h3 - 66*h2 + 36*h1 - 8*h0

def initial : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 60 | 3 => 598 | 4 => 2347 | 5 => 6809
  | 6 => 17404 | 7 => 41872 | 8 => 97565 | _ => 0

theorem initial_entry (n : ℕ) (hn : n ≤ 8) : (a n : ℤ) = initial n := by
  rw [from_start,first_columns n 0 (by omega) (by decide)]
  exact (by decide : ∀ j : Fin 9, column j.val 0 = initial j.val) ⟨n,by omega⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem series (s : ℕ → ℤ) (sm : ∀ n, n ≤ 8 → s n = initial n)
    (rr : ∀ n, recurrence s (n+3)) :
    PowerSeries.mk s *
      ((1 - PowerSeries.X)^3 * (1 - 2*PowerSeries.X)^3) =
      PowerSeries.X * (1 + 51*PowerSeries.X + 91*PowerSeries.X^2 -
        1118*PowerSeries.X^3 + 1706*PowerSeries.X^4 - 176*PowerSeries.X^5 -
        612*PowerSeries.X^6 - 64*PowerSeries.X^7) := by
  have h0 := sm 0 (by decide)
  have h1 := sm 1 (by decide)
  have h2 := sm 2 (by decide)
  have h3 := sm 3 (by decide)
  have h4 := sm 4 (by decide)
  have h5 := sm 5 (by decide)
  have h6 := sm 6 (by decide)
  have h7 := sm 7 (by decide)
  have h8 := sm 8 (by decide)
  let G := PowerSeries.mk s
  let X : PowerSeries ℤ := PowerSeries.X
  change G*((1-X)^3*(1-2*X)^3) = X*(1+51*X+91*X^2-1118*X^3+1706*X^4-176*X^5-612*X^6-64*X^7)
  calc
    _ = G - PowerSeries.C 9*(G*X^1) + PowerSeries.C 33*(G*X^2) -
        PowerSeries.C 63*(G*X^3) + PowerSeries.C 66*(G*X^4) -
        PowerSeries.C 36*(G*X^5) + PowerSeries.C 8*(G*X^6) := by
      simp only [map_ofNat]; ring
    _ = PowerSeries.C 1*X^1 + PowerSeries.C 51*X^2 + PowerSeries.C 91*X^3 -
        PowerSeries.C 1118*X^4 + PowerSeries.C 1706*X^5 - PowerSeries.C 176*X^6 -
        PowerSeries.C 612*X^7 - PowerSeries.C 64*X^8 := by
      ext n
      simp only [X,G,map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_C,PowerSeries.coeff_mk]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
        norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,initial]
      | m+9 =>
        have h := rr m
        simp only [recurrence] at h
        simp (disch := omega) [show m+9-1=m+8 by omega, show m+9-2=m+7 by omega,
          show m+9-3=m+6 by omega, show m+9-4=m+5 by omega,
          show m+9-5=m+4 by omega, show m+9-6=m+3 by omega]
        exact h
    _ = _ := by simp only [map_one,map_ofNat]; ring

end OMA.A229750Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a229750.main := by
  refine ⟨OMA.A229750Proof.series _ OMA.A229750Proof.initial_entry OMA.A229750Proof.strip_recurrence, ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  exact OMA.A229750Proof.closed_arithmetic k

namespace OMA.A229750Proof
open OMA.S_oeis_a229750

set_option maxHeartbeats 2000000 in
/-- The six shifts are linearly independent even after removing an arbitrary
finite prefix. Thus the empirical recurrence has the least possible order
among eventual homogeneous recurrences with constant rational coefficients. -/
theorem least_order (c₀ c₁ c₂ c₃ c₄ c₅ : ℚ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → c₀*(a n : ℚ) + c₁*(a (n+1) : ℚ) +
      c₂*(a (n+2) : ℚ) + c₃*(a (n+3) : ℚ) + c₄*(a (n+4) : ℚ) +
      c₅*(a (n+5) : ℚ) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  let b (k : ℕ) : ℚ := c₀*(a (k+3) : ℚ) + c₁*(a (k+4) : ℚ) +
    c₂*(a (k+5) : ℚ) + c₃*(a (k+6) : ℚ) + c₄*(a (k+7) : ℚ) + c₅*(a (k+8) : ℚ)
  have step (m : ℕ) : (a (m+9) : ℚ) - 9*a (m+8) + 33*a (m+7) -
      63*a (m+6) + 66*a (m+5) - 36*a (m+4) + 8*a (m+3) = 0 := by
    have hi := strip_recurrence m
    unfold recurrence at hi
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_zero]
      using congrArg (fun z : ℤ => (z : ℚ)) hi
  have br (k : ℕ) : b (k+6) - 9*b (k+5) + 33*b (k+4) - 63*b (k+3) +
      66*b (k+2) - 36*b (k+1) + 8*b k = 0 := by
    dsimp only [b]
    linear_combination c₀*step k + c₁*step (k+1) + c₂*step (k+2) +
      c₃*step (k+3) + c₄*step (k+4) + c₅*step (k+5)
  have backward (k : ℕ) (hk : ∀ j, k ≤ j → b j = 0) : ∀ j, b j = 0 := by
    induction k with
    | zero => exact fun j => hk j (Nat.zero_le _)
    | succ k ih =>
      apply ih
      intro j hj
      by_cases hkj : k+1 ≤ j
      · exact hk j hkj
      · have e : j = k := by omega
        subst j
        have rel := br k
        rw [hk (k+6) (by omega), hk (k+5) (by omega), hk (k+4) (by omega),
          hk (k+3) (by omega), hk (k+2) (by omega), hk (k+1) (by omega)] at rel
        linarith only [rel]
  have vanishes := backward N (fun j hj => h (j+3) (by omega))
  have value (j : ℕ) (hj : 3 ≤ j) : (a j : ℚ) = (polynomial j : ℚ)/8 := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
    have eqn : 8*(a (k+3) : ℚ) = (polynomial (k+3) : ℚ) := by
      simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using
        congrArg (fun z : ℤ => (z : ℚ)) (closed_arithmetic k)
    linarith only [eqn]
  have h₀ := vanishes 0
  have h₁ := vanishes 1
  have h₂ := vanishes 2
  have h₃ := vanishes 3
  have h₄ := vanishes 4
  have h₅ := vanishes 5
  simp (disch := decide) only [b,Nat.reduceAdd,value] at h₀ h₁ h₂ h₃ h₄ h₅
  norm_num [polynomial] at h₀ h₁ h₂ h₃ h₄ h₅
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

end OMA.A229750Proof
