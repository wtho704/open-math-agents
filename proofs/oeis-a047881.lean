import OMAStatements.S_oeis_a047881
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The corner-knight distance sum

The exact layers of the quarter-plane knight graph give the metric. Away
from four exceptional squares it is the least integer of the correct parity
satisfying the coordinate and taxicab displacement bounds. Summing a row
uses two different expressions on the two sides of 2y = x. This gives the
square sum as a cubic quasipolynomial and proves Wu's recurrence.
The generating function and a verified inverse Hankel matrix show the
exact recurrence and its least possible eventual order.

Related work: A049604 gives an earlier bivariate generating function for the
individual distances (Yu-Sheng Chang, 2020). A047879 records a 2014 empirical
generating function for the shell sums (Colin Barker).
The statement in upstream PR #43641 was formalized by @marcusbuffett.
The final lemmas identify its recursively defined sets with the exact
walk lengths used in this proof.
Source: https://oeis.org/A047881
Credit: @wtho704
-/

namespace OMA.CornerKnight
open Finset

def offset (k x u : ℕ) : Prop := u = x+k ∨ x = u+k

def knight (x y u v : ℕ) : Prop :=
  (offset 1 x u ∧ offset 2 y v) ∨ (offset 2 x u ∧ offset 1 y v)

/-- An exact-length walk from the corner. Natural coordinates keep every
intermediate square on the board. -/
inductive Reach : ℕ → ℕ → ℕ → Prop where
  | origin : Reach 0 0 0
  | step {m x y u v : ℕ} : Reach m x y → knight x y u v → Reach (m+1) u v

noncomputable def distance (x y : ℕ) : ℕ := sInf {m : ℕ | Reach m x y}

noncomputable def a (n : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (n+1), ∑ y ∈ Finset.range (n+1), (distance x y : ℤ)



def layer (m x y : ℕ) : Prop :=
  x ≤ 2*m ∧ y ≤ 2*m ∧ x+y ≤ 3*m ∧ (x+y)%2 = m%2 ∧
    (m ≠ 1 ∨ x+y ≠ 1) ∧ (m ≠ 2 ∨ x ≠ y ∨ x = 0 ∨ 2 < x)

instance (m x y : ℕ) : Decidable (layer m x y) := by unfold layer; infer_instance
instance (x y u v : ℕ) : Decidable (knight x y u v) := by unfold knight offset; infer_instance

theorem layer_swap (m x y : ℕ) : layer m x y ↔ layer m y x := by unfold layer; omega

theorem forward {m x y u v : ℕ} (h : layer m x y) (move : knight x y u v) :
    layer (m+1) u v := by
  unfold knight offset at move
  unfold layer at *
  rcases move with ⟨h₁|h₁,h₂|h₂⟩ | ⟨h₁|h₁,h₂|h₂⟩ <;> omega

theorem backward_ordered {m x y : ℕ} (h : layer (m+1) x y) (hyx : y ≤ x) :
    ∃ u v : ℕ, layer m u v ∧ knight u v x y := by
  by_cases sm : m < 3
  · have small : ∀ m : Fin 3, ∀ x y : Fin 7, layer (m.val+1) x y →
        ∃ u v : Fin 5, layer m u v ∧ knight u v x y := by decide
    have hx := h.1
    have hy := h.2.1
    obtain ⟨u,v,hu⟩ := small ⟨m,sm⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ h
    exact ⟨u,v,hu⟩
  · unfold layer at h
    by_cases hx : x < 2
    · exact ⟨x+2,y+1,by unfold layer; omega,by unfold knight offset; omega⟩
    · by_cases hy : y = 0
      · exact ⟨x-2,1,by unfold layer; omega,by unfold knight offset; omega⟩
      · exact ⟨x-2,y-1,by unfold layer; omega,by unfold knight offset; omega⟩

theorem reach_iff_layer (m x y : ℕ) : Reach m x y ↔ layer m x y := by
  constructor
  · intro h
    induction h with
    | origin => decide
    | step _ move ih => exact forward ih move
  · induction m generalizing x y with
    | zero =>
      intro h
      have hx := h.1
      have hy := h.2.1
      obtain rfl : x = 0 := by omega
      obtain rfl : y = 0 := by omega
      exact .origin
    | succ m ih =>
      intro h
      rcases le_total y x with hxy | hxy
      · obtain ⟨u,v,ht,move⟩ := backward_ordered h hxy
        exact .step ((ih u v) ht) move
      · obtain ⟨u,v,ht,move⟩ := backward_ordered ((layer_swap _ _ _).mp h) hxy
        apply Reach.step ((ih v u) ((layer_swap _ _ _).mp ht))
        exact move.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

theorem distance_swap (x y : ℕ) : distance x y = distance y x := by
  unfold distance
  congr 1
  ext m
  exact (reach_iff_layer m x y).trans ((layer_swap m x y).trans (reach_iff_layer m y x).symm)

def outer (x y : ℕ) : ℕ := (x+1)/2 + ((x+1)/2 + x + y)%2
def inner (s : ℕ) : ℕ := s/3 + s%3

/-- The shortest distance when y ≤ x. -/
def ordered (x y : ℕ) : ℕ :=
  if x+y = 1 then 3 else if x = y ∧ (x = 1 ∨ x = 2) then 4 else
  if 2*y ≤ x then outer x y else inner (x+y)

theorem distance_ordered (x y : ℕ) (hy : y ≤ x) : distance x y = ordered x y := by
  have exact_layer : layer (ordered x y) x y := by
    unfold ordered outer inner layer
    split_ifs <;> omega
  have lb (m : ℕ) (hm : layer m x y) : ordered x y ≤ m := by
    unfold ordered outer inner
    unfold layer at hm
    split_ifs <;> omega
  apply le_antisymm
  · exact Nat.sInf_le ((reach_iff_layer _ _ _).mpr exact_layer)
  · apply le_csInf (s := {m : ℕ | Reach m x y})
      ⟨ordered x y,(reach_iff_layer (ordered x y) x y).mpr exact_layer⟩
    intro m hm
    exact lb m ((reach_iff_layer _ _ _).mp hm)

/-- Sum of the outer expression for y = 0,...,t-1. -/
def outerSum (x t : ℕ) : ℤ :=
  (t:ℤ)*(((x+1)/2 : ℕ):ℤ) + ((t/2 : ℕ):ℤ) +
    ((t%2 : ℕ):ℤ)*(((((x+1)/2+x)%2 : ℕ)):ℤ)

/-- Twice the sum of inner(s) over 0 ≤ s < t. Each full block has
values q, q+1 and q+2. -/
def twiceInner (t : ℕ) : ℤ :=
  let q : ℤ := (t/3 : ℕ)
  let r : ℤ := (t%3 : ℕ)
  3*q*(q+1) + 2*r*q + r*(r-1)

theorem outer_step (x t : ℕ) :
    outerSum x (t+1) = outerSum x t + (outer x t : ℤ) := by
  rcases (show t%2=0 ∨ t%2=1 by omega) with e | e
  · simp only [outerSum,outer, show (t+1)/2=t/2 by omega,
      show (t+1)%2=1 by omega, show ((x+1)/2+x+t)%2=((x+1)/2+x)%2 by omega,e]
    push_cast
    ring
  · have h : ((((x+1)/2+x+t)%2 : ℕ):ℤ) = 1-(((((x+1)/2+x)%2 : ℕ)):ℤ) := by omega
    simp only [outerSum,outer,show (t+1)/2=t/2+1 by omega,
      show (t+1)%2=0 by omega,e,Nat.cast_add,h]
    push_cast
    ring

theorem inner_step (s : ℕ) :
    twiceInner (s+1) = twiceInner s + 2*(inner s : ℤ) := by
  rcases (show s%3=0 ∨ s%3=1 ∨ s%3=2 by omega) with e | e | e
  · simp only [twiceInner,inner,show (s+1)/3=s/3 by omega,
      show (s+1)%3=1 by omega,e]; push_cast; ring
  · simp only [twiceInner,inner,show (s+1)/3=s/3 by omega,
      show (s+1)%3=2 by omega,e]; push_cast; ring
  · simp only [twiceInner,inner,show (s+1)/3=s/3+1 by omega,
      show (s+1)%3=0 by omega,e]; push_cast; ring

noncomputable def rowSum (x t : ℕ) : ℤ :=
  ∑ j ∈ range t, (distance x j : ℤ)

theorem row_step (x t : ℕ) : rowSum x (t+1) = rowSum x t + distance x t :=
  sum_range_succ _ _

theorem row_outer (x t : ℕ) (hx : 3 ≤ x) (ht : t ≤ x/2+1) :
    rowSum x t = outerSum x t := by
  induction t with
  | zero => simp [rowSum,outerSum]
  | succ t ih =>
    rw [row_step,outer_step,ih (by omega),distance_ordered x t (by omega)]
    unfold ordered
    split_ifs <;> first | rfl | omega

theorem row_inner (x d : ℕ) (hx : 3 ≤ x) (hd : x/2+1+d ≤ x+1) :
    2*rowSum x (x/2+1+d) =
      2*outerSum x (x/2+1) + twiceInner (x+(x/2+1+d)) - twiceInner (x+(x/2+1)) := by
  induction d with
  | zero => simp [row_outer x _ hx]
  | succ d ih =>
    let t := x/2+1+d
    have h : distance x t = inner (x+t) := by
      rw [distance_ordered x t (by dsimp [t]; omega)]
      unfold ordered
      split_ifs <;> first | rfl | dsimp [t] at *; omega
    change 2*rowSum x (t+1) = _ + twiceInner ((x+t)+1) - _
    rw [row_step,inner_step,h]
    linear_combination ih (by omega)

theorem square_step (n : ℕ) :
    a (n+1) = a n + 2*rowSum (n+1) (n+2) - distance (n+1) (n+1) := by
  change (∑ x ∈ range ((n+1)+1), rowSum x ((n+1)+1)) = _
  rw [sum_range_succ]
  have expand : (∑ x ∈ range (n+1), rowSum x (n+2)) =
      a n + rowSum (n+1) (n+1) := by
    change _ = (∑ x ∈ range (n+1), rowSum x (n+1)) +
      ∑ x ∈ range (n+1), (distance (n+1) x : ℤ)
    rw [←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [row_step,distance_swap x (n+1)]
  rw [expand,row_step (n+1) (n+1)]
  ring

/-- The new row and column, counting the corner once. -/
def shell (x : ℕ) : ℤ :=
  2*outerSum x (x/2+1) + twiceInner (2*x+1) - twiceInner (x+(x/2+1)) - inner (2*x)

theorem shell_correct (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a n + shell (n+1) := by
  let x := n+1
  have row := row_inner x (x - x/2) (by dsimp [x]; omega) (by omega)
  rw [show x/2+1+(x-x/2)=x+1 by omega,show x+(x+1)=2*x+1 by omega] at row
  have diag : distance x x = inner (2*x) := by
    have h : 3 ≤ x := by dsimp [x]; omega
    rw [distance_ordered x x le_rfl]
    unfold ordered
    rw [show x+x=2*x by omega]
    split_ifs <;> first | rfl | omega
  rw [square_step]
  change a n + 2*rowSum x (x+1) - distance x x = a n + shell x
  rw [row,diag]
  unfold shell
  ring

def blockSum (q r : ℤ) := 3*q*(q+1) + 2*r*q + r*(r-1)

theorem twice_block (q t : ℕ) :
    twiceInner (3*q+t) = blockSum ((q+t/3 : ℕ):ℤ) ((t%3 : ℕ):ℤ) := by
  unfold twiceInner blockSum
  rw [show (3*q+t)/3=q+t/3 by omega,show (3*q+t)%3=t%3 by omega]

theorem inner_block (q t : ℕ) : inner (3*q+t) = q+t/3+t%3 := by
  unfold inner
  omega

theorem outer_block (q c u : ℕ) :
    outerSum (12*q+c) (6*q+u) =
      ((6*q+u : ℕ):ℤ)*((6*q+(c+1)/2 : ℕ):ℤ) + ((3*q+u/2 : ℕ):ℤ) +
        ((u%2 : ℕ):ℤ)*(((((c+1)/2+c)%2 : ℕ)):ℤ) := by
  unfold outerSum
  rw [show (12*q+c+1)/2=6*q+(c+1)/2 by omega,show (6*q+u)/2=3*q+u/2 by omega,
    show (6*q+u)%2=u%2 by omega,show (6*q+(c+1)/2+(12*q+c))%2=((c+1)/2+c)%2 by omega]

theorem shell_block (q c : ℕ) :
    let u := c/2+1
    shell (12*q+c) =
      2 * (((6*q+u : ℕ):ℤ)*((6*q+(c+1)/2 : ℕ):ℤ) + ((3*q+u/2 : ℕ):ℤ) +
        ((u%2 : ℕ):ℤ)*(((((c+1)/2+c)%2 : ℕ)):ℤ)) +
      blockSum ((8*q+(2*c+1)/3 : ℕ):ℤ) (((2*c+1)%3 : ℕ):ℤ) -
      blockSum ((6*q+(c+u)/3 : ℕ):ℤ) (((c+u)%3 : ℕ):ℤ) -
      ((8*q+(2*c)/3+(2*c)%3 : ℕ):ℤ) := by
  dsimp only
  unfold shell
  rw [show (12*q+c)/2+1=6*q+(c/2+1) by omega,outer_block,
    show 2*(12*q+c)+1=3*(8*q)+(2*c+1) by omega,twice_block,
    show 12*q+c+(6*q+(c/2+1))=3*(6*q)+(c+(c/2+1)) by omega,twice_block,
    show 2*(12*q+c)=3*(8*q)+2*c by omega,inner_block]

/-- Linear and constant coefficients of a(12q+r+2), for residues r=0,...,11. -/
def coefficients : ℕ → ℤ × ℤ
  | 0 => (144,20) | 1 => (248,38) | 2 => (372,62) | 3 => (528,100)
  | 4 => (704,150) | 5 => (912,220) | 6 => (1140,302) | 7 => (1400,410)
  | 8 => (1680,536) | 9 => (1992,692) | 10 => (2324,868) | _ => (2688,1080)

def cubic (r : ℕ) (q : ℤ) : ℤ :=
  624*q^3 + (528+156*(r:ℤ))*q^2 + (coefficients r).1*q + (coefficients r).2

def profile (k : ℕ) : ℤ := cubic (k%12) ((k/12 : ℕ):ℤ)

theorem profile_block (q c : ℕ) :
    profile (12*q+c) = cubic (c%12) ((q+c/12 : ℕ):ℤ) := by
  unfold profile
  rw [show (12*q+c)%12=c%12 by omega,show (12*q+c)/12=q+c/12 by omega]

theorem profile_step (k : ℕ) : profile (k+1) = profile k + shell (k+3) := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r<12 ∧ k=12*q+r := ⟨k/12,k%12,by omega,by omega⟩
  change profile (12*q+(r+1)) = profile (12*q+r) + shell (12*q+(r+3))
  rw [profile_block,profile_block,shell_block]
  interval_cases r <;> norm_num [cubic,coefficients,blockSum] <;> ring

theorem metric (x y : ℕ) :
    distance x y = if y ≤ x then ordered x y else ordered y x := by
  split
  · exact distance_ordered _ _ ‹_›
  · rw [distance_swap]
    apply distance_ordered
    omega

theorem first_two : a 1 = 10 ∧ a 2 = 20 := by
  norm_num [a,sum_range_succ,metric,ordered,outer,inner]

theorem sum_profile (k : ℕ) : a (k+2) = profile k := by
  induction k with
  | zero => exact first_two.2
  | succ k ih =>
    rw [profile_step,←ih]
    exact shell_correct (k+2) (by omega)

/-- An explicit cubic on each residue class, valid all the way down to n=2. -/
theorem sum_by_residue (q r : ℕ) (hr : r<12) : a (12*q+r+2) = cubic r q := by
  rw [sum_profile,profile_block,Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr,Nat.add_zero]

theorem recurrence_profile (k : ℕ) :
    profile (k+10) = profile (k+9) + profile (k+8) - 2*profile (k+5) +
      profile (k+2) + profile (k+1) - profile k := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r<12 ∧ k=12*q+r := ⟨k/12,k%12,by omega,by omega⟩
  simp only [Nat.add_assoc,profile_block]
  interval_cases r <;> norm_num [cubic,coefficients] <;> ring

theorem wu (n : ℕ) (hn : 11 < n) :
    a n = a (n-1) + a (n-2) - 2*a (n-5) + a (n-8) + a (n-9) - a (n-10) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+12 := ⟨n-12,by omega⟩
  rw [show k+12-1=k+9+2 by omega,show k+12-2=k+8+2 by omega,
    show k+12-5=k+5+2 by omega,show k+12-8=k+2+2 by omega,
    show k+12-9=k+1+2 by omega,show k+12-10=k+2 by omega]
  change a (k+10+2) = _
  simp only [sum_profile]
  exact recurrence_profile k

theorem sharp_start :
    a 11 = 692 ∧ a 10 + a 9 - 2*a 6 + a 3 + a 2 - a 1 = 694 := by
  have v (k : ℕ) := sum_profile k
  norm_num [v 9,v 8,v 7,v 4,v 1,v 0,first_two.1,profile,cubic,coefficients]

def initial : ℕ → ℤ
  | 0 => 0 | 1 => 10 | 2 => 20 | 3 => 38 | 4 => 62 | 5 => 100 | 6 => 150
  | 7 => 220 | 8 => 302 | 9 => 410 | 10 => 536 | _ => 692

theorem initial_values (n : ℕ) (hn : n ≤ 11) : a n = initial n := by
  match n with
  | 0 => norm_num [a,sum_range_succ,metric,ordered,outer,inner,initial]
  | 1 => exact first_two.1
  | k+2 =>
    rw [sum_profile]
    exact (by decide : ∀ i : Fin 10, profile i.val = initial (i.val+2)) ⟨k,by omega⟩

set_option maxHeartbeats 1200000 in
/-- Exact auxiliary generating function. Its numerator records the finite
failures of the homogeneous relation, ending with the discrepancy at 11. -/
theorem series_formula (s : ℕ → ℤ) (hs : ∀ n, n ≤ 11 → s n = initial n)
    (hr : ∀ n, 11 < n → s n = s (n-1) + s (n-2) - 2*s (n-5) +
      s (n-8) + s (n-9) - s (n-10)) :
    let X : PowerSeries ℤ := PowerSeries.X
    PowerSeries.mk s * ((1-X)^4 * (1+X)^2 * (1+X^2) * (1+X+X^2)) =
      10*X + 10*X^2 + 8*X^3 + 4*X^4 + 8*X^6 + 10*X^7 + 8*X^8 +
        2*X^9 - 6*X^10 - 2*X^11 := by
  let G := PowerSeries.mk s
  let X : PowerSeries ℤ := PowerSeries.X
  change G*((1-X)^4*(1+X)^2*(1+X^2)*(1+X+X^2)) = _
  calc
    _ = G - G*X^1 - G*X^2 + PowerSeries.C 2*(G*X^5) - G*X^8 - G*X^9 + G*X^10 := by
      simp only [map_ofNat]; ring
    _ = PowerSeries.C 10*X^1 + PowerSeries.C 10*X^2 + PowerSeries.C 8*X^3 +
        PowerSeries.C 4*X^4 + PowerSeries.C 8*X^6 + PowerSeries.C 10*X^7 +
        PowerSeries.C 8*X^8 + PowerSeries.C 2*X^9 - PowerSeries.C 6*X^10 -
        PowerSeries.C 2*X^11 := by
      ext n
      simp only [X,G,map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_C,PowerSeries.coeff_mk]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
        norm_num [hs 0 (by decide),hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),
          hs 4 (by decide),hs 5 (by decide),hs 6 (by decide),hs 7 (by decide),
          hs 8 (by decide),hs 9 (by decide),hs 10 (by decide),hs 11 (by decide),initial]
      | k+12 =>
        have h := hr (k+12) (by omega)
        rw [show k+12-1=k+11 by omega,show k+12-2=k+10 by omega,
          show k+12-5=k+7 by omega,show k+12-8=k+4 by omega,
          show k+12-9=k+3 by omega,show k+12-10=k+2 by omega] at h
        simp (disch := omega)
        linear_combination h
    _ = _ := by simp only [map_ofNat,X]; ring

theorem generating_function :
    let X : PowerSeries ℤ := PowerSeries.X
    PowerSeries.mk a * ((1-X)^4 * (1+X)^2 * (1+X^2) * (1+X+X^2)) =
      10*X + 10*X^2 + 8*X^3 + 4*X^4 + 8*X^6 + 10*X^7 + 8*X^8 +
        2*X^9 - 6*X^10 - 2*X^11 :=
  series_formula a initial_values wu

/-- An integer multiple of the inverse of the ten-by-ten Hankel matrix
whose (i,j) entry is a(i+j+2). The multiplication is checked below. -/
def inverseEntry (i j : Fin 10) : ℤ :=
  let entries : Array (Array ℤ) := #[
    #[-43022, -74542, 96751, 16151, 95087, 16830, -83569, -60091, -38883, 70894],
    #[-74542, 128271, -80600, 78936, 7787, -100399, 23478, -21814, 66755, -27872],
    #[96751, -80600, -17815, -8364, -46402, 6648, 61755, 52304, -63531, 3648],
    #[16151, 78936, -8364, -46402, -186854, 61755, 52304, 33220, 100399, -96751],
    #[95087, 7787, -46402, -186854, 29453, 52304, 33220, 116550, -80600, -16151],
    #[16830, -100399, 6648, 61755, 52304, 66880, -50588, -105695, 1170, 46701],
    #[-83569, 23478, 61755, 52304, 33220, -50588, -105695, 18000, 63531, -16830],
    #[-60091, -21814, 52304, 33220, 116550, -105695, 18000, -20038, -100399, 83569],
    #[-38883, 66755, -63531, 100399, -80600, 1170, 63531, -100399, 62361, -10803],
    #[70894, -27872, 3648, -96751, -16151, 46701, -16830, 83569, -10803, -32011]]
  (entries[i.val]?.getD #[])[j.val]?.getD 0

def scale : ℤ := 228488

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem hankel_inverse : ∀ u j : Fin 10,
    (∑ i : Fin 10, inverseEntry u i * profile (i.val+j.val)) =
      if u = j then scale else 0 := by decide

/-- No nontrivial rational relation among ten consecutive shifts can hold on
a tail. Consequently order ten is minimal for constant-coefficient
homogeneous recurrences, regardless of the starting height. -/
theorem independent_shifts (c : Fin 10 → ℚ) (N : ℕ)
    (h : ∀ n, N ≤ n → (∑ j : Fin 10, c j*(a (n+j.val) : ℚ)) = 0) :
    ∀ j, c j = 0 := by
  let b (t : ℕ) : ℚ := ∑ j : Fin 10, c j*(a (j.val+t+2) : ℚ)
  have rq (t : ℕ) : (a (t+12):ℚ) = a (t+11) + a (t+10) - 2*a (t+7) +
      a (t+4) + a (t+3) - a (t+2) := by
    have eqn := wu (t+12) (by omega)
    rw [show t+12-1=t+11 by omega,show t+12-2=t+10 by omega,show t+12-5=t+7 by omega,
      show t+12-8=t+4 by omega,show t+12-9=t+3 by omega,show t+12-10=t+2 by omega] at eqn
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ℚ)) eqn
  have br (t : ℕ) : b (t+10) = b (t+9) + b (t+8) - 2*b (t+5) + b (t+2) +
      b (t+1) - b t := by
    calc
      _ = ∑ j : Fin 10, c j*((a (j.val+t+11):ℚ) + a (j.val+t+10) -
          2*a (j.val+t+7) + a (j.val+t+4) + a (j.val+t+3) - a (j.val+t+2)) := by
        exact sum_congr rfl fun j _ => congrArg (c j * ·) (rq (j.val+t))
      _ = _ := by
        simp only [b,mul_add,mul_sub,show ∀ u v : ℚ, u*(2*v)=2*(u*v) by intros; ring,
          sum_sub_distrib,sum_add_distrib,mul_sum,Nat.add_assoc,Nat.reduceAdd]
  have backward (k : ℕ) (hk : ∀ j, k ≤ j → b j = 0) : ∀ j, b j = 0 := by
    induction k with
    | zero => exact fun j => hk j (Nat.zero_le _)
    | succ k ih =>
      apply ih
      intro j hj
      by_cases hkj : k+1 ≤ j
      · exact hk j hkj
      · have ej : j=k := by omega
        subst j
        have eqn := br k
        rw [hk (k+10) (by omega),hk (k+9) (by omega),hk (k+8) (by omega),
          hk (k+5) (by omega),hk (k+2) (by omega),hk (k+1) (by omega)] at eqn
        linarith only [eqn]
  have zero_rows (i : Fin 10) : (∑ j : Fin 10, c j*(profile (i.val+j.val) : ℚ)) = 0 := by
    have tail (k : ℕ) (hk : N ≤ k) : b k = 0 := by
      rw [←h (k+2) (by omega)]
      refine sum_congr rfl fun j _ => ?_
      rw [show j.val+k+2=k+2+j.val by omega]
    rw [←backward N tail i.val]
    refine sum_congr rfl fun j _ => ?_
    rw [show i.val+j.val=j.val+i.val by omega,←sum_profile]
  have inverseQ (u j : Fin 10) :
      (∑ i : Fin 10, (inverseEntry u i : ℚ)*(profile (i.val+j.val) : ℚ)) =
        if u = j then (scale : ℚ) else 0 := by
    have eqn := congrArg (fun z : ℤ => (z : ℚ)) (hankel_inverse u j)
    push_cast at eqn
    split <;> simp_all
  intro u
  have killed : (scale : ℚ)*c u = 0 := by
    calc
      _ = ∑ j : Fin 10, (if u=j then (scale:ℚ) else 0)*c j := by simp
      _ = ∑ j : Fin 10, (∑ i : Fin 10, (inverseEntry u i : ℚ)*(profile (i.val+j.val) : ℚ))*c j := by
        simp only [inverseQ]
      _ = ∑ i : Fin 10, (inverseEntry u i : ℚ)*(∑ j : Fin 10, c j*(profile (i.val+j.val):ℚ)) := by
        simp only [sum_mul,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [zero_rows]
  exact (mul_eq_zero.mp killed).resolve_left (by norm_num [scale])


theorem published_move (x y u v : ℕ) :
    OMA.S_oeis_a047881.KnightMove (x,y) (u,v) ↔ knight x y u v := by
  have off (b s t : ℕ) : |(t:ℤ)-s| = (b:ℤ) ↔ offset b s t := by
    rw [abs_eq (by positivity : (0:ℤ) ≤ b)]
    unfold offset
    omega
  unfold OMA.S_oeis_a047881.KnightMove knight
  change (|(u:ℤ)-x|=1 ∧ |(v:ℤ)-y|=2 ∨ |(u:ℤ)-x|=2 ∧ |(v:ℤ)-y|=1) ↔ _
  exact or_congr (and_congr (off 1 x u) (off 2 y v)) (and_congr (off 2 x u) (off 1 y v))

theorem published_reach (m x y : ℕ) :
    (x,y) ∈ OMA.S_oeis_a047881.reach m ↔ Reach m x y := by
  induction m generalizing x y with
  | zero =>
    constructor
    · intro h
      have eq : (x,y) = (0,0) := h
      have ex := congrArg Prod.fst eq
      have ey := congrArg Prod.snd eq
      simp only at ex ey
      subst x; subst y; exact .origin
    · intro h
      cases h
      exact rfl
  | succ m ih =>
    constructor
    · rintro ⟨⟨u,v⟩, prior, move⟩
      exact .step ((ih u v).mp prior) ((published_move u v x y).mp move)
    · intro h
      cases h with
      | step prior move =>
        exact ⟨(_, _), (ih _ _).mpr prior, (published_move _ _ _ _).mpr move⟩

theorem published_distance (x y : ℕ) : OMA.S_oeis_a047881.T x y = distance x y := by
  unfold OMA.S_oeis_a047881.T distance
  congr 1
  ext m
  exact published_reach m x y

theorem published_sum (n : ℕ) : (OMA.S_oeis_a047881.a n : ℤ) = a n := by
  unfold OMA.S_oeis_a047881.a a
  push_cast
  simp only [published_distance]

end OMA.CornerKnight

theorem OMA.solution : type_of% @OMA.S_oeis_a047881.main := by
  intro n hn
  simp only [OMA.CornerKnight.published_sum]
  exact OMA.CornerKnight.wu n hn
