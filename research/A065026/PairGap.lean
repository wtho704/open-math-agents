import PairModel
import BarkerGap

namespace BarkerPairs
open Finset
open Barker065026 (Linear3 linear_mul linear_sub Separate cert separate_mul separate_sub cert_sound)

theorem linear_tail (d : ℕ) (hd : 11 ≤ d) : Linear3 fun n => (b (d+2*n):ℤ) := by
  intro n
  have r := b_step (d+2*n) (by omega)
  simpa only [Nat.mul_add,Nat.reduceMul,Nat.add_assoc] using r

def factorVals : List ℕ → List ℕ → ℤ
  | [],_ => 1
  | d::ds,j::js => (b (d+2*j):ℤ)*factorVals ds js
  | d::ds,[] => (b d:ℤ)*factorVals ds []

theorem separate_factors (cs : List ℕ) (good : ∀ c ∈ cs, 11 ≤ c) :
    Separate cs.length (factorVals cs) := by
  induction cs with
  | nil => trivial
  | cons d ds ih =>
    have hd := good d (.head ..)
    have sub := ih (fun j hj => good _ (.tail _ hj))
    constructor
    · intro l
      simpa only [factorVals,mul_comm (factorVals ds l)] using linear_mul (linear_tail d hd) (factorVals ds l)
    · exact fun j => separate_mul ds.length _ _ sub

def endpoint (d : ℕ) (js : List ℕ) : ℤ := b (d+2*js.sum)

theorem separate_endpoint (k d : ℕ) (ok : 11 ≤ d) : Separate k (endpoint d) := by
  induction k generalizing d with
  | zero => trivial
  | succ k ih =>
    constructor
    · intro l
      have eq (j : ℕ) : endpoint d (j::l)=(b ((d+2*l.sum)+2*j):ℤ) := by
        simp only [endpoint,List.sum_cons]; congr 2 <;> omega
      simpa only [eq] using linear_tail (d+2*l.sum) (by omega)
    · intro j
      have e : (fun l => endpoint d (j::l))=endpoint (d+2*j) := by
        funext l; simp only [endpoint,List.sum_cons]; congr 2 <;> omega
      rw [e]; exact ih _ (by omega)

def gapTest (p : ℕ) (cs : List ℕ) (d : ℕ) : Bool :=
  cert cs.length (fun l => (p:ℤ)*factorVals cs l-endpoint d l) &&
  cert cs.length (fun l => endpoint (d+1) l-(p:ℤ)*factorVals cs l)

theorem gap_sound {p d : ℕ} {cs : List ℕ} (hd : 11 ≤ d) (hc : ∀ c ∈ cs, 11 ≤ c)
    (ok : gapTest p cs d=true) (js : List ℕ) (hl : js.length=cs.length) (n : ℕ) :
    (b n:ℤ) ≠ (p:ℤ)*factorVals cs js := by
  have good := separate_mul cs.length _ (p:ℤ) (separate_factors cs hc)
  simp only [gapTest,Bool.and_eq_true] at ok
  obtain ⟨lo,hi⟩ := ok
  have low := cert_sound _ _ (separate_sub _ _ _ good (separate_endpoint cs.length d hd)) lo js hl
  have high := cert_sound _ _ (separate_sub _ _ _ (separate_endpoint cs.length (d+1) (by omega)) good) hi js hl
  dsimp only [endpoint] at low high
  rw [show d+1+2*js.sum=d+2*js.sum+1 by omega] at high
  by_cases e : n ≤ d+2*js.sum
  · have q := strict_b.monotone e; omega
  · have q := strict_b.monotone (show d+2*js.sum+1 ≤ n by omega); omega

end BarkerPairs
