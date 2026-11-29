import BarkerModel

namespace Barker065026
open Finset

def Linear3 (f : ℕ → ℤ) : Prop :=
  ∀ n, f (n+3)+2*f n=2*f (n+2)+4*f (n+1)

theorem linear_mul {f : ℕ → ℤ} (h : Linear3 f) (c : ℤ) : Linear3 (fun n => c*f n) := by
  intro n; dsimp only; linear_combination c*h n

theorem linear_sub {f g : ℕ → ℤ} (h : Linear3 f) (j : Linear3 g) :
    Linear3 (fun n => f n-g n) := by
  intro n; dsimp only; linarith [h n,j n]

theorem linear_positive {f : ℕ → ℤ} (h : Linear3 f) (a : 0<f 0)
    (b : 0<f 1-f 0) (c : 0<f 2-f 1) : ∀ n, 0<f n := by
  have s (n : ℕ) : 0<f n ∧ f n<f (n+1) ∧ f (n+1)<f (n+2) := by
    induction n with
    | zero => change 0<f 0 ∧ f 0<f 1 ∧ f 1<f 2; exact ⟨a,by omega,by omega⟩
    | succ n ih =>
      change 0<f (n+1) ∧ f (n+1)<f (n+2) ∧ f (n+2)<f (n+3)
      have eq := h n
      exact ⟨by omega,ih.2.2,by omega⟩
  exact fun n => (s n).1

theorem linear_tail (d : ℕ) (hd : 17 ≤ d) : Linear3 fun n => (b (d+2*n):ℤ) := by
  intro n
  have r := b_step (d+2*n) (by omega)
  simpa only [Nat.mul_add,Nat.reduceMul,Nat.add_assoc] using r

def Separate : ℕ → (List ℕ → ℤ) → Prop
  | 0,_ => True
  | k+1,f => (∀ l, Linear3 (fun j => f (j::l))) ∧ ∀ j, Separate k (fun l => f (j::l))

def cert : ℕ → (List ℕ → ℤ) → Bool
  | 0,f => decide (0<f [])
  | k+1,f => cert k (fun l => f (0::l)) &&
      cert k (fun l => f (1::l)-f (0::l)) &&
      cert k (fun l => f (2::l)-f (1::l))

theorem separate_sub (k : ℕ) (f g : List ℕ → ℤ) (hf : Separate k f) (hg : Separate k g) :
    Separate k (fun l => f l-g l) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    exact ⟨fun l => linear_sub (hf.1 l) (hg.1 l),fun j => ih _ _ (hf.2 j) (hg.2 j)⟩

theorem separate_mul (k : ℕ) (f : List ℕ → ℤ) (c : ℤ) (hf : Separate k f) :
    Separate k (fun l => c*f l) := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih => exact ⟨fun l => linear_mul (hf.1 l) c,fun j => ih _ (hf.2 j)⟩

theorem cert_sound (k : ℕ) (f : List ℕ → ℤ) (hf : Separate k f) (ok : cert k f=true) :
    ∀ l : List ℕ, l.length=k → 0<f l := by
  induction k generalizing f with
  | zero => intro l hl; have e : l=[] := List.length_eq_zero_iff.mp hl; subst l; simpa [cert] using ok
  | succ k ih =>
    simp only [cert,Bool.and_eq_true] at ok
    intro l hl; cases l with
    | nil => simp at hl
    | cons j l =>
      have len : l.length=k := by simpa using hl
      exact linear_positive (hf.1 l)
        (ih _ (hf.2 0) ok.1.1 l len)
        (ih _ (separate_sub k _ _ (hf.2 1) (hf.2 0)) ok.1.2 l len)
        (ih _ (separate_sub k _ _ (hf.2 2) (hf.2 1)) ok.2 l len) j

def factorVals : List ℕ → List ℕ → ℤ
  | [],_ => 1
  | d::ds,j::js => (b (d+2*j):ℤ)*factorVals ds js
  | d::ds,[] => (b d:ℤ)*factorVals ds []

theorem separate_factors (cs : List ℕ) (good : ∀ c ∈ cs, 17 ≤ c) :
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

theorem separate_endpoint (k d : ℕ) (ok : 17 ≤ d) : Separate k (endpoint d) := by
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

theorem gap_sound {p d : ℕ} {cs : List ℕ} (hd : 17 ≤ d) (hc : ∀ c ∈ cs, 17 ≤ c)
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

end Barker065026
