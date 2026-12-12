import Mathlib

/-!
# Strategy-sensitive and compositional distances on proofs

Source: Tamas Nagy, MathOverflow 509682 (CC BY-SA)
https://mathoverflow.net/questions/509682
Credit: @wtho704

We address the metric question, using the specified strict comparison
between sharing a key lemma and having disjoint lemma sets. P is the
space of proof terms of the fixed arrow modulo definitional equality.
Key sets are assigned to these classes, so unfolding or a change of
syntax within a class does not affect them. R indexes the available
common precompositions acting on this hom-set. No metric on propositions
or string edit operations are assumed.

For any choice of nonempty key sets we give an exact criterion. Common
precomposition must preserve overlap. When this holds, distances 0, 1, 2
according to equality, overlap, or disjointness suffice. This construction
also works between hom-sets whenever the maps preserve overlap.

There is an obstruction even in a proof-relevant case-analysis fragment
with only three named lemmas. For input a two-way sum of units and output
a type with three opaque proofs, take the constant proofs and the proofs
by cases that return a specified lemma in each branch. Tags record these
normal forms. Common precomposition by a constant injection reduces the
case split to one branch by definitional equality. The keys are precisely
the named lemmas used in the normal form. Any distance satisfying both
requirements on the whole calculus would do so on these terms. The
obstruction therefore does not rely on proof irrelevance.
-/

namespace OMA.S_mo_509682

variable {P R I : Type*}

def Shares (K : P → Set I) (x y : P) : Prop := ∃ i, i ∈ K x ∧ i ∈ K y

def Natural (K : P → Set I) (pre : R → P → P) (d : P → P → ℝ) : Prop :=
  (∀ x y u v, Shares K x y → ¬ Shares K u v → d x y < d u v) ∧
  (∀ r x y, d (pre r x) (pre r y) ≤ d x y)

def Preserves (K : P → Set I) (pre : R → P → P) : Prop :=
  ∀ r x y, Shares K x y → Shares K (pre r x) (pre r y)

abbrev Term := Fin 3 ⊕ (Fin 3 × Fin 3)

def keys : Term → Set (Fin 3)
  | .inl i => {i}
  | .inr p => {p.1, p.2}

def specialize (b : Bool) : Term → Term
  | .inl i => .inl i
  | .inr p => .inl (if b then p.2 else p.1)

theorem main : (∀ {P R I : Type*} (K : P → Set I) (pre : R → P → P),
    (∀ x, (K x).Nonempty) →
    ((∃ m : PseudoMetricSpace P, Natural K pre m.dist) ↔ Preserves K pre)) ∧
    ¬ ∃ m : PseudoMetricSpace Term, Natural keys specialize m.dist := by
  sorry

end OMA.S_mo_509682
