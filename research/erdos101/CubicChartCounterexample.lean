import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A cubic counterexample to the chart step in an Erdős 101 reduction

Theorems `not_H3` and `not_parent_H1` refute the chart assertions in
`reductions/Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.lean` and
`reductions/Erdos101.erdos_101.R1.H2.R1.H2.R1.lean`, respectively.
The two definitions below reproduce their upstream text at commit
`9b19b373f08de6307d9c209aa20cbdd53d22a5f1`. The local plane notation has the
same expansion as in FormalConjecturesForMathlib.Geometry.«2d».

For every positive m, take the points (x,x³) at all integers from -5m to 5m.
Use three disjoint bands of abscissas: [-5m,-3m], [-m,m], [3m,5m].
Keep the triples (a,b,c) with a+b+c=0. Their chords are distinct because the
chord through a,b meets the cubic only at a,b,-a-b. Each used coordinate
belongs to at least m+1 triples, and there are at least (m+1)² triples.
These bounds give the fixed density 1/100 for arbitrarily large n=10m+1.

The asserted charts require separation for every affine subspace of the plane.
The whole plane contains the two specified points on the first graph and a
point on the second graph, contradicting separation for every r>0.

Credit: @Acelogic identified the whole-plane obstruction and proposed testing
the cubic in desk note #266081. The final separation argument follows the
merged sibling proof `Erdos101.erdos_101.R1.H2.R1.H1.R1.H2`. The integer bands,
fiber-size bounds, line injectivity and their application to both exact
assertions are included here.
-/

namespace Erdos101Cubic

open MvPolynomial
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
noncomputable section
/-- The smooth affine cubic used for all three slots. -/
def cubic : MvPolynomial (Fin 2) ℝ := X 1 - X 0 ^ 3

theorem cubic_irreducible : Irreducible cubic := by
  let swap := renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  let e := swap.trans (finSuccEquiv ℝ 1)
  apply (MulEquiv.irreducible_iff e).mp
  have h : e cubic = Polynomial.X - Polynomial.C ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 3) := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    simp only [e, swap, cubic, AlgEquiv.trans_apply, map_sub, map_pow, renameEquiv_apply,
      rename_X, Equiv.swap_apply_right, Equiv.swap_apply_left, finSuccEquiv_X_zero]
    rw [h1, finSuccEquiv_X_succ]
  rw [h]
  exact Polynomial.irreducible_X_sub_C _

theorem cubic_degree : cubic.totalDegree = 3 := by
  change (X (1 : Fin 2) - (X 0 : MvPolynomial (Fin 2) ℝ) ^ 3).totalDegree = 3
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_neg,
    totalDegree_X_pow]
  simp [totalDegree_neg, totalDegree_X_pow, totalDegree_X]

def point (a : ℝ) : ℝ² := !₂[a, a^3]

theorem cubic_zero (a : ℝ) : eval (fun i => point a i) cubic = 0 := by
  simp only [cubic, map_sub, map_pow, eval_X]
  change a ^ 3 - a ^ 3 = 0
  exact sub_self _

theorem cubic_smooth : pderiv 1 cubic = 1 := by
  simp [cubic, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

/-- A cubic point is on the chord precisely at its three roots. -/
theorem point_on_chord {a b x : ℝ} (hab : a ≠ b) :
    point x ∈ line[ℝ, point a, point b] ↔ (x = a ∨ x = b ∨ x = -a-b) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨u, hu⟩
    rw [AffineMap.lineMap_apply] at hu
    have hx := congrArg (fun z : ℝ² => z 0) hu
    have hy := congrArg (fun z : ℝ² => z 1) hu
    change u * (b - a) + a = x at hx
    change u * (b^3 - a^3) + a^3 = x^3 at hy
    have roots : (x-a) * (x-b) * (x+a+b) = 0 := by
      linear_combination (a^2+a*b+b^2)*hx - hy
    rcases mul_eq_zero.mp roots with h | h
    · exact (mul_eq_zero.mp h).elim (fun h => Or.inl (sub_eq_zero.mp h))
        (fun h => Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, AffineMap.lineMap_apply_zero _ _⟩
    · exact ⟨1, AffineMap.lineMap_apply_one _ _⟩
    · refine ⟨(-a-b-a)/(b-a), ?_⟩
      rw [AffineMap.lineMap_apply]
      apply PiLp.ext
      intro i
      fin_cases i
      · change (-a-b-a)/(b-a)*(b-a)+a = -a-b
        field_simp [sub_ne_zero.mpr hab.symm]
        ring
      · change (-a-b-a)/(b-a)*(b^3-a^3)+a^3 = (-a-b)^3
        field_simp [sub_ne_zero.mpr hab.symm]
        ring

/-- The inclusive interval of parameters 0,...,2m for each of the three bands. -/
abbrev Slot (m : ℕ) := Fin (2*m+1)
abbrev Indices (m : ℕ) := Slot m × Slot m × Slot m

def good (m : ℕ) (u : Indices m) : Prop :=
  u.1.val + u.2.1.val + u.2.2.val = 3*m

def points (m : ℕ) : Finset ℝ² :=
  (Finset.range (10*m+1)).image (fun j : ℕ => point ((j : ℝ) - 5*m))

theorem points_size (m : ℕ) : (points m).card ≤ 10*m+1 := by
  simpa [points] using (Finset.card_image_le (s := Finset.range (10*m+1))
    (f := fun j : ℕ => point ((j : ℝ) - 5*m)))

def atIndex (m j : ℕ) (hj : j ≤ 10*m) : ↥(points m) :=
  ⟨point ((j : ℝ) - 5*m), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩

/-- Shift the three index intervals into disjoint bands of abscissas. -/
def encode (m : ℕ) (u : Indices m) : ↥(points m) × ↥(points m) × ↥(points m) :=
  ⟨atIndex m u.1 (by have := u.1.isLt; omega),
   atIndex m (4*m+u.2.1) (by have := u.2.1.isLt; omega),
   atIndex m (8*m+u.2.2) (by have := u.2.2.isLt; omega)⟩

theorem encode_injective (m : ℕ) : Function.Injective (encode m) := by
  intro u v h
  have h1 := congrArg (fun t : ↥(points m) × ↥(points m) × ↥(points m) => (t.1 : ℝ²) 0) h
  have h2 := congrArg (fun t : ↥(points m) × ↥(points m) × ↥(points m) => (t.2.1 : ℝ²) 0) h
  have h3 := congrArg (fun t : ↥(points m) × ↥(points m) × ↥(points m) => (t.2.2 : ℝ²) 0) h
  change (u.1.val : ℝ) - 5*m = (v.1.val : ℝ) - 5*m at h1
  change ((4*m+u.2.1.val : ℕ) : ℝ) - 5*m = ((4*m+v.2.1.val : ℕ) : ℝ) - 5*m at h2
  change ((8*m+u.2.2.val : ℕ) : ℝ) - 5*m = ((8*m+v.2.2.val : ℕ) : ℝ) - 5*m at h3
  have cancel (a b : ℕ) (hx : (a : ℝ) - 5*m = (b : ℝ) - 5*m) : a = b := by
    exact_mod_cast (show (a : ℝ) = (b : ℝ) by linarith)
  exact Prod.ext (Fin.ext (cancel _ _ h1))
    (Prod.ext (Fin.ext (Nat.add_left_cancel (cancel _ _ h2)))
      (Fin.ext (Nat.add_left_cancel (cancel _ _ h3))))

def triples (m : ℕ) : Finset (↥(points m) × ↥(points m) × ↥(points m)) :=
  (Finset.univ.filter (good m)).image (encode m)

theorem encode_mem {m : ℕ} {u : Indices m} (hu : good m u) : encode m u ∈ triples m := by
  exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

theorem from_triples {m : ℕ} {t} (ht : t ∈ triples m) :
    ∃ u : Indices m, good m u ∧ encode m u = t := by
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp ht
  exact ⟨u, (Finset.mem_filter.mp hu).2, he⟩

/-- Complete any chosen first index in at least m+1 ways. -/
def complete (m : ℕ) (i : Slot m) (t : Fin (m+1)) : Indices m :=
  let j := m-i.val+t.val
  ⟨i, ⟨j, by dsimp [j]; have := i.isLt; have := t.isLt; omega⟩,
   ⟨3*m-i.val-j, by dsimp [j]; have := i.isLt; have := t.isLt; omega⟩⟩

theorem complete_good {m : ℕ} (i : Slot m) (t : Fin (m+1)) :
    good m (complete m i t) := by
  dsimp [complete, good]
  have := i.isLt
  have := t.isLt
  omega

theorem complete_injective {m : ℕ} (i : Slot m) : Function.Injective (complete m i) := by
  intro t t' h
  have hj := congrArg (fun u : Indices m => u.2.1.val) h
  exact Fin.ext (Nat.add_left_cancel hj)

def smallIndex {m : ℕ} (i : Fin (m+1)) : Slot m := ⟨i, by have := i.isLt; omega⟩

theorem grid_injective (m : ℕ) :
    Function.Injective (fun u : Fin (m+1) × Fin (m+1) =>
      complete m (smallIndex u.1) u.2) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ h
  have hi : i = j := Fin.ext (congrArg (fun u : Indices m => u.1.val) h)
  subst j
  exact Prod.ext rfl (complete_injective _ h)

theorem count_in_finset {A B : Type*} [Fintype A] (s : Finset B) (f : A → B)
    (hinj : Function.Injective f) (hmem : ∀ x, f x ∈ s) : Fintype.card A ≤ s.card := by
  let g : A → s := fun x => ⟨f x, hmem x⟩
  have hg : Function.Injective g := fun _ _ h => hinj (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective g hg

/-- Vary a first index and its completion parameter independently over 0,...,m. -/
theorem triples_size (m : ℕ) : (m+1)*(m+1) ≤ (triples m).card := by
  let f (u : Fin (m+1) × Fin (m+1)) := complete m (smallIndex u.1) u.2
  have h := count_in_finset (triples m) (fun u => encode m (f u))
    ((encode_injective m).comp (grid_injective m)) (fun _ => encode_mem (complete_good _ _))
  simpa using h

def swap12 {m : ℕ} (u : Indices m) : Indices m := (u.2.1, u.1, u.2.2)
def swap13 {m : ℕ} (u : Indices m) : Indices m := (u.2.2, u.2.1, u.1)

/-- The same completion count holds in the other slots by permuting the indices. -/
theorem fibers_size {m : ℕ} (u : Indices m) :
    m+1 ≤ ((triples m).filter (·.1 = (encode m u).1)).card ∧
    m+1 ≤ ((triples m).filter (·.2.1 = (encode m u).2.1)).card ∧
    m+1 ≤ ((triples m).filter (·.2.2 = (encode m u).2.2)).card := by
  have bound (f : Fin (m+1) → Indices m) (hf : Function.Injective f)
      (hg : ∀ t, good m (f t))
      (P : (↥(points m) × ↥(points m) × ↥(points m)) → Prop) [DecidablePred P] (hP : ∀ t, P (encode m (f t))) :
      m+1 ≤ ((triples m).filter P).card := by
    simpa using count_in_finset ((triples m).filter P) (fun t => encode m (f t))
      ((encode_injective m).comp hf) (fun t => Finset.mem_filter.mpr ⟨encode_mem (hg t), hP t⟩)
  refine ⟨bound (complete m u.1) (complete_injective _) (complete_good _) (fun t => t.1 = (encode m u).1) (fun _ => rfl), ?_, ?_⟩
  · apply bound (fun t => swap12 (complete m u.2.1 t)) _ _ (fun t => t.2.1 = (encode m u).2.1) (fun _ => rfl)
    · intro x y h
      exact complete_injective _ (congrArg swap12 h)
    · intro t
      simpa [good, swap12, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using complete_good u.2.1 t
  · apply bound (fun t => swap13 (complete m u.2.2 t)) _ _ (fun t => t.2.2 = (encode m u).2.2) (fun _ => rfl)
    · intro x y h
      exact complete_injective _ (congrArg swap13 h)
    · intro t
      simpa [good, swap13, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using complete_good u.2.2 t

def leftX (m : ℕ) (i : Slot m) : ℝ := (i.val : ℝ) - 5*m
def middleX (m : ℕ) (i : Slot m) : ℝ := ((4*m+i.val : ℕ) : ℝ) - 5*m
def rightX (m : ℕ) (i : Slot m) : ℝ := ((8*m+i.val : ℕ) : ℝ) - 5*m

theorem left_lt_middle {m : ℕ} (hm : 0 < m) (i j : Slot m) :
    leftX m i < middleX m j := by
  apply sub_lt_sub_right
  exact_mod_cast (show i.val < 4*m+j.val by have := i.isLt; omega)

theorem middle_lt_right {m : ℕ} (hm : 0 < m) (i j : Slot m) :
    middleX m i < rightX m j := by
  apply sub_lt_sub_right
  exact_mod_cast (show 4*m+i.val < 8*m+j.val by have := i.isLt; omega)

theorem third_root {m : ℕ} {u : Indices m} (hu : good m u) :
    rightX m u.2.2 = -leftX m u.1 - middleX m u.2.1 := by
  have hs : (u.1.val : ℝ) + u.2.1.val + u.2.2.val = 3*m := by exact_mod_cast hu
  dsimp [leftX, middleX, rightX]
  push_cast
  linarith

theorem triples_line_injective {m : ℕ} (hm : 0 < m) :
    (triples m : Set (↥(points m) × ↥(points m) × ↥(points m))).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) := by
  intro t ht s hs he
  obtain ⟨u, hu, rfl⟩ := from_triples ht
  obtain ⟨v, hv, rfl⟩ := from_triples hs
  change line[ℝ, point (leftX m u.1), point (middleX m u.2.1)] =
    line[ℝ, point (leftX m v.1), point (middleX m v.2.1)] at he
  have roots (x : ℝ) (hx : point x ∈ line[ℝ, point (leftX m v.1), point (middleX m v.2.1)]) :
      x = leftX m u.1 ∨ x = middleX m u.2.1 ∨ x = rightX m u.2.2 := by
    rw [third_root hu]
    exact (point_on_chord (left_lt_middle hm _ _).ne).mp (he.symm ▸ hx)
  have ha : leftX m v.1 = leftX m u.1 := by
    rcases roots _ (left_mem_affineSpan_pair _ _ _) with h | h | h
    · exact h
    · linarith [left_lt_middle hm v.1 u.2.1]
    · linarith [left_lt_middle hm v.1 u.2.1, middle_lt_right hm u.2.1 u.2.2]
  have hb : middleX m v.2.1 = middleX m u.2.1 := by
    rcases roots _ (right_mem_affineSpan_pair _ _ _) with h | h | h
    · linarith [left_lt_middle hm u.1 v.2.1]
    · exact h
    · linarith [middle_lt_right hm v.2.1 u.2.2]
  have hc : rightX m v.2.2 = rightX m u.2.2 := by rw [third_root hv, third_root hu, ha, hb]
  exact Prod.ext (Subtype.ext (congrArg point ha.symm))
    (Prod.ext (Subtype.ext (congrArg point hb.symm)) (Subtype.ext (congrArg point hc.symm)))

theorem triple_collinear {m : ℕ} (hm : 0 < m) {u : Indices m} (hu : good m u) :
    Collinear ℝ ({point (leftX m u.1), point (middleX m u.2.1), point (rightX m u.2.2)} : Set ℝ²) := by
  have hc : point (rightX m u.2.2) ∈ line[ℝ, point (leftX m u.1), point (middleX m u.2.1)] :=
    (point_on_chord (left_lt_middle hm _ _).ne).mpr (Or.inr (Or.inr (third_root hu)))
  exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair _ _ _)
    (right_mem_affineSpan_pair _ _ _) hc

/-- Exact H3 of the reduction merged in #48099. -/
def H3 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
        (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        (∀ t ∈ T2, ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
          ev t.1 (pderiv 1 F) ≠ 0 ∧ ev t.2.1 (pderiv 1 G) ≠ 0 ∧ ev t.2.2 (pderiv 1 H) ≠ 0 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
          (ρ / 3) * n ≤ (T2.filter (·.1 = t.1)).card ∧ (ρ / 3) * n ≤ (T2.filter (·.2.1 = t.2.1)).card ∧
          (ρ / 3) * n ≤ (T2.filter (·.2.2 = t.2.2)).card) →
        ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
          let C := fun h => ContinuousOn h I
          C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
          (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
          (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
          (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
            ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
              ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
                 (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
                 (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
          (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
            Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)


/-- The separation requirement fails on the whole plane, and the cubic supplies its
antecedent for arbitrarily large n at the single fixed density 1/100. -/
theorem not_H3 : ¬ H3 := by
  intro hyp
  obtain ⟨N, hN⟩ := hyp 3 (1/100) (by norm_num)
  let m := N+1
  have hm : 0 < m := Nat.succ_pos _
  have hn : N ≤ 10*m+1 := by dsimp [m]; omega
  have hdegree : 2 ≤ cubic.totalDegree := by rw [cubic_degree]; decide
  have hub : cubic.totalDegree ≤ 3 := cubic_degree.le
  have hsize : (1/100 : ℝ) * (10*m+1 : ℕ)^2 ≤ ((triples m).card : ℝ) := by
    have hh : ((m : ℝ)+1)*((m : ℝ)+1) ≤ ((triples m).card : ℝ) := by exact_mod_cast triples_size m
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hfiber (k : ℕ) (hk : m+1 ≤ k) : ((1/100 : ℝ)/3)*(10*m+1 : ℕ) ≤ k := by
    have hk' : (m : ℝ)+1 ≤ k := by exact_mod_cast hk
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨e,r,α,β,γ,f₁,f₂,f₃,hr, hcharts⟩ := hN (10*m+1) hn (points m) (points_size m)
    cubic cubic cubic cubic_irreducible cubic_irreducible cubic_irreducible
    hdegree hdegree hdegree hub hub hub (triples m) hsize (triples_line_injective hm) (by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := from_triples ht
      obtain ⟨h1,h2,h3⟩ := fibers_size u
      have hab := left_lt_middle hm u.1 u.2.1
      have hbc := middle_lt_right hm u.2.1 u.2.2
      refine ⟨cubic_zero _, cubic_zero _, cubic_zero _, ?_, ?_, ?_,
        hab.ne, (hab.trans hbc).ne, hbc.ne, triple_collinear hm hu,
        hfiber _ h1, hfiber _ h2, hfiber _ h3⟩ <;> simp [cubic_smooth])
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hsep,_⟩ := hcharts
  have hzero : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith,hr⟩
  have hhalf : r/2 ∈ Set.Ioo (-r) r := ⟨by linarith,by linarith⟩
  let p : ℝ² := !₂[0, α 0]
  let p' : ℝ² := !₂[r/2, α (r/2)]
  let q : ℝ² := !₂[0, β 0]
  have hne : p ≠ p' := by
    intro he
    have h := congrArg (fun z : ℝ² => z 0) he
    change (0 : ℝ) = r/2 at h
    linarith
  exact hsep ⊤ p p' q hne (by simp) (by simp) (by simp)
    0 hzero (r/2) hhalf 0 hzero (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)

/-- Exact H1 that the reduction in #48099 was designed to prove. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ T : Finset (S × S × S), δ * (n : ℝ)^2 ≤ T.card →
          (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧
            eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
            eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧
            (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
          ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ),
            0 < r ∧
            let I := Set.Ioo (-r) r
            ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
            ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
            Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
            (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
            (∀ x ∈ I,
              eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
              eval (fun i => e.symm !₂[x, β x] i) G = 0 ∧
              eval (fun i => e.symm !₂[x, γ x] i) H = 0) ∧
            (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
              ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
                ¬ ((p₁ = !₂[x₁, α x₁] ∧ p₂ = !₂[x₂, α x₂] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
                   (p₁ = !₂[x₁, β x₁] ∧ p₂ = !₂[x₂, β x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
                   (p₁ = !₂[x₁, γ x₁] ∧ p₂ = !₂[x₂, γ x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
            (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
              Collinear ℝ ({!₂[x₁, α x₁], !₂[x₂, β x₂], !₂[x₃, γ x₃]} : Set ℝ²) ↔
                f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)


/-- The parent chart assertion has the same conclusion and fewer incidence hypotheses. -/
theorem not_parent_H1 : ¬ H1 := by
  intro h
  apply not_H3
  intro d ρ hρ
  obtain ⟨N,hN⟩ := h d ρ hρ
  refine ⟨N, ?_⟩
  intro n hn S hS F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hcard hinj ht
  apply hN n hn S hS F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hcard hinj
  intro t hmem
  obtain ⟨hF,hG,hH,_,_,_,hxy,hxz,hyz,hcol,_⟩ := ht t hmem
  exact ⟨hF,hG,hH,hxy,hxz,hyz,hcol⟩

end
end Erdos101Cubic
