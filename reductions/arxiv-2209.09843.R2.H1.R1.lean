import OMAReductions.R_arxiv_2209_09843_R2

-- Reduction arxiv-2209.09843.R2.H1.R1
-- Credit: @wtho704
/-!
The proof of UnfairDepth.shifted below adds a restriction on the number of
fractional coefficients. Set H equal to the degree over the rationals
of the exceptional coefficient t. We prove H ≥ 3, and the cofactor has
at least max(10,4H-3) fractional entries. Their span exceeds (H-2) times
the width of the first support plus c-a. The proof uses a power basis,
linear functionals and the totally real theorem by @altock. There is
no bound on degrees, sizes of supports or the number of unit entries.
In addition we retain two constraints on V, the number of unit
entries of the cofactor. Each unit has a disjoint set of fractional
partners of total weight 1-t. The number N of ones in the product
is divisible by the minimal polynomial of t evaluated at minus the
number of units in the first factor. These constraints hold in all
degrees. This narrows both finite row problems H1 and H2. The general case
with one exceptional coefficient remains open.

A uniform first-gap bound is proved below, regardless of all other gaps.
Let a be the first ordinary exponent and c the next, with the exceptional
term at i > a. We prove c-a ≤ C (i-a) for a constant C depending only
on the number of ordinary terms. The parameters in H1 give an explicit
C. The three numerical tests always have solutions. Take J large enough
for the block argument, take n large enough by exponential growth against
a polynomial, and finally choose w large enough for a power of 2 to
exceed A. H2 already has the much stronger 2(c-a) ≤ i-a.

The standalone polynomial result here is ManyTerms.gap_bound. After
shifting, write m=c-a, p=i-a, and let Y be the cofactor multiplied
by 1-X^p after sending t to an arbitrary conjugate s. Write F for
the transformed fractional factor and G for its conjugate reflection
shifted to have constant term 1. Geometric approximation on the circle
bounds every coefficient of G^a0 Y in terms of the support size.

For |s| ≥ 1, damp the initial stretch below m at rate |s|^(-1/p).
By positivity the nonzero entries never occur at a difference of two
ordinary exponents. Thus convolution by the short shifts of the damped
G increases the squared mass on every finite restriction, as does its
a0-th power. A uniformly small output would force exponential growth of
mass on boxes with polynomial cardinality. This bounds |s|^(m/p). For
sufficiently long gaps, all conjugates therefore satisfy |s|^N < 2.

An integer norm argument gives degree(t) > N. Within the first N steps of
size p after m there is a block of J steps with no new active shifts.
Summing the recursion with weights that telescope forces an integer
polynomial of degree ≤ N to have modulus less than 1 at every conjugate.
The polynomial is nonzero at -1, so this contradicts the integer norm.
See also A. Baravelli's use of conjugates for trinomials,
https://hexagonmath.org/2611.00674v2. Wiki sources are credited inline.

Only the fractional part of the second factor is needed. Let S consist of the
unit exponents on the first side and J of the fractional ones on the second.
The row sum D is the convolution of the indicator of S with these weights.
There are three kinds of occupied rows. A value strictly between 1-t and 1
is at i+x for x in J. A value 1-t recovers a unit exponent of the second
factor by subtracting i. A value 1 has no exceptional contribution.
The last two separation conditions say that a unit-unit sum is never
obtained in either of the other ways.

The first two ordinary exponents a,c force weights 1-t and t at positions
h and h+c-a. At i+h a single ordinary contribution forces the further
weight 1-t+t². At i+h+c-a the two known contributions then force 2t ≤ 1.
Multiple ordinary contributions instead force a gap u+d-a in S. In
particular this requires 2(c-a) ≤ i-a, independently of the weights.

For a set of r unit exponents in arithmetic progression with step m
we get a sharper estimate, applicable even to interior gaps. If r ≥ 7
then r*m ≤ 7*(i-a). This excludes the first gap in all those lengths.

The proof is WideStrip.gap_bound, transferred to supports by
finite_progression. If 7*(i-a) < r*m, move in columns of step m.
Horizontal differences at column eight have binomial coefficients.
The normal bottom of the strip may change at this last step, but
r-1 intervening entries still vanish. Evaluate the recurrence under
a conjugate embedding with the modulus of the fractional coefficient
greater than one. For a column radius ρ satisfying ρ^r=13/20, a
five-term Laurent multiplier controls energy by the sum of geometric
series over the rising and falling edges of runs. The four coefficients
in rows two through five already violate this bound.

For earlier structural restrictions on the single fractional coefficient
case see Yi Yu, Green's Problem 28, https://doi.org/10.5281/zenodo.24767612.
-/

namespace OMA.R_arxiv_2209_09843_R2_H1_R1
open Finset

def H1 : Prop :=
  ∀ (S J : Finset ℕ) (i a c h j : ℕ) (t : ℝ) (w : ℕ → ℝ),
    i ∉ S → a ∈ S → c ∈ S → h ∈ J → j ∈ J →
    a < i → a < c → (∀ u ∈ S, u ≠ a → c ≤ u) → (∃ u ∈ S, i < u) →
    (∀ x ∈ J, h ≤ x) → a+j = c+h →
    0 < t → t < 1 → (∀ x ∈ J, 0 < w x ∧ w x < 1) → w h = 1-t → w j = t →
    (let H := (minpoly ℚ t).natDegree
     3 ≤ H ∧ 10 ≤ J.card ∧ 4*(H-1)+1 ≤ J.card ∧
     (∃ V N : ℕ, 2 ≤ V ∧ 0 < N ∧
      (minpoly ℤ t).eval (-(S.card:ℤ)) ∣ (N:ℤ) ∧
      ((S.card:ℝ)+t)*((V:ℝ)+∑ j ∈ J, w j)=N ∧
      (V:ℝ)*(1+t)+(∑ j ∈ J, w j) ≤ J.card+((J.filter fun j => w j=1-t).card:ℝ)) ∧
     ∀ u ∈ S, ∃ y ∈ J, h+(H-2)*(u-a)+(c-a) < y) →
    2*t ≤ 1 → (∃ k ∈ J, a+k = i+h ∧ w k = 1-t+t^2) →
    (let d0 := (S.erase a).card+2
    let a0 := 2*d0+3
    let H := (d0:ℝ)^2
    let B0 := H^a0*(2*((4*((d0+2:ℕ):ℝ)+5)^d0*((d0+2:ℕ):ℝ)^(d0+2)))/H
    ∀ J0 n w0 : ℕ, H^a0*2+3*B0 < J0 →
    ((2*(2*a0*n)+1:ℕ):ℝ)^d0 < (1+1/(2*(H^a0)^2))^n →
    let N := (d0^(a0+1)+1)*J0
    let rad := 2*a0*n
    let e := 1/(2*((2*rad+1:ℕ):ℝ)^d0)
    let V := 8*(d0*rad+1)
    let A := (((a0+1:ℝ)*H^a0+B0)/e)^(2*V)
    max A 1 < 2^w0 → c-a ≤ (V+N*w0+N+2)*(i-a)) →
    (∀ r m : ℕ, 7 ≤ r → 0 < m →
      S = (range r).image (fun z => a+z*m) → r*m ≤ 7*(i-a)) →
    let D : ℕ → ℝ := fun n =>
      ∑ p ∈ (antidiagonal n).filter (fun z => z.1 ∈ S ∧ z.2 ∈ J), w p.2
    ¬ ((∀ x ∈ J, D (i+x) = 1-t*w x) ∧
      (∀ n, D n = 0 ∨ D n = 1 ∨ D n = 1-t ∨ ∃ x ∈ J, n = i+x) ∧
      (∀ n, D n = 1-t → i ≤ n ∧ ∀ u ∈ S,
        (∀ m, i+m = u+n → D m = 0) ∧
        (∀ v ∈ S, ∀ m, 0 < D m → D m < 1 → v+m = u+n → v = u)))

def H2 : Prop :=
  ∀ (S J : Finset ℕ) (i a c h j : ℕ) (t : ℝ) (w : ℕ → ℝ),
    i ∉ S → a ∈ S → c ∈ S → h ∈ J → j ∈ J →
    a < i → a < c → (∀ u ∈ S, u ≠ a → c ≤ u) → (∃ u ∈ S, i < u) →
    (∀ x ∈ J, h ≤ x) → a+j = c+h →
    0 < t → t < 1 → (∀ x ∈ J, 0 < w x ∧ w x < 1) → w h = 1-t → w j = t →
    (let H := (minpoly ℚ t).natDegree
     3 ≤ H ∧ 10 ≤ J.card ∧ 4*(H-1)+1 ≤ J.card ∧
     (∃ V N : ℕ, 2 ≤ V ∧ 0 < N ∧
      (minpoly ℤ t).eval (-(S.card:ℤ)) ∣ (N:ℤ) ∧
      ((S.card:ℝ)+t)*((V:ℝ)+∑ j ∈ J, w j)=N ∧
      (V:ℝ)*(1+t)+(∑ j ∈ J, w j) ≤ J.card+((J.filter fun j => w j=1-t).card:ℝ)) ∧
     ∀ u ∈ S, ∃ y ∈ J, h+(H-2)*(u-a)+(c-a) < y) →
    2*c ≤ a+i → (∃ u ∈ S, ∃ d ∈ S, ∃ v ∈ J, ∃ k ∈ J,
      c ≤ u ∧ c ≤ d ∧ u+v = i+h ∧ d+k = a+v ∧ u+d-a ∉ S) →
    (∀ r m : ℕ, 7 ≤ r → 0 < m →
      S = (range r).image (fun z => a+z*m) → r*m ≤ 7*(i-a)) →
    let D : ℕ → ℝ := fun n =>
      ∑ p ∈ (antidiagonal n).filter (fun z => z.1 ∈ S ∧ z.2 ∈ J), w p.2
    ¬ ((∀ x ∈ J, D (i+x) = 1-t*w x) ∧
      (∀ n, D n = 0 ∨ D n = 1 ∨ D n = 1-t ∨ ∃ x ∈ J, n = i+x) ∧
      (∀ n, D n = 1-t → i ≤ n ∧ ∀ u ∈ S,
        (∀ m, i+m = u+n → D m = 0) ∧
        (∀ v ∈ S, ∀ m, 0 < D m → D m < 1 → v+m = u+n → v = u)))

section

variable {L B J : Finset ℕ} {i : ℕ} {t : ℝ} {w : ℕ → ℝ}
variable (hi : i ∈ L) (sub : J ⊆ B)
  (unq : ∀ a ∈ L, ∀ b ∈ B, (∀ u ∈ L, ∀ v ∈ B, u + v = a + b → u = a) ↔
      a ≠ i ∧ b ∉ J)
  (hw : ∀ b ∈ B, (b ∈ J → 0 < w b ∧ w b < 1) ∧ (b ∉ J → w b = 1))
  (sums : ∀ a ∈ L, ∀ b ∈ B,
    ∑ p ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
       (if p.1 = i then t else 1) * w p.2 = 1)

include unq in
private theorem cross {a b u v : ℕ} (ha : a ∈ L) (hb : b ∈ B) (hu : u ∈ L)
    (hv : v ∈ B) (eq : u + v = a + b) (diff : u ≠ a) : u = i ∨ v ∈ J := by
  by_contra! h
  exact diff (((unq u hu v hv).mpr h) a ha b hb eq.symm).symm

include hi unq in
private theorem pred_exists {x : ℕ} (hx : x ∈ B) :
    ∃ a ∈ L.erase i, ∃ j ∈ J, a + j = i + x := by
  by_contra h
  have hsingle : ∀ a ∈ L, ∀ b ∈ B, a + b = i + x → a = i := by
    intro a ha b hb eq
    by_contra ne
    exact h ⟨a, mem_erase.mpr ⟨ne,ha⟩, b, (cross unq hi hx ha hb eq ne).resolve_left ne, eq⟩
  exact ((unq i hi x hx).mp hsingle).1 rfl

include sums in
private theorem two_terms {a b u v : ℕ} (ha : a ∈ L) (hb : b ∈ B)
    (hu : u ∈ L) (hv : v ∈ B) (diff : a ≠ u) (eq : u + v = a + b)
    (only : ∀ c ∈ L, ∀ d ∈ B, c + d = a + b → c = a ∨ c = u) :
    (if a = i then t else 1) * w b + (if u = i then t else 1) * w v = 1 := by
  have hset : (antidiagonal (a+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B) =
      {(a,b),(u,v)} := by
    ext ⟨c,d⟩
    simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨he,hc,hd⟩
      have e : c + d = a + b := HasAntidiagonal.mem_antidiagonal.mp he
      rcases only c hc d hd e with rfl|rfl
      · exact Or.inl ⟨rfl,by omega⟩
      · exact Or.inr ⟨rfl,by omega⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl, ha, hb⟩
      · exact ⟨HasAntidiagonal.mem_antidiagonal.mpr eq, hu, hv⟩
  have h := sums a ha b hb
  rw [hset, sum_insert (by simp [diff]), sum_singleton] at h
  exact h

include hi sub unq hw sums in
private theorem corner {a b h : ℕ} (ha : a ∈ L.erase i) (hb : b ∈ B) (hh : h ∈ J)
    (amin : ∀ u ∈ L.erase i, a ≤ u) (bmin : ∀ v ∈ B, b ≤ v) (hmin : ∀ j ∈ J, h ≤ j) :
    a + h = i + b ∧ b ∉ J ∧ w h = 1-t := by
  obtain ⟨nai,haL⟩ := mem_erase.mp ha
  obtain ⟨a',ha',j,hj,e⟩ := pred_exists hi unq hb
  have le : a + h ≤ i + b := (Nat.add_le_add (amin a' ha') (hmin j hj)).trans e.le
  have only : ∀ u ∈ L, ∀ v ∈ B, u + v = a + h → u = a ∨ u = i := by
    intro u hu v hv eq
    by_cases same : u = a
    · exact Or.inl same
    by_cases hu' : u = i
    · exact Or.inr hu'
    have hvJ := (cross unq haL (sub hh) hu hv eq same).resolve_left hu'
    have := amin u (mem_erase.mpr ⟨hu',hu⟩)
    have := hmin v hvJ
    omega
  have eq : a + h = i + b := by
    by_contra ne
    have single : ∀ u ∈ L, ∀ v ∈ B, u + v = a + h → u = a := by
      intro u hu v hv he
      rcases only u hu v hv he with hu'|rfl
      · exact hu'
      have := bmin v hv
      omega
    exact ((unq a haL h (sub hh)).mp single).2 hh
  have bn : b ∉ J := by
    intro bj
    have := hmin b bj
    have := bmin h (sub hh)
    omega
  have et := two_terms sums haL (sub hh) hi hb nai eq.symm only
  rw [if_neg nai, if_pos rfl, (hw b hb).2 bn, one_mul, mul_one] at et
  exact ⟨eq,bn,by linarith⟩

include sub unq sums in
private theorem forcedPair {a b h c : ℕ} (ha : a ∈ L.erase i) (hb : b ∈ B)
    (hh : h ∈ J) (hc : c ∈ L.erase i) (lt : a < c)
    (cmin : ∀ u ∈ L.erase i, u ≠ a → c ≤ u) (hmin : ∀ j ∈ J, h ≤ j)
    (eq : a + h = i + b) (bn : b ∉ J) (wh : w h = 1-t) :
    ∃ j ∈ J, a + j = c + h ∧ w j = t := by
  obtain ⟨nai,haL⟩ := mem_erase.mp ha
  obtain ⟨nci,hcL⟩ := mem_erase.mp hc
  have force : ∀ u ∈ L, ∀ v ∈ B, u + v = c + h → u ≠ c → u = a ∧ v ∈ J := by
    intro u hu v hv he ne
    have ni : u ≠ i := by
      intro ui
      have he' : a + v = c + b := by omega
      have ac := (unq c hcL b hb).mpr ⟨nci,bn⟩ a haL v hv he'
      omega
    have vj := (cross unq hcL (sub hh) hu hv he ne).resolve_left ni
    refine ⟨?_,vj⟩
    by_contra nua
    have := cmin u (mem_erase.mpr ⟨ni,hu⟩) nua
    have := hmin v vj
    omega
  have many : ¬ ∀ u ∈ L, ∀ v ∈ B, u + v = c + h → u = c :=
    fun only => ((unq c hcL h (sub hh)).mp only).2 hh
  push Not at many
  obtain ⟨u,hu,j,hj,he,ne⟩ := many
  obtain ⟨hua, hjJ⟩ := force u hu j hj he ne
  subst u
  have only : ∀ u ∈ L, ∀ v ∈ B, u + v = c + h → u = c ∨ u = a := by
    intro u hu v hv e
    exact or_iff_not_imp_left.mpr fun n => (force u hu v hv e n).1
  have et := two_terms sums hcL (sub hh) haL hj ne.symm he only
  rw [if_neg nci, if_neg nai, one_mul, one_mul, wh] at et
  exact ⟨j,hjJ,he,by linarith⟩

-- If the row i+h has no other ordinary summand, its missing mass determines w k.
include hi sub unq sums in
private theorem squareRow {a h : ℕ} (ha : a ∈ L.erase i) (hh : h ∈ J)
    (wh : w h = 1-t)
    (force : ∀ u ∈ L.erase i, ∀ v ∈ J, u+v = i+h → u = a) :
    ∃ k ∈ J, a+k = i+h ∧ w k = 1-t+t^2 := by
  obtain ⟨nai,haL⟩ := mem_erase.mp ha
  obtain ⟨u,hu,k,hk,he⟩ := pred_exists hi unq (sub hh)
  have := force u hu k hk he
  subst u
  have only : ∀ u ∈ L, ∀ v ∈ B, u+v = i+h → u = i ∨ u = a := by
    intro u hu v hv he'
    by_cases ui : u = i
    · exact Or.inl ui
    exact Or.inr (force u (mem_erase.mpr ⟨ui,hu⟩) v
      ((cross unq hi (sub hh) hu hv he' ui).resolve_left ui) he')
  have et := two_terms sums hi (sub hh) haL (sub hk) nai.symm he only
  rw [if_pos rfl, if_neg nai, one_mul, wh] at et
  exact ⟨k,hk,he,by linarith⟩

include hi sub hw sums in
private theorem sliceBound {a c h j k : ℕ}
    (hc : c ∈ L.erase i) (hj : j ∈ J) (hk : k ∈ J) (ej : a+j = c+h)
    (ek : a+k = i+h) (wj : w j = t) (wk : w k = 1-t+t^2) (ht : 0 < t) :
    2*t ≤ 1 := by
  obtain ⟨nci,hcL⟩ := mem_erase.mp hc
  let F : ℕ × ℕ → ℝ := fun p => (if p.1 = i then t else 1) * w p.2
  let U := (antidiagonal (i+j)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B)
  have subset : {(i,j),(c,k)} ⊆ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hh
    · exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl, hi, sub hj⟩
    obtain rfl := mem_singleton.mp hh
    have e : c+k = i+j := by omega
    exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr e, hcL, sub hk⟩
  have le : ∑ x ∈ ({(i,j),(c,k)} : Finset (ℕ × ℕ)), F x ≤ ∑ x ∈ U, F x := by
    apply sum_le_sum_of_subset_of_nonneg subset
    intro x hx _
    have wb := (mem_filter.mp hx).2.2
    have wp : 0 ≤ w x.2 := by
      by_cases xj : x.2 ∈ J
      · exact ((hw _ wb).1 xj).1.le
      rw [(hw _ wb).2 xj]
      exact zero_le_one
    exact mul_nonneg (by split <;> positivity) wp
  have to_one : ∑ x ∈ U, F x = 1 := sums i hi j (sub hj)
  rw [to_one, sum_insert (by simp [Ne.symm nci]), sum_singleton] at le
  change (if i = i then t else 1) * w j + (if c = i then t else 1) * w k ≤ 1 at le
  rw [if_pos rfl, if_neg nci, wj, wk] at le
  exact le_of_mul_le_mul_left (by nlinarith) ht

-- In the other case take the largest ordinary exponent u in the row i+h.
-- A collision at a+v supplies a second exponent d. If u+d-a were in the
-- ordinary support, it would be a larger choice for u in the original row.
include hi sub unq in
private theorem gapRow {a b h c : ℕ} (ha : a ∈ L.erase i) (hb : b ∈ B)
    (ac : a < c) (cmin : ∀ u ∈ L.erase i, u ≠ a → c ≤ u)
    (hmin : ∀ j ∈ J, h ≤ j) (eq : a + h = i + b)
    (extra : ¬ ∀ u ∈ L.erase i, ∀ v ∈ J, u+v = i+h → u = a) :
    2*c ≤ a+i ∧ ∃ u ∈ L.erase i, ∃ d ∈ L.erase i, ∃ v ∈ J, ∃ k ∈ J,
      c ≤ u ∧ c ≤ d ∧ u+v = i+h ∧ d+k = a+v ∧ u+d-a ∉ L.erase i := by
  classical
  push Not at extra
  obtain ⟨r,hr,z,hz,ez,ra⟩ := extra
  let U := (L.erase i).filter (fun u => ∃ v ∈ J, u+v = i+h)
  have rin : r ∈ U := mem_filter.mpr ⟨hr,z,hz,ez⟩
  have ne : U.Nonempty := ⟨r,rin⟩
  let u := U.max' ne
  have ru : r ≤ u := le_max' _ _ rin
  have cu := (cmin r hr ra).trans ru
  obtain ⟨hu,v,hv,e⟩ := mem_filter.mp (max'_mem U ne)
  change u + v = i + h at e
  obtain ⟨nui, huL⟩ := mem_erase.mp hu
  obtain ⟨_,haL⟩ := mem_erase.mp ha
  have alt : ¬ ∀ d ∈ L, ∀ k ∈ B, d+k = a+v → d = a :=
    fun only => ((unq a haL v (sub hv)).mp only).2 hv
  push Not at alt
  obtain ⟨d,hd,k,hk,ek,nda⟩ := alt
  have di : d ≠ i := by
    intro di
    have cent : u+k = i+b := by omega
    have kj := (cross unq hi hb huL hk cent nui).resolve_left nui
    have := hmin k kj
    omega
  have kj := (cross unq haL (sub hv) hd hk ek nda).resolve_left di
  have hm := hmin k kj
  have hd' := mem_erase.mpr ⟨di,hd⟩
  have cd := cmin d hd' nda
  refine ⟨by omega, u, hu, d, hd', v, hv, k, kj, cu, cd, e, ek, ?_⟩
  intro hh
  have hin : u+d-a ∈ U := mem_filter.mpr ⟨hh,k,kj,by omega⟩
  have bound : u+d-a ≤ u := le_max' _ _ hin
  omega

-- On every row containing a fractional coefficient of the second factor,
-- all contributions other than the exceptional term come from S × J.
include sub unq sums in
private theorem ordinaryRow {a h : ℕ} (ha : a ∈ L.erase i) (hh : h ∈ J)
    (ex : ¬ ∃ b ∈ B, a+h = i+b) :
    (∑ p ∈ (antidiagonal (a+h)).filter (fun z => z.1 ∈ L.erase i ∧ z.2 ∈ J), w p.2) = 1 := by
  let U := (antidiagonal (a+h)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B)
  let V := (antidiagonal (a+h)).filter (fun z => z.1 ∈ L.erase i ∧ z.2 ∈ J)
  let f : ℕ × ℕ → ℝ := fun z => (if z.1 = i then t else 1) * w z.2
  obtain ⟨_, haL⟩ := mem_erase.mp ha
  have he : ∑ p ∈ U, f p = 1 := sums a haL h (sub hh)
  have incl : V ⊆ U := by
    intro p hp
    obtain ⟨e,hp,hq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨e, (mem_erase.mp hp).2, sub hq⟩
  have keep : ∀ p ∈ U, p.1 ≠ i → p ∈ V := by
    rintro ⟨u,v⟩ hp ne
    obtain ⟨e,hu,hv⟩ := mem_filter.mp hp
    have e' : u+v = a+h := HasAntidiagonal.mem_antidiagonal.mp e
    refine mem_filter.mpr ⟨e, mem_erase.mpr ⟨ne,hu⟩, ?_⟩
    by_cases ua : u = a
    · have vh : v = h := by omega
      exact vh.symm ▸ hh
    exact (cross unq haL (sub hh) hu hv e' ua).resolve_left ne
  have same : ∑ p ∈ V, f p = ∑ p ∈ V, w p.2 := by
    apply sum_congr rfl
    intro p hp
    have ne := (mem_erase.mp (mem_filter.mp hp).2.1).1
    simp [f,ne]
  have eq : U = V := by
    refine Subset.antisymm (fun p hp => keep p hp ?_) incl
    intro pi
    have e : p.1 + p.2 = a+h := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp).1
    exact ex ⟨p.2,(mem_filter.mp hp).2.2, by omega⟩
  rw [eq,same] at he
  exact he

include hi sub unq hw sums in
private theorem compress (ht : 0 < t) (lt : t < 1) :
    let S := L.erase i
    let D : ℕ → ℝ := fun n =>
      ∑ p ∈ (antidiagonal n).filter (fun z => z.1 ∈ S ∧ z.2 ∈ J), w p.2
    (∀ x ∈ J, D (i+x) = 1-t*w x) ∧
    (∀ n, D n = 0 ∨ D n = 1 ∨ D n = 1-t ∨ ∃ x ∈ J, n = i+x) ∧
    (∀ n, D n = 1-t → i ≤ n ∧ ∀ u ∈ S,
      (∀ m, i+m = u+n → D m = 0) ∧
      (∀ v ∈ S, ∀ m, 0 < D m → D m < 1 → v+m = u+n → v = u)) := by
  intro S D
  have supported : ∀ n, D n ≠ 0 → ∃ a ∈ S, ∃ h ∈ J, a+h = n := by
    intro n hn
    have ne : ((antidiagonal n).filter (fun z => z.1 ∈ S ∧ z.2 ∈ J)).Nonempty := by
      by_contra hempty
      exact hn (by simp [D, not_nonempty_iff_eq_empty.mp hempty])
    obtain ⟨p,hp⟩ := ne
    obtain ⟨e,ha,hh⟩ := mem_filter.mp hp
    exact ⟨p.1,ha,p.2,hh,HasAntidiagonal.mem_antidiagonal.mp e⟩
  have full : ∀ b ∈ B, D (i+b) = 1-t*w b := by
    intro b hb
    -- Separate the exceptional contribution on a row indexed by i+b.
    have he : (∑ p ∈ (antidiagonal (i+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
          (if p.1 = i then t else 1) * w p.2) = 1 := sums i hi b hb
    have eqset : (antidiagonal (i+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B) =
        insert (i,b) ((antidiagonal (i+b)).filter (fun z => z.1 ∈ S ∧ z.2 ∈ J)) := by
      ext ⟨c,y⟩
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨e,hc,hy⟩
        by_cases ci : c = i
        · exact Or.inl ⟨ci,by omega⟩
        exact Or.inr ⟨e, mem_erase.mpr ⟨ci,hc⟩,
          (cross unq hi hb hc hy e ci).resolve_left ci⟩
      · rintro (⟨rfl,rfl⟩ | ⟨e,hc,hy⟩)
        · exact ⟨rfl,hi,hb⟩
        exact ⟨e,(mem_erase.mp hc).2,sub hy⟩
    rw [eqset,sum_insert (by simp [S])] at he
    have hs : (∑ p ∈ (antidiagonal (i+b)).filter (fun z => z.1 ∈ S ∧ z.2 ∈ J),
          (if p.1 = i then t else 1) * w p.2) = D (i+b) := by
      apply sum_congr rfl
      intro p hp
      rw [if_neg (mem_erase.mp (mem_filter.mp hp).2.1).1, one_mul]
    rw [hs] at he
    simp only [if_true] at he
    exact eq_sub_of_add_eq' he
  have find : ∀ n, D n ≠ 0 → D n ≠ 1 → ∃ b ∈ B, n = i+b ∧ D n = 1-t*w b := by
    intro n hn no
    obtain ⟨a,ha,j,hj,rfl⟩ := supported n hn
    by_cases ex : ∃ b ∈ B, a+j = i+b
    · obtain ⟨b,hb,e⟩ := ex
      exact ⟨b,hb,e,by rw [e,full b hb]⟩
    exact (no (ordinaryRow sub unq sums ha hj ex)).elim
  refine ⟨fun x hx => full x (sub hx), ?_, ?_⟩
  · intro n
    by_cases hn : D n = 0
    · exact Or.inl hn
    by_cases ho : D n = 1
    · exact Or.inr (Or.inl ho)
    obtain ⟨b,hb,e,d⟩ := find n hn ho
    right; right
    by_cases bj : b ∈ J
    · exact Or.inr ⟨b,bj,e⟩
    rw [(hw b hb).2 bj, mul_one] at d
    exact Or.inl d
  · intro n dn
    obtain ⟨b,hb,eb,db⟩ := find n (by linarith) (by linarith)
    have bn : b ∉ J := by
      intro bj
      have := mul_lt_mul_of_pos_left ((hw b hb).1 bj).2 ht
      linarith
    refine ⟨by omega, ?_⟩
    intro u hu
    obtain ⟨nui,huL⟩ := mem_erase.mp hu
    have uniq := (unq u huL b hb).mpr ⟨nui,bn⟩
    constructor
    · intro m em
      by_contra hm
      obtain ⟨v,hv,x,hx,ex⟩ := supported m hm
      have vu := uniq v (mem_erase.mp hv).2 x (sub hx) (by omega)
      have xb : x = b := by omega
      exact bn (xb ▸ hx)
    · intro v hv m pm lm em
      obtain ⟨y,hy,ey,_⟩ := find m pm.ne' lm.ne
      exact uniq v (mem_erase.mp hv).2 y hy (by omega)

end

/-! Elementary constant-term bounds for finite Laurent sums on the unit circle. -/
section
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate

@[simp] theorem evT (z : ℂˣ) (n : ℤ) : eval₂ (RingHom.id ℂ) z (T n) = (z:ℂ)^n := by
  simp [eval₂_T,Units.val_zpow_eq_zpow_val]

@[simp] theorem evC (z : ℂˣ) (c : ℂ) : eval₂ (RingHom.id ℂ) z (C c) = c := by
  simp

theorem flip (n : ℤ) (ne : n ≠ 0) : ∃ z : ℂˣ, ‖(z:ℂ)‖=1 ∧ (z:ℂ)^n = -1 := by
  let w : ℂ := ((Real.pi:ℂ)*Complex.I) / n
  refine ⟨Units.mk0 (Complex.exp w) (Complex.exp_ne_zero _),?_,?_⟩
  · change ‖Complex.exp w‖ = 1
    rw [Complex.norm_exp]
    simp [w,div_eq_mul_inv,Complex.mul_re]
  · change Complex.exp w ^ n = -1
    rw [← Complex.exp_int_mul]
    unfold w
    rw [mul_div_cancel₀ _ (by exact_mod_cast ne : (n:ℂ) ≠ 0),Complex.exp_pi_mul_I]

theorem average {α : Type*} (s : Finset α) (f : α → ℤ) (g : α → ℂ) (M : ℝ)
    (h : ∀ z : ℂˣ, ‖(z:ℂ)‖ = 1 → (∑ i ∈ s, g i * (z:ℂ)^(f i)).re ≤ M) :
    (∑ i ∈ s, if f i = 0 then g i else 0).re ≤ M := by
  classical
  induction s using Finset.induction_on generalizing g M with
  | empty => simpa using h 1 (by simp)
  | @insert i s he ih =>
    simp only [sum_insert he,Complex.add_re] at h ⊢
    by_cases hz : f i = 0
    · simp only [hz,zpow_zero,mul_one,if_true] at h ⊢
      exact add_le_of_le_sub_left (ih g (M-(g i).re) (fun z z1 => by linarith [h z z1]))
    obtain ⟨w,hw,flipw⟩ := flip (f i) hz
    let G := fun j => (g j + g j*(w:ℂ)^(f j))/2
    have b : (∑ j ∈ s, if f j = 0 then G j else 0).re ≤ M := by
      apply ih
      intro z z1
      have a := h z z1
      have c := h (w*z) (by simp [hw,z1])
      rw [Units.val_mul,mul_zpow,flipw,neg_one_mul,mul_neg,Complex.neg_re] at c
      have e : (∑ j ∈ s, G j * (z:ℂ)^(f j)) =
          ((∑ j ∈ s, g j * (z:ℂ)^(f j)) + ∑ j ∈ s, g j * ((↑(w*z):ℂ)^(f j)))/2 := by
        rw [← sum_add_distrib,Finset.sum_div]
        apply sum_congr rfl
        intro j _
        rw [Units.val_mul,mul_zpow]
        unfold G
        ring
      rw [e,Complex.div_ofNat_re,Complex.add_re]
      simp only [Units.val_mul] at *
      linarith
    have e : (∑ j ∈ s, if f j = 0 then G j else 0) =
        ∑ j ∈ s, if f j = 0 then g j else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : f j = 0 <;> simp [hj,G]
    rw [e] at b
    simpa [hz] using b

theorem expand (P : (LaurentPolynomial ℂ)) (z : ℂˣ) :
    eval₂ (RingHom.id ℂ) z P = ∑ i ∈ P.coeff.support, P.coeff i * (z:ℂ)^i := by
  have e : P = ∑ i ∈ P.coeff.support, C (P.coeff i) * T i := by
    ext i
    simp [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      Finsupp.single_apply,Finset.sum_ite_eq',Finsupp.mem_support_iff]
  conv_lhs => rw [e]
  simp

theorem conjpow (z : ℂ) (hz : ‖z‖=1) (j : ℤ) : conj (z^j) = z^(-j) := by
  rw [zpow_neg]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,hz,one_zpow,one_pow,Complex.ofReal_one]

theorem energy (P : (LaurentPolynomial ℂ)) (M : ℝ) (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖ ≤ M) :
    (∑ i ∈ P.coeff.support, ‖P.coeff i‖^2) ≤ M^2 := by
  let s := P.coeff.support
  let f := fun a : ℤ × ℤ => a.1-a.2
  let g := fun a : ℤ × ℤ => P.coeff a.1 * conj (P.coeff a.2)
  have a : (∑ i ∈ s ×ˢ s, if f i = 0 then g i else 0).re ≤ M^2 := by
    apply average
    intro z hz
    have e : (∑ i ∈ s ×ˢ s, g i * (z:ℂ)^f i) = eval₂ (RingHom.id ℂ) z P * conj (eval₂ (RingHom.id ℂ) z P) := by
      rw [sum_product,expand,map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [g,f,map_mul,conjpow _ hz,zpow_sub₀ (Units.ne_zero z),zpow_neg,div_eq_mul_inv]
      ring
    rw [e,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) _
  rw [sum_product] at a
  have e (i : ℤ) (hi : i ∈ s) :
      (∑ j ∈ s, if f (i,j) = 0 then g (i,j) else 0) = ((‖P.coeff i‖^2 : ℝ):ℂ) := by
    simp [f,g,sub_eq_zero,hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl e, ← Complex.ofReal_sum, Complex.ofReal_re] at a
  exact a
end StripEstimate
end

/-! Summation and a uniform coefficient estimate. -/
section
namespace StripEstimate
open Finset LaurentPolynomial
open scoped ComplexConjugate

theorem pointwise (P : (LaurentPolynomial ℂ)) (M : ℝ) (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖ ≤ M)
    (n : ℤ) : ‖P.coeff n‖ ≤ M := by
  have h0 := (norm_nonneg _).trans (h 1 (by simp))
  by_cases mem : n ∈ P.coeff.support
  · exact le_of_sq_le_sq ((single_le_sum (f := fun i => ‖P.coeff i‖ ^ 2)
        (fun i _ => sq_nonneg _) mem).trans (energy P M h)) h0
  · rw [Finsupp.notMem_support_iff.mp mem,norm_zero];exact h0

theorem ev_bound (P : (LaurentPolynomial ℂ)) (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    ‖eval₂ (RingHom.id ℂ) z P‖ ≤ ∑ i ∈ P.coeff.support, ‖P.coeff i‖ := by
  rw [expand]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum (fun i _ => by rw [norm_mul,norm_zpow,hz,one_zpow,mul_one])

theorem product_coeff (P Q : (LaurentPolynomial ℂ)) (n : ℤ) :
    (P*Q).coeff n = ∑ i ∈ P.coeff.support, P.coeff i * Q.coeff (n-i) := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  apply sum_congr rfl
  intro i _
  by_cases h : n-i ∈ Q.coeff.support
  · rw [sum_eq_single_of_mem (n-i) h]
    · rw [if_pos (by omega)]
    · intro j _ ne
      exact if_neg (by omega)
  · rw [Finsupp.notMem_support_iff.mp h,mul_zero]
    apply sum_eq_zero
    intro j hj
    exact if_neg (by intro e;exact h ((show j=n-i by omega) ▸ hj))

theorem coeff_shift (P : (LaurentPolynomial ℂ)) (k n : ℤ) :
    (T k*P).coeff n = P.coeff (n-k) := by
  rw [product_coeff, sum_eq_single k]
  · simp
  · intro i _ ne
    simp [ne.symm]
  · intro hk
    simp [Finsupp.mem_support_iff] at hk

theorem coeff_scalar (P : (LaurentPolynomial ℂ)) (x : ℂ) (n : ℤ) :
    (C x*P).coeff n = x * P.coeff n := by
  rw [product_coeff, sum_eq_single 0]
  · simp
  · intro i _ ne
    simp [ne]
  · intro hk
    simp [Finsupp.mem_support_iff] at hk
    simp [hk]

end StripEstimate
end

namespace ManyTerms
open LaurentPolynomial Finset StripEstimate
open scoped ComplexConjugate

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open Finset StripEstimate LaurentPolynomial

variable {S : Finset ℤ} {i j : ℕ} {x y : ℤ}

include ballEq in
theorem mem_ball : x ∈ ball S j ↔
    ∃ u : S → ℤ, (∀ i, |u i| ≤ (j:ℤ)) ∧ ∑ i : S, u i*(i:ℤ) = x := by
  simp only [ballEq,mem_image,Fintype.mem_piFinset,mem_Icc,abs_le]

include ballEq in
theorem ball_size (S : Finset ℤ) (j : ℕ) : (ball S j).card ≤ (2*j+1)^S.card := by
  rw [ballEq]
  apply card_image_le.trans
  rw [Fintype.card_piFinset]
  have c : (Icc (-(j:ℤ)) (j:ℤ)).card = 2*j+1 := by rw [Int.card_Icc];omega
  simp [c]

include ballEq in
theorem ball_zero (S : Finset ℤ) (j : ℕ) : 0 ∈ ball S j :=
  (mem_ball ballEq).mpr ⟨fun _ => 0, by simp⟩

include ballEq in
theorem ball_mono (e : i ≤ j) : ball S i ⊆ ball S j := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (mem_ball ballEq).mp hx
  exact (mem_ball ballEq).mpr ⟨u,fun a => (hu a).trans (by omega),rfl⟩

include ballEq in
theorem direction (h : x ∈ S) : x ∈ ball S 1 := by
  let z : S := ⟨x,h⟩
  refine (mem_ball ballEq).mpr ⟨fun a => if a=z then 1 else 0,?_,?_⟩
  · intro a;dsimp only;split <;> norm_num
  · simp [ite_mul,z]

include ballEq in
theorem neg_mem (h : x ∈ ball S i) : -x ∈ ball S i := by
  obtain ⟨u,hu,rfl⟩ := (mem_ball ballEq).mp h
  exact (mem_ball ballEq).mpr ⟨fun a => -u a,by simpa using hu, by simp⟩

include ballEq in
theorem add_mem (h : x ∈ ball S i) (g : y ∈ ball S j) : x+y ∈ ball S (i+j) := by
  obtain ⟨u,hu,rfl⟩ := (mem_ball ballEq).mp h
  obtain ⟨v,hv,rfl⟩ := (mem_ball ballEq).mp g
  refine (mem_ball ballEq).mpr ⟨fun a => u a+v a,?_,by simp [add_mul,sum_add_distrib]⟩
  intro a
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hu a) (hv a))

include ballEq in
theorem sub_mem (h : x ∈ ball S i) (g : y ∈ ball S j) : x-y ∈ ball S (i+j) := by
  rw [sub_eq_add_neg];exact add_mem ballEq h (neg_mem ballEq g)

include ballEq in
theorem radius {M : ℤ} (a : ∀ z ∈ S, |z| ≤ M) (h : x ∈ ball S j) :
    |x| ≤ (S.card:ℤ)*j*M := by
  obtain ⟨u,hu,rfl⟩ := (mem_ball ballEq).mp h
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b : ∀ i : S, |u i*(i:ℤ)| ≤ (j:ℤ)*M := by
    intro i
    rw [abs_mul]
    exact mul_le_mul (hu i) (a _ i.property) (abs_nonneg _) (by omega)
  refine (sum_le_sum (s:=univ) (fun i _ => b i)).trans ?_
  simp [mul_assoc]

theorem coeff_in {P : (LaurentPolynomial ℂ)} (h : P.coeff.support ⊆ ball S i) (e : P.coeff x ≠ 0) :
    x ∈ ball S i := h (Finsupp.mem_support_iff.mpr e)

include ballEq in
theorem mul_in {P Q : (LaurentPolynomial ℂ)} (a : P.coeff.support ⊆ ball S i) (b : Q.coeff.support ⊆ ball S j) :
    (P*Q).coeff.support ⊆ ball S (i+j) := by
  intro n hn
  by_contra bad
  apply (Finsupp.mem_support_iff.mp hn)
  rw [product_coeff]
  apply sum_eq_zero
  intro k hk
  have z : Q.coeff (n-k) = 0 := by
    by_contra no
    exact bad (by simpa [Nat.add_comm] using add_mem ballEq (coeff_in b no) (a hk))
  rw [z,mul_zero]

include ballEq in
theorem const_in (z : ℂ) : (C z).coeff.support ⊆ ball S i := by
  intro n hn
  have h := Finsupp.mem_support_iff.mp hn
  by_cases e : n=0
  · subst n;exact ball_zero ballEq _ _
  · simp [e] at h

include ballEq in
theorem one_in : (1:(LaurentPolynomial ℂ)).coeff.support ⊆ ball S i := by
  simpa using (const_in ballEq (S:=S) (i:=i) 1)

include ballEq in
theorem pow_in {P : (LaurentPolynomial ℂ)} (a : P.coeff.support ⊆ ball S i) (n : ℕ) :
    (P^n).coeff.support ⊆ ball S (n*i) := by
  induction n with
  | zero => rw [pow_zero];exact one_in ballEq
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact mul_in ballEq ih a

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset
open scoped ComplexConjugate

include reflectEq in
theorem reflect_at (P : (LaurentPolynomial ℂ)) (n : ℤ) : (reflect P).coeff (-n) = conj (P.coeff n) := by
  simp only [reflectEq,← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,neg_inj,Finset.sum_ite_eq']
  split
  · rfl
  · next h => rw [Finsupp.notMem_support_iff.mp h,map_zero]

include reflectEq in
theorem reflect_eval (P : (LaurentPolynomial ℂ)) (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    eval₂ (RingHom.id ℂ) z (reflect P) = conj (eval₂ (RingHom.id ℂ) z P) := by
  rw [reflectEq,map_sum,expand P,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,evC,evT,map_mul,conjpow _ hz]

include massEq reflectEq in
theorem square_at (P : (LaurentPolynomial ℂ)) : (P*reflect P).coeff 0 = ((mass P:ℝ):ℂ) := by
  rw [product_coeff,massEq,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [zero_sub,reflect_at reflectEq,Complex.mul_conj,Complex.normSq_eq_norm_sq]

include reflectEq in
theorem square_eval (P : (LaurentPolynomial ℂ)) (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    eval₂ (RingHom.id ℂ) z (P*reflect P) = ((‖eval₂ (RingHom.id ℂ) z P‖^2:ℝ):ℂ) := by
  rw [map_mul,reflect_eval reflectEq _ _ hz,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem constant_le (P : (LaurentPolynomial ℂ)) (b : ℝ)
    (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → (eval₂ (RingHom.id ℂ) z P).re ≤ b) : (P.coeff 0).re ≤ b := by
  have a := average P.coeff.support (fun i => i) P.coeff b (fun z hz => by
    rw [← expand]; exact h z hz)
  rw [Finset.sum_ite_eq'] at a
  split at a
  · exact a
  · next he => rwa [Finsupp.notMem_support_iff.mp he]

include massEq reflectEq in
theorem mass_power (T P : (LaurentPolynomial ℂ)) (a : ℕ) (h : mass P ≤ mass (T*P)) :
    mass P ≤ mass (T^a*P) := by
  let A := T*P
  let B := T^a*P
  let W := P*reflect P+C (a:ℂ)*(A*reflect A-P*reflect P)-B*reflect B
  have u : (W.coeff 0).re ≤ 0 := by
    apply constant_le
    intro z hz
    unfold W
    rw [map_sub,map_add,map_mul (eval₂ (RingHom.id ℂ) z) (C _),evC,map_sub,square_eval reflectEq _ _ hz,
      square_eval reflectEq _ _ hz,square_eval reflectEq _ _ hz]
    simp only [A,B,map_mul,map_pow,norm_mul,norm_pow,mul_pow,Complex.sub_re,
      Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero]
    have e := one_add_mul_le_pow (by nlinarith : -2 ≤ ‖eval₂ (RingHom.id ℂ) z T‖^2-1) a
    rw [add_sub_cancel] at e
    rw [← pow_mul,Nat.mul_comm a 2,pow_mul]
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg ‖eval₂ (RingHom.id ℂ) z P‖)]
  unfold W at u
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,
    Finsupp.sub_apply,coeff_scalar,square_at massEq reflectEq,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at u
  change mass P ≤ mass B
  linarith only [u,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (sub_nonneg.mpr h)]

include massEq reflectEq in
theorem mass_upper (T P : (LaurentPolynomial ℂ)) (M : ℝ) (bound : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z T‖ ≤ M) :
    mass (T*P) ≤ M^2*mass P := by
  let Q := T*P
  let W := Q*reflect Q-C ((M^2:ℝ):ℂ)*(P*reflect P)
  have u : (W.coeff 0).re ≤ 0 := by
    apply constant_le
    intro z hz
    unfold W
    rw [map_sub,map_mul (eval₂ (RingHom.id ℂ) z) (C _),evC,square_eval reflectEq _ _ hz,square_eval reflectEq _ _ hz]
    simp only [Q,map_mul,norm_mul,mul_pow,Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_mul]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound z hz) 2) (sq_nonneg _))
  unfold W at u
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,square_at massEq reflectEq,square_at massEq reflectEq,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re] at u
  exact sub_nonpos.mp u

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset

include cutEq in
theorem cut_at (D : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) :
    (cut D f).coeff n = if n ∈ D then f n else 0 := by
  simp only [cutEq,← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_ite_eq']

include cutEq in
theorem cut_inside {D : Finset ℤ} {f : ℤ → ℂ} {n : ℤ} (h : n ∈ D) :
    (cut D f).coeff n = f n := by rw [cut_at cutEq,if_pos h]

include cutEq in
theorem cut_support (D : Finset ℤ) (f : ℤ → ℂ) : (cut D f).coeff.support ⊆ D := by
  intro i hi
  by_contra he
  apply Finsupp.mem_support_iff.mp hi
  rw [cut_at cutEq,if_neg he]

include massEq in
theorem mass_of (P : (LaurentPolynomial ℂ)) {D : Finset ℤ} (h : P.coeff.support ⊆ D) :
    mass P = ∑ i ∈ D, ‖P.coeff i‖^2 := by
  rw [massEq]
  apply sum_subset h
  intro j _ hj
  simp [Finsupp.notMem_support_iff.mp hj]

include massEq cutEq in
theorem mass_cut (D : Finset ℤ) (f : ℤ → ℂ) :
    mass (cut D f) = ∑ i ∈ D, ‖f i‖^2 := by
  rw [mass_of massEq _ (cut_support cutEq D f)]
  exact sum_congr rfl fun i hi => by rw [cut_inside cutEq hi]

include massEq in
theorem mass_part (D : Finset ℤ) (P : (LaurentPolynomial ℂ)) : (∑ i ∈ D, ‖P.coeff i‖^2) ≤ mass P := by
  rw [mass_of massEq P (subset_union_right (s₁:=D))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)

include massEq in
theorem mass_dominate (D : Finset ℤ) (P Q : (LaurentPolynomial ℂ)) (h : ∀ i, i ∉ D → P.coeff i = Q.coeff i) :
    mass P ≤ (∑ i ∈ D, ‖P.coeff i‖^2) + mass Q := by
  let A := P.coeff.support ∪ D
  have a := mass_of massEq P (show P.coeff.support ⊆ A from subset_union_left)
  rw [a,← sum_sdiff (show D ⊆ A from subset_union_right),add_comm]
  apply add_le_add le_rfl
  apply le_trans _ (mass_part massEq (A \ D) Q)
  apply le_of_eq
  exact sum_congr rfl fun i hi => by rw [h i (mem_sdiff.mp hi).2]

include massEq cutEq in
theorem mass_increase (U : (LaurentPolynomial ℂ)) (D : Finset ℤ) (f : ℤ → ℂ) (h0 : U.coeff 0 = 1)
    (sparse : ∀ i, f i ≠ 0 → ∀ j ∈ U.coeff.support, j ≠ 0 → f (i-j) = 0) :
    mass (cut D f) ≤ mass (U*cut D f) := by
  rw [mass_cut massEq cutEq]
  apply le_trans _ (mass_part massEq D _)
  apply sum_le_sum
  intro i hi
  by_cases y : f i = 0
  · simp [y]
  rw [product_coeff,sum_eq_single_of_mem 0 (Finsupp.mem_support_iff.mpr (by rw [h0];exact one_ne_zero))]
  · rw [h0,sub_zero,one_mul,cut_inside cutEq hi]
  intro j hj ne
  rw [cut_at cutEq,sparse i y j hj ne,ite_self,mul_zero]

include massEq cutEq in
theorem mass_difference {A D : Finset ℤ} (h : A ⊆ D) (f : ℤ → ℂ) :
    mass (cut (D \ A) f) = mass (cut D f) - mass (cut A f) := by
  rw [mass_cut massEq cutEq,mass_cut massEq cutEq,mass_cut massEq cutEq]
  exact eq_sub_of_add_eq (sum_sdiff h)

include ballEq cutEq in
theorem outside {S : Finset ℤ} {a r : ℕ} (P : (LaurentPolynomial ℂ)) (supp : P.coeff.support ⊆ ball S a)
    (f : ℤ → ℂ) (i : ℤ) (hi : i ∉ ball S (r+a)) :
    (P*cut (ball S (r+a+a)) f).coeff i =
      (P*cut (ball S (r+a+a) \ ball S r) f).coeff i := by
  rw [product_coeff,product_coeff]
  apply sum_congr rfl
  intro j hj
  have e : i-j ∉ ball S r := fun h => hi (by simpa using add_mem ballEq h (supp hj))
  simp [cut_at cutEq,e]

include ballEq cutEq in
theorem locality {S : Finset ℤ} {a r : ℕ} (P : (LaurentPolynomial ℂ)) (supp : P.coeff.support ⊆ ball S a)
    (f : ℤ → ℂ) (i : ℤ) (hi : i ∈ ball S r) :
    (P*cut (ball S (r+a)) f).coeff i =
      ∑ j ∈ P.coeff.support, P.coeff j * f (i-j) := by
  rw [product_coeff]
  exact sum_congr rfl fun j hj => by rw [cut_inside cutEq (sub_mem ballEq hi (supp hj))]

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open Finset StripEstimate LaurentPolynomial Filter

variable {S : Finset ℤ} {a r h rad : ℕ} {f : ℤ → ℂ} {U : (LaurentPolynomial ℂ)} {A M e : ℝ}

include ballEq in
theorem size_real (c : S.card ≤ h) (rle : r ≤ rad) :
    ((ball S r).card:ℝ) ≤ ((2*rad+1:ℕ):ℝ)^h := by
  exact_mod_cast (ball_size ballEq S r).trans ((Nat.pow_le_pow_left (by omega : 2*r+1 ≤ 2*rad+1) _).trans
    (Nat.pow_le_pow_right (by omega) c))

include ballEq massEq cutEq in
theorem mass_lower (one : ‖f 0‖ = 1) : 1 ≤ mass (cut (ball S r) f) := by
  rw [mass_cut massEq cutEq]
  have h := single_le_sum (f:=fun i => ‖f i‖^2) (fun i _ => sq_nonneg _) (ball_zero ballEq S r)
  rwa [one,one_pow] at h

include massEq cutEq in
theorem mass_box (small : ∀ n, ‖f n‖ ≤ 1) :
    mass (cut (ball S r) f) ≤ ((ball S r).card:ℝ) := by
  rw [mass_cut massEq cutEq]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
  exact fun i _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (small i) 2

theorem gain (m : 0 < M) (s t : ℝ) (one : 1 ≤ s) (le : t ≤ s)
    (b : s ≤ 1/2+M^2*(s-t)) : (1+1/(2*M^2))*t ≤ s := by
  rw [add_mul,one_mul,one_div,inv_mul_eq_div,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith

include ballEq massEq reflectEq cutEq in
theorem growth_step (hs : U.coeff.support ⊆ ball S 1) (u : U.coeff 0 = 1)
    (sparse : ∀ i, f i ≠ 0 → ∀ j ∈ U.coeff.support, j ≠ 0 → f (i-j) = 0)
    (one : ‖f 0‖ = 1) (m : 0 < M)
    (norm : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z (U^a)‖ ≤ M)
    (size : ((ball S (r+a)).card:ℝ)*e^2 ≤ 1/2)
    (small : ∀ i ∈ ball S (r+a), ‖∑ j ∈ (U^a).coeff.support, (U^a).coeff j * f (i-j)‖ ≤ e) :
    (1+1/(2*M^2))*mass (cut (ball S r) f) ≤ mass (cut (ball S (r+a+a)) f) := by
  have ps : (U^a).coeff.support ⊆ ball S a := by simpa using pow_in ballEq hs a
  let B := cut (ball S (r+a+a)) f
  let D := cut (ball S (r+a+a) \ ball S r) f
  have d : mass D = mass B - mass (cut (ball S r) f) :=
    mass_difference massEq cutEq (ball_mono ballEq (by omega)) f
  have le : mass (cut (ball S r) f) ≤ mass B := by
    have dn : 0 ≤ mass D := by rw [massEq];exact sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  refine gain m _ _ (mass_lower ballEq massEq cutEq one) le ?_
  have v := mass_power massEq reflectEq U B a (mass_increase massEq cutEq U _ _ u sparse)
  have o := mass_dominate massEq (ball S (r+a)) _ _ (outside ballEq cutEq (r:=r) _ ps f)
  have b : (∑ i ∈ ball S (r+a), ‖(U^a*B).coeff i‖^2) ≤ 1/2 := by
    apply le_trans _ size
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    unfold B
    rw [locality ballEq cutEq _ ps f _ hi]
    exact pow_le_pow_left₀ (norm_nonneg _) (small i hi) 2
  have y := mass_upper massEq reflectEq (U^a) D M norm
  rw [d] at y
  exact v.trans (o.trans (add_le_add b y))

/- A convolution whose translates of f are disjoint cannot have a high
power uniformly small near a point where |f| reaches one. -/
include ballEq massEq reflectEq cutEq in
theorem local_limit (a h : ℕ) (M : ℝ) (m : 0 < M)
    (n rad : ℕ) (e : ℝ) (hn : ((2*(2*a*n)+1:ℕ):ℝ)^h < (1+1/(2*(M)^2))^n)
    (hr : rad = 2*a*n) (he : e = 1/(2*((2*rad+1:ℕ):ℝ)^h)) :
    0 < e ∧
      ∀ (S : Finset ℤ) (U : (LaurentPolynomial ℂ)) (f : ℤ → ℂ), S.card ≤ h →
      U.coeff.support ⊆ ball S 1 → U.coeff 0 = 1 →
      (∀ i, f i ≠ 0 → ∀ j ∈ U.coeff.support, j ≠ 0 → f (i-j) = 0) →
      ‖f 0‖ = 1 → (∀ i, ‖f i‖ ≤ 1) →
      (∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z (U^a)‖ ≤ M) →
      ∃ i ∈ ball S rad, e < ‖∑ j ∈ (U^a).coeff.support, (U^a).coeff j * f (i-j)‖ := by
  let q := 1+1/(2*M^2)
  have hq : 1 < q := by unfold q;exact lt_add_of_pos_right _ (by positivity)
  have hbig : ((2*(2*a*n)+1:ℕ):ℝ)^h < q^n := hn
  subst rad
  subst e
  let rad := 2*a*n
  let A := ((2*rad+1:ℕ):ℝ)^h
  have ha : 1 ≤ A := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2*rad+1))
  let e := 1/(2*A)
  have ep : 0 < e := by unfold e;positivity
  have cost : A*e^2 ≤ 1/2 := by
    have az := zero_lt_one.trans_le ha
    unfold e
    field_simp
    linarith
  refine ⟨ep,?_⟩
  intro S U f count supp u sparse one small bound
  by_contra! none
  have grow (k : ℕ) (hk : k ≤ n) : q^k ≤ mass (cut (ball S (2*a*k)) f) := by
    induction k with
    | zero => rw [pow_zero];exact mass_lower ballEq massEq cutEq one
    | succ k ih =>
      have rle : 2*a*k+a ≤ rad := by
        unfold rad
        have := Nat.mul_le_mul_left (2*a) hk
        rw [Nat.mul_succ] at this
        omega
      rw [pow_succ',show 2*a*(k+1)=2*a*k+a+a by ring]
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans hq.le)).trans ?_
      apply growth_step ballEq massEq reflectEq cutEq (e:=e) supp u sparse one m bound
      · exact (mul_le_mul_of_nonneg_right (size_real ballEq count rle) (sq_nonneg e)).trans cost
      · exact fun i hi => none _ (ball_mono ballEq rle hi)
  exact (not_le.mpr hbig) ((grow n le_rfl).trans ((mass_box massEq cutEq small).trans (size_real ballEq count le_rfl)))

end

end ManyTerms

namespace ManyTerms
open LaurentPolynomial Finset StripEstimate
open scoped ComplexConjugate

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset
open scoped ComplexConjugate

theorem geom_decay {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) (k : ℕ) :
    (k+1:ℝ)*(x*(1-x)^k) ≤ 1 := by
  have z : 0 ≤ 1-x := sub_nonneg.mpr hi
  have a : ∀ n : ℕ, (n:ℝ)*(x*(1-x)^n) ≤ 1-(1-x)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have b := mul_le_of_le_one_right (show 0 ≤ (n:ℝ)*(x*(1-x)^n) by positivity)
        (show 1-x ≤ 1 by linarith)
      rw [Nat.cast_succ,pow_succ]
      linarith only [b,ih,mul_nonneg (sq_nonneg x) (pow_nonneg z n)]
  linarith only [a k,mul_le_of_le_one_left (pow_nonneg z k) hi]

theorem high_decay {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) (k d : ℕ) (pos : 0 < d) :
    x^d*(1-x)^k ≤ (d:ℝ)^d/(k+1:ℝ)^d := by
  let n := k/d
  have h : n*d ≤ k := Nat.div_mul_le_self k d
  have h' : k+1 ≤ (n+1)*d := by
    have u := Nat.mod_add_div k d
    have := Nat.mod_lt k pos
    unfold n
    rw [Nat.succ_mul,Nat.mul_comm (k/d)]
    omega
  have v : (k:ℝ)+1 ≤ ((n:ℝ)+1)*d := by exact_mod_cast h'
  have c : 0 ≤ 1-x := sub_nonneg.mpr hi
  calc
    _ ≤ x^d*(1-x)^(n*d) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one c (by linarith) h) (by positivity)
    _ = (x*(1-x)^n)^d := by rw [mul_pow,pow_mul]
    _ ≤ ((d:ℝ)/(k+1))^d := by
      apply pow_le_pow_left₀ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ x*(1-x)^n*(((n:ℝ)+1)*d) := by gcongr
        _ = ((n:ℝ)+1)*(x*(1-x)^n)*d := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (geom_decay lo hi _)
    _ = _ := by rw [div_pow]

include ballEq in
theorem kernel_count {h k d : ℕ} {S : Finset ℤ} {P : (LaurentPolynomial ℂ)} (card : S.card ≤ h)
    (supp : P.coeff.support ⊆ ball S (2*d+2*k)) :
    (P.coeff.support.card:ℝ) ≤ (4*d+5:ℝ)^h*(k+1:ℝ)^h := by
  refine (Nat.cast_le.mpr (card_le_card supp)).trans ((size_real ballEq card le_rfl).trans ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) k)]

include ballEq in
theorem cost_count {h k d : ℕ} {S : Finset ℤ} {P Q : (LaurentPolynomial ℂ)} {A : ℝ} (card : S.card ≤ h)
    (supp : P.coeff.support ⊆ ball S (2*d+2*k)) (dval : d = h+2)
    (bound : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖ ≤ A/(k+1:ℝ)^d)
    (small : ∀ i, ‖Q.coeff i‖ ≤ 1) (n : ℤ) :
    ‖(P*Q).coeff n‖ ≤ ((4*d+5:ℝ)^h*A)/(k+1:ℝ)^2 := by
  have an : 0 ≤ A/(k+1:ℝ)^d := (norm_nonneg _).trans (bound 1 (by simp))
  rw [product_coeff]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ P.coeff.support, A/(k+1:ℝ)^d := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (small _)).trans (pointwise P _ bound _)
    _ ≤ ((4*d+5:ℝ)^h*(k+1:ℝ)^h)*(A/(k+1:ℝ)^d) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (kernel_count ballEq card supp) an
    _ = _ := by
      rw [dval,pow_add (↑k+1:ℝ) h 2]
      field_simp

include ballEq in
theorem scalar_in {i : ℕ} {S : Finset ℤ} {P : (LaurentPolynomial ℂ)} (z : ℂ) (h : P.coeff.support ⊆ ball S i) :
    (C z*P).coeff.support ⊆ ball S i := by
  simpa using mul_in ballEq (const_in ballEq (S:=S) (i:=0) z) h

theorem sub_in {i : ℕ} {S : Finset ℤ} {P Q : (LaurentPolynomial ℂ)}
    (a : P.coeff.support ⊆ ball S i) (b : Q.coeff.support ⊆ ball S i) :
    (P-Q).coeff.support ⊆ ball S i := by
  intro n hn
  by_contra bad
  have p : n ∉ P.coeff.support := fun h => bad (a h)
  have q : n ∉ Q.coeff.support := fun h => bad (b h)
  apply Finsupp.mem_support_iff.mp hn
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,Finsupp.notMem_support_iff.mp p,
    Finsupp.notMem_support_iff.mp q,sub_zero]

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open StripEstimate LaurentPolynomial Finset
open scoped ComplexConjugate
variable {S : Finset ℤ} {h a d : ℕ} {F G B : (LaurentPolynomial ℂ)}

theorem step_sum (k : ℕ) (A : ℝ) (an : 0 ≤ A) :
    2*A-2*A/(k+1:ℝ) + A/(k+1:ℝ)^2 ≤ 2*A-2*A/((k:ℝ)+1+1) := by
  field_simp
  linarith only [mul_nonneg an (Nat.cast_nonneg (α:=ℝ) k)]

theorem telescope (V : (LaurentPolynomial ℂ)) (K W : ℕ → (LaurentPolynomial ℂ)) (n : ℤ) (A M : ℝ)
    (an : 0 ≤ A) (init : W 0 = V)
    (inc : ∀ k, V-W (k+1) = V-W k+K k)
    (costs : ∀ k, ‖(K k).coeff n‖ ≤ A/(k+1:ℝ)^2)
    (last : ∀ k, ‖(W k).coeff n‖ ≤ 1/(k+1:ℝ)*M) : ‖V.coeff n‖ ≤ 2*A := by
  have approx (k : ℕ) : ‖(V-W k).coeff n‖ ≤ 2*A-2*A/(k+1:ℝ) := by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [inc,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      apply (norm_add_le _ _).trans
      apply (add_le_add ih (costs k)).trans
      rw [Nat.cast_succ]
      exact step_sum k A an
  by_contra! bad
  have p : 0 < ‖V.coeff n‖-2*A := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (M/(‖V.coeff n‖-2*A))
  have near : 1/(k+1:ℝ)*M < ‖V.coeff n‖-2*A := by
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    apply (div_lt_iff₀ p).mp
    exact hk.trans (by linarith)
  have a1 := approx k
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at a1
  have gap := norm_sub_norm_le (V.coeff n) ((W k).coeff n)
  linarith only [gap,a1,(last k).trans_lt near,show (0:ℝ) ≤ 2*A/(k+1:ℝ) by positivity]

theorem circle (F G : (LaurentPolynomial ℂ)) (z : ℂˣ)
    (good : ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F)) :
    ‖eval₂ (RingHom.id ℂ) z G‖ ≤ 1 ∧ ‖eval₂ (RingHom.id ℂ) z G‖^2 ≤ 1 ∧ ‖eval₂ (RingHom.id ℂ) z (1-F*G)‖ = 1-‖eval₂ (RingHom.id ℂ) z G‖^2 := by
  obtain ⟨b,c⟩ := good
  have l : ‖eval₂ (RingHom.id ℂ) z F‖^2 ≤ 1 := by nlinarith [norm_nonneg (eval₂ (RingHom.id ℂ) z F)]
  rw [c,RCLike.norm_conj]
  refine ⟨b,l,?_⟩
  rw [show eval₂ (RingHom.id ℂ) z (1-F*G) = ((1-‖eval₂ (RingHom.id ℂ) z F‖^2:ℝ):ℂ) by
    rw [map_sub,map_one,map_mul,c,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub,Complex.ofReal_one],
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)]

theorem change_step (F G B : (LaurentPolynomial ℂ)) (k a : ℕ) :
    G^a*B - G^a*(1-F*G)^(k+1)*B =
      G^a*B - G^a*(1-F*G)^k*B + G^(a+1)*(1-F*G)^k*(F*B) := by
  rw [pow_succ (1-F*G),pow_succ G]
  ring

include ballEq in
theorem tail_cost (card : S.card ≤ h) (deq : d=h+2) (aeq : a+1=2*d)
    (f : F.coeff.support ⊆ ball S 1) (g : G.coeff.support ⊆ ball S 1)
    (good : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F))
    (small : ∀ i, ‖(F*B).coeff i‖ ≤ 1) (n : ℤ) (k : ℕ) :
    ‖(G^(a+1)*(1-F*G)^k*(F*B)).coeff n‖ ≤ ((4*d+5:ℝ)^h*(d:ℝ)^d)/(k+1:ℝ)^2 := by
  let Q := 1-F*G
  have q := sub_in (S:=S) (i:=1+1) (P:=(1:(LaurentPolynomial ℂ))) (Q:=F*G) (one_in ballEq) (mul_in ballEq f g)
  change Q.coeff.support ⊆ ball S 2 at q
  have supp : (G^(a+1)*Q^k).coeff.support ⊆ ball S (2*d+2*k) := by
    have e := mul_in ballEq (pow_in ballEq g (a+1)) (pow_in ballEq q k)
    rw [Nat.mul_one, Nat.mul_comm k 2] at e
    rw [← aeq]
    exact e
  refine cost_count ballEq (A:=(d:ℝ)^d) card supp deq ?_ small n
  intro z hz
  obtain ⟨_,l,e⟩ := circle F G z (good z hz)
  unfold Q
  rw [map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,e,aeq,pow_mul]
  exact high_decay (sq_nonneg _) l k d (by omega)

theorem remainder (ha : 2 ≤ a)
    (good : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F))
    (B : (LaurentPolynomial ℂ)) (n : ℤ) (k : ℕ) :
    ‖(G^a*(1-F*G)^k*B).coeff n‖ ≤ 1/(k+1:ℝ)*(∑ i ∈ B.coeff.support, ‖B.coeff i‖) := by
  apply pointwise
  intro z hz
  obtain ⟨b,l,e⟩ := circle F G z (good z hz)
  rw [map_mul,norm_mul]
  refine mul_le_mul ?_ (ev_bound B z hz) (norm_nonneg _) (by positivity)
  rw [map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,e]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
    (norm_nonneg _) b ha) (pow_nonneg (sub_nonneg.mpr l) _))
  rw [le_div_iff₀ (by positivity),mul_comm _ ((k:ℝ)+1)]
  exact geom_decay (sq_nonneg _) l k

include ballEq in
theorem normalized (card : S.card ≤ h) (deq : d=h+2) (aeq : a+1=2*d)
    (f : F.coeff.support ⊆ ball S 1) (g : G.coeff.support ⊆ ball S 1)
    (good : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F))
    (small : ∀ i, ‖(F*B).coeff i‖ ≤ 1) (n : ℤ) :
    ‖(G^a*B).coeff n‖ ≤ 2*((4*d+5:ℝ)^h*(d:ℝ)^d) := by
  let Q := 1-F*G
  let V := G^a*B
  let W := fun k : ℕ => G^a*Q^k*B
  let K := fun k : ℕ => G^(a+1)*Q^k
  let A := (4*d+5:ℝ)^h*(d:ℝ)^d
  have an : 0 ≤ A := by unfold A;positivity
  let M := ∑ i ∈ B.coeff.support, ‖B.coeff i‖
  refine telescope V (fun k => K k*(F*B)) W n A M an (by simp [W,V]) ?_ ?_ ?_
  · exact fun k => change_step F G B k a
  · exact tail_cost ballEq card deq aeq f g good small n
  · exact remainder (by omega : 2 ≤ a) good B n

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset
open scoped ComplexConjugate

include ballEq in
theorem ceiling (h a : ℕ) (aeq : a+1=2*(h+2)) (H : ℝ) (pos : 0 < H) (B0 : ℝ)
    (beq : B0 = H^a*(2*((4*((h+2:ℕ):ℝ)+5)^h*((h+2:ℕ):ℝ)^(h+2)))/H) :
    0 < B0 ∧ ∀ (S : Finset ℤ) (F G B : (LaurentPolynomial ℂ)), S.card ≤ h →
      F.coeff.support ⊆ ball S 1 → G.coeff.support ⊆ ball S 1 →
      (∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ H ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F)) →
      (∀ i, ‖(F*B).coeff i‖ ≤ 1) → ∀ n, ‖(G^a*B).coeff n‖ ≤ B0 := by
  let d := h+2
  let A := 2*((4*d+5:ℝ)^h*(d:ℝ)^d)
  subst B0
  refine ⟨by positivity,?_⟩
  intro S F G B card f g good small n
  let x := (H:ℂ)⁻¹
  have hx : x * H = 1 := inv_mul_cancel₀ (by exact_mod_cast pos.ne')
  have xn : ‖x‖ = H⁻¹ := by simp [x,abs_of_pos pos]
  have bh : C x * F * (C (H:ℂ) * B) = F*B := by
    rw [mul_mul_mul_comm,← map_mul,hx,map_one,one_mul]
  have p (z : ℂˣ) (hz : ‖(z:ℂ)‖=1) :
      ‖eval₂ (RingHom.id ℂ) z (C x*F)‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z (C x*G) = conj (eval₂ (RingHom.id ℂ) z (C x*F)) := by
    obtain ⟨b,c⟩ := good z hz
    simp only [map_mul,evC,norm_mul,xn,c]
    exact ⟨(inv_mul_le_iff₀ pos).mpr (by simpa using b),by simp [x]⟩
  have l := normalized ballEq (d:=d) (B:=C (H:ℂ)*B) card rfl aeq
    (scalar_in ballEq x f) (scalar_in ballEq x g) p (by rw [bh];exact small) n
  rw [mul_pow,mul_mul_mul_comm,← map_pow,← map_mul,coeff_scalar,norm_mul,norm_mul,
    norm_pow,xn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,inv_pow,mul_assoc,
    inv_mul_le_iff₀ (by positivity),mul_comm H] at l
  exact (le_div_iff₀ pos).mpr l

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset

variable {r H : ℝ} {m t : ℤ} {G Y : (LaurentPolynomial ℂ)}

include weightEq in
theorem weight_norm (hr : 1 ≤ r) (j : ℤ) : ‖weight r j‖ = r^(-j) := by
  have rp : 0 < r := zero_lt_one.trans_le hr
  rw [weightEq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

include weightEq in
theorem weight_le (hr : 1 ≤ r) {j : ℤ} (hj : 0 ≤ j) : ‖weight r j‖ ≤ 1 := by
  rw [weight_norm weightEq hr]
  exact zpow_le_one_of_nonpos₀ hr (by omega)

include weightEq in
theorem weight_split (hr : 1 ≤ r) (n j : ℤ) : weight r n = weight r j * weight r (n-j) := by
  have rp := zero_lt_one.trans_le hr
  simp only [weightEq]
  rw [← Complex.ofReal_mul,← zpow_add₀ rp.ne',show -j+ -(n-j) = -n by omega]

include cutEq dampEq in
theorem damp_at (Y : (LaurentPolynomial ℂ)) (r : ℝ) {n : ℤ} (hn : n < m) :
    (damp r m Y).coeff n = weight r n*Y.coeff n := by
  by_cases h : n ∈ Y.coeff.support
  · rw [dampEq];exact cut_inside cutEq (mem_filter.mpr ⟨h,hn⟩)
  · simp [dampEq,cut_at cutEq,h,Finsupp.notMem_support_iff.mp h]

include cutEq dampEq in
theorem damp_ne {n : ℤ} (p : (damp r m Y).coeff n ≠ 0) : n ∈ Y.coeff.support ∧ n < m := by
  rw [dampEq] at p
  exact mem_filter.mp (cut_support cutEq _ _ (Finsupp.mem_support_iff.mpr p))

include cutEq dampEq in
theorem damp_above (Y : (LaurentPolynomial ℂ)) (r : ℝ) {n : ℤ} (hn : m ≤ n) : (damp r m Y).coeff n = 0 := by
  by_contra bad
  exact not_lt.mpr hn (damp_ne cutEq dampEq bad).2

theorem product_over {P : (LaurentPolynomial ℂ)} (A : Finset ℤ) (h : P.coeff.support ⊆ A) (Q : (LaurentPolynomial ℂ)) (n : ℤ) :
    (P*Q).coeff n = ∑ j ∈ A, P.coeff j*Q.coeff (n-j) := by
  rw [product_coeff]
  apply sum_subset h
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi,zero_mul]

include cutEq weightEq dampEq in
theorem damp_l1 (G : (LaurentPolynomial ℂ)) (hr : 1 ≤ r) (t : ℤ) (pos : ∀ j ∈ G.coeff.support, 0 ≤ j) :
    (∑ j ∈ (damp r t G).coeff.support, ‖(damp r t G).coeff j‖) ≤ ∑ j ∈ G.coeff.support, ‖G.coeff j‖ := by
  refine (sum_le_sum (g:=fun j => ‖G.coeff j‖) ?_).trans ?_
  · intro j hj
    obtain ⟨h,k⟩ := damp_ne cutEq dampEq (Finsupp.mem_support_iff.mp hj)
    rw [damp_at cutEq dampEq _ _ k,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le weightEq hr (pos j h))
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hj => (damp_ne cutEq dampEq (Finsupp.mem_support_iff.mp hj)).1)
      (fun _ _ _ => norm_nonneg _)

theorem sum_majorant (G : (LaurentPolynomial ℂ)) {A H : ℝ} (ha : 0 ≤ A)
    (hg : (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H)
    (f : ℤ → ℂ) (g : ∀ j ∈ G.coeff.support, ‖f j‖ ≤ ‖G.coeff j‖*A) :
    ‖∑ j ∈ G.coeff.support, f j‖ ≤ H*A := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum g).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hg ha

include weightEq in
theorem weighted_power (hr : 1 ≤ r) (hh : 0 ≤ H)
    (pos : ∀ j ∈ G.coeff.support, 0 ≤ j)
    (hg : (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H)
    (hy : ∀ n < m, ‖weight r n*Y.coeff n‖ ≤ 1)
    (k : ℕ) (n : ℤ) (hn : n < m) : ‖weight r n*(G^k*Y).coeff n‖ ≤ H^k := by
  induction k generalizing n with
  | zero => simpa using hy n hn
  | succ k ih =>
    rw [pow_succ',mul_assoc,product_coeff,Finset.mul_sum,pow_succ']
    apply sum_majorant _ (by positivity) hg
    intro j hj
    have b := pos j hj
    rw [weight_split weightEq hr n j,show weight r j*weight r (n-j)*(G.coeff j*(G^k*Y).coeff (n-j)) =
        G.coeff j*(weight r j*(weight r (n-j)*(G^k*Y).coeff (n-j))) by ring,
      norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (weight_le weightEq hr b)).trans
      (ih _ (by omega))) (norm_nonneg _)

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset
variable {r H : ℝ} {m t : ℤ} {G Y : (LaurentPolynomial ℂ)}

include weightEq in
theorem weight_anti (hr : 1 ≤ r) {i j : ℤ} (h : i ≤ j) : ‖weight r j‖ ≤ r^(-i) := by
  rw [weight_norm weightEq hr]
  exact zpow_le_zpow_right₀ hr (by omega)

include cutEq weightEq dampEq in
theorem approximation (hr : 1 ≤ r) (hh : 0 ≤ H)
    (pos : ∀ j ∈ G.coeff.support, 0 ≤ j)
    (hg : (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H)
    (hy : ∀ n < m, ‖weight r n*Y.coeff n‖ ≤ 1)
    (k : ℕ) (n : ℤ) (hn : n < m) :
    ‖((damp r t G)^k*damp r m Y).coeff n - weight r n*(G^k*Y).coeff n‖ ≤
      (k+1:ℝ)*H^k*r^(-t) := by
  have rp := zero_lt_one.trans_le hr
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,one_mul,damp_at cutEq dampEq _ _ hn,sub_self,norm_zero]
    positivity
  | succ k ih =>
    have sub : (damp r t G).coeff.support ⊆ G.coeff.support :=
      fun _ h => (damp_ne cutEq dampEq (Finsupp.mem_support_iff.mp h)).1
    rw [pow_succ' (damp r t G),pow_succ' G,mul_assoc,mul_assoc G,product_over _ sub,
      product_coeff,Finset.mul_sum,← Finset.sum_sub_distrib]
    let U := (damp r t G)^k*damp r m Y
    let V := G^k*Y
    apply le_trans (b:=H*((k+1:ℝ)*H^k*r^(-t)))
    · apply sum_majorant _ (by positivity) hg
      intro j hj
      have z := pos j hj
      rw [weight_split weightEq hr n j]
      change ‖(damp r t G).coeff j * U.coeff (n-j) -
        weight r j*weight r (n-j)*(G.coeff j*V.coeff (n-j))‖ ≤ _
      by_cases small : j < t
      · rw [damp_at cutEq dampEq _ _ small,
          show weight r j*G.coeff j*U.coeff (n-j) -
            weight r j*weight r (n-j)*(G.coeff j*V.coeff (n-j)) =
              G.coeff j*(weight r j*(U.coeff (n-j)-weight r (n-j)*V.coeff (n-j))) by ring,
          norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (norm_nonneg _) (weight_le weightEq hr z)).trans (ih _ (by omega))) (norm_nonneg _)
      rw [damp_above cutEq dampEq _ _ (le_of_not_gt small),zero_mul,zero_sub,norm_neg,
        show weight r j*weight r (n-j)*(G.coeff j*V.coeff (n-j)) =
          G.coeff j*((weight r (n-j)*V.coeff (n-j))*weight r j) by ring,norm_mul,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul _ (weight_anti weightEq hr (le_of_not_gt small)) (norm_nonneg _) (by positivity)
      exact (weighted_power weightEq hr hh pos hg hy k _ (by omega)).trans
        (le_mul_of_one_le_left (by positivity) (by simp))
    · rw [Nat.cast_succ,pow_succ',show H*((k+1:ℝ)*H^k*r^(-t))=(k+1:ℝ)*(H*H^k)*r^(-t) by ring]
      gcongr
      linarith

include cutEq weightEq dampEq in
theorem localized (hr : 1 ≤ r) (hh : 0 ≤ H)
    (pos : ∀ j ∈ G.coeff.support, 0 ≤ j)
    (hg : (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H)
    (hy : ∀ n < m, ‖weight r n*Y.coeff n‖ ≤ 1)
    (a : ℕ) (n : ℤ) (hn : n < m) (tn : t ≤ n)
    {B0 : ℝ} (limit : ∀ i, ‖(G^a*Y).coeff i‖ ≤ B0) :
    ‖((damp r t G)^a*damp r m Y).coeff n‖ ≤ ((a+1:ℝ)*H^a+B0)*r^(-t) := by
  have rp := zero_lt_one.trans_le hr
  have e := approximation cutEq weightEq dampEq (t:=t) hr hh pos hg hy a n hn
  rw [add_mul]
  have b : ‖weight r n*(G^a*Y).coeff n‖ ≤ B0*r^(-t) := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul (limit _) (weight_anti weightEq hr tn) (norm_nonneg _) ((norm_nonneg _).trans (limit n))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add e b)

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open LaurentPolynomial StripEstimate Finset

theorem window (h rad W : ℕ) (hw : W = 8*(h*rad+1)) {m p : ℤ}
    (pp : 0 < p) (mp : (W:ℤ)*p ≤ m) :
    ∃ t k : ℤ, 0 < t ∧ 2*t ≤ m ∧ m ≤ (2*(W:ℤ))*t ∧
    0 ≤ k ∧ ∀ i : ℤ, |i| ≤ (h:ℤ)*rad*t → t ≤ k*p+i ∧ k*p+i < m := by
  have w : (W:ℤ) = 8*((h:ℤ)*rad+1) := by exact_mod_cast hw
  have wp : (8:ℤ) ≤ W := by rw [w];nlinarith [show 0 ≤ (h:ℤ)*rad by positivity]
  let t := m/(W:ℤ)
  have pt : p ≤ t := (Int.le_ediv_iff_mul_le (by omega : 0 < (W:ℤ))).mpr
    (by rw [mul_comm];exact mp)
  have tm : t*(W:ℤ) ≤ m := (Int.le_ediv_iff_mul_le (by omega : 0 < (W:ℤ))).mp le_rfl
  have mt : m < (t+1)*(W:ℤ) := (Int.ediv_lt_iff_lt_mul (by omega : 0 < (W:ℤ))).mp (by unfold t;omega)
  have small : 8*((h:ℤ)*rad*t+t) ≤ m := by rw [w] at tm;linarith
  have pos : 0 ≤ (h:ℤ)*rad*t := by
    have : 0 ≤ t := by omega
    positivity
  let k := m/(2*p)
  have kp : k*(2*p) ≤ m := (Int.le_ediv_iff_mul_le (by omega : 0 < 2*p)).mp le_rfl
  have mk : m < (k+1)*(2*p) := (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*p)).mp (by unfold k;omega)
  refine ⟨t,k,by omega,by omega,?_,Int.ediv_nonneg (by omega) (by omega),?_⟩
  · have e := mul_le_mul_of_nonneg_right (show t+1 ≤ 2*t by omega) (show (0:ℤ) ≤ W by omega)
    linarith
  · intro i hi
    obtain ⟨b,c⟩ := abs_le.mp hi
    constructor <;> linarith

include ballEq massEq reflectEq cutEq weightEq dampEq in
theorem house (h a : ℕ) (H B0 : ℝ) (hh : 0 < H) (n rad W : ℕ) (e A : ℝ)
    (hn : ((2*(2*a*n)+1:ℕ):ℝ)^h < (1+1/(2*(H^a)^2))^n)
    (hrd : rad = 2*a*n) (he : e = 1/(2*((2*rad+1:ℕ):ℝ)^h))
    (hw : W = 8*(h*rad+1)) (ha : A = (((a+1:ℝ)*H^a+B0)/e)^(2*W)) :
    ∀ (m p : ℤ) (G Y : (LaurentPolynomial ℂ)) (r : ℝ), 0 < p → (W:ℤ)*p ≤ m → 1 ≤ r →
    G.coeff.support.card ≤ h → G.coeff 0 = 1 →
    (∀ j ∈ G.coeff.support, 0 ≤ j) → (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H →
    (∀ n < m, ‖weight r n*Y.coeff n‖ ≤ 1) →
    (∀ k : ℤ, 0 ≤ k → k*p < m → ‖weight r (k*p)*Y.coeff (k*p)‖ = 1) →
    (∀ n < m, Y.coeff n ≠ 0 → ∀ j ∈ G.coeff.support, j ≠ 0 → 2*j < m →
      Y.coeff (n-j) = 0) →
    (∀ i, ‖(G^a*Y).coeff i‖ ≤ B0) → r^m ≤ A := by
  obtain ⟨ep,lower⟩ := local_limit ballEq massEq reflectEq cutEq a h (H^a) (by positivity) n rad e hn hrd he
  let C0 := ((a+1:ℝ)*H^a+B0)
  subst A
  intro m p G Y r pp mp hr card g0 pos hg hy peak sep limit
  obtain ⟨t,k,tp,tm,mt,kp,zone⟩ := window h rad W hw pp mp
  let U := damp r t G
  let S := U.coeff.support
  let P := damp r m Y
  let f := fun i => P.coeff (k*p+i)
  have sub (i : ℤ) (hi : i ∈ S) : i ∈ G.coeff.support ∧ i < t :=
    damp_ne cutEq dampEq (Finsupp.mem_support_iff.mp hi)
  have c : S.card ≤ h := (card_le_card (show S ⊆ G.coeff.support from
    fun i hi => (sub i hi).1)).trans card
  have u0 : U.coeff 0 = 1 := by unfold U;rw [damp_at cutEq dampEq _ _ tp,g0];simp [weightEq]
  have s : ∀ i, f i ≠ 0 → ∀ j ∈ U.coeff.support, j ≠ 0 → f (i-j) = 0 := by
    intro i fi j hj jne
    obtain ⟨yi,im⟩ := damp_ne cutEq dampEq fi
    obtain ⟨gj,jt⟩ := sub j hj
    have jp := pos j gj
    have yj := sep _ im (Finsupp.mem_support_iff.mp yi) _ gj jne (by omega)
    unfold f P
    rw [← add_sub_assoc,damp_at cutEq dampEq _ _ (by omega),yj,mul_zero]
  have o : ‖f 0‖ = 1 := by
    have z := (zone 0 (by simp;positivity)).2
    simp only [add_zero] at z
    unfold f P
    rw [add_zero,damp_at cutEq dampEq _ _ z,peak _ kp z]
  have b (i) : ‖f i‖ ≤ 1 := by
    unfold f P
    by_cases im : k*p+i < m
    · rw [damp_at cutEq dampEq _ _ im];exact hy _ im
    · rw [damp_above cutEq dampEq _ _ (le_of_not_gt im),norm_zero];exact zero_le_one
  have v (z : ℂˣ) (hz : ‖(z:ℂ)‖=1) : ‖eval₂ (RingHom.id ℂ) z (U^a)‖ ≤ H^a := by
    rw [map_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ev_bound U z hz).trans
      ((damp_l1 cutEq weightEq dampEq G hr t pos).trans hg)) _
  obtain ⟨i,hi,big⟩ := lower S U f c (fun _ hj => direction ballEq hj) u0 s o b v
  have ri : |i| ≤ (h:ℤ)*rad*t := by
    apply (radius ballEq (M:=t) (fun j hj => by
      obtain ⟨gj,jt⟩ := sub j hj
      rw [abs_of_nonneg (pos j gj)]
      exact jt.le) hi).trans
    gcongr
  obtain ⟨tn,nm⟩ := zone i ri
  have e1 : e < ‖(U^a*P).coeff (k*p+i)‖ := by
    rw [product_coeff]
    simpa only [f,add_sub_assoc] using big
  have e2 : e < C0*r^(-t) := e1.trans_le (localized cutEq weightEq dampEq hr hh.le pos hg hy _ _ nm tn limit)
  rw [zpow_neg,← div_eq_mul_inv] at e2
  have rp := zero_lt_one.trans_le hr
  have e3 : r^t ≤ C0/e := (le_div_iff₀ ep).mpr (by rw [mul_comm];exact ((lt_div_iff₀ (by positivity)).mp e2).le)
  apply (zpow_le_zpow_right₀ hr mt).trans
  rw [mul_comm, zpow_mul,show 2*(W:ℤ) = ((2*W:ℕ):ℤ) by simp,zpow_natCast]
  exact pow_le_pow_left₀ (by positivity) e3 _

end

section
open Finset StripEstimate LaurentPolynomial

theorem near (N W : ℕ) (A : ℝ) (w : ℕ) (hw : max A 1 < 2^w) :
    let D := W+N*w
    W ≤ D ∧ ∀ (m p : ℤ) (x : ℝ), 0 < p → (D:ℤ)*p ≤ m → 0 ≤ x →
    (∀ r : ℝ, 1 ≤ r → r^p = x → r^m ≤ A) → x^N < 2 := by
  have wn : w ≠ 0 := by intro z;rw [z,pow_zero] at hw;exact (not_lt_of_ge (le_max_right _ _)) hw
  refine ⟨by omega,?_⟩
  intro m p x pp mp xp bound
  rcases le_total x 1 with a|a
  · exact (pow_le_one₀ xp a).trans_lt (by norm_num)
  let r := x^((p:ℝ)⁻¹)
  have pr : (0:ℝ) < p := by exact_mod_cast pp
  have rp : 1 ≤ r := Real.one_le_rpow a (by positivity)
  have eq : r^p = x := by
    rw [show r=x^((p:ℝ)⁻¹) from rfl,← Real.rpow_mul_intCast xp,inv_mul_cancel₀ pr.ne',Real.rpow_one]
  have nm : p*((N*w:ℕ):ℤ) ≤ m := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N*w ≤ W+N*w)) pp.le).trans mp
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) wn).mp
  rw [← pow_mul,← eq,← zpow_natCast,← zpow_mul]
  exact ((zpow_le_zpow_right₀ rp nm).trans (bound r rp eq)).trans_lt ((le_max_left _ _).trans_lt hw)

end

end ManyTerms

namespace ManyTerms
open LaurentPolynomial Finset StripEstimate
open scoped ComplexConjugate

section
open Finset NumberField Polynomial
open scoped IntermediateField NumberField

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Mathoverflow339137.mathoverflow_339137.R2.H1.lean#L180-L200 (LTS Wiki #243372).
theorem prod_lower {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    1 ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
  let z : 𝓞 K := ⟨x,hx⟩
  have hz : z ≠ 0 := fun e => hne (congrArg Subtype.val e)
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast,
    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  change (1 : ℝ) ≤ |(Algebra.norm ℚ (z : K) : ℝ)|
  rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hz)

theorem large_degree {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) (hne : x ≠ 0) (ι : K →ₐ[ℚ] ℂ) (hi : 2*‖ι x‖ < 1)
    (N : ℕ) (small : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖^N < 2) :
    N < Module.finrank ℚ K := by
  classical
  by_contra! hn
  obtain ⟨τ,_,ht⟩ := univ.exists_max_image (fun σ : K →ₐ[ℚ] ℂ => ‖σ x‖) ⟨ι,mem_univ _⟩
  let U := univ.erase ι
  have nc : U.card ≤ N := (card_le_univ U).trans (by rw [AlgHom.card];exact hn)
  have c : ‖τ x‖^U.card < 2 := by
    rcases le_total 1 ‖τ x‖ with h|h
    · exact (pow_le_pow_right₀ h nc).trans_lt (small τ)
    exact (pow_le_one₀ (norm_nonneg _) h).trans_lt (by norm_num)
  have b : (∏ σ ∈ U, ‖σ x‖) < 2 := by
    refine lt_of_le_of_lt (prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ht i (mem_univ _))) ?_
    rw [prod_const];exact c
  have e := prod_lower x hx hne
  rw [← mul_prod_erase _ _ (mem_univ ι)] at e
  exact (not_lt_of_ge e) ((mul_le_mul_of_nonneg_left b.le (norm_nonneg _)).trans_lt
    (by rw [mul_comm];exact hi))

theorem big_value {ι : Type*} (A : Finset ι) (ne : A.Nonempty) (f : ι → ℕ) {N : ℕ}
    (h : ∀ i ∈ A, f i ≤ N) {t : ℝ} (ht : IsIntegral ℤ t) (tp : 0 < t) (th : 2*t < 1)
    (small : ∀ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, ‖σ (IntermediateField.AdjoinSimple.gen ℚ t)‖^N < 2) :
    ∃ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, 1 ≤ ‖∑ i ∈ A, (-(σ (IntermediateField.AdjoinSimple.gen ℚ t)))^(f i)‖ := by
  classical
  let K := ℚ⟮t⟯
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ht.tower_top
  let _ : NumberField K := {}
  let x : K := IntermediateField.AdjoinSimple.gen ℚ t
  let g := algebraMap K ℝ
  have gx : g x = t := rfl
  have hx : IsIntegral ℤ x := (isIntegral_algebraMap_iff g.injective).mp ht
  have hne : x ≠ 0 := fun e => tp.ne' (by rw [← gx,e,map_zero])
  let τ := (Complex.ofRealHom.comp g).toRatAlgHom
  have hi : 2*‖τ x‖ < 1 := by
    change 2*‖(t:ℂ)‖ < 1
    simpa [Real.norm_eq_abs,abs_of_pos tp] using th
  have deg : N < (minpoly ℚ t).natDegree :=
    (large_degree x hx hne τ hi N small).trans_eq (IntermediateField.adjoin.finrank ht.tower_top)
  let y := ∑ i ∈ A, (-x)^(f i)
  have yn : y ≠ 0 := by
    let q : ℚ[X] := ∑ i ∈ A, (-X)^(f i)
    have qn : q ≠ 0 := by
      intro z
      have ez := congrArg (aeval (-1:ℚ)) z
      simp [q,ne.card_pos.ne'] at ez
    have dq : q.natDegree ≤ N := by
      apply natDegree_sum_le_of_forall_le
      intro i hi'
      simpa only [natDegree_pow,natDegree_neg,natDegree_X,mul_one] using h i hi'
    intro z
    have root : aeval t q = 0 := by
      have u := congrArg g z
      simpa only [q,y,map_sum,map_pow,map_neg,aeval_X,gx,map_zero] using u
    exact (not_le_of_gt deg) ((natDegree_le_of_dvd (minpoly.dvd ℚ t root) qn).trans dq)
  have yi : IsIntegral ℤ y := IsIntegral.sum _ (fun i _ => hx.neg.pow (f i))
  by_contra! bad
  have b (σ : K →ₐ[ℚ] ℂ) : ‖σ y‖ < 1 := by
    simp only [y,map_sum,map_pow,map_neg]
    exact bad σ
  have v := prod_lt_prod_of_nonempty (s:=univ)
    (fun σ _ => norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr yn))
    (fun σ _ => b σ) ⟨τ,mem_univ _⟩
  rw [prod_const_one] at v
  exact (not_lt_of_ge (prod_lower y yi yn)) v

end

section
open Finset

namespace Data
variable {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ} (d : (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j))))
include d

theorem tail_nn (n : ℤ) : 0 ≤ ∑ i ∈ S, b (n-i) := by
  have ⟨_, _, _, _, _, _, _, nonnegB, _, _, _, _⟩ := And.intro d.1 d.2
  exact sum_nonneg fun _ _ => nonnegB _

theorem row_le (n j : ℤ) (hj : j ∈ S) : b (n-j) ≤ ∑ i ∈ S, b (n-i) := by
  have ⟨_, _, _, _, _, _, _, nonnegB, _, _, _, _⟩ := And.intro d.1 d.2
  exact single_le_sum (f:=fun i => b (n-i)) (fun i _ => nonnegB _) hj

theorem upper (n : ℤ) : c n ≤ 1 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  rcases bits n with h|h <;> simp [h]

theorem b_le (n : ℤ) : b n ≤ 1 := by
  have ⟨_, _, _, _, tPos, _, _, nonnegB, _, _, _, rowsEq⟩ := And.intro d.1 d.2
  linarith only [Data.upper d n,rowsEq n,Data.tail_nn d n,mul_nonneg tPos.le (nonnegB (n-p))]

theorem weighted (n : ℤ) : t*b n < 1 := by
  have ⟨_, _, _, _, tPos, tLt, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  exact (mul_le_of_le_one_right tPos.le (Data.b_le d n)).trans_lt tLt

theorem active (n : ℤ) (h : 0 < b n) : c n = 1 := by
  have ⟨_, _, _, _, tPos, _, _, nonnegB, _, _, bits, rowsEq⟩ := And.intro d.1 d.2
  refine (bits n).resolve_left (fun z => ?_)
  linarith only [h,z,rowsEq n,Data.tail_nn d n,mul_nonneg tPos.le (nonnegB (n-p))]

theorem carries (n : ℤ) (h : 0 < b (n-p)) : c n = 1 := by
  have ⟨_, _, _, _, tPos, _, _, nonnegB, _, _, bits, rowsEq⟩ := And.intro d.1 d.2
  refine (bits n).resolve_left (fun z => ?_)
  linarith only [mul_pos tPos h,z,rowsEq n,nonnegB n,Data.tail_nn d n]

theorem low (n : ℤ) (h : n < m) : c n = b n + t*b (n-p) := by
  have ⟨_, _, _, minimal, _, _, _, _, negB, _, _, rowsEq⟩ := And.intro d.1 d.2
  rw [rowsEq,sum_eq_zero (fun i hi => negB _ (sub_neg.mpr (h.trans_le (minimal i hi)))),add_zero]

theorem early (n : ℤ) (h : n < m) (a : c n = 1) : 0 < b n := by
  linarith only [a,Data.low d n h,Data.weighted d (n-p)]

theorem up_step (n : ℤ) (h : n < m) (a : 0 < b (n-p)) : 0 < b n :=
  Data.early d n h (Data.carries d n a)

theorem bottom (k : ℕ) (h : (k:ℤ)*p < m) : 0 < b ((k:ℤ)*p) := by
  have ⟨pPos, _, _, _, _, _, _, _, _, bStart, _, _⟩ := And.intro d.1 d.2
  have := pPos
  induction k with
  | zero => simp [bStart]
  | succ k ih =>
    apply Data.up_step d _ h
    rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right]
    rw [Nat.cast_succ,add_mul,one_mul] at h
    exact ih (by omega)

theorem half : 2*t < 1 := by
  have ⟨pPos, longGap, mStart, minimal, tPos, tLt, tNe, nonnegB, negB, bStart, bits, rowsEq⟩ := And.intro d.1 d.2
  have a := pPos
  have f := longGap
  have bp : b p = 1-t := by
    have s := Data.carries d p (by simp [bStart])
    rw [Data.low d _ (by omega),sub_self,bStart] at s
    linarith
  have b2 : b (2*p) = 1-t*(1-t) := by
    have s := Data.carries d (2*p) (by rw [show 2*p-p=p by omega,bp];linarith only [tLt])
    rw [Data.low d _ (by omega),show 2*p-p=p by omega,bp] at s
    linarith
  have bm : b m = 0 := by
    have s := Data.row_le d m m mStart
    rw [sub_self,bStart] at s
    linarith only [s,rowsEq m,Data.upper d m,nonnegB m,mul_nonneg tPos.le (nonnegB (m-p))]
  have x : b (m+p) = t := by
    have s := rowsEq (m+p)
    rw [add_sub_cancel_right,bm,← add_sum_erase _ _ mStart,add_sub_cancel_left,bp] at s
    have z : ∀ i ∈ S.erase m, b (m+p-i) = 0 := by
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have mi := minimal i mem
      have u := bits (m+p-i)
      rw [Data.low d _ (by omega),negB (m+p-i-p) (by omega),mul_zero,add_zero] at u
      refine u.resolve_right (fun one => ?_)
      have high := single_le_sum (s:=S.erase m) (f:=fun j => b (m+p-j)) (fun _ _ => nonnegB _) hi
      linarith only [s,Data.upper d (m+p),high,one,nonnegB (m+p),tLt]
    rw [sum_eq_zero z] at s
    rcases bits (m+p) with e|e <;> linarith only [e,s,nonnegB (m+p),tLt]
  have u := rowsEq (m+2*p)
  have q := Data.row_le d (m+2*p) m mStart
  rw [show m+2*p-p=m+p by omega,x] at u
  rw [add_sub_cancel_left,b2] at q
  apply lt_of_le_of_ne _ tNe
  apply le_of_mul_le_mul_left _ tPos
  linarith only [u,q,nonnegB (m+2*p),Data.upper d (m+2*p)]

theorem separate (n : ℤ) (h : n < m) (z : b n ≠ 0) (i j : ℤ) (hi : i ∈ S)
    (hj : j ∈ S) (lt : i < j) : b (n-(j-i)) = 0 := by
  have ⟨_, _, _, _, tPos, _, _, nonnegB, _, _, _, rowsEq⟩ := And.intro d.1 d.2
  by_contra y
  have high (u : ℤ) (hu : u < m) (ne : b u ≠ 0) : 1 < 2*b u := by
    have q := Data.active d u (lt_of_le_of_ne (nonnegB u) (Ne.symm ne))
    linarith only [q,Data.low d u hu,mul_le_of_le_one_right tPos.le (Data.b_le d (u-p)),Data.half d]
  have a := rowsEq (n+i)
  rw [← add_sum_erase _ _ hi,add_sub_cancel_right] at a
  have q := single_le_sum (f:=fun l => b (n+i-l)) (fun _ _ => nonnegB _)
    (mem_erase.mpr ⟨lt.ne',hj⟩ : j ∈ S.erase i)
  rw [show n+i-j=n-(j-i) by omega] at q
  linarith only [a,q,high n h z,high (n-(j-i)) (by omega) y,nonnegB (n+i),
    mul_nonneg tPos.le (nonnegB (n+i-p)),Data.upper d (n+i)]

theorem mono (n : ℤ) (h : n < 2*m) : c (n-p) ≤ c n := by
  have ⟨_, _, _, minimal, tPos, _, _, nonnegB, _, _, bits, rowsEq⟩ := And.intro d.1 d.2
  rcases bits (n-p) with e|e
  · rw [e];rcases bits n with f|f <;> simp [f]
  have l : 0 < b (n-p) ∨ ∃ i ∈ S, 0 < b (n-p-i) := by
    by_contra! bad
    have a : (∑ i ∈ S, b (n-p-i)) ≤ 0 := sum_nonpos bad.2
    linarith only [bad.1,a,rowsEq (n-p),e,Data.weighted d (n-p-p)]
  rw [e]
  rcases l with a | ⟨i,hi,a⟩
  · exact le_of_eq (Data.carries d n a).symm
  rw [sub_right_comm] at a
  have mi := minimal i hi
  exact le_of_eq ((bits n).resolve_left (by
    intro z;linarith only [z,Data.up_step d (n-i) (by omega) a,rowsEq n,nonnegB n,Data.row_le d n i hi,
      mul_nonneg tPos.le (nonnegB (n-p))])).symm

end Data

end

section
open Finset LaurentPolynomial StripEstimate
open scoped IntermediateField

theorem assemble {K : IntermediateField ℚ ℝ} (x : ℤ → K) (σ : K →ₐ[ℚ] ℂ) (M : ℤ)
    (hneg : ∀ n, n < 0 → x n = 0) (hlarge : ∀ n, M < n → x n = 0) :
    ∃ B : (LaurentPolynomial ℂ), ∀ n, B.coeff n = σ (x n) := by
  classical
  refine ⟨∑ i ∈ Icc 0 M, C (σ (x i))*T i, ?_⟩
  intro n
  simp only [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_ite_eq']
  split
  · rfl
  · next h =>
    rw [mem_Icc] at h
    rcases lt_or_ge n 0 with i|i
    · rw [hneg n i,map_zero]
    · rw [hlarge n (by omega),map_zero]

namespace Data
variable {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ} (d : (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j))))
include d

theorem lift_coeff (K : IntermediateField ℚ ℝ) (ht : t ∈ K) (n : ℤ) : b n ∈ K := by
  have ⟨pPos, longGap, _, minimal, _, _, _, _, negB, _, bits, rowsEq⟩ := And.intro d.1 d.2
  suffices aux : ∀ k : ℕ, ∀ i : ℤ, i < (k:ℤ) → b i ∈ K from aux (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [negB i (by omega)]
    exact K.zero_mem
  | succ k ih =>
    intro i hi
    have hp := pPos
    have hm := longGap
    have hc : c i ∈ K := by
      rcases bits i with e|e
      · rw [e];exact K.zero_mem
      · rw [e];exact K.one_mem
    have hs : (∑ j ∈ S, b (i-j)) ∈ K := by
      apply K.sum_mem
      intro j hj
      have := minimal j hj
      exact ih _ (by omega)
    have a := K.sub_mem (K.sub_mem hc hs) (K.mul_mem ht (ih (i-p) (by omega)))
    rwa [rowsEq,add_sub_cancel_right,add_sub_cancel_right] at a

theorem embed (finite : ∃ M : ℤ, ∀ n, M < n → b n = 0)
    (σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ) :
    ∃ B : (LaurentPolynomial ℂ), B.coeff 0 = 1 ∧ (∀ n, b n = 0 → B.coeff n = 0) ∧
    ∀ n, B.coeff n + σ (IntermediateField.AdjoinSimple.gen ℚ t) * B.coeff (n-p) +
      (∑ i ∈ S, B.coeff (n-i)) = (c n:ℂ) := by
  have ⟨_, _, _, _, _, _, _, _, negB, bStart, bits, rowsEq⟩ := And.intro d.1 d.2
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let x : ℤ → K := fun n => ⟨b n,Data.lift_coeff d K u.property n⟩
  have realx (n : ℤ) : f (x n) = b n := rfl
  have zero (n : ℤ) (h : b n = 0) : x n = 0 := f.injective (by rw [realx,h,map_zero])
  obtain ⟨M,hM⟩ := finite
  obtain ⟨B,coeff⟩ := assemble x σ M (fun n hn => zero n (negB n hn)) (fun i hi => zero i (hM i hi))
  refine ⟨B,?_,?_,?_⟩
  · rw [coeff,show x 0=1 from f.injective (by rw [realx,bStart,map_one]),map_one]
  · intro n hn
    rw [coeff,zero _ hn,map_zero]
  · intro n
    let y : K := if c n = 0 then 0 else 1
    have cy : f y = c n := by unfold y;rcases bits n with h|h <;> simp [h]
    have yc : σ y = (c n:ℂ) := by unfold y;rcases bits n with h|h <;> simp [h]
    have e : x n+u*x (n-p)+(∑ i ∈ S, x (n-i)) = y := by
      apply f.injective
      simp only [map_add,map_mul,map_sum,realx,ht,cy,rowsEq]
    simp only [coeff,← yc]
    simpa only [map_add,map_mul,map_sum] using congrArg σ e

theorem coarse {s : ℂ} (B : (LaurentPolynomial ℂ)) (b0 : B.coeff 0 = 1)
    (eq : ∀ n, B.coeff n + s*B.coeff (n-p) + (∑ i ∈ S, B.coeff (n-i)) = (c n:ℂ)) :
    ‖s‖ ≤ S.card+2 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  have z : 0 ∈ B.coeff.support := Finsupp.mem_support_iff.mpr (by simp [b0])
  obtain ⟨l,_,maxi⟩ := B.coeff.support.exists_max_image (fun i => ‖B.coeff i‖) ⟨0,z⟩
  let M := ‖B.coeff l‖
  have mo : 1 ≤ M := by simpa only [b0,norm_one] using maxi 0 z
  have bd (i : ℤ) : ‖B.coeff i‖ ≤ M := by
    by_cases h : i ∈ B.coeff.support
    · exact maxi i h
    · rw [Finsupp.notMem_support_iff.mp h,norm_zero];exact norm_nonneg _
  have tail : ‖∑ i ∈ S, B.coeff (l+p-i)‖ ≤ S.card*M := by
    apply (norm_sum_le _ _).trans
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=S) (f:=fun i => ‖B.coeff (l+p-i)‖) (g:=fun _ => M) (fun i _ => bd _))
  have digit : ‖(c (l+p):ℂ)‖ ≤ M := by
    rcases bits (l+p) with e|e
    · rw [e,Complex.ofReal_zero,norm_zero];exact norm_nonneg _
    · rw [e,Complex.ofReal_one,norm_one];exact mo
  have e := eq (l+p)
  rw [add_sub_cancel_right] at e
  have u : s*B.coeff l = (c (l+p):ℂ) - B.coeff (l+p) - ∑ i ∈ S, B.coeff (l+p-i) := by
    rw [← e];ring
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le mo)
  change ‖s‖*‖B.coeff l‖ ≤ _
  rw [← norm_mul,u]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add digit (bd _))) tail).trans (by change M+M+S.card*M ≤ _; exact le_of_eq (by ring)))

end Data

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open Finset StripEstimate LaurentPolynomial
open scoped ComplexConjugate

theorem cost {P : (LaurentPolynomial ℂ)} {h : ℕ} (hc : P.coeff.support.card ≤ h)
    (bound : ∀ i ∈ P.coeff.support, ‖P.coeff i‖ ≤ h) :
    (∑ i ∈ P.coeff.support, ‖P.coeff i‖) ≤ (h:ℝ)^2 := by
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul,sq]
  gcongr

include reflectEq cutEq in
theorem symbols {S : Finset ℤ} {m D p : ℤ} {h : ℕ} {s : ℂ}
    (pp : 0 < p) (pm : 2*p < m) (last : D ∈ S) (least : ∀ i ∈ S, m ≤ i)
    (top : ∀ i ∈ S, i ≤ D) (size : S.card+2 ≤ h) (hs : ‖s‖ ≤ h) :
    ∃ F G : (LaurentPolynomial ℂ), G = T D*reflect F ∧ F.coeff.support.card ≤ h ∧
    (∑ j ∈ F.coeff.support, ‖F.coeff j‖) ≤ (h:ℝ)^2 ∧
    G.coeff.support.card ≤ h ∧ G.coeff 0 = 1 ∧
    (∀ j ∈ G.coeff.support, 0 ≤ j) ∧ (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ (h:ℝ)^2 ∧
    (∀ j ∈ G.coeff.support, 2*j < m → D-j ∈ S) ∧
    (∀ (B : (LaurentPolynomial ℂ)) n, (F*B).coeff n = B.coeff n+s*B.coeff (n-p)+(∑ i ∈ S, B.coeff (n-i))) ∧
    (∀ (Y : (LaurentPolynomial ℂ)), (∀ i < 0, Y.coeff i = 0) → ∀ n < m-p,
      (G*Y).coeff n = ∑ i ∈ S, Y.coeff (n-(D-i))) := by
  let A := insert 0 (insert p S)
  let V := A.image (fun i => D-i)
  let F := cut A (fun i => if i=p then s else 1)
  let G : (LaurentPolynomial ℂ) := T D*reflect F
  have mD := least _ last
  have pi : ∀ i ∈ S, i ≠ p := fun i hi => by have := least i hi;omega
  have pS : p ∉ S := fun x => pi p x rfl
  have zS : (0:ℤ) ∉ insert p S := by
    intro e
    rcases mem_insert.mp e with z|z
    · omega
    · have := least _ z;omega
  have sz : A.card ≤ h := by rw [show A=insert 0 (insert p S) from rfl,
    card_insert_of_notMem zS,card_insert_of_notMem pS];exact size
  have sf : F.coeff.support ⊆ A := cut_support cutEq _ _
  have cf := (card_le_card sf).trans sz
  have atf (i : ℤ) (hi : i ∈ A) : F.coeff i = if i=p then s else 1 := cut_inside cutEq hi
  have atg (j : ℤ) : G.coeff j = conj (F.coeff (D-j)) := by
    unfold G
    rw [coeff_shift,show j-D=-(D-j) by omega,reflect_at reflectEq]
  have rev (j : ℤ) (hj : j ∈ G.coeff.support) : D-j ∈ A := by
    apply sf
    rw [Finsupp.mem_support_iff]
    intro z
    apply Finsupp.mem_support_iff.mp hj
    rw [atg,z,map_zero]
  have sub : G.coeff.support ⊆ V :=
    fun j hj => mem_image.mpr ⟨D-j,rev j hj,by omega⟩
  have cg := (card_le_card sub).trans (card_image_le.trans sz)
  have bf (i : ℤ) (hi : i ∈ A) : ‖F.coeff i‖ ≤ h := by
    rw [atf i hi]
    split
    · exact hs
    · rw [norm_one];exact_mod_cast (by omega : 1 ≤ h)
  have sA (i : ℤ) (hi : i ∈ S) : i ∈ A := mem_insert_of_mem (mem_insert_of_mem hi)
  refine ⟨F,G,rfl,cf,cost cf (fun i hi => bf i (sf hi)),cg,?_,?_,
    cost cg (fun j hj => by rw [atg,RCLike.norm_conj];exact bf _ (rev j hj)),?_,?_,?_⟩
  · rw [atg,sub_zero,atf _ (sA _ last),if_neg (pi _ last),map_one]
  · intro j hj
    have h := rev j hj
    simp only [A,mem_insert] at h
    rcases h with u|u|u
    · omega
    · omega
    · have := top _ u;omega
  · intro j hj small
    have h := rev j hj
    simp only [A,mem_insert] at h
    rcases h with u|u|u <;> first | assumption | omega
  · intro B n
    rw [product_over A sf]
    unfold A
    rw [sum_insert zS,sum_insert pS,atf _ (mem_insert_self ..),if_neg pp.ne,one_mul,sub_zero,
      atf _ (mem_insert_of_mem (mem_insert_self ..)),if_pos rfl,← add_assoc]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [atf _ (sA i hi),if_neg (pi i hi),one_mul]
  · intro Y neg n hn
    have v (i : ℤ) (hi : i ∈ A) : G.coeff (D-i) = conj (if i=p then s else 1) := by
      rw [atg,sub_sub_cancel,atf i hi]
    rw [product_over V sub,sum_image (by intro i _ j _ e;dsimp at e;omega)]
    unfold A
    rw [sum_insert zS,sum_insert pS,neg (n-(D-0)) (by omega),neg (n-(D-p)) (by omega),
      mul_zero,mul_zero,zero_add,zero_add]
    apply sum_congr rfl
    intro i hi
    rw [v _ (sA i hi),if_neg (pi i hi),map_one,one_mul]

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open Finset StripEstimate LaurentPolynomial
namespace Data
variable {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ} (d : (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j))))
include d

theorem origin : c 0 = 1 := by
  have ⟨_, _, _, _, _, _, _, _, _, bStart, _, _⟩ := And.intro d.1 d.2
  exact Data.active d 0 (by simp [bStart])

theorem void (n : ℤ) (hn : n < 0) : c n = 0 := by
  have ⟨pPos, longGap, _, _, _, _, _, _, negB, _, bits, _⟩ := And.intro d.1 d.2
  have := longGap
  have := pPos
  rcases bits n with u|u
  · exact u
  have z := Data.early d _ (by omega) u
  rw [negB _ hn] at z
  exact (lt_irrefl _ z).elim

theorem forward (n : ℤ) (hn : n < m) (one : c (n-p) = 1) : c n = 1 := by
  have ⟨pPos, _, _, _, _, _, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  have := pPos
  exact Data.carries d _ (Data.early d _ (by omega) one)

theorem prepare {s : ℂ} (F B : (LaurentPolynomial ℂ)) (zero : ∀ i, b i = 0 → B.coeff i = 0)
    (prod : ∀ n, (F*B).coeff n = (c n:ℂ))
    (act : ∀ (Z : (LaurentPolynomial ℂ)) n, (F*Z).coeff n =
      Z.coeff n+s*Z.coeff (n-p)+(∑ i ∈ S, Z.coeff (n-i))) :
    ∃ Y : (LaurentPolynomial ℂ), (∀ n, (F*Y).coeff n = ((c n-c (n-p):ℝ):ℂ)) ∧
    (∀ n < 0, Y.coeff n = 0) ∧ (∀ n < m, c n = 0 → Y.coeff n = 0) ∧
    (∀ n < m, Y.coeff n+s*Y.coeff (n-p) = ((c n-c (n-p):ℝ):ℂ)) := by
  have ⟨pPos, longGap, _, minimal, tPos, _, _, nonnegB, _, _, _, _⟩ := And.intro d.1 d.2
  have pp := pPos
  have far := longGap
  let Y := B-T p*B
  have pr (n) : (F*Y).coeff n = ((c n-c (n-p):ℝ):ℂ) := by
    rw [show F*Y=F*B-T p*(F*B) by unfold Y;ring,AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply,coeff_shift,prod,prod,Complex.ofReal_sub]
  have z (n : ℤ) (hn : n < m) (e : c n = 0) : Y.coeff n = 0 := by
    have q := Data.low d n hn
    have a := mul_nonneg tPos.le (nonnegB (n-p))
    have bn : b n = 0 := by linarith only [q,a,e,nonnegB n]
    have bp : b (n-p) = 0 := by
      apply (mul_eq_zero.mp (show t*b (n-p) = 0 by linarith only [q,bn,e])).resolve_left tPos.ne'
    unfold Y
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_shift,zero _ bn,zero _ bp,sub_zero]
  have neg (n : ℤ) (h : n < 0) : Y.coeff n = 0 := z n (by omega) (Data.void d n h)
  refine ⟨Y,pr,neg,z,?_⟩
  intro n hn
  have e := pr n
  rw [act,sum_eq_zero (fun i hi => neg _ (sub_neg.mpr (hn.trans_le (minimal i hi)))),add_zero] at e
  exact e

variable {s : ℂ} {Y : (LaurentPolynomial ℂ)} (z : ∀ n < m, c n = 0 → Y.coeff n = 0)
    (eqn : ∀ n < m, Y.coeff n+s*Y.coeff (n-p) = ((c n-c (n-p):ℝ):ℂ))

include eqn in
theorem evolve (n : ℤ) (hn : n < m) (on : c (n-p) = 1) :
    Y.coeff n = -s*Y.coeff (n-p) := by
  have e := eqn n hn
  rw [Data.forward d _ hn on,on,sub_self,Complex.ofReal_zero] at e
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left e

include z eqn in
theorem first (n : ℤ) (hn : n < m) (off : c (n-p) = 0) : Y.coeff n = (c n:ℂ) := by
  have ⟨pPos, _, _, _, _, _, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  have := pPos
  have e := eqn n hn
  rwa [z _ (by omega) off,mul_zero,add_zero,off,sub_zero] at e

include weightEq z eqn in
theorem damping (r : ℝ) (hr : 1 ≤ r) (rs : r^p = ‖s‖) :
    (∀ n < m, ‖weight r n*Y.coeff n‖ ≤ 1) ∧
    (∀ k : ℤ, 0 ≤ k → k*p < m → ‖weight r (k*p)*Y.coeff (k*p)‖ = 1) := by
  have ⟨pPos, longGap, _, _, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  have pp := pPos
  have far := longGap
  have step (n : ℤ) (hn : n < m) (on : c (n-p) = 1) :
      ‖weight r n*Y.coeff n‖ = ‖weight r (n-p)*Y.coeff (n-p)‖ := by
    have rp := zero_lt_one.trans_le hr
    rw [Data.evolve d eqn _ hn on,weight_split weightEq hr n p,norm_mul,norm_mul,norm_mul,norm_neg,
      weight_norm weightEq hr,← rs,zpow_neg,norm_mul,mul_mul_mul_comm,inv_mul_cancel₀ (by positivity),one_mul]
  have aux : ∀ j : ℕ, ∀ n : ℤ, n < (j:ℤ) → n < m → ‖weight r n*Y.coeff n‖ ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro n nj hn
      rw [z _ hn (Data.void d n (by omega)),mul_zero,norm_zero];exact zero_le_one
    | succ j ih =>
      intro n nj hn
      rcases bits (n-p) with e|e
      · rw [Data.first d z eqn n hn e]
        rcases bits n with v|v
        · simp [v]
        · have np : 0 ≤ n := le_of_not_gt (by intro h;rw [Data.void d _ h] at v;exact zero_ne_one v)
          rw [v,Complex.ofReal_one,mul_one]
          exact weight_le weightEq hr np
      rw [step n hn e]
      exact ih _ (by omega) (by omega)
  refine ⟨fun n hn => aux (n.toNat+1) n (by omega) hn,?_⟩
  intro k kp km
  lift k to ℕ using kp
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at km ⊢
    rw [Data.first d z eqn _ km (Data.void d _ (by omega)),Data.origin d]
    simp [weightEq]
  | succ k ih =>
    have eq : (↑(k+1:ℕ):ℤ)*p-p=(k:ℤ)*p := by push_cast;ring
    have low : (k:ℤ)*p < m := by omega
    have one : c ((k:ℤ)*p) = 1 := Data.active d _ (Data.bottom d k low)
    rw [step _ km (by rw [eq];exact one),eq]
    exact ih low

end Data

end

section
variable {ball : Finset ℤ → ℕ → Finset ℤ} (ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)))
variable {mass : (LaurentPolynomial ℂ) → ℝ} (massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2)
variable {reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i))
variable {cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ)} (cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i)
variable {weight : ℝ → ℤ → ℂ} (weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ))
variable {damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j))

open Finset StripEstimate LaurentPolynomial
open scoped IntermediateField ComplexConjugate

include ballEq reflectEq in
theorem reflected_ceiling (h a : ℕ) (aeq : a+1=2*(h+2)) (H : ℝ) (hp : 0 < H) (B0 : ℝ)
    (beq : B0 = H^a*(2*((4*((h+2:ℕ):ℝ)+5)^h*((h+2:ℕ):ℝ)^(h+2)))/H) :
    0 < B0 ∧ ∀ (F G Y : (LaurentPolynomial ℂ)) (D : ℤ), G = T D*reflect F →
      F.coeff.support.card ≤ h → (∑ j ∈ F.coeff.support, ‖F.coeff j‖) ≤ H →
      (∀ i, ‖(F*Y).coeff i‖ ≤ 1) → ∀ n, ‖(G^a*Y).coeff n‖ ≤ B0 := by
  obtain ⟨hb,u⟩ := ceiling ballEq h a aeq H hp B0 beq
  refine ⟨hb,?_⟩
  rintro F G Y D rfl card mag small n
  have supp : (reflect F).coeff.support ⊆ ball F.coeff.support 1 := by
    intro i hi
    have x : -i ∈ F.coeff.support := by
      rw [Finsupp.mem_support_iff]
      intro neg
      have v := reflect_at reflectEq F (-i)
      rw [neg_neg,neg,map_zero] at v
      exact Finsupp.mem_support_iff.mp hi v
    simpa only [neg_neg] using ManyTerms.neg_mem ballEq (direction ballEq x)
  rw [mul_pow,T_pow,mul_assoc,coeff_shift]
  exact u _ _ _ _ card (fun _ hj => direction ballEq hj) supp
    (fun z hz => ⟨(ev_bound F z hz).trans mag,reflect_eval reflectEq F z hz⟩) small _

end

open scoped IntermediateField
theorem conjugates (h a : ℕ) (hh : 0 < h) (aeq : a+1=2*(h+2))
    (H B0 : ℝ) (n rad V N w : ℕ) (e A : ℝ)
    (heq : H = (h:ℝ)^2) (beq : B0 = H^a*(2*((4*((h+2:ℕ):ℝ)+5)^h*((h+2:ℕ):ℝ)^(h+2)))/H)
    (hn : ((2*(2*a*n)+1:ℕ):ℝ)^h < (1+1/(2*(H^a)^2))^n) (hrd : rad = 2*a*n)
    (he : e = 1/(2*((2*rad+1:ℕ):ℝ)^h)) (hv : V = 8*(h*rad+1))
    (ha : A = (((a+1:ℝ)*H^a+B0)/e)^(2*V)) (hw : max A 1 < 2^w) :
    let W := V+N*w
    ∀ {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ}, (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j))) →
    S.card+2 ≤ h → (∃ M : ℤ, ∀ n, M < n → b n = 0) → (W:ℤ)*p ≤ m →
    ∀ D ∈ S, (∀ i ∈ S, i ≤ D) → ∀ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ,
    let s := σ (IntermediateField.AdjoinSimple.gen ℚ t)
    ‖s‖^N < 2 ∧ ∃ F G Y : (LaurentPolynomial ℂ),
      (∀ j ∈ G.coeff.support, 0 ≤ j) ∧ (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ (h:ℝ)^2 ∧
      (∀ (Z : (LaurentPolynomial ℂ)) n, (F*Z).coeff n = Z.coeff n+s*Z.coeff (n-p)+(∑ i ∈ S, Z.coeff (n-i))) ∧
      (∀ (Z : (LaurentPolynomial ℂ)), (∀ i < 0, Z.coeff i = 0) → ∀ n < m-p,
        (G*Z).coeff n = ∑ i ∈ S, Z.coeff (n-(D-i))) ∧
      (∀ n, (F*Y).coeff n = ((c n-c (n-p):ℝ):ℂ)) ∧
      (∀ n < 0, Y.coeff n = 0) ∧ (∀ n < m, c n = 0 → Y.coeff n = 0) ∧
      (∀ n < m, Y.coeff n+s*Y.coeff (n-p) = ((c n-c (n-p):ℝ):ℂ)) ∧
      (∀ i, ‖(G^a*Y).coeff i‖ ≤ B0) := by
  let ball : Finset ℤ → ℕ → Finset ℤ := fun (S : Finset ℤ) (j : ℕ) =>
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ))
  have ballEq : ∀ (S : Finset ℤ) (j : ℕ), ball S j =
    (Fintype.piFinset (fun _ : S => Icc (-(j:ℤ)) (j:ℤ))).image
    (fun u : S → ℤ => ∑ i : S, u i * (i:ℤ)) := fun _ _ => rfl
  let mass : (LaurentPolynomial ℂ) → ℝ := fun (P : (LaurentPolynomial ℂ)) =>
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2
  have massEq : ∀ (P : (LaurentPolynomial ℂ)), mass P =
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2 := fun _ => rfl
  let reflect : (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ) := fun (P : (LaurentPolynomial ℂ)) =>
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i)
  have reflectEq : ∀ (P : (LaurentPolynomial ℂ)), reflect P =
    ∑ i ∈ P.coeff.support, C (conj (P.coeff i))*T (-i) := fun _ => rfl
  let cut : Finset ℤ → (ℤ → ℂ) → (LaurentPolynomial ℂ) := fun (D : Finset ℤ) (f : ℤ → ℂ) =>
    ∑ i ∈ D, C (f i) * T i
  have cutEq : ∀ (D : Finset ℤ) (f : ℤ → ℂ), cut D f =
    ∑ i ∈ D, C (f i) * T i := fun _ _ => rfl
  let weight : ℝ → ℤ → ℂ := fun (r : ℝ) (n : ℤ) =>
    ((r^(-n):ℝ):ℂ)
  have weightEq : ∀ (r : ℝ) (n : ℤ), weight r n =
    ((r^(-n):ℝ):ℂ) := fun _ _ => rfl
  let damp : ℝ → ℤ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ) := fun (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)) =>
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j)
  have dampEq : ∀ (r : ℝ) (m : ℤ) (Y : (LaurentPolynomial ℂ)), damp r m Y =
    cut (Y.coeff.support.filter (fun j => j < m)) (fun j => weight r j*Y.coeff j) := fun _ _ _ => rfl
  have hp : 0 < H := by rw [heq];positivity
  obtain ⟨_,ce⟩ := reflected_ceiling ballEq reflectEq h a aeq H hp B0 beq
  have bound := house ballEq massEq reflectEq cutEq weightEq dampEq h a H B0 hp n rad V e A hn hrd he hv ha
  let W := V+N*w
  obtain ⟨vw,rule⟩ := near N V A w hw
  subst H
  intro _ b c S m p t d size finite far D last top σ s
  have ⟨pPos, longGap, _, minimal, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  obtain ⟨B,b0,zero,eq⟩ := Data.embed d finite σ
  have hs : ‖s‖ ≤ h :=
    (Data.coarse d B b0 eq).trans (by exact_mod_cast size)
  obtain ⟨F,G,g,card,mag,cg,g0,pos,cost,short,act,low⟩ :=
    symbols reflectEq cutEq pPos longGap last minimal top size hs
  have prod (n) : (F*B).coeff n = (c n:ℂ) := by rw [act];exact eq n
  obtain ⟨Y,digit,neg,z,eqn⟩ := Data.prepare d F B zero prod act
  have limit : ∀ i, ‖(G^a*Y).coeff i‖ ≤ B0 := by
    refine ce F G Y D g card mag ?_
    intro i
    rw [digit]
    rcases bits i with u|u <;> rcases bits (i-p) with v|v <;> simp [u,v]
  refine ⟨?_,F,G,Y,pos,cost,act,low,digit,neg,z,eqn,limit⟩
  refine rule m p _ pPos far (norm_nonneg _) ?_
  intro r hr rs
  obtain ⟨hy,peak⟩ := Data.damping weightEq d z eqn r hr rs
  have vp : (V:ℤ)*p ≤ m :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast vw) pPos.le).trans far
  refine bound m p G Y r pPos vp hr cg g0 pos cost hy peak ?_ limit
  intro n nm ne j hj jn sm
  have jp := pos j hj
  have on := (bits n).resolve_left (fun off => ne (z n nm off))
  have yes := Data.early d n nm on
  have none := Data.separate d n nm yes.ne' (D-j) D (short j hj sm) last (by omega)
  rw [sub_sub_cancel] at none
  apply z _ (by omega)
  exact (bits _).resolve_right (fun e => (Data.early d _ (by omega) e).ne' none)

end ManyTerms

namespace ManyTerms
open LaurentPolynomial Finset StripEstimate
open scoped ComplexConjugate

section
open Finset StripEstimate LaurentPolynomial

theorem offsets (a : ℕ) {S : Finset ℤ} {D m p : ℤ} (mp : p < m)
    (last : D ∈ S) (top : ∀ i ∈ S, i ≤ D) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℤ), Fintype.card ι = S.card^a ∧
    (∀ i, 0 ≤ j i) ∧ (∃ i, j i = 0) ∧
    ∀ G Y : (LaurentPolynomial ℂ), (∀ (Z : (LaurentPolynomial ℂ)), (∀ i < 0, Z.coeff i = 0) → ∀ n < m-p,
      (G*Z).coeff n = ∑ i ∈ S, Z.coeff (n-(D-i))) →
    (∀ n < 0, Y.coeff n = 0) → ∀ n < m-p, (G^a*Y).coeff n = ∑ i, Y.coeff (n-j i) := by
  induction a with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 0,by simp,fun _ => le_rfl,⟨(),rfl⟩,?_⟩
    intro G Y _ _ n _
    simp
  | succ a ih =>
    obtain ⟨ι,fi,j,count,pos,⟨q,qz⟩,step⟩ := ih
    let f : S × ι → ℤ := fun u => D-u.1.val+j u.2
    refine ⟨S × ι,inferInstance,f,by simp [count,pow_succ'],?_,⟨(⟨D,last⟩,q),by simp [f,qz]⟩,?_⟩
    · intro i
      exact add_nonneg (sub_nonneg.mpr (top _ i.1.property)) (pos _)
    intro G Y low neg n hn
    have sub (i : ℤ) (hi : i < 0) : (G^a*Y).coeff i = 0 := by
      rw [step _ _ low neg _ (by omega)]
      apply sum_eq_zero
      intro l _
      exact neg _ (sub_neg.mpr (hi.trans_le (pos l)))
    rw [pow_succ',mul_assoc,low _ sub n hn,Fintype.sum_prod_type,← sum_attach]
    apply sum_congr rfl
    intro i _
    have hi := top _ i.property
    rw [step _ _ low neg _ (by omega)]
    apply sum_congr rfl
    intro u _
    simp [f,sub_sub]

theorem shifts (a : ℕ) {S : Finset ℤ} {D m p : ℤ} (mp : p < m)
    (last : D ∈ S) (top : ∀ i ∈ S, i ≤ D) (start : m ∈ S) (least : ∀ i ∈ S, m ≤ i) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℤ), Fintype.card ι = S.card^(a+1) ∧
    (∀ i, 0 ≤ j i) ∧ (∃ i, j i = 0) ∧
    ∀ G Y : (LaurentPolynomial ℂ), (∀ (Z : (LaurentPolynomial ℂ)), (∀ i < 0, Z.coeff i = 0) → ∀ n < m-p,
      (G*Z).coeff n = ∑ i ∈ S, Z.coeff (n-(D-i))) →
    (∀ n < 0, Y.coeff n = 0) → ∀ n < m-p,
      (∑ i ∈ S, (G^a*Y).coeff (m+n-i)) = ∑ i, Y.coeff (n-j i) := by
  obtain ⟨ι,fi,j,count,pos,⟨q,qz⟩,step⟩ := offsets a mp last top
  let f : S × ι → ℤ := fun u => u.1.val-m+j u.2
  refine ⟨S × ι,inferInstance,f,by simp [count,pow_succ'],?_,⟨(⟨m,start⟩,q),by simp [f,qz]⟩,?_⟩
  · intro i
    exact add_nonneg (sub_nonneg.mpr (least _ i.1.property)) (pos _)
  intro G Y low neg n hn
  rw [Fintype.sum_prod_type,← sum_attach]
  apply sum_congr rfl
  intro i _
  have hi := least _ i.property
  rw [step _ _ low neg _ (by omega)]
  apply sum_congr rfl
  intro u _
  unfold f
  dsimp only
  congr 1
  omega

end

section
open Finset StripEstimate LaurentPolynomial

theorem plateau {ι : Type} [Fintype ι] (A : ℕ → Finset ι) (N J : ℕ)
    (big : (Fintype.card ι+1)*J ≤ N) (h : ∀ u v : ℕ, u ≤ v → v ≤ N → A u ⊆ A v) :
    ∃ u : ℕ, u+J ≤ N ∧ A u = A (u+J) := by
  by_contra! bad
  have aux : ∀ k : ℕ, k*J ≤ N → k ≤ (A (k*J)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul]
      intro hn
      have e := h (k*J) (k*J+J) (by omega) hn
      have lt := card_lt_card (ssubset_of_subset_of_ne e (bad (k*J) hn))
      exact (ih (by omega)).trans_lt lt
  exact (Nat.not_succ_le_self _) ((aux _ big).trans (card_le_univ _))

namespace Data
variable {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ} (d : (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j))))
include d

theorem persistence (j : ℤ) (jp : 0 ≤ j) (u v : ℕ) (uv : u ≤ v) (vm : (v:ℤ)*p < m)
    (one : c ((u:ℤ)*p-j) = 1) : c ((v:ℤ)*p-j) = 1 := by
  have ⟨pPos, _, _, _, _, _, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  have := pPos
  induction v,uv using Nat.le_induction with
  | base => exact one
  | succ v _ ih =>
    apply Data.forward d _ (by omega)
    have a : (↑(v+1:ℕ):ℤ)*p-j-p=(v:ℤ)*p-j := by push_cast;ring
    rw [a]
    exact ih (by omega)

theorem phase (j : ℤ) (jp : 0 ≤ j) (k : ℕ) (km : (k:ℤ)*p < m)
    (one : c ((k:ℤ)*p-j) = 1) :
    ∃ l : ℕ, l ≤ k ∧ ∀ (s : ℂ) (Y : (LaurentPolynomial ℂ)),
    (∀ n < m, c n = 0 → Y.coeff n = 0) →
    (∀ n < m, Y.coeff n+s*Y.coeff (n-p) = ((c n-c (n-p):ℝ):ℂ)) →
    Y.coeff ((k:ℤ)*p-j) = (-s)^l := by
  have ⟨pPos, _, _, _, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  have pp := pPos
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro s Y z eqn
    rw [Data.first d z eqn _ (by omega) (Data.void d _ (by omega)),one,Complex.ofReal_one,pow_zero]
  | succ k ih =>
    have a : (↑(k+1:ℕ):ℤ)*p-j-p=(k:ℤ)*p-j := by push_cast;ring
    rcases bits ((k:ℤ)*p-j) with off|on
    · refine ⟨0,by omega,?_⟩
      intro s Y z eqn
      rw [Data.first d z eqn _ (by omega) (by rw [a,off]),one,Complex.ofReal_one,pow_zero]
    obtain ⟨l,lk,out⟩ := ih (by omega) on
    refine ⟨l+1,by omega,?_⟩
    intro s Y z eqn
    rw [Data.evolve d eqn _ (by omega) (by rw [a,on]),a,out s Y z eqn,pow_succ']

theorem constant_block {ι : Type} [Fintype ι] (j : ι → ℤ)
    (jp : ∀ i, 0 ≤ j i) (j0 : ∃ i, j i = 0) (N J : ℕ) (big : (Fintype.card ι+1)*J ≤ N)
    (far : (N:ℤ)*p < m) :
    ∃ (u : ℕ) (A : Finset ι) (f : ι → ℕ), u+J ≤ N ∧ A.Nonempty ∧ (∀ i ∈ A, f i ≤ N) ∧
    ∀ (s : ℂ) (Y : (LaurentPolynomial ℂ)),
    (∀ n < m, c n = 0 → Y.coeff n = 0) →
    (∀ n < m, Y.coeff n+s*Y.coeff (n-p) = ((c n-c (n-p):ℝ):ℂ)) →
    ∀ k : ℕ, u ≤ k → k ≤ u+J →
    (-s)^(u+J-k) * (∑ i, Y.coeff ((k:ℤ)*p-j i)) = ∑ i ∈ A, (-s)^(f i) := by
  have ⟨pPos, _, _, _, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  classical
  let B := fun k : ℕ => univ.filter (fun i => c ((k:ℤ)*p-j i) = 1)
  have mn (k : ℕ) (kn : k ≤ N) : (k:ℤ)*p < m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast kn) pPos.le) far
  have mem (k : ℕ) (i : ι) : i ∈ B k ↔ c ((k:ℤ)*p-j i) = 1 := by simp [B]
  have mono (u v : ℕ) (uv : u ≤ v) (vn : v ≤ N) : B u ⊆ B v := by
    intro i hi
    exact (mem _ _).mpr (Data.persistence d _ (jp i) u v uv (mn v vn) ((mem _ _).mp hi))
  obtain ⟨u,un,eq⟩ := plateau B N J big mono
  let v := u+J
  have vm := mn v un
  have phases := fun i (hi : i ∈ B v) => Data.phase d _ (jp i) v vm ((mem _ _).mp hi)
  choose! f hf out using phases
  have ne : (B v).Nonempty := by
    obtain ⟨q,qz⟩ := j0
    refine ⟨q,(mem _ _).mpr ?_⟩
    rw [qz,sub_zero]
    exact Data.active d _ (Data.bottom d _ vm)
  refine ⟨u,B v,f,un,ne,fun i hi => (hf i hi).trans un,?_⟩
  intro s Y z eqn k uk kv
  change k ≤ v at kv
  change (-s)^(v-k) * _ = _
  rw [Finset.mul_sum,← sum_subset (subset_univ (B v)) (f:=fun i => (-s)^(v-k)*Y.coeff ((k:ℤ)*p-j i)) ?_]
  · apply sum_congr rfl
    intro i hi
    have iu : i ∈ B u := by rw [eq];exact hi
    have ik : i ∈ B k := mono u k uk (kv.trans un) iu
    have q : ∀ w : ℕ, k ≤ w → w ≤ v →
        (-s)^(w-k)*Y.coeff ((k:ℤ)*p-j i) = Y.coeff ((w:ℤ)*p-j i) := by
      intro w kw
      induction w,kw using Nat.le_induction with
      | base => simp
      | succ w kw ih =>
        intro wv
        have wx := mn (w+1) (wv.trans un)
        have jp' := jp i
        have iw := (mem w i).mp (mono k w kw (by omega) ik)
        have a : (↑(w+1:ℕ):ℤ)*p-j i-p=(w:ℤ)*p-j i := by push_cast;ring
        rw [Data.evolve d eqn ((↑(w+1:ℕ):ℤ)*p-j i) (by omega) (by rw [a,iw]),a,
          show w+1-k=w-k+1 by omega,pow_succ',mul_assoc,ih (by omega)]
    rw [q v kv le_rfl,out i hi s Y z eqn]
  · intro i _ hi
    have ik : i ∉ B k := fun e => hi (mono k v kv un e)
    have off := (bits _).resolve_right (mt (mem _ _).mpr ik)
    have nm := mn k (kv.trans un)
    have jp' := jp i
    rw [z _ (by omega) off,mul_zero]

end Data

end

section
open Finset StripEstimate LaurentPolynomial

theorem small_power {s : ℂ} {N k : ℕ} (near : ‖s‖^N < 2) (kn : k ≤ N) :
    ‖(-s)^k‖ ≤ 2 := by
  rw [norm_pow,norm_neg]
  rcases le_total 1 ‖s‖ with a|a
  · exact (pow_le_pow_right₀ a kn).trans near.le
  exact (pow_le_one₀ (norm_nonneg _) a).trans (by norm_num)

theorem digits {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ}
    (d : (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j)))) {G Z : (LaurentPolynomial ℂ)} {s : ℂ} {H : ℝ}
    (hh : 0 ≤ H) (pos : ∀ j ∈ G.coeff.support, 0 ≤ j)
    (cost : (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H)
    (digit : ∀ n, Z.coeff n = ((c n-c (n-p):ℝ):ℂ))
    {N u J : ℕ} (un : u+J ≤ N) (mn : (N:ℤ)*p < m) (near : ‖s‖^N < 2)
    (a : ℕ) (i : ℤ) (hi : i ≤ m) :
    ‖∑ k ∈ range J, (-s)^(J-(k+1))*(G^a*Z).coeff (i+(↑(u+k+1:ℕ):ℤ)*p)‖ ≤ H^a*2 := by
  have ⟨pPos, _, _, _, _, _, _, _, _, _, bits, _⟩ := And.intro d.1 d.2
  induction a generalizing i with
  | zero =>
    simp only [pow_zero,one_mul]
    let g := fun k : ℕ => c (i+(↑(u+k:ℕ):ℤ)*p)
    have sum : (∑ k ∈ range J, (g (k+1)-g k)) ≤ 1 := by
      rw [sum_range_sub]
      have z : 0 ≤ g 0 := by
        unfold g
        rcases bits (i+(↑(u+0:ℕ):ℤ)*p) with e|e <;> simp only [e] <;> norm_num
      exact (sub_le_self _ z).trans (Data.upper d _)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (show (2:ℝ)*(∑ k ∈ range J, (g (k+1)-g k)) ≤ 2 by linarith)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    have kj := mem_range.mp hk
    have km : (↑(u+k+1:ℕ):ℤ)*p < m := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : u+k+1 ≤ N)) pPos.le) mn
    have mon := Data.mono d (i+(↑(u+k+1:ℕ):ℤ)*p) (by omega)
    rw [norm_mul,digit,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr mon)]
    apply (mul_le_mul_of_nonneg_right (small_power near (show J-(k+1) ≤ N by omega))
      (sub_nonneg.mpr mon)).trans
    unfold g
    rw [← Nat.add_assoc,show i+(↑(u+k+1:ℕ):ℤ)*p-p=i+(↑(u+k:ℕ):ℤ)*p by push_cast;ring]
  | succ a ih =>
    have eq : (∑ k ∈ range J, (-s)^(J-(k+1))*(G^(a+1)*Z).coeff (i+(↑(u+k+1:ℕ):ℤ)*p)) =
        ∑ j ∈ G.coeff.support, G.coeff j *
        (∑ k ∈ range J, (-s)^(J-(k+1))*(G^a*Z).coeff (i-j+(↑(u+k+1:ℕ):ℤ)*p)) := by
      simp only [pow_succ' G,mul_assoc G,product_coeff G,Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      rw [add_sub_right_comm,mul_left_comm]
    rw [eq,pow_succ',mul_assoc]
    apply sum_majorant _ (by positivity) cost
    intro j hj
    rw [norm_mul]
    have := pos j hj
    exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (norm_nonneg _)

end

section
open Finset StripEstimate LaurentPolynomial

theorem telescope_block {s Q : ℂ} {J N : ℕ} {B0 H : ℝ}
    (jn : J ≤ N) (small : ‖s‖^N < 2) (large : 1 ≤ ‖Q‖)
    (A Z : ℕ → ℂ) (bound : ∀ k, ‖A k‖ ≤ B0)
    (eq : ∀ k < J, (-s)^(J-(k+1)) * Z k =
      (-s)^(J-(k+1))*(A (k+1)+s*A k)+Q)
    (digit : ‖∑ k ∈ range J, (-s)^(J-(k+1))*Z k‖ ≤ H) :
    (J:ℝ) ≤ H + 3*B0 := by
  let g := fun k => (-s)^(J-k)*A k
  have e : (∑ k ∈ range J, (-s)^(J-(k+1))*Z k) = g J-g 0+(J:ℂ)*Q := by
    have u : (∑ k ∈ range J, (-s)^(J-(k+1))*Z k) = ∑ k ∈ range J, ((g (k+1)-g k)+Q) := by
      apply sum_congr rfl
      intro k hk
      have kj := mem_range.mp hk
      rw [eq _ kj]
      unfold g
      rw [show J-k=J-(k+1)+1 by omega,pow_succ]
      ring
    rw [u,sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
  have p : ‖g J‖ ≤ B0 := by simpa [g] using bound J
  have q : ‖g 0‖ ≤ 2*B0 := by
    unfold g
    rw [tsub_zero,norm_mul]
    exact mul_le_mul (small_power small jn) (bound 0) (norm_nonneg _) (by norm_num)
  have large' : (J:ℝ) ≤ ‖(J:ℂ)*Q‖ := by
    rw [norm_mul,Complex.norm_natCast]
    exact le_mul_of_one_le_right (by positivity) large
  rw [e] at digit
  have r := norm_sub_le (g J-g 0+(J:ℂ)*Q) (g J-g 0)
  rw [add_sub_cancel_left] at r
  linarith only [large',r,norm_sub_le (g J) (g 0),p,q,digit]

theorem final_estimate {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ}
    (d : (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j)))) {F G Y : (LaurentPolynomial ℂ)} {s Q : ℂ} {H B0 : ℝ}
    (hh : 0 ≤ H) (pos : ∀ j ∈ G.coeff.support, 0 ≤ j)
    (cost : (∑ j ∈ G.coeff.support, ‖G.coeff j‖) ≤ H)
    (act : ∀ (Z : (LaurentPolynomial ℂ)) n, (F*Z).coeff n = Z.coeff n+s*Z.coeff (n-p)+(∑ i ∈ S, Z.coeff (n-i)))
    (digit : ∀ n, (F*Y).coeff n = ((c n-c (n-p):ℝ):ℂ))
    {N u J a : ℕ} (un : u+J ≤ N) (mn : (N:ℤ)*p < m) (small : ‖s‖^N < 2)
    (limit : ∀ i, ‖(G^a*Y).coeff i‖ ≤ B0) (large : 1 ≤ ‖Q‖)
    (freeze : ∀ k : ℕ, u ≤ k → k ≤ u+J →
      (-s)^(u+J-k)*(∑ i ∈ S, (G^a*Y).coeff (m+(k:ℤ)*p-i)) = Q) :
    (J:ℝ) ≤ H^a*2 + 3*B0 := by
  let A := fun k : ℕ => (G^a*Y).coeff (m+(↑(u+k:ℕ):ℤ)*p)
  let Z := fun k : ℕ => (G^a*(F*Y)).coeff (m+(↑(u+k+1:ℕ):ℤ)*p)
  refine telescope_block (J:=J) (by omega) small large A Z (fun k => limit _) ?_
    (digits d hh pos cost digit un mn small a m le_rfl)
  intro k hk
  unfold Z A
  have e := freeze (u+k+1) (by omega) (by omega)
  rw [show u+J-(u+k+1)=J-(k+1) by omega] at e
  rw [mul_left_comm (G^a) F Y,act,mul_add,e,
    show m+(↑(u+k+1:ℕ):ℤ)*p-p=m+(↑(u+k:ℕ):ℤ)*p by push_cast;ring,← Nat.add_assoc]

end

section
open Finset StripEstimate LaurentPolynomial
open scoped IntermediateField

theorem sequence_bound (h : ℕ) (hh : 0 < h) (a : ℕ) (aeq : a+1=2*(h+2))
    (H B0 : ℝ) (J n rad V w : ℕ) (e A : ℝ)
    (heq : H = (h:ℝ)^2) (beq : B0 = H^a*(2*((4*((h+2:ℕ):ℝ)+5)^h*((h+2:ℕ):ℝ)^(h+2)))/H)
    (hJ : H^a*2+3*B0 < J) (hn : ((2*(2*a*n)+1:ℕ):ℝ)^h < (1+1/(2*(H^a)^2))^n)
    (hrd : rad = 2*a*n) (he : e = 1/(2*((2*rad+1:ℕ):ℝ)^h)) (hv : V = 8*(h*rad+1))
    (ha : A = (((a+1:ℝ)*H^a+B0)/e)^(2*V)) (hw : max A 1 < 2^w) :
    let N := (h^(a+1)+1)*J
    let C0 := V+N*w+N+2
    2 ≤ C0 ∧ ∀ {b c : ℤ → ℝ} {S : Finset ℤ} {m p : ℤ} {t : ℝ},
    (0 < p ∧ 2*p < m ∧ m ∈ S ∧ (∀ i ∈ S, m ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-p) + ∑ j ∈ S, b (i-j))) → S.card+2 ≤ h → IsIntegral ℤ t →
    (∃ M : ℤ, ∀ n, M < n → b n = 0) → m ≤ (C0:ℤ)*p := by
  let N := (h^(a+1)+1)*J
  let W := V+N*w
  subst H
  refine ⟨by omega,?_⟩
  intro b c S m p t d size integral finite
  have ⟨pPos, longGap, mStart, minimal, tPos, _, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  by_contra! far
  change (↑(W+N+2:ℕ):ℤ)*p < m at far
  have pp := pPos
  have mp := longGap
  have sh : (S.card:ℕ) ≤ h := by omega
  have wp : (W:ℤ)*p ≤ m := le_trans
    (mul_le_mul_of_nonneg_right (by push_cast;omega) pp.le) far.le
  have np : (N:ℤ)*p < m-p := by
    have e : (↑(N+1:ℕ):ℤ)*p < m := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by push_cast;omega) pp.le) far
    rw [Nat.cast_succ,add_mul,one_mul] at e
    omega
  obtain ⟨D,last,top⟩ := S.exists_max_image id ⟨m,mStart⟩
  have maxD : ∀ i ∈ S, i ≤ D := top
  have all' := conjugates h a hh aeq _ B0 n rad V N w e A rfl beq hn hrd he hv ha hw d size finite wp D last maxD
  obtain ⟨ι,fi,j,count,jp,j0,representation⟩ :=
    shifts a (by omega : p < m) last maxD mStart minimal
  have big : (Fintype.card ι+1)*J ≤ N := by
    rw [count]
    unfold N
    gcongr
  obtain ⟨u,A,f,un,ne,bound,freeze⟩ :=
    Data.constant_block d j jp j0 N J big (by omega)
  obtain ⟨σ,large⟩ := big_value A ne f bound integral tPos (Data.half d) (fun σ => (all' σ).1)
  obtain ⟨small,F,G,Y,pos,cost,act,low,digit,neg,z,eqn,limit⟩ := all' σ
  refine (not_le_of_gt hJ) (final_estimate d (by positivity) pos cost act digit
    un (by omega) small limit large ?_)
  intro k uk kv
  have kp : (k:ℤ)*p < m-p := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (kv.trans un)) pp.le) np
  rw [representation G Y low neg _ kp]
  exact freeze _ _ z eqn k uk kv

end

section
open Polynomial Finset

private theorem integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have liftsZ : P * Q ∈ lifts (algebraMap ℤ ℝ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases binary i with e|e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp liftsZ
  have rm : R.Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff.mpr (by rw [hR];exact hp.mul hq)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ rm hp _ n
  rw [hR]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1018-L1034 (via LTS Wiki)
private theorem irr_of_integral {t : ℝ} (pos : 0 < t) (small : t < 1)
    (integ : IsIntegral ℤ t) : Irrational t := by
  rintro ⟨q,hq⟩
  let emb : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have z : IsIntegral ℤ (emb q) := by
    change IsIntegral ℤ (q:ℝ)
    rwa [hq]
  have iq := (isIntegral_algHom_iff emb (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp z
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change (i:ℚ) = q at hi
  have e : (i:ℝ) = t := by rw [← hq, ← hi];simp
  rw [← e] at pos small
  have x : 0 < i := by exact_mod_cast pos
  have y : i < 1 := by exact_mod_cast small
  omega

private theorem leading {S : Finset ℕ} {m p : ℕ} (pp : 0 < p) (pm : p < m)
    (start : m ∈ S) (least : ∀ i ∈ S, m ≤ i) (t : ℝ) :
    let P : ℝ[X] := 1+Polynomial.C t*X^p+∑ i ∈ S, X^i
    P.Monic ∧ P.coeff p = t := by
  obtain ⟨D,mem,top⟩ := S.exists_max_image id ⟨m,start⟩
  have maxD : ∀ i ∈ S, i ≤ D := top
  have pd := pm.trans_le (least D mem)
  have form (i : ℕ) : (∑ j ∈ S, (X:ℝ[X])^j).coeff i = if i ∈ S then 1 else 0 := by
    simp only [finsetSum_coeff,coeff_X_pow,Finset.sum_ite_eq]
  constructor
  · apply monic_of_natDegree_le_of_coeff_eq_one D
    · apply natDegree_add_le _ _ |>.trans
      apply max_le
      · apply natDegree_add_le _ _ |>.trans
        simp only [natDegree_one,zero_le,max_eq_right]
        exact (natDegree_C_mul_le _ _).trans (by simpa using pd.le)
      · exact natDegree_sum_le_of_forall_le _ _ (fun i hi => by simpa using maxD i hi)
    · simp [coeff_one,coeff_X_pow,form,mem,pd.ne',show D ≠ 0 by omega]
  · have pe : p ∉ S := fun hp => (not_le_of_gt pm) (least _ hp)
    simp [coeff_one,coeff_X_pow,form,pe,pp.ne']

private theorem rows (Q : ℝ[X]) (S : Finset ℕ) (p u : ℕ) (t : ℝ)
    (below : ∀ k < u, Q.coeff k = 0)
    (binary : ∀ k, ((1+Polynomial.C t*X^p+(∑ i ∈ S, X^i))*Q).coeff k = 0 ∨
      ((1+Polynomial.C t*X^p+(∑ i ∈ S, X^i))*Q).coeff k = 1) (n : ℤ) :
    let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff (u+i.toNat)
    let A := S.image (fun i : ℕ => (i:ℤ))
    let z := b n+t*b (n-p)+∑ j ∈ A, b (n-j)
    z = 0 ∨ z = 1 := by
  let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff (u+i.toNat)
  let A := S.image (fun i : ℕ => (i:ℤ))
  change b n+t*b (n-p)+(∑ j ∈ A, b (n-j)) = 0 ∨ b n+t*b (n-p)+(∑ j ∈ A, b (n-j)) = 1
  by_cases neg : n < 0
  · left
    have z (i : ℤ) (hi : i < 0) : b i = 0 := if_pos hi
    have all : ∀ i ∈ A, b (n-i) = 0 := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact z _ (by omega)
    rw [sum_eq_zero all,z n neg,z (n-p) (by omega)]
    ring
  have formula (i : ℕ) : (X^i*Q).coeff (u+n.toNat) = b (n-(i:ℤ)) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | apply below;omega | congr 1;omega
  have z : Q.coeff (u+n.toNat) = b n := (if_neg neg).symm
  have e := binary (u+n.toNat)
  simp only [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,Finset.sum_mul,
    finsetSum_coeff,formula,z] at e
  unfold A
  rw [sum_image (by intro i _ j _ h;exact Int.ofNat_injective h)]
  exact e

/-- For a fixed number of unit coefficients a single fractional term cannot
lie arbitrarily near the left end of the first gap. No restrictions are
imposed on the other gaps, on the degree of the nonnegative cofactor, or
on the algebraic degree of the fractional coefficient. -/
theorem gap_bound (h0 : ℕ) (S : Finset ℕ) (m p : ℕ) (t : ℝ) (Q : ℝ[X])
    (size : S.card ≤ h0) (start : m ∈ S) (least : ∀ i ∈ S, m ≤ i)
    (pp : 0 < p) (lo : 0 < t) (hi : t < 1)
    (q : Q ≠ 0) (nn : ∀ n, 0 ≤ Q.coeff n)
    (binary : ∀ n, ((1+Polynomial.C t*X^p+(∑ i ∈ S, X^i))*Q).coeff n = 0 ∨
      ((1+Polynomial.C t*X^p+(∑ i ∈ S, X^i))*Q).coeff n = 1) :
    let h := h0+2
    let a := 2*h+3
    let H := (h:ℝ)^2
    let B0 := H^a*(2*((4*((h+2:ℕ):ℝ)+5)^h*((h+2:ℕ):ℝ)^(h+2)))/H
    ∀ J n w : ℕ, H^a*2+3*B0 < J →
    ((2*(2*a*n)+1:ℕ):ℝ)^h < (1+1/(2*(H^a)^2))^n →
    let N := (h^(a+1)+1)*J
    let rad := 2*a*n
    let e := 1/(2*((2*rad+1:ℕ):ℝ)^h)
    let V := 8*(h*rad+1)
    let A := (((a+1:ℝ)*H^a+B0)/e)^(2*V)
    max A 1 < 2^w → m ≤ (V+N*w+N+2)*p := by
  intro h a H B0 J n w hJ hn N rad e V A hw
  have hh : 0 < h := by unfold h;omega
  obtain ⟨ct,bound⟩ := sequence_bound h hh a (by unfold a;omega) H B0 J n rad V w e A
    rfl rfl hJ hn rfl rfl rfl rfl hw
  let C0 := V+N*w+N+2
  change 2 ≤ C0 at ct
  change m ≤ C0*p
  by_contra! far
  have mf := lt_of_le_of_lt (Nat.mul_le_mul_right p ct) far
  have pm : p < m := by omega
  let P : ℝ[X] := 1+Polynomial.C t*X^p+∑ i ∈ S, X^i
  obtain ⟨hp,atp⟩ := leading pp pm start least t
  have hq : Q.Monic := by
    have z : (P*Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (mul_ne_zero hp.ne_zero q)
    have y : (P*Q).leadingCoeff = 1 := (binary (P*Q).natDegree).resolve_left z
    rw [leadingCoeff_mul,hp.leadingCoeff,one_mul] at y
    exact y
  have it := integral hp hq binary p
  rw [atp] at it
  have strict : 2*t ≠ 1 := by
    intro e
    apply (irr_of_integral lo hi it).ne_rat (1/2)
    push_cast
    linarith
  have qn : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using q)
  let u := Q.support.min' qn
  have mem : u ∈ Q.support := min'_mem _ _
  have below (k) (ku : k < u) : Q.coeff k = 0 := by
    by_contra z
    exact (not_le_of_gt ku) (min'_le _ _ (Polynomial.mem_support_iff.mpr z))
  let b : ℤ → ℝ := fun n => if n < 0 then 0 else Q.coeff (u+n.toNat)
  let I := S.image (fun i : ℕ => (i:ℤ))
  let c := fun n => b n+t*b (n-p)+∑ j ∈ I, b (n-j)
  have pos : 0 < (p:ℤ) := by omega
  have gap : 2*(p:ℤ) < m := by omega
  have first : (m:ℤ) ∈ I := mem_image_of_mem _ start
  have minA : ∀ i ∈ I, (m:ℤ) ≤ i := by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    exact_mod_cast least _ hj
  have nonneg : ∀ n, 0 ≤ b n := by
    intro n;unfold b;split
    · exact le_rfl
    · exact nn _
  have neg : ∀ n, n < 0 → b n = 0 := fun n i => if_pos i
  have bit (n) : c n = 0 ∨ c n = 1 := rows Q S p u t below binary n
  have init : b 0 = 1 := by
    have e := bit 0
    have k : ∀ i ∈ I, b (0-i) = 0 := fun i hi' => neg _ (by have := minA _ hi';omega)
    unfold c at e
    rw [sum_eq_zero k,neg (0-p) (by omega),mul_zero,add_zero,add_zero] at e
    exact e.resolve_left (by simpa [b] using Polynomial.mem_support_iff.mp mem)
  have finite : ∃ M : ℤ, ∀ n, M < n → b n = 0 := by
    refine ⟨Q.natDegree, ?_⟩
    intro i hi'
    have h0 : ¬ i < 0 := by omega
    simp only [b,h0,if_false]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have d : (0 < (p:ℤ) ∧ 2*(p:ℤ) < (m:ℤ) ∧ (m:ℤ) ∈ I ∧ (∀ i ∈ I, (m:ℤ) ≤ i) ∧
    0 < t ∧ t < 1 ∧ 2*t ≠ 1 ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, i < 0 → b i = 0) ∧
    b 0 = 1 ∧ (∀ i, c i = 0 ∨ c i = 1) ∧
    (∀ i, c i = b i + t*b (i-(p:ℤ)) + ∑ j ∈ I, b (i-j))) :=
    ⟨pos,gap,first,minA,lo,hi,strict,nonneg,neg,init,bit,fun _ => rfl⟩
  have sa : I.card ≤ h0 := card_image_le.trans size
  have le := bound (S:=I) d (by unfold h;omega) it finite
  change (m:ℤ) ≤ (C0:ℤ)*p at le
  exact (not_le_of_gt far) (by exact_mod_cast le)

end

end ManyTerms

namespace StripEstimate
open NumberField
open scoped NumberField

/-- The nonzero integral norm compensates for an embedding strictly inside the unit disk. -/
theorem exists_large_embedding {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) (hne : x ≠ 0) (ι : K →ₐ[ℚ] ℂ) (hi : ‖ι x‖ < 1) :
    ∃ σ : K →ₐ[ℚ] ℂ, 1 < ‖σ x‖ := by
  classical
  by_contra! h
  let z : 𝓞 K := ⟨x, hx⟩
  have hz : z ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have hnorm : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
    change (1 : ℝ) ≤ |(Algebra.norm ℚ (z : K) : ℝ)|
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hz)
  have hprod : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖) < 1 := by
    calc
      _ < ∏ _ : K →ₐ[ℚ] ℂ, (1 : ℝ) := Finset.prod_lt_prod
        (fun σ _ => norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr hne))
        (fun σ _ => h σ) ⟨ι, Finset.mem_univ _, hi⟩
      _ = 1 := by simp
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast,
    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs] at hprod
  exact (not_lt_of_ge hnorm) hprod

end StripEstimate

namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate

theorem decreasing {u : ℝ} (hu : 0 < u) (top : u ≤ 1) {i j : ℤ} (le : i ≤ j) :
    u ^ j ≤ u ^ i := by
  have a : u ^ (j-i) ≤ 1 := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr le),zpow_natCast]
    exact pow_le_one₀ hu.le top
  rw [show j = j-i+i by omega, zpow_add₀ hu.ne']
  exact mul_le_of_le_one_left (by positivity) a

theorem periodic_max {m : ℤ} (hm : 0 < m) (f : ℤ → ℝ) (period : Function.Periodic f m) :
    ∃ n : ℤ, ∀ j, f j ≤ f n := by
  obtain ⟨n,_,top⟩ := (Ico 0 m).exists_max_image f ⟨0,mem_Ico.mpr ⟨le_rfl,hm⟩⟩
  refine ⟨n,fun j => ?_⟩
  have e := period.zsmul (j/m) (j%m)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm (j/m),Int.emod_add_mul_ediv] at e
  rw [e]
  exact top _ (mem_Ico.mpr ⟨Int.emod_nonneg j hm.ne',Int.emod_lt_of_pos _ hm⟩)

theorem columns {m : ℤ} (mp : 0 < m) (u : ℝ) (b : ℤ → ℂ)
    (neg : ∀ i < 0, b i = 0) (M : ℤ) (fin : ∀ i > M, b i = 0) :
    ∃ B : ℤ → (LaurentPolynomial ℂ), ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m) := by
  let g (n i : ℤ) := ((u^(n+i*m):ℝ):ℂ) * b (n+i*m)
  refine ⟨fun n => ∑ i ∈ Icc (-|n|) (|M|+|n|), C (g n i)*T i, ?_⟩
  intro n i
  change (∑ j ∈ Icc (-|n|) (|M|+|n|), C (g n j)*T j).coeff i = g n i
  simp only [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_ite_eq']
  split
  · rfl
  · next h =>
    rw [mem_Icc] at h
    have h1 := le_abs_self n
    have h2 := neg_le_abs n
    have h3 := abs_nonneg n
    have h4 := le_abs_self M
    have h5 := abs_nonneg M
    unfold g
    by_cases f : i < -|n|
    · have z := mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ m by omega) (show i ≤ 0 by omega)
      rw [neg _ (by omega),mul_zero]
    · have z := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m by omega) (show 0 ≤ i by omega)
      rw [fin _ (by omega),mul_zero]

variable {u : ℝ} {m : ℤ} {b : ℤ → ℂ} {B : ℤ → (LaurentPolynomial ℂ)}

theorem Cols.shift (bcol : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m)) (n : ℤ) : B (n+m) = T (-1)*B n := by
  ext i
  rw [coeff_shift,bcol,bcol,show n+m+i*m=n+(i- -1)*m by ring]

theorem Cols.horizontal (bcol : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m)) (hu : 0 < u) (p : ℤ) :
    ∀ n i, ((fun n => B n-C ((u^p:ℝ):ℂ)*B (n-p)) n).coeff i = ((u^(n+i*m):ℝ):ℂ)*(fun i => b i-b (i-p)) (n+i*m) := by
  intro n i
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,bcol,bcol,
    show n-p+i*m=n+i*m-p by omega,← mul_assoc,← Complex.ofReal_mul,
    ← zpow_add₀ hu.ne',show p+(n+i*m-p)=n+i*m by omega,mul_sub]

end ThreeUnits

/- Estimates for a progression of arbitrary length. We take the column radius
so that a full block has weight 13/20. A run of ones contains a full block. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open ThreeUnits in
theorem packed {u : ℝ} (hu : 0 < u) (top : u ≤ 1) {m r : ℤ}
    (scale : u^(r*m)=(13/20:ℝ)) (s : Finset ℤ) (f : ℤ → ℤ) (a : ℤ)
    (low : ∀ i ∈ s, a ≤ f i)
    (space : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + r*m ≤ f j) :
    (∑ i ∈ s, u^(f i)) ≤ u^a / (1-(13/20:ℝ)) := by
  have den : 0 < 1-(13/20:ℝ) := by norm_num
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      positivity
    let i := s.min' h
    have mem : i ∈ s := min'_mem s h
    have next (j : ℤ) (hj : j ∈ s.erase i) : f i + r*m ≤ f j := by
      obtain ⟨ne,jm⟩ := mem_erase.mp hj
      exact space _ mem j jm (lt_of_le_of_ne (min'_le s j jm) ne.symm)
    have xs := ih _ (erase_ssubset mem) (f i + r*m) next
      (fun l hl j hj => space l (mem_of_mem_erase hl) j (mem_of_mem_erase hj))
    rw [zpow_add₀ hu.ne',scale] at xs
    rw [← add_sum_erase s _ mem]
    refine (add_le_add_right xs _).trans ?_
    have hle := decreasing hu top (low i mem)
    rw [le_div_iff₀ den,add_mul,div_mul_cancel₀ _ den.ne']
    linarith only [hle]

variable {c : ℤ → ℝ} {m r : ℤ} (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < r → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ r → c (n-i*m) = 1)))
include d

theorem spacing {a b i j n : ℤ} (eq : c a = c b) (xa : c a ≠ c (a-m)) (xb : c b ≠ c (b-m))
    (ia : a=n+i*m) (jb : b=n+j*m) (lt : i < j) : a+r*m ≤ b := by
  by_cases h : i+r ≤ j
  · rw [ia,jb,add_assoc,← add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h d.1.le) _
  exfalso
  rcases d.2.2.1 a with e|e
  · have z := eq.symm.trans e
    have q := (d.2.2.1 _).resolve_left (fun t => xb (z.trans t.symm))
    have y := d.2.2.2.2 _ z q (j-i) (by omega) (by omega)
    rw [show b-(j-i)*m=a by rw [ia,jb];ring,e] at y
    exact zero_ne_one y
  · have q := (d.2.2.1 _).resolve_right (fun t => xa (e.trans t.symm))
    have y := d.2.2.2.1 _ e q (j-i-1) (by omega) (by omega)
    rw [show a+(j-i-1)*m=b-m by rw [ia,jb];ring] at y
    exact xb ((eq.symm.trans e).trans y.symm)

theorem cost (hr : 0 < r) (n : ℤ) {u : ℝ} (hu : 0 < u) (top : u ≤ 1) (scale : u^(r*m)=(13/20:ℝ))
    (s : Finset ℤ) (active : ∀ i ∈ s, c (n+i*m) ≠ c (n+i*m-m)) :
    (∑ i ∈ s, u^(n+i*m)) ≤ (66/7:ℝ)/2 := by
  classical
  let f := fun i : ℤ => n+i*m
  let P := fun i : ℤ => c (f i) = 1
  have low (i) (h : c (f i) = 1) : 0 ≤ f i := by
    by_contra! neg
    exact zero_ne_one ((d.2.1 _ neg).symm.trans h)
  have rise := packed hu top scale (s.filter P) f 0
    (fun i h => low i (mem_filter.mp h).2) (by
      intro i hi j hj lt
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨e,g⟩ := mem_filter.mp hj
      exact (spacing d) (b.trans g.symm) (active i a) (active j e) rfl rfl lt)
  let S := s.filter (fun i => ¬ P i)
  have fall (i) (h : i ∈ S) : c (f i) = 0 :=
    (d.2.2.1 _).resolve_right (mem_filter.mp h).2
  have later (i) (h : i ∈ S) : r*m ≤ f i := by
    have eq : c (f i-m) = 1 := (d.2.2.1 _).resolve_left
      (fun z => active i (mem_filter.mp h).1 ((fall i h).trans z.symm))
    have x := d.2.2.2.2 _ (fall i h) eq r hr le_rfl
    by_contra! neg
    exact zero_ne_one ((d.2.1 _ (show f i-r*m<0 by omega)).symm.trans x)
  have ends := packed hu top scale S f (r*m) later (by
    intro i hi j hj lt
    exact (spacing d) ((fall i hi).trans (fall j hj).symm)
      (active i (mem_filter.mp hi).1) (active j (mem_filter.mp hj).1) rfl rfl lt)
  have both := add_le_add rise ends
  unfold S at both
  rw [sum_filter_add_sum_filter_not,zpow_zero,scale] at both
  refine both.trans ?_
  norm_num

theorem eval_cost (hr : 0 < r) (n : ℤ) {u : ℝ} (hu : 0 < u) (top : u ≤ 1) (scale : u^(r*m)=(13/20:ℝ))
    (P : (LaurentPolynomial ℂ)) (hp : ∀ i : ℤ, P.coeff i =
        ((u^(n+i*m):ℝ):ℂ) * ((c (n+i*m)-c (n+i*m-m):ℝ):ℂ))
    (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) : ‖eval₂ (RingHom.id ℂ) z P‖ ≤ (66/7:ℝ)/2 := by
  have act (i : ℤ) (hi : i ∈ P.coeff.support) : c (n+i*m) ≠ c (n+i*m-m) := by
    intro e
    apply Finsupp.mem_support_iff.mp hi
    rw [hp,e,sub_self,Complex.ofReal_zero,mul_zero]
  rw [expand]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans ((cost d) hr n hu top scale _ act))
  intro i _
  rw [norm_mul,norm_zpow,hz,one_zpow,mul_one,hp,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^(n+i*m))]
  apply mul_le_of_le_one_right (by positivity)
  rcases d.2.2.1 (n+i*m) with h|h <;> rcases d.2.2.1 (n+i*m-m) with g|g <;> norm_num [h,g]

end WideStrip

/- A filter supported at the five shifts 0, r-1, r, r+1 and 2r. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem peak {A w : ℂ} {m p : ℤ} (hm : 0 < m) (D : ℤ → ℂ)
    (per : ∀ n, ‖D (n+m)‖ = ‖D n‖)
    (eq : ∀ n, ‖A * D n - w * D (n-p)‖ ≤ (66/7:ℝ)) (n : ℤ) :
    |‖A‖-‖w‖| * ‖D n‖ ≤ (66/7:ℝ) := by
  obtain ⟨i,top⟩ := ThreeUnits.periodic_max hm (fun n => ‖D n‖) per
  refine (mul_le_mul_of_nonneg_left (top n) (abs_nonneg _)).trans ?_
  have diff (j : ℤ) : |‖A‖*‖D j‖ - ‖w‖*‖D (j-p)‖| ≤ (66/7:ℝ) := by
    rw [← norm_mul,← norm_mul]
    exact (abs_norm_sub_norm_le _ _).trans (eq j)
  rcases le_total ‖w‖ ‖A‖ with ge|le
  · rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    linarith only [(le_abs_self _).trans (diff i),
      mul_le_mul_of_nonneg_left (top (i-p)) (norm_nonneg w)]
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    have v := (neg_le_abs _).trans (diff (i+p))
    rw [add_sub_cancel_right] at v
    linarith only [v,mul_le_mul_of_nonneg_left (top (i+p)) (norm_nonneg A)]

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((13/20:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((13/20:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem value (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    let E := eval₂ (RingHom.id ℂ) z
    ‖E K‖ = (13/20:ℝ) * |‖E (1-Z)‖^2-(x*‖E (1-Y)‖)^2| := by
  let E := eval₂ (RingHom.id ℂ) z
  have hZ : ‖E Z‖ = (13/20:ℝ) := by
    unfold E
    rw [zEq,map_mul,evC,evT,norm_mul,norm_zpow,hz,one_zpow,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<13/20)]
  have hW : E (1-W) = conj (E (1-Y)) := by
    unfold E
    rw [wEq,yEq,map_sub,map_sub,map_one,map_mul,map_mul,evC,evT,evT,map_sub,map_one,
        map_mul,Complex.conj_ofReal,conjpow _ hz]
  have hA : E (C (((13/20:ℝ):ℂ)^2)-Z) = -E Z * conj (E (1-Z)) := by
    have v : E Z * conj (E Z) = (((13/20:ℝ):ℂ)^2) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hZ,Complex.ofReal_pow]
    have eq : E (C (((13/20:ℝ):ℂ)^2)) = (((13/20:ℝ):ℂ)^2) := evC _ _
    rw [map_sub,eq,map_sub,map_one,map_sub,map_one,← v]
    ring
  have h : E K = -E Z * ((‖E (1-Z)‖^2 - (x*‖E (1-Y)‖)^2:ℝ):ℂ) := by
    rw [kEq,map_add,map_mul,hA,map_mul,hW,map_mul,map_mul,
      show E (C ((x:ℂ)^2))=(x:ℂ)^2 from evC _ _,
      mul_pow,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow x,
      ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj,← Complex.mul_conj]
    ring
  change ‖E K‖ = _
  rw [h,norm_mul,norm_neg,hZ,Complex.norm_real,Real.norm_eq_abs]

theorem read (P : LaurentPolynomial ℂ) (i : ℤ)
    (a : P.coeff (i-r-1) = 0) (b : P.coeff (i-r) = 0)
    (c : P.coeff (i-r+1) = 0) (d : P.coeff (i-r-r) = 0) :
    (K*P).coeff i = (((13/20:ℝ):ℂ)^2)*P.coeff i := by
  rw [kEq,add_mul,mul_assoc,mul_assoc (C _ * Z * _),mul_assoc (C _ * Z),
      mul_assoc (C ((x:ℂ)^2))]
  simp only [zEq,yEq,wEq,sub_mul,one_mul,mul_assoc,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,coeff_shift,
    sub_neg_eq_add,sub_add_cancel,a,b,c,d,mul_zero,sub_zero,add_zero]

end WideStrip

/- Energy bound obtained at a maximizing column or its immediate successor. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((13/20:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((13/20:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem bound {m p : ℤ} (hm : 0 < m) (a : ℂ) (ha : ‖a‖ = x)
    (hp : 0 < ρ) (ht : ρ ≤ 1) (D : ℤ → LaurentPolynomial ℂ)
    (period : ∀ n, D (n+m) = T (-1)*D n)
    (jump : ∀ n (z : ℂˣ), ‖(z:ℂ)‖ = 1 →
      ‖eval₂ (RingHom.id ℂ) z ((1-Z)*D n-C a*((1-Y)*D (n-p)))‖ ≤ (66/7:ℝ))
    (n : ℤ) (I : Finset ℤ) :
    (∑ i ∈ I, ‖(K*D n).coeff i‖^2) ≤ ((13/20)*(66/7)*(33/20+2*x))^2 := by
  have hx := (norm_nonneg _).trans_eq ha
  let P := K*D n
  have z0 : (∑ i ∈ I, ‖P.coeff i‖^2) = ∑ i ∈ I ∩ P.coeff.support, ‖P.coeff i‖^2 := by
    symm
    apply sum_subset inter_subset_left
    intro i hi hn
    have out : i ∉ P.coeff.support := fun he => hn (mem_inter.mpr ⟨hi,he⟩)
    simp [Finsupp.notMem_support_iff.mp out]
  change ∑ i ∈ I, ‖P.coeff i‖^2 ≤ _
  rw [z0]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun i _ _ => sq_nonneg ‖P.coeff i‖)).trans (energy P _ ?_)
  intro z hz
  let E := eval₂ (RingHom.id ℂ) z
  have h := peak (p:=p) (A:=E (1-Z)) (w:=a*E (1-Y)) hm (fun j => E (D j)) (by
    intro j
    unfold E
    rw [period,map_mul,evT,norm_mul,norm_zpow,hz,one_zpow,one_mul]) (by
    intro j
    have e := jump j z hz
    rw [map_sub,map_mul,map_mul,evC,map_mul] at e
    rw [mul_assoc]
    exact e) n
  rw [norm_mul a,ha] at h
  have hz1 : ‖E (1-Z)‖ ≤ 33/20 := by
    rw [map_sub,map_one]
    apply (norm_sub_le _ _).trans
    unfold E
    rw [zEq,map_mul,evT,evC,norm_mul,norm_zpow,hz]
    norm_num
  have hz2 : ‖E (1-Y)‖ ≤ 2 := by
    rw [map_sub,map_one]
    apply (norm_sub_le _ _).trans
    unfold E
    rw [yEq,map_mul,evT,evC,norm_mul,norm_zpow,hz,one_zpow,norm_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,mul_one]
    linarith only [ht]
  have l := mul_le_mul_of_nonneg_left hz2 hx
  have e := value zEq yEq wEq kEq z hz
  change ‖E K‖ = _ at e
  change ‖E (K*D n)‖ ≤ _
  rw [map_mul,norm_mul,e,sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖E (1-Z)‖+x*‖E (1-Y)‖ by positivity)]
  have g : ‖E (1-Z)‖+x*‖E (1-Y)‖ ≤ 33/20+2*x := by linarith only [hz1,l]
  have t := mul_le_mul h g (by positivity) (by norm_num)
  linarith only [t]
end WideStrip

/- Form the weighted horizontal differences as finite Laurent polynomials. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem shift {m : ℤ} {u : ℝ} (hu : 0 < u)
    {b : ℤ → ℂ} {B : ℤ → LaurentPolynomial ℂ}
    (bc : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m))
    (r n i : ℤ) :
    ((1-C ((u^(r*m):ℝ):ℂ)*T r)*B n).coeff i =
    ((u^(n+i*m):ℝ):ℂ)*(b (n+i*m)-b (n+i*m-r*m)) := by
  rw [sub_mul,one_mul,mul_assoc,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    coeff_scalar,coeff_shift,bc,bc,show n+(i-r)*m=n+i*m-r*m by ring,mul_sub,
    ← mul_assoc,← Complex.ofReal_mul,← zpow_add₀ hu.ne',add_sub_cancel]

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((13/20:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((13/20:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem column {m p : ℤ} {u : ℝ} {w : ℂ} {b : ℤ → ℂ} {c : ℤ → ℝ}
    (pp : 0 < p) (hr : 0 < r) (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < r → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ r → c (n-i*m) = 1)))
    (hu : 0 < u) (top : u ≤ 1) (scale : u^(r*m) = 13/20)
    (yy : ρ=u^m) (xx : x=u^p*‖w‖)
    (eq : ∀ i, b i - b (i-r*m) - w*(b (i-p)-b (i-p-m)) = ((c i - c (i-m):ℝ):ℂ))
    {B : ℤ → LaurentPolynomial ℂ}
    (bc : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m))
    (n : ℤ) (I : Finset ℤ) :
    let D := B n-C ((u^p:ℝ):ℂ)*B (n-p)
    (∑ i ∈ I, ‖(K*D).coeff i‖^2) ≤ ((13/20)*(66/7)*(33/20+2*x))^2 := by
  let q := ((u^p:ℝ):ℂ)
  let D (j : ℤ) := B j-C q*B (j-p)
  let V (j : ℤ) := (1-Z)*B j-C (q*w)*((1-Y)*B (j-p))
  have hz : ‖q‖ = u^p := by
    unfold q
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^p)]
  have one (j : ℤ) (z : ℂˣ) (h : ‖(z:ℂ)‖=1) : ‖eval₂ (RingHom.id ℂ) z (V j)‖ ≤ (66/7:ℝ)/2 := by
    apply eval_cost d hr j hu top scale _ _ z h
    intro i
    have hZ := shift hu bc r j i
    have hY := shift hu bc 1 (j-p) i
    rw [scale,← zEq] at hZ
    rw [one_mul,← yy,← yEq,show j-p+i*m=j+i*m-p by omega] at hY
    unfold V
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,hZ,hY,← eq]
    have e : q * ((u^(j+i*m-p):ℝ):ℂ) = ((u^(j+i*m):ℝ):ℂ) := by
      unfold q
      rw [← Complex.ofReal_mul,← zpow_add₀ hu.ne',show p+(j+i*m-p)=j+i*m by omega]
    rw [show q*w*(((u^(j+i*m-p):ℝ):ℂ)*(b (j+i*m-p)-b (j+i*m-p-m)))=
      (q*((u^(j+i*m-p):ℝ):ℂ))*(w*(b (j+i*m-p)-b (j+i*m-p-m))) by ring,e]
    ring
  refine bound zEq yEq wEq kEq (p:=p) d.1 (q*w) (by rw [norm_mul,hz,xx]) (by rw [yy]; positivity)
    (by rw [yy];simpa using ThreeUnits.decreasing hu top d.1.le)
    D (ThreeUnits.Cols.shift (b:=fun i => b i-b (i-p)) (u:=u) (ThreeUnits.Cols.horizontal bc hu p)) ?_ n I
  intro j z h
  rw [show (1-Z)*D j - C (q*w)*((1-Y)*D (j-p)) = V j-C q*V (j-p) by unfold D V;ring,
    map_sub,map_mul (eval₂ (RingHom.id ℂ) z) (C q),evC]
  have q1 : ‖q‖ ≤ 1 := by rw [hz];simpa using ThreeUnits.decreasing hu top pp.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (one j z h) ((mul_le_of_le_one_left (norm_nonneg _) q1).trans
      (one (j-p) z h))).trans (add_halves (66/7:ℝ)).le

end WideStrip

/- Four binomial coefficients suffice for a contradiction. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem conflict {x ρ : ℝ} (hx : 47/50 ≤ x) (hy : 47/50 ≤ ρ)
    (P : LaurentPolynomial ℂ)
    (rows : ∀ i ∈ ({2,3,4,5} : Finset ℤ), ‖P.coeff i‖ =
      (13/20:ℝ)^2*x^8*ρ^i*(Nat.choose 8 i.toNat:ℝ))
    (cap : (∑ i ∈ ({2,3,4,5} : Finset ℤ), ‖P.coeff i‖^2) ≤ ((13/20)*(66/7)*(33/20+2*x))^2) :
    False := by
  have xp : 0 < x := by linarith only [hx]
  let d := (13/20:ℝ)^2*x^8
  have dp : 0 < d := by unfold d; positivity
  have num : (86:ℝ)^2 ≤ ∑ i ∈ ({2,3,4,5} : Finset ℤ),
      ((47/50:ℝ)^i*(Nat.choose 8 i.toNat:ℝ))^2 := by
    norm_num [show (2:ℤ).toNat=2 by rfl,show (3:ℤ).toNat=3 by rfl,show (4:ℤ).toNat=4 by rfl,show (5:ℤ).toNat=5 by rfl,Nat.choose]
  have n : (d*86)^2 ≤ ∑ i ∈ ({2,3,4,5} : Finset ℤ), ‖P.coeff i‖^2 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left num (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rw [rows i hi,← mul_pow,mul_assoc d (ρ^i)]
    apply pow_le_pow_left₀ (by positivity)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) dp.le
    have pos : 0 ≤ i := by simp only [mem_insert,mem_singleton] at hi; omega
    rw [← Int.toNat_of_nonneg pos,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hy _
  have l := le_of_sq_le_sq (n.trans cap) (by positivity)
  unfold d at l
  have pow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤47/50) hx 7) xp.le
  rw [← pow_succ'] at pow
  linarith only [hx,pow,l]

theorem radius {m p r : ℤ} (hm : 0 < m) (hr : 7 ≤ r) (far : 7*p < r*m) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u^(r*m)=13/20 ∧ 47/50 ≤ u^m ∧ 47/50 ≤ u^p := by
  have hp : 0 < r*m := mul_pos (by omega) hm
  have rad (n : ℤ) (gt : 0 < n) : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u^n=13/20 := by
    lift n to ℕ using gt.le
    have h : n ≠ 0 := by omega
    have pos : (0:ℝ)<13/20 := by norm_num
    exact ⟨(13/20:ℝ) ^ (n:ℝ)⁻¹, by positivity,
      Real.rpow_le_one pos.le (by norm_num) (by positivity),
      (zpow_natCast _ n).trans (Real.rpow_inv_natCast_pow pos.le h)⟩
  obtain ⟨u,hu,ht,a⟩ := rad _ hp
  have test (k : ℤ) (hk : 7*k ≤ r*m) : (47/50:ℝ) ≤ u^k := by
    have s := ThreeUnits.decreasing hu ht hk
    rw [a,mul_comm 7 k,zpow_mul,zpow_ofNat] at s
    exact le_of_not_gt (fun h => (show (47/50:ℝ)^7 < 13/20 by norm_num).not_ge
      (s.trans (pow_le_pow_left₀ (by positivity) h.le _)))
  exact ⟨u,hu,ht,a,test m (mul_le_mul_of_nonneg_right hr hm.le),test p far.le⟩

end WideStrip

/- Apply the energy estimate to four entries from the eighth column. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem obstruction {m p r : ℤ} {w : ℂ} {b : ℤ → ℂ} {c : ℤ → ℝ}
    (pp : 0 < p) (hr : 7 ≤ r) (far : 7*p < r*m) (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < r → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ r → c (n-i*m) = 1)))
    (big : 1 ≤ ‖w‖) (neg : ∀ i < 0, b i = 0) (fin : ∃ M : ℤ, ∀ i > M, b i = 0)
    (eq : ∀ i, b i - b (i-r*m) - w*(b (i-p)-b (i-p-m)) = ((c i - c (i-m):ℝ):ℂ))
    (vac : ∀ j : ℤ, 0 < j → j < r → b (8*p-j*m)=0 ∧ b (7*p-j*m)=0)
    (row8 : ∀ i : ℕ, i ≤ 5 →
      b (8*p+i*m)-b (7*p+i*m) = w^8 * (-1:ℂ)^i * (Nat.choose 8 i:ℂ)) :
    False := by
  obtain ⟨M,hM⟩ := fin
  obtain ⟨u,hu,top,scale,hy,hq⟩ := radius d.1 hr far
  obtain ⟨B,bc⟩ := ThreeUnits.columns d.1 u b neg M hM
  let ρ := u^m
  let x := u^p*‖w‖
  let Z : LaurentPolynomial ℂ := C (((13/20:ℝ):ℂ))*T r
  let Y : LaurentPolynomial ℂ := C (ρ:ℂ)*T 1
  let W : LaurentPolynomial ℂ := C (ρ:ℂ)*T (-1)
  let K := (1-Z)*(C (((13/20:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W)
  let D := B (8*p) - C ((u^p:ℝ):ℂ)*B (8*p-p)
  have dc (i : ℤ) : D.coeff i = ((u^(8*p+i*m):ℝ):ℂ)*(b (8*p+i*m)-b (7*p+i*m)) := by
    have g := ThreeUnits.Cols.horizontal bc hu p (8*p) i
    dsimp only at g
    rw [show 8*p+i*m-p=7*p+i*m by omega] at g
    exact g
  have hx : 47/50 ≤ x := hq.trans (le_mul_of_one_le_right (by positivity) big)
  refine conflict hx hy (K*D) ?_ (column (K:=K) (Z:=Z) (Y:=Y) (W:=W) (ρ:=ρ) (x:=x)
    rfl rfl rfl rfl pp (by omega) d hu top scale rfl rfl eq bc (8*p) _)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  have z (j : ℤ) (jl : -r < j) (jn : j < 0) : D.coeff j=0 := by
    obtain ⟨a,g⟩ := vac (-j) (by omega) (by omega)
    rw [neg_mul,sub_neg_eq_add] at a g
    rw [dc,a,g,sub_self,mul_zero]
  have deep : D.coeff (i-r-r)=0 := by
    have h1 := mul_le_mul_of_nonneg_right hr d.1.le
    have h2 := mul_le_mul_of_nonneg_right (show i ≤ 5 by omega) d.1.le
    rw [dc,sub_mul,sub_mul,neg _ (by omega),neg _ (by omega),sub_self,mul_zero]
  have co : b (8*p+i*m)-b (7*p+i*m)=w^8*(-1:ℂ)^i.toNat*(Nat.choose 8 i.toNat:ℂ) := by
    have g := row8 i.toNat (by omega)
    rwa [Int.toNat_of_nonneg (show 0 ≤ i by omega)] at g
  rw [read (K:=K) (Z:=Z) (Y:=Y) (W:=W) (r:=r) (ρ:=ρ) (x:=x) rfl rfl rfl rfl D i
      (z _ (by omega) (by omega)) (z _ (by omega) (by omega))
      (z _ (by omega) (by omega)) deep,dc,co]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^(8*p+i*m)),
    abs_of_pos (by norm_num : (0:ℝ)<13/20)]
  rw [zpow_add₀ hu.ne',mul_comm 8 p,zpow_mul,zpow_ofNat,mul_comm i m,zpow_mul]
  unfold x
  ring

end WideStrip

/- Every occupied position is covered by at least one ordinary summand. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem slide (n : ℤ) : c n + b (n - (r:ℤ)*m) + t*b (n-m-p) =
    c (n-m) + b n + t*b (n-p) := by
  have h := sum_range_succ (fun j : ℕ => b (n-(j:ℤ)*m)) r
  rw [sum_range_succ' _ r] at h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero] at h
  have g (i : ℕ) : n-((i:ℤ)+1)*m = n-m-(i:ℤ)*m := by ring
  simp_rw [g] at h
  rw [d.2.2.2.2.2.2.2.2.2,d.2.2.2.2.2.2.2.2.2]
  linarith only [h]

theorem lower (n : ℤ) (i : ℕ) (below : i < r) :
    b (n-(i:ℤ)*m) + t*b (n-p) ≤ c n := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  rw [row]
  exact add_le_add_left (single_le_sum (f:=fun j : ℕ => b (n - (j:ℤ)*m))
    (fun j _ => nn _) (mem_range.mpr below)) _

theorem cap (n : ℤ) : b n ≤ 1 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have h := lower d n 0 hr
  simp only [Nat.cast_zero,zero_mul,sub_zero] at h
  rcases bit n with e | e <;> linarith only [h,e,mul_nonneg lo.le (nn (n-p))]

theorem on {n : ℤ} (h : 0 < b n) (i : ℤ) (a : 0 ≤ i) (l : i < r) : c (n+i*m) = 1 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have f := lower d (n+i*m) i.toNat (by omega)
  rw [Int.toNat_of_nonneg a,add_sub_cancel_right] at f
  exact (bit _).resolve_left (by intro e;linarith only [h,f,e,mul_nonneg lo.le (nn (n+i*m-p))])

theorem cover (n : ℤ) (h : c n=1) : ∃ i : ℤ, 0 ≤ i ∧ i < r ∧ 0 < b (n-i*m) := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  by_contra! no
  have z : ∀ j ∈ range r, b (n-(j:ℤ)*m)=0 :=
    fun j hj => le_antisymm (no j (by omega) (by have := mem_range.mp hj;omega)) (nn _)
  rw [row,sum_eq_zero z,zero_add] at h
  linarith only [h,hi,mul_le_of_le_one_right lo.le (cap d (n-p))]

theorem runs :
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < (r:ℤ) → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ (r:ℤ) → c (n-i*m) = 1) := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  refine ⟨mp,?_,bit,?_,?_⟩
  · intro n hn
    rcases bit n with z|o
    · exact z
    obtain ⟨i,a,_,h⟩ := cover d _ o
    rw [neg _ (by have := mul_nonneg a mp.le;omega)] at h
    exact (lt_irrefl _ h).elim
  · intro n h z j a l
    obtain ⟨i,u,v,s⟩ := cover d _ h
    have k : i=0 := by
      by_contra e
      have g := on d s (i-1) (by omega) (by omega)
      rw [show n-i*m+(i-1)*m=n-m by ring,z] at g
      exact zero_ne_one g
    subst i
    simp only [zero_mul,sub_zero] at s
    exact on d s j a l
  · intro n z h j a l
    obtain ⟨i,u,v,s⟩ := cover d _ h
    have k : i=(r:ℤ)-1 := by
      by_contra e
      have g := on d s (i+1) (by omega) (by omega)
      rw [show n-m-i*m+(i+1)*m=n by ring,z] at g
      exact zero_ne_one g
    subst i
    have g := on d s ((r:ℤ)-j) (by omega) (by omega)
    rw [show n-m-((r:ℤ)-1)*m+((r:ℤ)-j)*m=n-j*m by ring] at g
    exact g

end WideStrip

/- A new bottom can appear at step eight, but the r−1 intervening entries still vanish. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem early (n : ℤ) (h : n < p) : b n=0 ∨ b n=1 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have rm : 0 < (r:ℤ)*m := by positivity
  suffices aux : ∀ k : ℕ, ∀ j : ℤ, j < p → j < (k:ℤ) → b j=0 ∨ b j=1 from
    aux (n.toNat+1) _ h (by omega)
  intro k
  induction k with
  | zero =>
    intro j _ hj
    exact Or.inl (neg _ (by omega))
  | succ k ih =>
    intro j hj ht
    have e := slide d j
    rw [neg (j-m-p) (by omega),neg (j-p) (by omega),mul_zero,add_zero,add_zero] at e
    rcases ih (j-(r:ℤ)*m) (by omega) (by omega) with a|a <;>
      rcases bit j with u|u <;> rcases bit (j-m) with v|v <;>
        (first | exact Or.inl (by linarith only [e,a,u,v,nn j,cap d j])
               | exact Or.inr (by linarith only [e,a,u,v,nn j,cap d j]))

theorem alone (n : ℤ) (h : c n = b n+t*b (n-p))
    (i : ℤ) (ip : 0 < i) (it : i < r) : b (n-i*m)=0 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have e := row n
  rw [h,← add_sum_erase (range r) _ (mem_range.mpr hr)] at e
  simp only [Nat.cast_zero,zero_mul,sub_zero] at e
  have a := single_le_sum (s:=(range r).erase 0) (f:=fun j : ℕ => b (n-(j:ℤ)*m))
    (fun j _ => nn _) (mem_erase.mpr ⟨show i.toNat ≠ 0 by omega,mem_range.mpr (by omega)⟩)
  rw [Int.toNat_of_nonneg ip.le] at a
  linarith only [e,a,nn (n-i*m)]

theorem advance (n : ℤ) (far : n-p < (r:ℤ)*m) (prev : 0 < b (n-p))
    (vac : b (n-p-m)=0) :
    b n=1-t*b (n-p) ∧ 0 < b n ∧ ∀ i : ℤ, 0 < i → i < r → b (n-i*m)=0 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have u := lower d n 0 hr
  simp only [Nat.cast_zero,zero_mul,sub_zero] at u
  have o : c n=1 := (bit n).resolve_left (by intro e;linarith only [e,u,nn n,mul_pos lo prev])
  have e := slide d n
  rw [o,sub_right_comm n m p,vac,mul_zero,add_zero] at e
  have pos := mul_pos lo prev
  have small := mul_le_of_le_one_right lo.le (cap d (n-p))
  have z : b n=1-t*b (n-p) := by
    rcases early d (n-(r:ℤ)*m) (by omega) with a|a <;> rcases bit (n-m) with g|g <;>
      linarith only [e,nn n,pos,a,g,u,o]
  exact ⟨z,by linarith only [z,hi,small],alone d n (by linarith only [o,z])⟩

theorem bottom (length : 2 ≤ r) (k : ℕ) (far : (k:ℤ)*p-p < (r:ℤ)*m) :
    b ((k:ℤ)*p)=1-t*b ((k:ℤ)*p-p) ∧ 0 < b ((k:ℤ)*p) ∧
    ∀ i : ℤ, 0 < i → i < r → b ((k:ℤ)*p-i*m)=0 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    refine ⟨by rw [init,neg _ (by omega)];ring,by rw [init];norm_num,?_⟩
    intro i ip _
    exact neg _ (by have := mul_pos ip mp;omega)
  | succ k ih =>
    have s : (↑(k+1:ℕ):ℤ)*p-p=(k:ℤ)*p := by push_cast;ring
    have a := ih (by rw [s] at far; omega)
    apply advance d _ far
    · rw [s];exact a.2.1
    · rw [s];simpa using a.2.2 1 (by decide) (by omega)

end WideStrip

/- The first five rows evolve by the Pascal recurrence through step eight. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem corner (j : ℕ) (hj : j < r) :
    b ((j:ℤ)*m) = if 0 = j then 1 else 0 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  split
  · next h => subst j;simpa using init
  · next h =>
    have hi : 0 < j := by omega
    have e := row (j*m)
    have sum := sum_range_succ' (fun i : ℕ => b ((j:ℤ)*m-(i:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel hr] at sum
    rw [sum] at e
    simp only [Nat.cast_zero,zero_mul,sub_zero] at e
    have a := single_le_sum (s:=range (r-1))
      (f:=fun i : ℕ => b ((j:ℤ)*m-(↑(i+1:ℕ):ℤ)*m))
      (fun i _ => nn _) (mem_range.mpr (by omega : j-1 < r-1))
    rw [Nat.sub_add_cancel hi,sub_self,init] at a
    rcases bit ((j:ℤ)*m) with f|f <;>
      linarith only [a,e,f,nn (j*m),mul_nonneg lo.le (nn ((j:ℤ)*m-p))]

theorem move (length : 7 ≤ r) (far : 7*p < (r:ℤ)*m)
    (k : ℕ) (hk : k < 8) (j : ℕ) (hj : j < 5) :
    b ((↑(k+1:ℕ):ℤ)*p+(↑(j+1:ℕ):ℤ)*m) =
      t*(b ((k:ℤ)*p+(j:ℤ)*m) - b ((k:ℤ)*p+(↑(j+1:ℕ):ℤ)*m)) := by
  have h : (↑(k+1:ℕ):ℤ)*p-p < (r:ℤ)*m := by
    rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) d.2.1.le) far
  have q := bottom d (by omega) (k+1) h
  let n := (↑(k+1:ℕ):ℤ)*p+(↑(j+1:ℕ):ℤ)*m
  have e0 : n-m = (↑(k+1:ℕ):ℤ)*p+(j:ℤ)*m := by unfold n; push_cast; ring
  have e1 : n-p = (k:ℤ)*p+(↑(j+1:ℕ):ℤ)*m := by unfold n; push_cast; ring
  have e2 : n-m-p = (k:ℤ)*p+(j:ℤ)*m := by rw [e0]; push_cast; ring
  have e3 : n-(r:ℤ)*m = (↑(k+1:ℕ):ℤ)*p-((r:ℤ)-↑(j+1:ℕ))*m := by unfold n;ring
  have s := slide d n
  have full : c n = 1 := on d q.2.1 _ (by omega) (by omega)
  rw [full,e3,q.2.2 _ (by omega) (by omega),e2,e0,on d q.2.1 _ (by omega) (by omega),e1] at s
  change b n = _
  linarith only [s]

omit d in
theorem growth {s : ℂ} {u : ℕ → ℕ → ℂ} (origin : ∀ j ≤ 5, u 0 j = if 0 = j then 1 else 0)
    (left : ∀ k < 8, u (k+1) 0 = 1 - s*u k 0)
    (step : ∀ k < 8, ∀ j < 5, u (k+1) (j+1) = s*(u k j - u k (j+1)))
    (k : ℕ) (hk : k < 8) (j : ℕ) (hj : j ≤ 5) :
    u (k+1) j - u k j = (-s)^(k+1) * (-1:ℂ)^j * ((k+1).choose j:ℂ) := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => rw [left 0 (by omega),origin 0 (by omega)];norm_num
    | succ j =>
      rw [step 0 (by omega) j (by omega),origin j (by omega),origin (j+1) hj]
      cases j with
      | zero => norm_num
      | succ j =>
        rw [Nat.choose_eq_zero_of_lt (by omega : 0+1 < j+1+1)]
        simp
  | succ k ih =>
    cases j with
    | zero =>
      have a := ih (by omega) 0 (by omega)
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero,mul_one] at a ⊢
      rw [left (k+1) hk]
      calc
        _ = -s*(u (k+1) 0-u k 0) := by linear_combination -(left k (by omega))
        _ = _ := by rw [a,pow_succ' _ (k+1)]
    | succ j =>
      have a := ih (by omega) j (by omega)
      have b := ih (by omega) (j+1) hj
      rw [step (k+1) hk j (by omega)]
      calc
        _ = s*((u (k+1) j-u k j)-(u (k+1) (j+1)-u k (j+1))) := by
          linear_combination -(step k (by omega) j (by omega))
        _ = _ := by
          rw [a,b,Nat.choose_succ_succ (k+1) j,Nat.succ_eq_add_one,Nat.cast_add,pow_succ (-s) (k+1),pow_succ (-1:ℂ) j]
          ring

end WideStrip

/- Send the coefficients of the cofactor to a large complex embedding. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open scoped IntermediateField NumberField
variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem lift_values (K : IntermediateField ℚ ℝ) (ht : t ∈ K) (n : ℤ) : b n ∈ K := by
  have ⟨lengthR, pPos, hm, _, _, _, negative, _, binary, rule⟩ := And.intro d.1 d.2
  suffices aux : ∀ k : ℕ, ∀ i : ℤ, i < (k:ℤ) → b i ∈ K from aux (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [negative i (by omega)]
    exact K.zero_mem
  | succ k ih =>
    intro i hi
    have hp := pPos
    have hc : c i ∈ K := by
      rcases binary i with e|e
      · rw [e];exact K.zero_mem
      · rw [e];exact K.one_mem
    have hl (j : ℕ) : b (i-(↑(j+1:ℕ):ℤ)*m) ∈ K := by
      have z : 0 < (↑(j+1:ℕ):ℤ)*m := by positivity
      exact ih _ (by omega)
    have hpos : 1 ≤ r := by have := lengthR;omega
    have hsum : (∑ j ∈ range (r-1), b (i-(↑(j+1:ℕ):ℤ)*m)) ∈ K :=
      K.sum_mem fun j _ => hl j
    have a := K.sub_mem (K.sub_mem hc (K.mul_mem ht (ih (i-p) (by omega)))) hsum
    rw [rule] at a
    have expand := sum_range_succ' (fun j : ℕ => b (i-(j:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel hpos] at expand
    rw [add_sub_cancel_right,expand] at a
    simpa only [Nat.cast_zero,zero_mul,sub_zero,add_sub_cancel_left] using a

theorem choose_embedding (int : IsIntegral ℤ t) :
    ∃ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, 1 < ‖σ (IntermediateField.AdjoinSimple.gen ℚ t)‖ := by
  have ⟨_, _, _, tPos, tSmall, _, _, _, _, _⟩ := And.intro d.1 d.2
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional int.tower_top
  let _ : NumberField K := {}
  let ι := (Complex.ofRealHom.comp f).toRatAlgHom
  have hgen : IsIntegral ℤ u := (isIntegral_algebraMap_iff f.injective).mp int
  have hne : u ≠ 0 := fun e => tPos.ne' (by rw [← ht,e,map_zero])
  have hi : ‖ι u‖ < 1 := by
    change ‖(t:ℂ)‖ < 1
    simpa [Real.norm_eq_abs,abs_of_pos tPos] using tSmall
  exact exists_large_embedding u hgen hne ι hi

theorem width (length : 7 ≤ r) (int : IsIntegral ℤ t)
    (finite : ∃ M : ℤ, ∀ i > M, b i=0) : (r:ℤ)*m ≤ 7*p := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  by_contra! far
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let x : ℤ → K := fun n => ⟨b n,lift_values d K u.property n⟩
  have realx (n : ℤ) : f (x n) = b n := rfl
  obtain ⟨σ,large⟩ := choose_embedding d int
  let B (n : ℤ) := σ (x n)
  have zero (n : ℤ) (e : b n=0) : B n=0 := by
    have z : x n=0 := f.injective (by rw [realx,e,map_zero])
    unfold B;rw [z,map_zero]
  have one : B 0=1 := by
    have z : x 0=1 := f.injective (by rw [realx,init,map_one])
    unfold B;rw [z,map_one]
  obtain ⟨M,last⟩ := finite
  refine obstruction (w:=-σ u) (b:=B) pp (by omega) far (runs d)
    (by rw [norm_neg];exact large.le) (fun i h => zero i (neg i h))
    ⟨M,fun i h => zero i (last i h)⟩ ?_ ?_ ?_
  · intro i
    let y (n : ℤ) : K := if c n=0 then 0 else 1
    have fy (n : ℤ) : f (y n) = c n := by
      unfold y
      rcases bit n with z|z <;> simp [z]
    have sy (n : ℤ) : σ (y n) = (c n:ℂ) := by
      unfold y
      rcases bit n with z|z <;> simp [z]
    have a : x i-x (i-r*m)+u*(x (i-p)-x (i-p-m))=y i-y (i-m) := by
      apply f.injective
      simp only [map_add,map_sub,map_mul,realx,ht,fy,show i-p-m=i-m-p by omega]
      linarith only [slide d i]
    unfold B
    simpa only [map_add,map_mul,map_sub,sy,neg_mul,sub_neg_eq_add,Complex.ofReal_sub] using congrArg σ a
  · intro j j1 j2
    have k8 := (bottom d (by omega) 8 (by push_cast;omega)).2.2 j j1 j2
    have k7 := (bottom d (by omega) 7 (by push_cast;omega)).2.2 j j1 j2
    norm_num only [Nat.cast_ofNat] at k8 k7
    exact ⟨zero _ k8,zero _ k7⟩
  · intro i hi
    let V (k j : ℕ) := B ((k:ℤ)*p+(j:ℤ)*m)
    have origin (j : ℕ) (le : j ≤ 5) : V 0 j = if 0=j then 1 else 0 := by
      simp only [V,Nat.cast_zero,zero_mul,zero_add]
      by_cases e : 0=j
      · subst j;simpa using one
      rw [if_neg e]
      exact zero _ ((corner d j (by omega)).trans (if_neg e))
    have left (k : ℕ) (hk : k < 8) : V (k+1) 0 = 1-σ u*V k 0 := by
      have h : (↑(k+1:ℕ):ℤ)*p-p=(k:ℤ)*p := by push_cast;ring
      have a : x ((↑(k+1:ℕ):ℤ)*p) = 1-u*x ((k:ℤ)*p) := by
        apply f.injective
        rw [realx,map_sub,map_one,map_mul,ht,realx]
        have aux := (bottom d (by omega) (k+1) (by
          rw [h]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) pp.le) far)).1
        rwa [h] at aux
      simpa only [V,B,Nat.cast_zero,zero_mul,add_zero,map_sub,map_one,map_mul] using congrArg σ a
    have step (k : ℕ) (hk : k < 8) (j : ℕ) (hj : j < 5) :
        V (k+1) (j+1) = σ u*(V k j - V k (j+1)) := by
      have a : x ((↑(k+1:ℕ):ℤ)*p+(↑(j+1:ℕ):ℤ)*m) =
          u*(x ((k:ℤ)*p+(j:ℤ)*m)-x ((k:ℤ)*p+(↑(j+1:ℕ):ℤ)*m)) := by
        apply f.injective
        rw [realx,map_mul,ht,map_sub,realx,realx]
        exact move d length far k hk j hj
      simpa only [map_mul,map_sub] using congrArg σ a
    simpa only [V,show (7:ℕ)+1=8 by rfl,Nat.cast_ofNat] using growth origin left step 7 (by decide) i hi

end WideStrip

/- Polynomial statement. There is no imposed bound on the degree or
number of terms of the second factor. -/
namespace WideStrip
open Polynomial Finset

private theorem integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have liftsZ : P * Q ∈ lifts (algebraMap ℤ ℝ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases binary i with e|e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp liftsZ
  have rm : R.Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff.mpr (by rw [hR];exact hp.mul hq)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ rm hp _ n
  rw [hR]
  exact dvd_mul_right _ _

private theorem leading {r m p : ℕ} (hr : 7 ≤ r) (mp : 0 < m) (far : 7*p < r*m)
    (t : ℝ) : ((∑ j ∈ range r, (X:ℝ[X])^(j*m))+C t*X^p).Monic := by
  let D := (r-1)*m
  have pd : p < D := by
    have le := Nat.mul_le_mul_right m hr
    have e : D+m=r*m := by unfold D;rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  apply monic_of_natDegree_le_of_coeff_eq_one D
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [natDegree_X_pow]
      exact Nat.mul_le_mul_right _ (by have := mem_range.mp hi;omega)
    · exact (natDegree_C_mul_le _ _).trans (by simpa using pd.le)
  · have eq (i : ℕ) : D=i*m ↔ i=r-1 := by
      unfold D
      rw [Nat.mul_right_cancel_iff mp,eq_comm]
    simp only [coeff_add,finsetSum_coeff,coeff_X_pow,eq,Finset.sum_ite_eq',
      coeff_C_mul,if_neg pd.ne',mul_zero,add_zero]
    simp [show r-1<r by omega]

private theorem digits (Q : ℝ[X]) (r m p u : ℕ) (t : ℝ)
    (below : ∀ k < u, Q.coeff k = 0)
    (binary : ∀ k, (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 0 ∨
      (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 1) (n : ℤ) :
    let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff (u+i.toNat)
    let z := (∑ j ∈ range r, b (n - (j:ℤ)*m)) + t * b (n-p)
    z = 0 ∨ z = 1 := by
  let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff (u+i.toNat)
  change (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p) = 0 ∨
    (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p) = 1
  by_cases neg : n < 0
  · left
    have z (i : ℕ) : b (n-(i:ℤ)) = 0 := if_pos (by omega)
    simp only [← Nat.cast_mul,z,sum_const_zero,mul_zero,add_zero]
  have formula (i : ℕ) : (X^i*Q).coeff (u+n.toNat) = b (n-(i:ℤ)) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | apply below;omega | congr 1;omega
  have e := binary (u+n.toNat)
  rw [add_mul, Finset.sum_mul, mul_assoc, coeff_add, finsetSum_coeff,coeff_C_mul] at e
  simpa only [formula,Nat.cast_mul] using e

theorem gap_bound {m p r : ℕ} (hr : 7 ≤ r) (mp : 0 < m) (pp : 0 < p)
    {t : ℝ} (lo : 0 < t) (hi : t < 1) (Q : ℝ[X]) (q : Q ≠ 0)
    (nn : ∀ n, 0 ≤ Q.coeff n)
    (binary : ∀ k, (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 0 ∨
      (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 1) : r*m ≤ 7*p := by
  by_contra! far
  let P : ℝ[X] := (∑ j ∈ range r, X^(j*m))+C t*X^p
  have hp : P.Monic := leading hr mp far t
  have hq : Q.Monic := by
    have z : (P*Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (mul_ne_zero hp.ne_zero q)
    have y : (P*Q).leadingCoeff = 1 := (binary (P*Q).natDegree).resolve_left z
    rw [leadingCoeff_mul,hp.leadingCoeff,one_mul] at y
    exact y
  have it : IsIntegral ℤ t := by
    have e := integral hp hq binary p
    have a : IsIntegral ℤ ((∑ j ∈ range r, (X:ℝ[X])^(j*m)).coeff p) := by
      rw [finsetSum_coeff]
      apply IsIntegral.sum
      intro i _
      rw [coeff_X_pow]
      split
      · exact isIntegral_one
      · exact isIntegral_zero
    unfold P at e
    rw [coeff_add,coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at e
    simpa using e.sub a
  have qn : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using q)
  let u := Q.support.min' qn
  have mem : u ∈ Q.support := min'_mem _ _
  have below (k) (ku : k < u) : Q.coeff k = 0 := by
    by_contra z
    exact (not_le_of_gt ku) (min'_le _ _ (Polynomial.mem_support_iff.mpr z))
  let b : ℤ → ℝ := fun n => if n < 0 then 0 else Q.coeff (u+n.toNat)
  let c (n : ℤ) := (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p)
  have nonneg : ∀ n, 0 ≤ b n := by
    intro n;unfold b;split
    · exact le_rfl
    · exact nn _
  have neg : ∀ n, n < 0 → b n = 0 := fun n i => if_pos i
  have bit (n) : c n = 0 ∨ c n = 1 := digits Q r m p u t below binary n
  have init : b 0 = 1 := by
    have e := bit 0
    have k (j : ℕ) (_ : j ∈ range (r-1)) : b (0-(↑(j+1:ℕ):ℤ)*m) = 0 :=
      neg _ (by have : (0:ℤ)<(↑(j+1:ℕ):ℤ)*m := by positivity
                omega)
    have sum := sum_range_succ' (fun i : ℕ => b (0-(i:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r),sum_eq_zero k] at sum
    unfold c at e
    simp only [sum,neg (0-p) (by omega),Nat.cast_zero,zero_mul,sub_zero,mul_zero,zero_add,add_zero] at e
    exact e.resolve_left (by simpa [b] using Polynomial.mem_support_iff.mp mem)
  have finite : ∃ M : ℤ, ∀ n, M < n → b n = 0 := by
    refine ⟨Q.natDegree, ?_⟩
    intro i hi'
    have h0 : ¬ i < 0 := by omega
    simp only [b,h0,if_false]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h := width (b:=b) (c:=c) (m:=m) (p:=p)
    ⟨by omega,by omega,by omega,lo,hi,nonneg,neg,init,bit,fun _ => rfl⟩ hr it finite
  exact far.not_ge (by exact_mod_cast h)
end WideStrip

section
open Polynomial Finset

private theorem build (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ S, C (f i)*X^i).coeff n = if n ∈ S then f n else 0 := by
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq]

private theorem split_factor {L : Finset ℕ} {i a : ℕ} (t : ℝ)
    (hi : i ∈ L) (ha : a ∈ L.erase i) (ai : a < i)
    (amin : ∀ j ∈ L.erase i, a ≤ j) :
    let T := ((L.erase i).erase a).image (fun j => j-a)
    (∑ j ∈ L, C (if j=i then t else 1)*X^j) =
      X^a * (1+C t*X^(i-a)+(∑ j ∈ T, X^j)) := by
  intro T
  have ordinary (j : ℕ) (hj : j ∈ L.erase i) : C (if j=i then t else 1)*X^j = X^j := by
    rw [if_neg (mem_erase.mp hj).1,map_one,one_mul]
  have inj : Set.InjOn (fun j => j-a) (↑((L.erase i).erase a) : Set ℕ) := by
    intro x hx y hy e
    have := amin _ (mem_erase.mp hx).2
    have := amin _ (mem_erase.mp hy).2
    dsimp at e
    omega
  have z : C t * X^i = X^a*(C t * X^(i-a)) := by
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le ai.le]
  rw [← add_sum_erase _ _ hi,if_pos rfl,← add_sum_erase _ _ ha,ordinary _ ha,z,mul_add,
    mul_add,mul_one,← add_assoc,add_comm _ (X^a)]
  congr 1
  unfold T
  rw [sum_image inj,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [ordinary _ (mem_erase.mp hj).2,← pow_add,Nat.add_sub_of_le (amin _ (mem_erase.mp hj).2)]

private theorem binary_of_rows {L B : Finset ℕ} {i : ℕ} {t : ℝ} {w : ℕ → ℝ}
    (sums : ∀ a ∈ L, ∀ b ∈ B,
      ∑ p ∈ (antidiagonal (a+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
        (if p.1=i then t else 1) * w p.2 = 1) (n : ℕ) :
    let P : ℝ[X] := ∑ j ∈ L, C (if j=i then t else 1)*X^j
    let Q : ℝ[X] := ∑ j ∈ B, C (w j)*X^j
    (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1 := by
  let D := (antidiagonal n).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B)
  intro P Q
  have eq : (P*Q).coeff n = ∑ p ∈ D, (if p.1=i then t else 1) * w p.2 := by
    unfold D P Q
    rw [coeff_mul,sum_filter]
    apply sum_congr rfl
    intro j _
    rw [build L (fun x => if x=i then t else 1),build B w]
    by_cases a : j.1 ∈ L <;> by_cases b : j.2 ∈ B <;> simp [a,b]
  rw [eq]
  rcases D.eq_empty_or_nonempty with h|⟨j,hj⟩
  · left;rw [h,sum_empty]
  right
  obtain ⟨e,x,y⟩ := mem_filter.mp hj
  have r := sums _ x _ y
  rw [mem_antidiagonal.mp e] at r
  exact r

private theorem finite_progression {L B J : Finset ℕ} {i a : ℕ} {t : ℝ} {w : ℕ → ℝ}
    (hi : i ∈ L) (ai : a < i)
    (bn : B.Nonempty) (ht : 0 < t) (lt : t < 1)
    (hw : ∀ b ∈ B, (b ∈ J → 0 < w b ∧ w b < 1) ∧ (b ∉ J → w b = 1))
    (sums : ∀ a ∈ L, ∀ b ∈ B,
      ∑ p ∈ (antidiagonal (a+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
        (if p.1=i then t else 1) * w p.2 = 1)
    (r m : ℕ) (hr : 7 ≤ r) (mp : 0 < m)
    (ap : L.erase i = (range r).image (fun j => a+j*m)) : r*m ≤ 7*(i-a) := by
  let Q : ℝ[X] := ∑ j ∈ B, C (w j)*X^j
  have tw (j : ℕ) (hj : j ∈ B) : 0 < w j := by
    by_cases x : j ∈ J
    · exact ((hw j hj).1 x).1
    · rw [(hw j hj).2 x];exact zero_lt_one
  have nz : Q ≠ 0 := by
    obtain ⟨j,hj⟩ := bn
    intro z
    have one : Q.coeff j = w j := (build B w j).trans (if_pos hj)
    rw [z,coeff_zero] at one
    exact (tw j hj).ne one
  have nn (j) : 0 ≤ Q.coeff j := by
    unfold Q
    rw [build]
    split
    · next h => exact (tw _ h).le
    · exact le_rfl
  have shape : (∑ j ∈ L, C (if j=i then t else 1)*X^j) =
      X^a*((∑ j ∈ range r, X^(j*m))+C t*X^(i-a)) := by
    have z : C t * X^i = X^a*(C t * X^(i-a)) := by
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le ai.le]
    rw [← add_sum_erase _ _ hi,if_pos rfl,mul_add,z,add_comm]
    congr 1
    have inj : Set.InjOn (fun j => a+j*m) (↑(range r) : Set ℕ) := by
      intro x _ y _ h
      exact (Nat.mul_right_cancel_iff mp).mp (Nat.add_left_cancel h)
    rw [ap,sum_image inj,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have mem : a+j*m ∈ L.erase i := ap.symm ▸ mem_image_of_mem _ hj
    rw [if_neg (mem_erase.mp mem).1,map_one,one_mul,pow_add]
  refine WideStrip.gap_bound hr mp (by omega : 0 < i-a) ht lt Q nz nn ?_
  intro n
  have e := binary_of_rows sums (n+a)
  dsimp only at e
  rw [shape,mul_assoc,coeff_X_pow_mul] at e
  exact e

private theorem finite_gap {L B J : Finset ℕ} {i a c : ℕ} {t : ℝ} {w : ℕ → ℝ}
    (hi : i ∈ L) (ha : a ∈ L.erase i) (hc : c ∈ (L.erase i).erase a)
    (ai : a < i) (amin : ∀ j ∈ L.erase i, a ≤ j)
    (cmin : ∀ j ∈ L.erase i, j ≠ a → c ≤ j)
    (bn : B.Nonempty) (ht : 0 < t) (lt : t < 1)
    (hw : ∀ b ∈ B, (b ∈ J → 0 < w b ∧ w b < 1) ∧ (b ∉ J → w b = 1))
    (sums : ∀ a ∈ L, ∀ b ∈ B,
      ∑ p ∈ (antidiagonal (a+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
        (if p.1=i then t else 1) * w p.2 = 1) :
    let h := ((L.erase i).erase a).card+2
    let a0 := 2*h+3
    let H := (h:ℝ)^2
    let B0 := H^a0*(2*((4*((h+2:ℕ):ℝ)+5)^h*((h+2:ℕ):ℝ)^(h+2)))/H
    ∀ J n w : ℕ, H^a0*2+3*B0 < J →
    ((2*(2*a0*n)+1:ℕ):ℝ)^h < (1+1/(2*(H^a0)^2))^n →
    let N := (h^(a0+1)+1)*J
    let rad := 2*a0*n
    let e := 1/(2*((2*rad+1:ℕ):ℝ)^h)
    let V := 8*(h*rad+1)
    let A := (((a0+1:ℝ)*H^a0+B0)/e)^(2*V)
    max A 1 < 2^w → c-a ≤ (V+N*w+N+2)*(i-a) := by
  let T := ((L.erase i).erase a).image (fun j => j-a)
  let Q : ℝ[X] := ∑ j ∈ B, C (w j)*X^j
  have tw (j : ℕ) (hj : j ∈ B) : 0 < w j := by
    by_cases x : j ∈ J
    · exact ((hw j hj).1 x).1
    · rw [(hw j hj).2 x];exact zero_lt_one
  have nz : Q ≠ 0 := by
    obtain ⟨j,hj⟩ := bn
    intro z
    have one : Q.coeff j = w j := (build B w j).trans (if_pos hj)
    rw [z,coeff_zero] at one
    exact (tw j hj).ne one
  have nn (j) : 0 ≤ Q.coeff j := by
    unfold Q
    rw [build]
    split
    · next h => exact (tw _ h).le
    · exact le_rfl
  have start : c-a ∈ T := mem_image_of_mem _ hc
  have least (j) (hj : j ∈ T) : c-a ≤ j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact Nat.sub_le_sub_right (cmin k (mem_erase.mp hk).2 (mem_erase.mp hk).1) _
  refine ManyTerms.gap_bound ((L.erase i).erase a).card T (c-a) (i-a) t Q
    card_image_le start least (by omega) ht lt nz nn ?_
  intro n
  have e := binary_of_rows sums (n+a)
  dsimp only at e
  rw [split_factor t hi ha ai amin,mul_assoc,coeff_X_pow_mul] at e
  exact e

end

section
-- The totally real case, by @altock. From Green28.green_28.R2.H2.R1.
open Polynomial Finset

namespace Green28Total

-- ## Elementary bounds

/-- One term of a product coefficient is at most the coefficient (nonnegative coefficients). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L62-L67 (via LTS Wiki)
lemma mul_coeff_le {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (i j : ℕ) :
    P.coeff i * Q.coeff j ≤ (P * Q).coeff (i + j) := by
  rw [coeff_mul]
  have hmem : (i, j) ∈ antidiagonal (i + j) := mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
    (fun x _ => mul_nonneg (hp _) (hq _)) hmem

/-- Every coefficient of `P` is at most `1`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L70-L75 (via LTS Wiki)
lemma coeff_le_one {P Q : ℝ[X]} (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (i : ℕ) :
    P.coeff i ≤ 1 := by
  have h := mul_coeff_le hp hq i Q.natDegree
  rw [hQ.coeff_natDegree, mul_one] at h
  rcases hR (i + Q.natDegree) with h0 | h1 <;> linarith

/-- The coefficient of `P * Q` at `t ≥ 1`: the two end terms plus the inner terms. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L78-L87 (via LTS Wiki)
lemma coeff_split (P Q : ℝ[X]) {t : ℕ} (ht : t ≠ 0) :
    (P * Q).coeff t = P.coeff 0 * Q.coeff t + P.coeff t * Q.coeff 0 +
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 := by
  have ha : ((0 : ℕ), t) ∈ antidiagonal t := mem_antidiagonal.mpr (zero_add t)
  have hb : (t, (0 : ℕ)) ∈ (antidiagonal t).erase (0, t) := by
    refine Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr (add_zero t)⟩
    intro h
    exact ht (congrArg Prod.fst h)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
  ring

/-- A finite sum of natural-number values is a natural number. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L90-L98 (via LTS Wiki)
lemma sum_nat {s : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℝ} (h : ∀ x ∈ s, ∃ m : ℕ, f x = m) :
    ∃ m : ℕ, ∑ x ∈ s, f x = m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m1, hm1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨m2, hm2⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact ⟨m1 + m2, by rw [Finset.sum_insert ha, hm1, hm2]; push_cast; ring⟩

-- ## The trace inequality

/-- In a number field all of whose complex embeddings are real, an algebraic integer `g` has
`trace (g ^ 2 - g) ≥ 0`, and the trace vanishes only when every conjugate of `g` is `0` or `1`.
With `w = 2 g - 1`, a nonzero algebraic integer, the norm of `w` is a nonzero integer, so the
squares of the conjugates of `w` have product at least `1`, and `log x ≤ x - 1` gives
`∑ (σ(w) ^ 2 - 1) ≥ 0`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L107-L233 (via LTS Wiki)
lemma trace_sq_sub_self {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hTR : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0) (g : K) (hg : IsIntegral ℤ g) :
    0 ≤ Algebra.trace ℚ K (g ^ 2 - g) ∧
      (Algebra.trace ℚ K (g ^ 2 - g) = 0 → ∀ σ : K →ₐ[ℚ] ℂ, σ g = 0 ∨ σ g = 1) := by
  classical
  have : CharZero K := algebraRat.charZero K
  have h2 : IsIntegral ℤ (2 : K) := by
    have := isIntegral_algebraMap (R := ℤ) (A := K) (x := 2)
    simpa using this
  set w : K := 2 * g - 1 with hw
  have hwint : IsIntegral ℤ w := (h2.mul hg).sub isIntegral_one
  have hw0 : w ≠ 0 := by
    intro h0
    have hg2 : g = algebraMap ℚ K (1 / 2) := by
      have h1 : 2 * g = 1 := by
        have := h0
        rw [hw] at this
        linear_combination this
      rw [map_div₀, map_one, map_ofNat, eq_div_iff (two_ne_zero)]
      linear_combination h1
    rw [hg2] at hg
    have hq : IsIntegral ℤ (1 / 2 : ℚ) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hg
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    have hz' : (2 * z : ℚ) = 1 := by
      have : ((z : ℤ) : ℚ) = 1 / 2 := hz
      rw [this]
      norm_num
    have hz2 : 2 * z = 1 := by exact_mod_cast hz'
    omega
  have hnint : IsIntegral ℤ (Algebra.norm ℚ w) := Algebra.isIntegral_norm ℚ hwint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnint
  have hz' : ((z : ℤ) : ℚ) = Algebra.norm ℚ w := hz
  have hn0 : Algebra.norm ℚ w ≠ 0 := Algebra.norm_ne_zero_iff.mpr hw0
  have hz0 : z ≠ 0 := by
    intro h
    apply hn0
    rw [← hz', h]
    simp
  have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : 1 ≤ z ^ 2 := by
      have := Int.one_le_abs hz0
      nlinarith [sq_abs z, abs_nonneg z]
    exact_mod_cast h1
  -- the real conjugates of `w`
  let x : (K →ₐ[ℚ] ℂ) → ℝ := fun σ => (σ w).re
  have hx : ∀ σ : K →ₐ[ℚ] ℂ, σ w = ((x σ : ℝ) : ℂ) := by
    intro σ
    apply Complex.ext
    · simp [x]
    · simp [hTR σ w]
  have hxne : ∀ σ : K →ₐ[ℚ] ℂ, x σ ≠ 0 := by
    intro σ h0
    have h1 : σ w = 0 := by rw [hx σ, h0]; simp
    exact hw0 ((map_eq_zero σ).mp h1)
  have hprod : ∏ σ : K →ₐ[ℚ] ℂ, x σ = (z : ℝ) := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ w
    rw [← hz'] at h1
    have h2 : ∏ σ : K →ₐ[ℚ] ℂ, σ w = ((∏ σ : K →ₐ[ℚ] ℂ, x σ : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl (fun σ _ => hx σ)
    rw [h2] at h1
    have h3 : (algebraMap ℚ ℂ) ((z : ℤ) : ℚ) = (((z : ℤ) : ℝ) : ℂ) := by simp
    rw [h3] at h1
    exact (Complex.ofReal_injective h1).symm
  have hprod2 : ∏ σ : K →ₐ[ℚ] ℂ, (x σ) ^ 2 = (z : ℝ) ^ 2 := by
    rw [Finset.prod_pow, hprod]
  have hpos : ∀ σ : K →ₐ[ℚ] ℂ, 0 < (x σ) ^ 2 := fun σ => by positivity [hxne σ]
  have hlog : 0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, Real.log ((x σ) ^ 2) := by
    rw [← Real.log_prod (fun σ _ => (hpos σ).ne'), hprod2]
    exact Real.log_nonneg hz1
  have hterm : ∀ σ : K →ₐ[ℚ] ℂ, Real.log ((x σ) ^ 2) ≤ (x σ) ^ 2 - 1 :=
    fun σ => Real.log_le_sub_one_of_pos (hpos σ)
  have hsum : 0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1) :=
    le_trans hlog (Finset.sum_le_sum (fun σ _ => hterm σ))
  -- the trace in terms of the conjugates
  have hgw : g ^ 2 - g = (w ^ 2 - 1) / 4 := by
    rw [hw]
    field_simp
    ring
  have hσ : ∀ σ : K →ₐ[ℚ] ℂ, σ (g ^ 2 - g) = (((x σ) ^ 2 - 1) / 4 : ℝ) := by
    intro σ
    rw [hgw, map_div₀, map_sub, map_pow, map_one, map_ofNat, hx σ]
    push_cast
    ring
  have htr : ((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) =
      (∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1)) / 4 := by
    have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := g ^ 2 - g)
    have h2 : ∑ σ : K →ₐ[ℚ] ℂ, σ (g ^ 2 - g) =
        (((∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1)) / 4 : ℝ) : ℂ) := by
      rw [Finset.sum_div, Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun σ _ => hσ σ)
    rw [h2] at h1
    have h3 : (algebraMap ℚ ℂ) (Algebra.trace ℚ K (g ^ 2 - g)) =
        (((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) : ℂ) := by simp
    rw [h3] at h1
    exact Complex.ofReal_injective h1
  constructor
  · have h : (0 : ℝ) ≤ ((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) := by
      rw [htr]
      positivity
    exact_mod_cast h
  · intro h0 σ
    have hs0 : ∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1) = 0 := by
      have : ((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) = 0 := by rw [h0]; simp
      rw [htr] at this
      linarith
    have hone : (x σ) ^ 2 = 1 := by
      by_contra hne
      have hlt : ∑ τ : K →ₐ[ℚ] ℂ, Real.log ((x τ) ^ 2) < ∑ τ : K →ₐ[ℚ] ℂ, ((x τ) ^ 2 - 1) :=
        Finset.sum_lt_sum (fun τ _ => hterm τ)
          ⟨σ, Finset.mem_univ σ, Real.log_lt_sub_one_of_pos (hpos σ) hne⟩
      linarith
    have hxσ : x σ = 1 ∨ x σ = -1 := by
      have hmul : (x σ - 1) * (x σ + 1) = 0 := by linear_combination hone
      rcases mul_eq_zero.mp hmul with h | h
      · left; linarith
      · right; linarith
    have hwσ : σ w = 2 * σ g - 1 := by
      rw [hw, map_sub, map_mul, map_one, map_ofNat]
    rcases hxσ with h1 | h1
    · right
      have : (2 : ℂ) * σ g - 1 = 1 := by rw [← hwσ, hx σ, h1]; simp
      linear_combination this / 2
    · left
      have : (2 : ℂ) * σ g - 1 = -1 := by rw [← hwσ, hx σ, h1]; simp
      linear_combination this / 2

-- ## The flip `P * Q.mirror`

/-- The coefficients of `P * Q.mirror` and of `P * Q` have the same sum (evaluate at `1`). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L238-L251 (via LTS Wiki)
lemma sum_coeff_flip (P Q : ℝ[X]) :
    ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q.mirror).coeff s =
      ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q).coeff s := by
  have h1 : (P * Q.mirror).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q.mirror)
    rw [mirror_natDegree] at this
    omega
  have h2 : (P * Q).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q)
    omega
  have e1 := eval_eq_sum_range' h1 (1 : ℝ)
  have e2 := eval_eq_sum_range' h2 (1 : ℝ)
  simp only [one_pow, mul_one] at e1 e2
  rw [← e1, ← e2, eval_mul, eval_mul, mirror_eval_one]

/-- The coefficients of `P * Q.mirror` and of `P * Q` have the same sum of squares: both are the
middle coefficient of `(P * Q) * (P * Q).mirror = (P * Q.mirror) * (P * Q.mirror).mirror`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L255-L281 (via LTS Wiki)
lemma sum_sq_coeff_flip (P Q : ℝ[X]) :
    ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q.mirror).coeff s ^ 2 =
      ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q).coeff s ^ 2 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQm0 : Q.mirror ≠ 0 := fun h => hQ0 (mirror_eq_zero.mp h)
  have h1 : (P * Q.mirror).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q.mirror)
    rw [mirror_natDegree] at this
    omega
  have h2 : (P * Q).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q)
    omega
  have hmm : (P * Q.mirror) * (P * Q.mirror).mirror = (P * Q) * (P * Q).mirror := by
    rw [mirror_mul_of_domain, mirror_mul_of_domain, mirror_mirror]
    ring
  have hd : (P * Q.mirror).natDegree + (P * Q.mirror).natTrailingDegree =
      (P * Q).natDegree + (P * Q).natTrailingDegree := by
    rw [natDegree_mul hP0 hQm0, natDegree_mul hP0 hQ0, natTrailingDegree_mul hP0 hQm0,
      natTrailingDegree_mul hP0 hQ0, mirror_natDegree, mirror_natTrailingDegree]
  have c1 := coeff_mul_mirror (P * Q.mirror)
  have c2 := coeff_mul_mirror (P * Q)
  rw [hmm, hd, c2] at c1
  rw [sum_over_range' _ (fun n => by simp) _ h1, sum_over_range' _ (fun n => by simp) _ h2] at c1
  exact c1.symm

-- ## Integrality

/-- A monic real factor of a `0, 1` polynomial has algebraic integer coefficients. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L286-L303 (via LTS Wiki)
lemma coeff_isIntegral {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (n : ℕ) :
    IsIntegral ℤ (P.coeff n) := by
  have hl : P * Q ∈ lifts (Int.castRingHom ℝ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rcases hR k with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨Rz, hmap, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hl (hP.mul hQ)
  have hdvd : P ∣ map (algebraMap ℤ ℝ) Rz := by
    rw [show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl, hmap]
    exact dvd_mul_right P Q
  have hmem := integralClosure.mem_lifts_of_monic_of_dvd_map ℝ hmon hP hdvd
  rw [lifts_iff_coeff_lifts] at hmem
  obtain ⟨y, hy⟩ := hmem n
  rw [← hy]
  exact y.2

-- ## No common support forces `0, 1` coefficients

/-- If `P_t Q_t = 0` for every `t ≥ 1`, then `P` is a `0, 1` polynomial: at the first index `t`
where `P` or `Q` leaves `{0, 1}`, the coefficient of `P * Q` is `P_t + Q_t` plus a natural number,
so `P_t + Q_t = 1` with both positive. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L310-L389 (via LTS Wiki)
lemma zero_one_of_disjoint {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hd : ∀ t, t ≠ 0 → P.coeff t * Q.coeff t = 0) : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
    rw [mul_comm]
    exact hR
  have hP1 := coeff_le_one hQ hp hq hR
  have hQ1 := coeff_le_one hP hq hp hRQ
  by_contra hcon
  have hex : ∃ t, ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) := by
    by_contra hall
    push Not at hall
    exact hcon fun n => (hall n).1
  classical
  set t := Nat.find hex with ht_def
  have ht : ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) :=
    Nat.find_spec hex
  have hbelow : ∀ i < t, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    intro i hi
    exact not_not.mp (Nat.find_min hex hi)
  have ht0 : t ≠ 0 := by
    intro h0
    apply ht
    rw [h0, hp0, hq0]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 = s := by
    apply sum_nat
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := mem_antidiagonal.mp hx2.2
    have hne1 : x.1 ≠ 0 := by
      intro h0
      apply hx2.1
      exact Prod.ext h0 (by show x.2 = t; omega)
    have hne2 : x.2 ≠ 0 := by
      intro h0
      apply hx1.1
      exact Prod.ext (by show x.1 = t; omega) h0
    have hlt1 : x.1 < t := by omega
    have hlt2 : x.2 < t := by omega
    rcases (hbelow x.1 hlt1).1 with h1 | h1 <;> rcases (hbelow x.2 hlt2).2 with h2 | h2
    exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
      ⟨1, by simp [h1, h2]⟩]
  have hrt := hR t
  rw [coeff_split P Q ht0, hs, hp0, hq0] at hrt
  have hpt := hp t
  have hqt := hq t
  have hpt1 := hP1 t
  have hqt1 := hQ1 t
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsum_pos : 0 < P.coeff t + Q.coeff t := by
    by_contra hle
    push Not at hle
    have hpz : P.coeff t = 0 := by linarith
    have hqz : Q.coeff t = 0 := by linarith
    exact ht ⟨Or.inl hpz, Or.inl hqz⟩
  have hsum1 : P.coeff t + Q.coeff t = 1 := by
    rcases hrt with h | h
    · linarith
    · rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0, Nat.cast_zero] at h
        linarith
      · have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
        linarith
  have hpt_pos : 0 < P.coeff t := by
    by_contra hle
    push Not at hle
    have hpz : P.coeff t = 0 := le_antisymm hle hpt
    have hq1' : Q.coeff t = 1 := by linarith
    exact ht ⟨Or.inl hpz, Or.inr hq1'⟩
  have hqt_pos : 0 < Q.coeff t := by
    by_contra hle
    push Not at hle
    have hqz : Q.coeff t = 0 := le_antisymm hle hqt
    have hp1' : P.coeff t = 1 := by linarith
    exact ht ⟨Or.inr hp1', Or.inl hqz⟩
  exact (mul_pos hpt_pos hqt_pos).ne' (hd t ht0)

-- ## The totally real case

/-- **Flips over totally real fields.** Let `P`, `Q` be monic real polynomials, `P` with constant
term `1`, whose product is a `0, 1` polynomial. If every coefficient of `P` is a totally real
algebraic number (every complex root of its minimal polynomial over `ℚ` is real), then the flip
`P * Q.mirror` is again a `0, 1` polynomial. No sign condition on the coefficients is needed. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L397-L537 (via LTS Wiki)
theorem flip_zero_one_of_totally_real {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp0 : P.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hTR : ∀ n, ∀ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 → z.im = 0) :
    ∀ s, (P * Q.mirror).coeff s = 0 ∨ (P * Q.mirror).coeff s = 1 := by
  classical
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
    rw [mul_comm]
    exact hR
  have hPint : ∀ n, IsIntegral ℤ (P.coeff n) := fun n => coeff_isIntegral hP hQ hR n
  have hQint : ∀ n, IsIntegral ℤ (Q.coeff n) := fun n => coeff_isIntegral hQ hP hRQ n
  -- the coefficient field `K`
  let K : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ ((P.support.image P.coeff : Finset ℝ) : Set ℝ)
  have hPK : ∀ n, P.coeff n ∈ K := by
    intro n
    by_cases hn : n ∈ P.support
    · apply IntermediateField.subset_adjoin
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)
    · rw [notMem_support_iff.mp hn]
      exact zero_mem K
  have hRK : ∀ n, (P * Q).coeff n ∈ K := by
    intro n
    rcases hR n with h | h
    · rw [h]
      exact zero_mem K
    · rw [h]
      exact one_mem K
  have hQK : ∀ n, Q.coeff n ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ t ih =>
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · rw [h0]
        have h00 : (P * Q).coeff 0 = Q.coeff 0 := by rw [mul_coeff_zero, hp0, one_mul]
        rw [← h00]
        exact hRK 0
      · have hs := coeff_split P Q
          (Nat.pos_iff_ne_zero.mp hpos)
        rw [hp0, one_mul] at hs
        have hQt : Q.coeff t = (P * Q).coeff t - P.coeff t * Q.coeff 0 -
            ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 := by
          linarith
        rw [hQt]
        refine sub_mem (sub_mem (hRK t) (mul_mem (hPK t) (ih 0 hpos))) (sum_mem ?_)
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        have hx3 := mem_antidiagonal.mp hx2.2
        have hne1 : x.1 ≠ 0 := by
          intro h0
          apply hx2.1
          exact Prod.ext h0 (by show x.2 = t; omega)
        have hlt2 : x.2 < t := by omega
        exact mul_mem (hPK x.1) (ih x.2 hlt2)
  have hSint : ∀ x ∈ ((P.support.image P.coeff : Finset ℝ) : Set ℝ), IsIntegral ℚ x := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (hPint n).tower_top
  have hfd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hSint
  -- every embedding of `K` is real
  have hKTR : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0 := by
    intro σ y
    obtain ⟨y, hy⟩ := y
    refine IntermediateField.adjoin_induction ℚ
      (p := fun x hx => (σ ⟨x, hx⟩).im = 0) ?_ ?_ ?_ ?_ ?_ hy
    · intro x hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      apply hTR n
      have h0 : aeval (⟨P.coeff n, IntermediateField.subset_adjoin ℚ _ hx⟩ : K)
          (minpoly ℚ (P.coeff n)) = 0 := by
        apply (algebraMap K ℝ).injective
        rw [map_zero, ← aeval_algebraMap_apply]
        exact minpoly.aeval ℚ (P.coeff n)
      rw [aeval_algHom_apply, h0, map_zero]
    · intro q
      have : (⟨algebraMap ℚ ℝ q, IntermediateField.algebraMap_mem _ q⟩ : K) = algebraMap ℚ K q := rfl
      rw [this, AlgHom.commutes]
      simp
    · intro x y hx hy ihx ihy
      have : (⟨x + y, add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, Complex.add_im, ihx, ihy, add_zero]
    · intro x hx ih
      have : (⟨x⁻¹, inv_mem hx⟩ : K) = (⟨x, hx⟩ : K)⁻¹ := rfl
      rw [this, map_inv₀, Complex.inv_im, ih]
      simp
    · intro x y hx hy ihx ihy
      have : (⟨x * y, mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, Complex.mul_im, ihx, ihy]
      simp
  -- the flip and its coefficients as elements of `K`
  have hFK : ∀ s, (P * Q.mirror).coeff s ∈ K := by
    intro s
    rw [coeff_mul]
    refine sum_mem (fun x _ => mul_mem (hPK x.1) ?_)
    rw [coeff_mirror]
    exact hQK _
  have hFint : ∀ s, IsIntegral ℤ ((P * Q.mirror).coeff s) := by
    intro s
    rw [coeff_mul]
    refine IsIntegral.sum _ (fun x _ => (hPint x.1).mul ?_)
    rw [coeff_mirror]
    exact hQint _
  let g : ℕ → K := fun s => ⟨(P * Q.mirror).coeff s, hFK s⟩
  have hgint : ∀ s, IsIntegral ℤ (g s) := by
    intro s
    apply (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
    exact hFint s
  have hsumR : ∑ s ∈ range (P.natDegree + Q.natDegree + 1),
      ((P * Q.mirror).coeff s ^ 2 - (P * Q.mirror).coeff s) = 0 := by
    rw [Finset.sum_sub_distrib, sum_sq_coeff_flip, sum_coeff_flip, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro s _
    rcases hR s with h | h <;> rw [h] <;> norm_num
  have hsumK : ∑ s ∈ range (P.natDegree + Q.natDegree + 1), ((g s) ^ 2 - g s) = 0 := by
    apply (algebraMap K ℝ).injective
    rw [map_sum, map_zero, ← hsumR]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_sub, map_pow]
    rfl
  have htrace : ∑ s ∈ range (P.natDegree + Q.natDegree + 1),
      Algebra.trace ℚ K ((g s) ^ 2 - g s) = 0 := by
    rw [← map_sum, hsumK, map_zero]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => (trace_sq_sub_self hKTR (g s) (hgint s)).1)).mp htrace
  intro s
  by_cases hs : s ∈ range (P.natDegree + Q.natDegree + 1)
  · have hgs := (trace_sq_sub_self hKTR (g s) (hgint s)).2 (hzero s hs)
    have hσ := hgs ((IsScalarTower.toAlgHom ℚ ℝ ℂ).comp K.val)
    rcases hσ with h | h
    · left
      have h' : (((P * Q.mirror).coeff s : ℝ) : ℂ) = 0 := h
      exact_mod_cast h'
    · right
      have h' : (((P * Q.mirror).coeff s : ℝ) : ℂ) = 1 := h
      exact_mod_cast h'
  · left
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg := natDegree_mul_le (p := P) (q := Q.mirror)
    rw [mirror_natDegree] at hdeg
    rw [Finset.mem_range] at hs
    omega

/-- **The totally real case of the unfair 0-1 polynomial problem.** Let `P`, `Q` be normalized
monic real polynomials with nonnegative coefficients whose product is a `0, 1` polynomial. If
every coefficient of `P` is a totally real algebraic number (every complex root of its minimal
polynomial over `ℚ` is real), then `P` is a `0, 1` polynomial. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Green28.green_28.R2.H2.R1.lean#L543-L587 (via LTS Wiki)
theorem zero_one_of_totally_real {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hTR : ∀ n, ∀ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 → z.im = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hFn : (P * Q.mirror).coeff Q.natDegree ≤ 1 := by
    rcases flip_zero_one_of_totally_real hP hQ hp0 hR hTR Q.natDegree with h | h <;> linarith
  -- the coefficient of the flip at exponent `deg Q` is `1 + ∑ P_t Q_t`
  have hntd : Q.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hq0]; exact one_ne_zero))
  have hQm : ∀ j ≤ Q.natDegree, Q.mirror.coeff j = Q.coeff (Q.natDegree - j) := by
    intro j hj
    rw [coeff_mirror, hntd, add_zero, revAt_le hj]
  have hqm : ∀ j, 0 ≤ Q.mirror.coeff j := by
    intro j
    rw [coeff_mirror]
    exact hq _
  have hd : ∀ t, t ≠ 0 → P.coeff t * Q.coeff t = 0 := by
    intro t ht
    by_cases htn : t ≤ Q.natDegree
    · have hmem1 : ((0 : ℕ), Q.natDegree) ∈ antidiagonal Q.natDegree :=
        mem_antidiagonal.mpr (zero_add _)
      have hmem2 : (t, Q.natDegree - t) ∈ antidiagonal Q.natDegree :=
        mem_antidiagonal.mpr (by omega)
      have hne : ((0 : ℕ), Q.natDegree) ≠ (t, Q.natDegree - t) := by
        intro h
        exact ht (congrArg Prod.fst h).symm
      have hsub : ({((0 : ℕ), Q.natDegree), (t, Q.natDegree - t)} : Finset (ℕ × ℕ)) ⊆
          antidiagonal Q.natDegree := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem1
        · exact hmem2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.mirror.coeff x.2)
        (fun x _ _ => mul_nonneg (hp _) (hqm _))
      rw [Finset.sum_pair hne, ← coeff_mul] at hle
      simp only at hle
      rw [hQm _ le_rfl, hQm _ (Nat.sub_le _ _), Nat.sub_self, hp0, hq0,
        Nat.sub_sub_self htn] at hle
      have hnn := mul_nonneg (hp t) (hq t)
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), mul_zero]
  exact zero_one_of_disjoint hP hQ hp hq hp0 hq0 hR hd

end Green28Total
open Polynomial Finset Green28Total
namespace UnfairDepth
set_option maxHeartbeats 34000000 in
set_option maxRecDepth 8192 in
theorem shifted : ∀ {i a c h b : ℕ} {t : ℝ} {L B J : Finset ℕ} {w : ℕ → ℝ} (_hi : i ∈ L) (_sub : J ⊆ B) (_ha : a ∈ L.erase i) (_hb : b ∈ B) (_bn : b ∉ J)
    (_ai : a < i) (_amin : ∀ j ∈ L.erase i, a ≤ j) (_bmin : ∀ j ∈ B, b ≤ j)
    (_cmin : ∀ j ∈ L.erase i, j ≠ a → c ≤ j)
    (_eq : a+h=i+b) (_ht : 0 < t) (_lt : t < 1)
    (_unq : ∀ u ∈ L, ∀ v ∈ B, (∀ x ∈ L, ∀ y ∈ B, x+y=u+v → x=u) ↔ u ≠ i ∧ v ∉ J)
    (_hw : ∀ j ∈ B, (j ∈ J → 0 < w j ∧ w j < 1) ∧ (j ∉ J → w j = 1))
    (_prod : ∀ n,
                  let A : ℝ[X] := ∑ j ∈ L, C (if j=i then t else 1)*X^j
                  let D : ℝ[X] := ∑ j ∈ B, C (w j)*X^j
                  (A*D).coeff n=0 ∨ (A*D).coeff n=1),
    let H := (minpoly ℚ t).natDegree
    3 ≤ H ∧ 10 ≤ J.card ∧ 4*(H-1)+1 ≤ J.card ∧
    (∃ V N : ℕ, 2 ≤ V ∧ 0 < N ∧
      (minpoly ℤ t).eval (-((L.erase i).card:ℤ)) ∣ (N:ℤ) ∧
      (((L.erase i).card:ℝ)+t)*((V:ℝ)+∑ j ∈ J, w j)=N ∧
      (V:ℝ)*(1+t)+(∑ j ∈ J, w j) ≤ J.card+((J.filter fun j => w j=1-t).card:ℝ)) ∧
     ∀ u ∈ L.erase i, ∃ j ∈ J, h+(H-2)*(u-a)+(c-a) < j := by
  classical
  let Low (z : ℝ) (k : ℕ) (x : ℝ) : Prop :=
    ∃ f : ℚ[X], f.degree < (k : WithBot ℕ) ∧ aeval z f = x

  let Lead (z : ℝ) (k : ℕ) (a : ℚ) (x : ℝ) : Prop :=
    Low z k (x - (a : ℝ) * z^k)

  have lowZero {z : ℝ} {k : ℕ} : Low z k 0 := ⟨0,by simp,by simp⟩

  have lowDigit {z x : ℝ} {k : ℕ} (kp : 0 < k) (d : x = 0 ∨ x = 1) : Low z k x := by
    rcases d with rfl|rfl
    · exact lowZero
    · exact ⟨1,by simpa using kp, by simp⟩

  have Low_add {z x y : ℝ} {k : ℕ} (hx : Low z k x) (hy : Low z k y) : Low z k (x+y) := by
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨g,hg,rfl⟩ := hy
    exact ⟨f+g,(degree_add_le _ _).trans_lt (max_lt hf hg),map_add _ _ _⟩

  have Low_sub {z x y : ℝ} {k : ℕ} (hx : Low z k x) (hy : Low z k y) : Low z k (x-y) := by
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨g,hg,rfl⟩ := hy
    exact ⟨f-g,(degree_sub_le _ _).trans_lt (max_lt hf hg),map_sub _ _ _⟩

  have Low_step {z x : ℝ} {k : ℕ} (hx : Low z k x) : Low z (k+1) (z*x) := by
    obtain ⟨f,hf,rfl⟩ := hx
    refine ⟨f*X,?_,by simp [mul_comm]⟩
    rw [degree_mul_X,Nat.cast_add,Nat.cast_one]
    exact WithBot.add_lt_add_right (by simp) hf

  have Low_sum {z : ℝ} {k : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, Low z k (f i)) :
      Low z k (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (lowZero (z:=z) (k:=k))
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact Low_add (h _ (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

  have Lead_low {z x : ℝ} {k l : ℕ} {a : ℚ} (hx : Lead z k a x) (kl : k < l) : Low z l x := by
    obtain ⟨f,hf,eq⟩ := hx
    refine ⟨f + C a * X^k,?_,?_⟩
    · exact (degree_add_le _ _).trans_lt (max_lt (hf.trans (Nat.cast_lt.mpr kl))
        ((degree_C_mul_X_pow_le k a).trans_lt (Nat.cast_lt.mpr kl)))
    · simp [eq]

  have Lead_high {z x : ℝ} {k : ℕ} {a : ℚ} (hx : Lead z k a x) (ha : a ≠ 0)
      (hk : k < (minpoly ℚ z).natDegree) : ¬ Low z k x := by
    intro hl
    have v := (Low_sub hl) hx
    rw [sub_sub_cancel] at v
    obtain ⟨f,hf,he⟩ := v
    have hdeg : (C a * X^k - f).degree = (k : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt (p:=C a * X^k) (q:=f) (by rwa [degree_C_mul_X_pow k ha]),
        degree_C_mul_X_pow k ha]
    have nz : C a * X^k - f ≠ 0 := by
      intro h
      rw [h,degree_zero] at hdeg
      simp at hdeg
    have le := minpoly.degree_le_of_ne_zero ℚ z nz (by simp [he])
    rw [hdeg,degree_eq_natDegree (ne_zero_of_natDegree_gt (Nat.zero_le k |>.trans_lt hk))] at le
    exact hk.not_ge (Nat.cast_le.mp le)

  have Lead_notDigit {z x : ℝ} {k : ℕ} {a : ℚ} (hx : Lead z k a x) (ha : a ≠ 0) (kp : 0 < k)
      (hk : k < (minpoly ℚ z).natDegree) : x ≠ 0 ∧ x ≠ 1 := by
    exact ⟨fun e => (Lead_high hx) ha hk (lowDigit kp (.inl e)),
      fun e => (Lead_high hx) ha hk (lowDigit kp (.inr e))⟩

  have Lead_unique {z x : ℝ} {k : ℕ} {a b : ℚ} (hx : Lead z k a x) (hy : Lead z k b x)
      (hk : k < (minpoly ℚ z).natDegree) : a = b := by
    by_contra n
    have h : Lead z k (a-b) 0 := by
      unfold Lead at hx hy ⊢
      convert (Low_sub hx) hy using 1
      push_cast
      ring
    exact (Lead_high h) (sub_ne_zero.mpr n) hk lowZero

  let Rows (P Q : ℝ[X]) (p : ℕ) (z : ℝ) : Prop :=
      (P.coeff 0 = 1) ∧
      (Q.coeff 0 = 1) ∧
      (0 < p) ∧
      (P.coeff p = z) ∧
      (∀ i, i ≠ p → P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)

  let off (p n : ℕ) := ((range (n+1)).erase 0).erase p

  let cell (P Q : ℝ[X]) (n i : ℕ) := P.coeff i * Q.coeff (n-i)

  have off_iff {p n i : ℕ} : i ∈ off p n ↔ i ≠ p ∧ i ≠ 0 ∧ i ≤ n := by
    simp only [off,mem_erase,mem_range_succ_iff]

  have Rows_row {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (n : ℕ) :
      (P*Q).coeff n = Q.coeff n + ((if p ≤ n then z * Q.coeff (n-p) else 0) +
        ∑ i ∈ off p n, cell P Q n i) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change ∑ i ∈ range (n+1), cell P Q n i = _
    rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos n))]
    rw [show cell P Q n 0 = Q.coeff n by simp [cell,r.1]]
    unfold off
    split
    next h =>
      have hp : p ∈ (range (n+1)).erase 0 :=
        mem_erase.mpr ⟨r.2.2.1.ne',mem_range_succ_iff.mpr h⟩
      rw [← add_sum_erase _ (cell P Q n) hp]
      simp only [cell,r.2.2.2.1]
    next h =>
      have hp : p ∉ (range (n+1)).erase 0 :=
        fun e => h (mem_range_succ_iff.mp (mem_erase.mp e).2)
      rw [erase_eq_of_notMem hp,zero_add]

  have Rows_digitCell {P Q : ℝ[X]} {p n i k : ℕ} {z : ℝ} (r : Rows P Q p z) (hi : i ≠ p)
      (l : Low z k (Q.coeff (n-i))) : Low z k (cell P Q n i) := by
    unfold cell
    rcases r.2.2.2.2.1 i hi with a|a
    · rw [a,zero_mul]; exact lowZero
    · rwa [a,one_mul]

  have Rows_below {P Q : ℝ[X]} {p n k : ℕ} {z : ℝ} (r : Rows P Q p z) (bound : n < k*p) : Low z k (Q.coeff n) := by
    induction n using Nat.strong_induction_on generalizing k with
    | h n ih =>
      cases k with
      | zero => simp at bound
      | succ k =>
        have lo := lowDigit (z:=z) (Nat.succ_pos k) (r.2.2.2.2.2 n)
        have main : Low z (k+1) (if p ≤ n then z * Q.coeff (n-p) else 0) := by
          split
          · rw [Nat.succ_mul] at bound
            exact Low_step (ih (n-p) (Nat.sub_lt (r.2.2.1.trans_le (by assumption)) r.2.2.1) (k:=k) (by omega))
          · exact lowZero
        have rest : Low z (k+1) (∑ i ∈ off p n, cell P Q n i) := by
          apply Low_sum
          intro i hi
          obtain ⟨a,b,c⟩ := off_iff.mp hi
          exact (Rows_digitCell r) a (ih (n-i) (by omega) (k:=k+1) (by omega))
        rw [(Rows_row r)] at lo
        simpa only [add_sub_cancel_right] using (Low_sub lo) ((Low_add main) rest)

  have advance {k : ℕ} {z x y w : ℝ} {a b : ℚ} (prev : Lead z k a y) (tail : Lead z (k+1) b w)
      (sum : Low z (k+1) (x + (z*y+w))) : Lead z (k+1) (-a-b) x := by
    unfold Lead at prev tail ⊢
    convert Low_sub (Low_sub sum (Low_step prev)) tail using 1
    push_cast
    ring

  have Rows_power {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (k : ℕ) :
      Lead z k ((-1)^k) (Q.coeff (k*p)) := by
    induction k with
    | zero => simpa [Lead,r.2.1] using (lowZero (z:=z) (k:=0))
    | succ k ih =>
      have lo := lowDigit (z:=z) (Nat.succ_pos k) (r.2.2.2.2.2 ((k+1)*p))
      rw [(Rows_row r),if_pos (by rw [Nat.succ_mul]; omega),
        show (k+1)*p-p=k*p by rw [Nat.succ_mul,Nat.add_sub_cancel]] at lo
      have rest : Low z (k+1) (∑ i ∈ off p ((k+1)*p), cell P Q ((k+1)*p) i) := by
        apply Low_sum
        intro i hi
        obtain ⟨a,b,c⟩ := off_iff.mp hi
        exact (Rows_digitCell r) a ((Rows_below r) (by omega))
      have t := advance (b:=0) ih (by simpa [Lead] using rest) lo
      simpa [pow_succ] using t

  have Lead_addLow {k : ℕ} {z x y : ℝ} {a : ℚ} (h : Lead z k a x) (l : Low z k y) : Lead z k a (x+y) := by
    unfold Lead at h ⊢
    rw [add_sub_right_comm]
    exact (Low_add h) l

  have Rows_shiftAny {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} {a b : ℚ} (r : Rows P Q p z) (gp : 0 < g) (gn : g ≠ p)
      (gap : ∀ i, i ≠ p → 0 < i → i < g → P.coeff i = 0)
      (pa : P.coeff g = (a : ℝ)) (qb : Q.coeff g = (b : ℝ))
      (k : ℕ) : Lead z k ((-1)^k * (b - k*a)) (Q.coeff (k*p+g)) := by
    induction k with
    | zero => simpa [Lead,qb] using (lowZero (z:=z) (k:=0))
    | succ k ih =>
      let n := (k+1)*p+g
      have hgn : g ≤ n := Nat.le_add_left g _
      have mem : g ∈ off p n := off_iff.mpr ⟨gn,gp.ne',hgn⟩
      have rest : Low z (k+1) (∑ i ∈ (off p n).erase g, cell P Q n i) := by
        apply Low_sum
        intro i hi
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        obtain ⟨ip,ip0,inc⟩ := off_iff.mp hi
        rcases lt_or_gt_of_ne ne with lt|gt
        · unfold cell; rw [gap i ip (Nat.pos_of_ne_zero ip0) lt,zero_mul];exact lowZero
        · exact (Rows_digitCell r) ip ((Rows_below r) (by unfold n at *;omega))
      have main : Lead z (k+1) ((-1)^(k+1)*a) (cell P Q n g) := by
        unfold cell; rw [show n-g=(k+1)*p by simp [n]]
        rcases r.2.2.2.2.1 g gn with h|h
        · have ha : a=0 := by exact_mod_cast (pa.symm.trans h)
          simpa [Lead,ha,h] using (lowZero (z:=z) (k:=k+1))
        · have ha : a=1 := by exact_mod_cast (pa.symm.trans h)
          simpa [ha,h] using (Rows_power r) (k+1)
      have lo := lowDigit (z:=z) (Nat.succ_pos k) (r.2.2.2.2.2 n)
      have np : n=k*p+g+p := by simp [n,Nat.succ_mul,add_right_comm]
      rw [(Rows_row r),if_pos (by omega),show n-p = k*p+g by omega,← add_sum_erase _ _ mem] at lo
      have h := advance ih ((Lead_addLow main) rest) lo
      rw [show -((-1:ℚ)^k * (b-k*a)) - (-1)^(k+1)*a =
        (-1)^(k+1)*(b-(↑(k+1:ℕ):ℚ)*a) by push_cast;ring] at h
      exact h

  have Rows_rev {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (hp : P.Monic) (hq : Q.Monic) (pd : p < P.natDegree) :
      Rows P.reverse Q.reverse (P.natDegree-p) z := by
    refine ⟨(coeff_zero_reverse P).trans hp.leadingCoeff,
      (coeff_zero_reverse Q).trans hq.leadingCoeff,by omega,?_,?_,?_⟩
    · rw [coeff_reverse,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self pd.le,r.2.2.2.1]
    · intro i hi
      rw [coeff_reverse]
      apply r.2.2.2.2.1
      intro he
      have h := congrArg (revAt P.natDegree) he
      rw [revAt_invol,revAt_le pd.le] at h
      exact hi h
    · intro i
      rw [← reverse_mul_of_domain,coeff_reverse]
      exact r.2.2.2.2.2 _

  have reach {P Q : ℝ[X]} {p n k : ℕ} {z : ℝ} {a : ℚ} (r' : Rows P.reverse Q.reverse (P.natDegree-p) z)
      (kp : 0 < k) (hk : k < (minpoly ℚ z).natDegree)
      (l : Lead z k a (Q.coeff n)) (na : a ≠ 0) :
      n + k*(P.natDegree-p) ≤ Q.natDegree ∧
        Lead z k a (Q.reverse.coeff (Q.natDegree-n)) := by
    have ne := ((Lead_notDigit l) na kp hk).1
    have le := le_natDegree_of_ne_zero ne
    have lr : Lead z k a (Q.reverse.coeff (Q.natDegree-n)) := by
      rwa [coeff_reverse,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self le]
    refine ⟨?_,lr⟩
    by_contra! h
    exact (Lead_high lr) na hk ((Rows_below r') (by omega))

  let UnitGap (P Q : ℝ[X]) (p g : ℕ) : Prop :=
      (0 < g) ∧
      (g ≠ p) ∧
      (∀ i, i ≠ p → 0 < i → i < g → P.coeff i = 0) ∧
      (P.coeff g = 1) ∧
      (Q.coeff g = 0)

  have Rows_vanish {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} (r : Rows P Q p z) (pn : ∀ i, 0 ≤ P.coeff i)
      (qn : ∀ i, 0 ≤ Q.coeff i) (gp : 0 < g) (pa : P.coeff g = 1) : Q.coeff g = 0 := by
    let s : Finset (ℕ × ℕ) := {(g,0),(0,g)}
    let f := fun t : ℕ × ℕ => P.coeff t.1 * Q.coeff t.2
    have sub : s ⊆ antidiagonal g := by simp [s,insert_subset_iff]
    have ht := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun i _ _ => mul_nonneg (pn _) (qn _))
    have es : ∑ t ∈ s, f t = 1 + Q.coeff g := by simp [s,f,pa,r.1,r.2.1,gp.ne']
    have eq : ∑ t ∈ antidiagonal g, f t = (P*Q).coeff g := (coeff_mul ..).symm
    rw [es,eq] at ht
    rcases r.2.2.2.2.2 g with c|c <;> linarith [qn g]

  have Rows_gap {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (pn : ∀ i, 0 ≤ P.coeff i)
      (qn : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) (ip : 0 < i) (ni : i ≠ p) (ui : P.coeff i = 1) :
      ∃ g, UnitGap P Q p g ∧ g ≤ i := by
    let S := (range (i+1)).filter fun j => 0 < j ∧ j ≠ p ∧ P.coeff j = 1
    have si : i ∈ S := mem_filter.mpr ⟨mem_range_succ_iff.mpr le_rfl,ip,ni,ui⟩
    have ne : S.Nonempty := ⟨i,si⟩
    let g := S.min' ne
    obtain ⟨gi,gp,ng,ug⟩ := mem_filter.mp (min'_mem S ne)
    have le : g ≤ i := mem_range_succ_iff.mp gi
    refine ⟨g,⟨gp,ng,?_,ug,(Rows_vanish r) pn qn gp ug⟩,le⟩
    intro j nj jp jg
    apply (r.2.2.2.2.1 j nj).resolve_right
    intro u
    exact jg.not_ge (min'_le S j (mem_filter.mpr
      ⟨mem_range_succ_iff.mpr (jg.le.trans le),jp,nj,u⟩))

  have UnitGap_lead {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} (u : UnitGap P Q p g) (r : Rows P Q p z) (k : ℕ) :
      Lead z k ((-1)^k * (-(k:ℚ))) (Q.coeff (k*p+g)) := by
    simpa using Rows_shiftAny r (a:=1) (b:=0) u.1 u.2.1 u.2.2.1
      (by simpa using u.2.2.2.1) (by simpa using u.2.2.2.2) k

  have negNZ {k : ℕ} (kp : 0 < k) : (-1:ℚ)^k * (-(k:ℚ)) ≠ 0 :=
    mul_ne_zero (by simp) (neg_ne_zero.mpr (by exact_mod_cast kp.ne'))

  have neqSigns (k : ℕ) : (-1:ℚ)^k * (-(k:ℚ)) ≠ (-1:ℚ)^k := by
    intro e
    have t : -(k:ℚ) = 1 := mul_left_cancel₀ (by simp : (-1:ℚ)^k ≠ 0) (by simpa using e)
    linarith [Nat.cast_nonneg (α:=ℚ) k]

  let Frame (P Q : ℝ[X]) (z : ℝ) (p g v : ℕ) : Prop :=
      (Rows P Q p z) ∧
      (Rows P.reverse Q.reverse (P.natDegree-p) z) ∧
      (UnitGap P Q p g) ∧
      (UnitGap P.reverse Q.reverse (P.natDegree-p) v)

  have Rows_frame {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (hp : P.Monic) (hq : Q.Monic) (pd : p < P.natDegree)
      (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) :
      ∃ g v, Frame P Q z p g v := by
    have down := (Rows_rev r) hp hq pd
    obtain ⟨g,l,_⟩ := (Rows_gap r) pn qn P.natDegree (by omega) pd.ne' hp.leadingCoeff
    obtain ⟨v,t,_⟩ := (Rows_gap down) (fun i => by rw [coeff_reverse];exact pn _)
      (fun i => by rw [coeff_reverse];exact qn _) P.natDegree (by omega)
      (by have := r.2.2.1;omega) (by rw [coeff_reverse,revAt_le le_rfl,Nat.sub_self,r.1])
    exact ⟨g,v,r,down,l,t⟩

  have revDeg {P : ℝ[X]} (h : P.coeff 0 = 1) : P.reverse.natDegree = P.natDegree := by
    apply Nat.le_antisymm P.reverse_natDegree_le
    apply le_natDegree_of_ne_zero
    rw [coeff_reverse,revAt_le le_rfl,Nat.sub_self,h]
    norm_num

  have revRev {P : ℝ[X]} (h : P.coeff 0 = 1) : P.reverse.reverse=P := by
    ext i
    rw [coeff_reverse,coeff_reverse,revDeg h,revAt_invol]

  have Frame_pd {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) : p < P.natDegree :=
    by have := F.2.1.2.2.1;omega

  have Frame_gd {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) : g ≤ P.natDegree :=
    le_natDegree_of_ne_zero (by rw [F.2.2.1.2.2.2.1];norm_num)

  have Frame_vd {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) : v ≤ P.natDegree :=
    (le_natDegree_of_ne_zero (p:=P.reverse) (by rw [F.2.2.2.2.2.2.1];norm_num)).trans P.reverse_natDegree_le

  have Frame_flip {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) :
      Frame P.reverse Q.reverse z (P.natDegree-p) v g := by
    refine ⟨F.2.1,?_,F.2.2.2,?_⟩ <;>
      rw [revRev F.1.1,revRev F.1.2.1,revDeg F.1.1,Nat.sub_sub_self (Frame_pd F).le]
    · exact F.1
    · exact F.2.2.1

  let Four (Q : ℝ[X]) (z : ℝ) (k x y g v : ℕ) : Prop :=
      (0 < k) ∧
      (k < (minpoly ℚ z).natDegree) ∧
      (0 < g) ∧
      (0 < v) ∧
      (x+g < y) ∧
      (x+v < y) ∧
      (Lead z k ((-1)^k) (Q.coeff x)) ∧
      (Lead z k ((-1)^k * (-(k:ℚ))) (Q.coeff (x+g))) ∧
      (Lead z k ((-1)^k * (-(k:ℚ))) (Q.coeff (y-v))) ∧
      (Lead z k ((-1)^k) (Q.coeff y))

  have undo {Q : ℝ[X]} {k n : ℕ} {z : ℝ} {a : ℚ} (l : Lead z k a (Q.reverse.coeff n)) (nz : a ≠ 0) (kp : 0 < k)
      (hk : k < (minpoly ℚ z).natDegree) :
      n ≤ Q.natDegree ∧ Lead z k a (Q.coeff (Q.natDegree-n)) := by
    have le := (le_natDegree_of_ne_zero ((Lead_notDigit l) nz kp hk).1).trans Q.reverse_natDegree_le
    rw [coeff_reverse,revAt_le le] at l
    exact ⟨le,l⟩

  have Frame_four {P Q : ℝ[X]} {p g v k : ℕ} {z : ℝ} (F : Frame P Q z p g v) (kp : 0 < k) (hk : k < (minpoly ℚ z).natDegree) :
      Four Q z k (k*p) (Q.natDegree-k*(P.natDegree-p)) g v := by
    have l := (Rows_power F.1) k
    have m := (UnitGap_lead F.2.2.1) F.1 k
    obtain ⟨a,u⟩ := undo ((UnitGap_lead F.2.2.2) F.2.1 k) (negNZ kp) kp hk
    obtain ⟨b,r⟩ := undo ((Rows_power F.2.1) k) (by simp) kp hk
    rw [← Nat.sub_sub] at u
    have lg := (reach F.2.1 kp hk m (negNZ kp)).1
    have rv : k*p ≤ Q.natDegree-k*(P.natDegree-p)-v := by
      by_contra! small
      exact (Lead_high u) (negNZ kp) hk ((Rows_below F.1) small)
    refine ⟨kp,hk,F.2.2.1.1,F.2.2.2.1,?_,?_,l,m,u,r⟩
    · have ne : k*p+g ≠ Q.natDegree-k*(P.natDegree-p) := by
        intro e
        rw [e] at m
        exact neqSigns k ((Lead_unique m) r hk)
      omega
    · have ne : Q.natDegree-k*(P.natDegree-p)-v ≠ k*p := by
        intro e
        rw [e] at u
        exact neqSigns k ((Lead_unique u) l hk)
      omega

  let frac (Q : ℝ[X]) : Finset ℕ := Q.support.filter fun i => Q.coeff i ≠ 1

  let below (Q : ℝ[X]) (z : ℝ) (k : ℕ) := (frac Q).filter fun i => Low z k (Q.coeff i)

  let level (Q : ℝ[X]) (z : ℝ) (k : ℕ) := below Q z (k+1) \ below Q z k

  have Low_mono {k l : ℕ} {z t : ℝ} (h : Low z k t) (le : k ≤ l) : Low z l t := by
    obtain ⟨f,d,e⟩ := h
    exact ⟨f,d.trans_le (Nat.cast_le.mpr le),e⟩

  have frac_iff {Q : ℝ[X]} {n : ℕ} : n ∈ frac Q ↔ Q.coeff n ≠ 0 ∧ Q.coeff n ≠ 1 := by
    simp only [frac,mem_filter,Polynomial.mem_support_iff]

  have layer_iff {Q : ℝ[X]} {k n : ℕ} {z : ℝ} : n ∈ level Q z k ↔ n ∈ frac Q ∧ Low z (k+1) (Q.coeff n) ∧ ¬Low z k (Q.coeff n) := by
    simp only [level,below,mem_sdiff,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2,fun l => h.2 ⟨h.1.1,l⟩⟩
    · exact fun h => ⟨⟨h.1,h.2.1⟩,fun l => h.2.2 l.2⟩

  have before_le {Q : ℝ[X]} {k : ℕ} {z : ℝ} : (below Q z k).card ≤ (frac Q).card := card_filter_le _ _

  have next_card {Q : ℝ[X]} {k : ℕ} {z : ℝ} : (level Q z k).card + (below Q z k).card = (below Q z (k+1)).card := by
    apply card_sdiff_add_card_eq_card
    intro i h
    obtain ⟨e,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨e,(Low_mono c) (Nat.le_succ _)⟩

  have Lead_place {Q : ℝ[X]} {k n : ℕ} {z : ℝ} {a : ℚ} (h : Lead z k a (Q.coeff n)) (na : a ≠ 0)
      (kp : 0 < k) (hk : k < (minpoly ℚ z).natDegree) : n ∈ level Q z k := by
    exact layer_iff.mpr ⟨frac_iff.mpr ((Lead_notDigit h) na kp hk),(Lead_low h) (Nat.lt_succ_self _),(Lead_high h) na hk⟩

  let marks (x y g v : ℕ) : Finset ℕ := {x,x+g,y-v,y}

  have Four_includeMarks {Q : ℝ[X]} {g v k x y : ℕ} {z : ℝ} (f : Four Q z k x y g v) : marks x y g v ⊆ level Q z k := by
    simp only [marks,insert_subset_iff,singleton_subset_iff]
    exact ⟨Lead_place f.2.2.2.2.2.2.1 (by simp) f.1 f.2.1,Lead_place f.2.2.2.2.2.2.2.1 (negNZ f.1) f.1 f.2.1,
      Lead_place f.2.2.2.2.2.2.2.2.1 (negNZ f.1) f.1 f.2.1,Lead_place f.2.2.2.2.2.2.2.2.2 (by simp) f.1 f.2.1⟩

  have Four_number {Q : ℝ[X]} {g v k x y : ℕ} {z : ℝ} (f : Four Q z k x y g v) :
      (marks x y g v).card = if x+g+v=y then 3 else 4 := by
    have := f.2.2.1
    have := f.2.2.2.1
    have := f.2.2.2.2.1
    have := f.2.2.2.2.2.1
    unfold marks
    rw [card_insert_of_notMem (by simp;omega)]
    split
    next h =>
      rw [show y-v=x+g by omega,insert_idem,card_insert_of_notMem (by simp;omega),card_singleton]
    next h =>
      rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),card_singleton]

  have Frame_size {P Q : ℝ[X]} {p g v k : ℕ} {z : ℝ} (F : Frame P Q z p g v) (kp : 0 < k) (hk : k < (minpoly ℚ z).natDegree) :
      k*P.natDegree + max g v < Q.natDegree := by
    have f := (Frame_four F) kp hk
    have deg : k*P.natDegree=k*p+k*(P.natDegree-p) := by
      rw [← Nat.left_distrib,Nat.add_sub_of_le (Frame_pd F).le]
    have := f.2.2.2.2.1
    have := f.2.2.2.2.2.1
    omega

  have Frame_apart {P Q : ℝ[X]} {p g v k : ℕ} {z : ℝ} (F : Frame P Q z p g v) (_kp : 0 < k) (hk : k+1 < (minpoly ℚ z).natDegree) :
      k*p+g+v < Q.natDegree-k*(P.natDegree-p) := by
    have deg : k*P.natDegree=k*p+k*(P.natDegree-p) := by
      rw [← Nat.left_distrib,Nat.add_sub_of_le (Frame_pd F).le]
    have s := (Frame_size F) (Nat.succ_pos _) hk
    rw [Nat.succ_mul] at s
    have := (Frame_gd F)
    omega

  have Frame_lower {P Q : ℝ[X]} {p g v k : ℕ} {z : ℝ} (F : Frame P Q z p g v) (kp : 0 < k) (hk : k+1 < (minpoly ℚ z).natDegree) :
      4 ≤ (level Q z k).card := by
    have f := (Frame_four F) kp (by omega)
    have sub := card_le_card (Four_includeMarks f)
    rwa [(Four_number f),if_neg ((Frame_apart F) kp hk).ne] at sub

  have Frame_many {P Q : ℝ[X]} {p g v K : ℕ} {z : ℝ} (F : Frame P Q z p g v) (hK : K < (minpoly ℚ z).natDegree) :
      4*(K-1) ≤ (below Q z K).card := by
    induction K with
    | zero => simp
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with e|kp
      · simp [e]
      have := ih (by omega)
      have := (Frame_lower F) kp hK
      have := next_card (Q:=Q) (z:=z) (k:=k)
      omega

  let Probe (z : ℝ) (K : ℕ) (L : (ℝ →ₗ[ℚ] ℝ)) : Prop :=
      (∀ {x}, Low z K x → L x = 0) ∧
      (L (z^K) = 1)

  have Low_scale {z x : ℝ} {K : ℕ} (h : Low z K x) (c : ℚ) : Low z K (c • x) := by
    obtain ⟨f,d,rfl⟩ := h
    exact ⟨C c*f,(degree_mul_le _ _).trans_lt (by grw [degree_C_le];simpa using d),by simp [Algebra.smul_def]⟩

  have separate {z : ℝ} {K : ℕ} (hk : K < (minpoly ℚ z).natDegree) : ∃ L, Probe z K L := by
    let S : Submodule ℚ ℝ := {
      carrier := {x | Low z K x}
      zero_mem' := lowZero
      add_mem' := fun h t => Low_add h t
      smul_mem' := fun c _ h => Low_scale h c }
    have nz : z^K ∉ S := by
      have l : Lead z K 1 (z^K) := by simpa [Lead] using (lowZero (z:=z) (k:=K))
      exact (Lead_high l) one_ne_zero hk
    obtain ⟨q,ne,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nz inferInstance
    let L : (ℝ →ₗ[ℚ] ℝ) := (Algebra.linearMap ℚ ℝ).comp ((q (z^K))⁻¹ • q)
    have app (x : ℝ) : L x = ((q (z^K))⁻¹ * q x : ℚ) := by
      simp [L,Algebra.linearMap_apply]
    refine ⟨L,?_,?_⟩
    · intro x hx
      have m : q x ∈ S.map q := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
      rw [h,Submodule.mem_bot] at m
      rw [app,m,mul_zero,Rat.cast_zero]
    · rw [app,inv_mul_cancel₀ ne,Rat.cast_one]

  have scale_apply (L : (ℝ →ₗ[ℚ] ℝ)) (a : ℚ) (x : ℝ) : L (a*x) = (a:ℝ)*L x := by
    simpa [Algebra.smul_def] using L.map_smul a x

  have Probe_read {z x : ℝ} {a : ℚ} {K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z K L) (l : Lead z K a x) : L x = (a : ℝ) := by
    have h := pr.1 l
    rw [map_sub,scale_apply,pr.2,mul_one] at h
    exact sub_eq_zero.mp h

  have Probe_zero {z : ℝ} {K k : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z K L) (lt : k < K) : L (z^k)=0 := by
    apply pr.1
    exact ⟨X^k,by rw [degree_X_pow];exact Nat.cast_lt.mpr lt,by simp⟩

  have Probe_readNext {z x : ℝ} {a : ℚ} {k : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z (k+1) L) (l : Lead z k a x) :
      L (z*x) = (a : ℝ) := by
    apply Probe_read pr (a:=a)
    unfold Lead at l ⊢
    convert (Low_step l) using 1
    ring

  have Probe_carry {z : ℝ} {K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z K L) (hK : (minpoly ℚ z).natDegree = K+1)
      (iz : IsIntegral ℤ z) : ∃ c : ℤ, L (z^(K+1)) = -(c:ℝ) := by
    have e := minpoly.aeval ℚ z
    rw [aeval_eq_sum_range,hK,sum_range_succ] at e
    have m : (minpoly ℚ z).coeff (K+1) = 1 := by
      rw [← hK]
      exact (minpoly.monic (iz.tower_top (A:=ℚ))).leadingCoeff
    rw [m,one_smul] at e
    have s := congrArg L e
    rw [map_add,map_sum,map_zero] at s
    have same := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ iz
    refine ⟨(minpoly ℤ z).coeff K,?_⟩
    rw [sum_range_succ] at s
    have van : ∑ i ∈ range K, L ((minpoly ℚ z).coeff i • z^i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [map_smul,(Probe_zero pr) (mem_range.mp hi),smul_zero]
    rw [van,zero_add,map_smul,pr.2,same,coeff_map] at s
    simp [Algebra.smul_def] at s
    linarith

  let units (P : ℝ[X]) (p : ℕ) (z : ℝ) := P - C z * X^p

  let slice (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (u : ℝ) : ℝ[X] :=
    ∑ i ∈ Q.support, C (L (u*Q.coeff i)) * X^i

  have slice_coeff (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (u : ℝ) (i : ℕ) :
      (slice L Q u).coeff i = L (u * Q.coeff i) := by
    unfold slice; rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases h : i ∈ Q.support
    · simp [h]
    · have a : Q.coeff i = 0 := by simpa using h
      simp [h,a]

  have slice_add (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (x y : ℝ) :
      slice L Q (x+y) = slice L Q x + slice L Q y := by
    ext n
    simp only [slice_coeff,coeff_add,add_mul,map_add]

  have slice_smul (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (a : ℚ) (x : ℝ) :
      slice L Q (a • x) = a • slice L Q x := by
    ext n
    rw [slice_coeff,coeff_smul,slice_coeff,smul_mul_assoc,map_smul]

  let sample (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (r : ℝ) : (ℝ →ₗ[ℚ] ℝ) := {
    toFun u := (slice L Q u).eval r
    map_add' a b := by rw [slice_add,eval_add]
    map_smul' a x := by simp only [slice_smul,eval_smul,RingHom.id_apply] }

  have sample_app (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (r u : ℝ) :
      sample L Q r u = (slice L Q u).eval r := rfl

  have units_coeff (P : ℝ[X]) (p : ℕ) (z : ℝ) (i : ℕ) :
      (units P p z).coeff i = P.coeff i - if p = i then z else 0 := by
    simp only [units,coeff_sub,coeff_C_mul_X_pow,eq_comm (a:=i) (b:=p)]

  have Rows_binary {P Q : ℝ[X]} {z : ℝ} {p : ℕ} (r : Rows P Q p z) (i : ℕ) :
      (units P p z).coeff i = 0 ∨ (units P p z).coeff i = 1 := by
    rw [units_coeff]
    split
    next h => left;rw [← h,r.2.2.2.1,sub_self]
    next h => rw [sub_zero];exact r.2.2.2.2.1 i (Ne.symm h)

  have Rows_transfer {P Q : ℝ[X]} {z : ℝ} {p : ℕ} (r : Rows P Q p z) (L : (ℝ →ₗ[ℚ] ℝ)) (u : ℝ) :
      C (L u) * (P*Q) =
        units P p z * slice L Q u + X^p * slice L Q (u*z) := by
    have e : P*Q = units P p z * Q + C z * (X^p*Q) := by unfold units; ring
    ext n
    rw [coeff_C_mul]
    have d : L u * (P*Q).coeff n = L (u*(P*Q).coeff n) := by
      rcases r.2.2.2.2.2 n with h|h <;> simp [h]
    rw [d,e,coeff_add,coeff_C_mul,mul_add,map_add,coeff_add]
    congr 1
    · rw [coeff_mul,coeff_mul,Finset.mul_sum,map_sum]
      apply sum_congr rfl
      intro i _
      rw [slice_coeff]
      rcases (Rows_binary r) i.1 with h|h <;> simp [h]
    · rw [coeff_X_pow_mul',coeff_X_pow_mul']
      split
      · rw [slice_coeff,mul_assoc]
      · simp

  have Rows_transfer_eval {P Q : ℝ[X]} {z : ℝ} {p : ℕ} (r : Rows P Q p z) (L : (ℝ →ₗ[ℚ] ℝ)) (u t : ℝ) :
      L u * (P*Q).eval t = (units P p z).eval t * sample L Q t u + t^p * sample L Q t (u*z) := by
    simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X,sample_app] using
      congrArg (Polynomial.eval t) ((Rows_transfer r) L u)

  have Rows_positive {P Q : ℝ[X]} {z t : ℝ} {p : ℕ} (r : Rows P Q p z) (tp : 0 < t) : 0 < (P*Q).eval t := by
    have one : (P*Q).coeff 0 = 1 := by simp [coeff_mul,r.1,r.2.1]
    rw [eval_eq_sum_range]
    apply sum_pos'
    · intro i hi
      have co : 0 ≤ (P*Q).coeff i := by rcases r.2.2.2.2.2 i with h|h <;> simp [h]
      exact mul_nonneg co (pow_nonneg tp.le i)
    · exact ⟨0,mem_range.mpr (Nat.succ_pos _),by rw [one,pow_zero];norm_num⟩

  have nextZero {z : ℝ} {K : ℕ} (H : (ℝ →ₗ[ℚ] ℝ)) (hK : (minpoly ℚ z).natDegree = K+1)
      (h : ∀ i ≤ K, H (z^i) = 0) : H (z^(K+1)) = 0 := by
    have e := minpoly.aeval ℚ z
    rw [aeval_eq_sum_range,hK,sum_range_succ] at e
    have m : (minpoly ℚ z).coeff (K+1) = 1 := by
      rw [← hK]
      exact (minpoly.monic (minpoly.ne_zero_iff.mp
        (ne_zero_of_natDegree_gt (by omega : 0 < (minpoly ℚ z).natDegree)))).leadingCoeff
    rw [m,one_smul] at e
    have s := congrArg H e
    rw [map_add,map_sum,map_zero] at s
    have nil : ∑ i ∈ range (K+1), H ((minpoly ℚ z).coeff i • z^i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [map_smul,h i (mem_range_succ_iff.mp hi),smul_zero]
    rwa [nil,zero_add] at s

  have Rows_noRoot {P Q : ℝ[X]} {z t : ℝ} {p K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z K L)
      (hK : (minpoly ℚ z).natDegree = K+1) (tp : 0 < t) : sample L Q t 1 ≠ 0 := by
    intro bad
    have all (i : ℕ) (hi : i ≤ K) : sample L Q t (z^i) = 0 := by
      induction i with
      | zero => rwa [pow_zero]
      | succ i ih =>
        have step := (Rows_transfer_eval r) L (z^i) t
        rw [(Probe_zero pr) hi,zero_mul,ih (by omega),mul_zero,zero_add] at step
        rw [pow_succ]
        exact (mul_eq_zero.mp step.symm).resolve_left (pow_ne_zero _ tp.ne')
    have step := (Rows_transfer_eval r) L (z^K) t
    rw [pr.2,one_mul,all K le_rfl,mul_zero,← pow_succ,nextZero _ hK all,mul_zero,zero_add] at step
    exact ((Rows_positive r) tp).ne' step

  let signal (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (K n : ℕ) : ℝ := (-1)^K * L (Q.coeff n)

  let profile (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (K p : ℕ) (t : ℝ) :=
    ∑ i ∈ Q.support, signal L Q K i * t^(i-K*p)

  have Probe_entry {Q : ℝ[X]} {z : ℝ} {n K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z K L) (l : Lead z K ((-1)^K) (Q.coeff n)) :
      signal L Q K n = 1 := by
    unfold signal; rw [(Probe_read pr) l]
    push_cast
    rw [← mul_pow]
    simp

  have Probe_shifted {Q : ℝ[X]} {z : ℝ} {n K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z K L) (l : Lead z K ((-1)^K * (-(K:ℚ))) (Q.coeff n)) :
      signal L Q K n = -(K:ℝ) := by
    unfold signal; rw [(Probe_read pr) l]
    push_cast
    rw [← mul_assoc,← mul_pow]
    simp

  have Rows_init {P Q : ℝ[X]} {z : ℝ} {p K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z K L) (kp : 0 < K)
      (hK : (minpoly ℚ z).natDegree = K+1) : profile L Q K p 0 = 1 := by
    have nz := (Lead_notDigit ((Rows_power r) K) (by simp) kp (by omega)).1
    unfold profile; rw [sum_eq_single_of_mem (K*p) (Polynomial.mem_support_iff.mpr nz)]
    · rw [Nat.sub_self,pow_zero,mul_one,(Probe_entry pr) ((Rows_power r) K)]
    intro i _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · unfold signal; rw [pr.1 ((Rows_below r) lt),mul_zero,zero_mul]
    · rw [zero_pow (by omega : i-K*p ≠ 0),mul_zero]

  have Rows_link {P Q : ℝ[X]} {z : ℝ} {p K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z K L) (t : ℝ) :
      t^(K*p) * profile L Q K p t = (-1)^K * sample L Q t 1 := by
    rw [sample_app];unfold slice profile;rw [eval_finsetSum,Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,eval_pow,eval_X,one_mul];unfold signal
    rcases lt_or_ge i (K*p) with low|le
    · simp [pr.1 ((Rows_below r) low)]
    · rw [← mul_assoc, mul_comm (t^_),mul_assoc,←pow_add,Nat.add_sub_of_le le]
      ring

  have Rows_sign {P Q : ℝ[X]} {z : ℝ} {p K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z K L) (kp : 0 < K)
      (hK : (minpoly ℚ z).natDegree = K+1) : 0 < ∑ i ∈ Q.support, signal L Q K i := by
    have cont : Continuous (profile L Q K p) := by unfold profile;fun_prop
    have init := (Rows_init r) pr kp hK
    by_contra! bad
    have hi : profile L Q K p 1 ≤ 0 := by simpa [profile] using bad
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
      cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hi,by rw [init];norm_num⟩)
    have tp : 0 < t := ht.1.lt_of_ne (by intro a;rw [← a,init] at e;norm_num at e)
    have eq := (Rows_link r) pr t
    rw [e,mul_zero] at eq
    exact (Rows_noRoot r) pr hK tp ((mul_eq_zero.mp eq.symm).resolve_left (by simp))

  let tops (Q : ℝ[X]) (z : ℝ) (K : ℕ) := frac Q \ below Q z K

  have top_iff {Q : ℝ[X]} {z : ℝ} {K n : ℕ} (kp : 0 < K) : n ∈ tops Q z K ↔ ¬Low z K (Q.coeff n) := by
    simp only [tops,below,mem_sdiff,mem_filter]
    constructor
    · exact fun h l => h.2 ⟨h.1,l⟩
    · intro h
      exact ⟨frac_iff.mpr ⟨fun e => h (lowDigit kp (.inl e)),fun e => h (lowDigit kp (.inr e))⟩,
        fun l => h l.2⟩

  have tops_add {Q : ℝ[X]} {z : ℝ} {K : ℕ} : (tops Q z K).card + (below Q z K).card = (frac Q).card :=
    card_sdiff_add_card_eq_card (filter_subset ..)

  have signal_mem {Q : ℝ[X]} {z : ℝ} {K n : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z K L) (kp : 0 < K) (h : signal L Q K n ≠ 0) : n ∈ tops Q z K := by
    rw [top_iff kp]
    intro l
    exact h (by unfold signal; rw [pr.1 l,mul_zero])

  have Four_top {Q : ℝ[X]} {z : ℝ} {g v K x y : ℕ} (f : Four Q z K x y g v) : marks x y g v ⊆ tops Q z K := by
    intro i hi
    exact (top_iff f.1).mpr (layer_iff.mp ((Four_includeMarks f) hi)).2.2

  have Four_subtotal {Q : ℝ[X]} {z : ℝ} {g v K x y : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Four Q z K x y g v) (pr : Probe z K L) (kp : 2 ≤ K) :
      ∑ i ∈ marks x y g v, signal L Q K i ≤ 0 := by
    have := f.2.2.1
    have := f.2.2.2.1
    have := f.2.2.2.2.1
    have := f.2.2.2.2.2.1
    have bound : (2:ℝ) ≤ K := by exact_mod_cast kp
    unfold marks
    rw [sum_insert (by simp;omega),(Probe_entry pr) f.2.2.2.2.2.2.1]
    by_cases eq : y-v=x+g
    · rw [eq,insert_idem,sum_insert (by simp;omega),sum_singleton,(Probe_shifted pr) f.2.2.2.2.2.2.2.1,(Probe_entry pr) f.2.2.2.2.2.2.2.2.2]
      linarith
    · rw [sum_insert (by simp;omega),sum_insert (by simp;omega),sum_singleton,
        (Probe_shifted pr) f.2.2.2.2.2.2.2.1,(Probe_shifted pr) f.2.2.2.2.2.2.2.2.1,(Probe_entry pr) f.2.2.2.2.2.2.2.2.2]
      linarith

  have Four_peak {Q : ℝ[X]} {z : ℝ} {g v K x y : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Four Q z K x y g v) (pr : Probe z K L) (kp : 2 ≤ K)
      (pos : 0 < ∑ i ∈ Q.support, signal L Q K i) :
      ∃ i, i ∉ marks x y g v ∧ 0 < signal L Q K i := by
    by_contra! h
    have sub : marks x y g v ⊆ Q.support :=
      (Four_top f).trans ((sdiff_subset).trans (filter_subset ..))
    have cut : ∑ i ∈ Q.support, signal L Q K i ≤ ∑ i ∈ marks x y g v, signal L Q K i :=
      by
        rw [←sum_sdiff sub]
        exact add_le_of_nonpos_left (sum_nonpos fun i hi => h i (mem_sdiff.mp hi).2)
    exact pos.not_ge (cut.trans ((Four_subtotal f) pr kp))

  have Frame_budget {P Q : ℝ[X]} {z : ℝ} {p g v K : ℕ} (F : Frame P Q z p g v) (hK : (minpoly ℚ z).natDegree = K+1)
      (few : (frac Q).card ≤ 4*K) : (tops Q z K).card ≤ 4 := by
    have := Frame_many F (K:=K) (by omega)
    have := tops_add (Q:=Q) (z:=z) (K:=K)
    omega

  have Frame_tied {P Q : ℝ[X]} {z : ℝ} {p g v K n : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (pr : Probe z K L) (kp : 0 < K)
      (hK : (minpoly ℚ z).natDegree = K+1) (few : (frac Q).card ≤ 4*K)
      (out : n ∉ marks (K*p) (Q.natDegree-K*(P.natDegree-p)) g v) (pos : 0 < signal L Q K n) :
      K*p+g+v=Q.natDegree-K*(P.natDegree-p) ∧
      tops Q z K = insert n (marks (K*p) (Q.natDegree-K*(P.natDegree-p)) g v) ∧
      (below Q z K).card ≤ 4*(K-1) := by
    have f := (Frame_four F) kp (by omega)
    have sub := insert_subset (signal_mem pr kp pos.ne') (Four_top f)
    have m := card_le_card sub
    have le := (Frame_budget F) hK few
    rw [card_insert_of_notMem out,(Four_number f)] at m
    split at m
    next eq =>
      refine ⟨eq,(eq_of_subset_of_card_le sub ?_).symm,?_⟩
      · rw [card_insert_of_notMem out,(Four_number f),if_pos eq]
        exact le
      · have := tops_add (Q:=Q) (z:=z) (K:=K)
        omega
    next => omega

  have Frame_tight {P Q : ℝ[X]} {p g v k K : ℕ} {z : ℝ} (F : Frame P Q z p g v) (hk : K < (minpoly ℚ z).natDegree)
      (low : (below Q z K).card ≤ 4*(K-1)) (kp : 0 < k) (lt : k < K) :
      level Q z k = marks (k*p) (Q.natDegree-k*(P.natDegree-p)) g v := by
    induction K with
    | zero => omega
    | succ j ih =>
      have lo := Frame_many F (K:=j) (by omega)
      have ct := next_card (Q:=Q) (z:=z) (k:=j)
      have hi := Frame_lower F (k:=j) (by omega) hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|e
      · subst j
        have f := (Frame_four F) kp (by omega)
        refine (eq_of_subset_of_card_le (Four_includeMarks f) ?_).symm
        rw [(Four_number f),if_neg ((Frame_apart F) kp hk).ne]
        omega
      · exact ih (by omega) (by omega) e

  have Frame_hole {P Q : ℝ[X]} {p g v k n K : ℕ} {z : ℝ} (F : Frame P Q z p g v) (hk : K < (minpoly ℚ z).natDegree)
      (few : (below Q z K).card ≤ 4*(K-1)) (kp : 0 < k) (lt : k < K)
      (left : k*p < n) (right : n < k*p+g)
      (bound : Low z (k+1) (Q.coeff n)) : Low z k (Q.coeff n) := by
    by_contra bad
    have mem : n ∈ level Q z k :=
      layer_iff.mpr ⟨frac_iff.mpr ⟨fun h => bad (lowDigit kp (.inl h)),
        fun h => bad (lowDigit kp (.inr h))⟩,bound,bad⟩
    rw [(Frame_tight F) hk few kp lt] at mem
    have s := (Frame_apart F) kp (by omega)
    simp only [marks,mem_insert,mem_singleton] at mem
    omega

  have Frame_noLower {P Q : ℝ[X]} {p g v k n K : ℕ} {z : ℝ} (F : Frame P Q z p g v) (hk : K < (minpoly ℚ z).natDegree)
      (few : (below Q z K).card ≤ 4*(K-1)) (kp : 0 < k) (lt : k < K)
      (pg : p < g) (ne : n ≠ k*p) (small : n < (k+1)*p) :
      Low z k (Q.coeff n) := by
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact (Rows_below F.1) lo
    · exact (Frame_hole F) hk few kp lt hi (by rw [Nat.succ_mul] at small;omega) ((Rows_below F.1) small)

  have Rows_peakRow {P Q : ℝ[X]} {p g n K : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (d : UnitGap P Q p g)
      (pr : Probe z K L) (kp : 0 < K) (lo : K*p < n) (hi : n < K*p+g) :
      L (Q.coeff n) + L (z * Q.coeff (n-p)) = 0 := by
    have ze := pr.1 (lowDigit kp (r.2.2.2.2.2 n))
    have le : p ≤ K*p := Nat.le_mul_of_pos_left _ kp
    rw [(Rows_row r),if_pos (by omega),map_add,map_add,map_sum] at ze
    have vanish : ∑ i ∈ off p n, L (cell P Q n i) = 0 := by
      apply sum_eq_zero
      intro i hi'
      obtain ⟨ne,nz,lt⟩ := off_iff.mp hi'
      apply pr.1
      rcases lt_or_ge i g with h|h
      · unfold cell; rw [d.2.2.1 _ ne (by omega) h,zero_mul]
        exact lowZero
      · exact (Rows_digitCell r) ne ((Rows_below r) (by omega))
    rwa [vanish,add_zero] at ze

  have Frame_identify {P Q : ℝ[X]} {p g v n K : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (pr : Probe z K L) (kp : 2 ≤ K)
      (hk : K < (minpoly ℚ z).natDegree)
      (few : (below Q z K).card ≤ 4*(K-1))
      (ties : K*p+g+v=Q.natDegree-K*(P.natDegree-p))
      (top : tops Q z K = insert n (marks (K*p) (Q.natDegree-K*(P.natDegree-p)) g v))
      (lo : K*p < n) (hi : n < K*p+g) (pos : 0 < signal L Q K n) : n=K*p+p := by
    have a := F.1.2.2.1
    have b : 0 < K := by omega
    have f := (Frame_four F) b hk
    have l := f.2.2.2.2.1
    have u := (Rows_peakRow F.1) F.2.2.1 pr b lo hi
    have notlow : ¬Low z (K-1) (Q.coeff (n-p)) := by
      intro h
      have step := (Low_step h)
      rw [Nat.sub_add_cancel b] at step
      rw [pr.1 step,add_zero] at u
      unfold signal at pos; rw [u,mul_zero] at pos
      exact lt_irrefl _ pos
    have eq : (K-1)*p+p=K*p := by rw [← Nat.succ_mul,show (K-1).succ = K by omega]
    have m : n-p ∈ tops Q z K := by
      rw [top_iff b]
      intro h
      apply notlow
      apply (Frame_hole F) hk few (by omega) (by omega) (by omega) (by omega)
      rwa [Nat.sub_add_cancel b]
    rw [top] at m
    simp only [marks,mem_insert,mem_singleton] at m
    omega

  have Rows_short {P Q : ℝ[X]} {z : ℝ} {p n g : ℕ} (r : Rows P Q p z) (u : UnitGap P Q p g) (ng : n < g) (np : n ≤ p) :
      (P*Q).coeff n = Q.coeff n + if n = p then z else 0 := by
    have h : ∑ i ∈ off p n, cell P Q n i = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨ne,j,le⟩ := off_iff.mp hi
      unfold cell; rw [u.2.2.1 i ne (by omega) (le.trans_lt ng),zero_mul]
    rw [(Rows_row r),h,add_zero]
    rcases np.eq_or_lt with e|e
    · simp [e,r.2.1]
    · rw [if_neg e.not_ge,if_neg e.ne]

  have Rows_firstPair {P Q : ℝ[X]} {z : ℝ} {p g : ℕ} (r : Rows P Q p z) (u : UnitGap P Q p g) (pg : p < g)
      (zp : 0 < z) (zl : z < 1) (qn : ∀ i, 0 ≤ Q.coeff i) :
      Q.coeff p = 1-z ∧ Q.coeff (p+g) = z ∧ P.coeff (p+g) = 0 := by
    have b := r.2.2.2.2.2 p
    rw [(Rows_short r) u pg le_rfl,if_pos rfl] at b
    have q : Q.coeff p = 1-z := by rcases b with h|h <;> linarith [qn p]
    have mem : g ∈ off p (p+g) := off_iff.mpr ⟨pg.ne',u.1.ne',by omega⟩
    let S := (off p (p+g)).erase g
    have binary (i : ℕ) (hi : i ∈ S) : cell P Q (p+g) i = 0 ∨ cell P Q (p+g) i = 1 := by
      obtain ⟨diff,h⟩ := mem_erase.mp hi
      obtain ⟨ne,j,le⟩ := off_iff.mp h
      unfold cell
      rcases lt_or_gt_of_ne diff with lt|gt
      · left;rw [u.2.2.1 i ne (by omega) lt,zero_mul]
      have c := r.2.2.2.2.2 (p+g-i)
      rw [(Rows_short r) u (by omega) (by omega),if_neg (by omega),add_zero] at c
      rcases r.2.2.2.2.1 i ne with e|e
      · left;rw [e,zero_mul]
      · rwa [e,one_mul]
    have v := r.2.2.2.2.2 (p+g)
    rw [(Rows_row r),if_pos (by omega),Nat.add_sub_cancel_left,u.2.2.2.2,mul_zero,zero_add,
      ←add_sum_erase _ _ mem,show cell P Q (p+g) g=1-z by simp [cell,u.2.2.2.1,q]] at v
    have van : ∀ i ∈ S, cell P Q (p+g) i = 0 := by
      intro i hi
      have e := single_le_sum (s:=S) (f:=cell P Q (p+g))
        (fun j hj => by rcases binary j hj with h|h <;> simp [h]) hi
      unfold S at e
      apply (binary i hi).resolve_right
      intro bad
      rcases v with h|h <;> linarith [qn (p+g)]
    have pn := van (p+g) (mem_erase.mpr ⟨by have := r.2.2.1;omega,off_iff.mpr
      ⟨by omega,by omega,le_rfl⟩⟩)
    simp only [cell,Nat.sub_self,r.2.1,mul_one] at pn
    rw [sum_eq_zero van,add_zero] at v
    exact ⟨q,by rcases v with h|h <;> linarith [qn (p+g)],pn⟩

  let Duo (z : ℝ) (k : ℕ) (a b : ℚ) (x : ℝ) : Prop :=
    Lead z k b (x - (a:ℝ)*z^(k+1))

  have duoStep {z w x y : ℝ} {a b c d : ℚ} {k : ℕ} (prev : Duo z k a b y) (here : Duo z (k+1) c d w)
      (row : Low z (k+1) (x + (z*y+w))) : Duo z (k+1) (-a-c) (-b-d) x := by
    unfold Duo Lead at prev here ⊢
    convert Low_sub (Low_sub row (Low_step prev)) here using 1
    push_cast
    ring

  have duoZero {z : ℝ} {k : ℕ} : Duo z k 0 0 0 := by simpa [Duo,Lead] using (lowZero (z:=z) (k:=k))

  have Duo_read {z x : ℝ} {a b : ℚ} {k : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} {m : ℤ} (pr : Probe z (k+1) L)
      (carry : L (z^(k+1+1)) = -(m:ℝ)) (h : Duo z k a b x) :
      L (z*x) = (b:ℝ) - (a:ℝ)*m := by
    have t := (Probe_readNext pr) h
    rw [mul_sub,show z*((a:ℝ)*z^(k+1)) = (a:ℝ)*z^(k+1+1) by ring,
      map_sub,scale_apply,carry] at t
    linarith

  have Frame_second {P Q : ℝ[X]} {p g v K : ℕ} {z : ℝ} (F : Frame P Q z p g v) (zp : 0 < z) (zl : z < 1)
      (qn : ∀ i, 0 ≤ Q.coeff i) (pg : p < g)
      (hk : K < (minpoly ℚ z).natDegree) (few : (below Q z K).card ≤ 4*(K-1))
      (k : ℕ) (lt : k < K) :
      Duo z k ((-1)^(k+1)) ((-1)^k) (Q.coeff ((k+1)*p)) ∧
      Duo z k ((-1)^(k+1)*(-(↑k+1))) ((-1)^(k+1)*k) (Q.coeff ((k+1)*p+g)) := by
    obtain ⟨qp,qg,pg0⟩ := (Rows_firstPair F.1) F.2.2.1 pg zp zl qn
    induction k with
    | zero =>
      constructor <;> unfold Duo Lead <;> push_cast <;> simp only [zero_add,one_mul,qp,qg] <;>
        convert (lowZero (z:=z) (k:=0)) using 1 <;> ring
    | succ k ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have mul : (k+1+1)*p=(k+1)*p+p := Nat.succ_mul _ _
      have main : Duo z (k+1) ((-1)^(k+1+1)) ((-1)^(k+1)) (Q.coeff ((k+1+1)*p)) := by
        let m := (k+1+1)*p
        have rem : Low z (k+1) (∑ i ∈ off p m, cell P Q m i) := by
          apply Low_sum
          intro i hi
          obtain ⟨ne,pos,le⟩ := off_iff.mp hi
          rcases lt_or_ge i g with h|h
          · unfold cell; rw [F.2.2.1.2.2.1 i ne (by omega) h,zero_mul];exact lowZero
          · exact (Rows_digitCell F.1) ne ((Rows_below F.1) (by unfold m at *;omega))
        have row := lowDigit (z:=z) (Nat.succ_pos k) (F.1.2.2.2.2.2 m)
        have eq : m=(k+1)*p+p := mul
        rw [(Rows_row F.1),if_pos (by omega),show m-p=(k+1)*p by omega,← add_assoc] at row
        have h := (Low_sub row) rem
        rw [add_sub_cancel_right] at h
        have s := duoStep a duoZero (x:=Q.coeff m) (by rwa [add_zero])
        simpa [pow_succ,m] using s
      refine ⟨main,?_⟩
      let n := (k+1+1)*p+g
      have ng : n=(k+1)*p+p+g := by unfold n;rw [mul]
      have mem : g ∈ off p n := off_iff.mpr ⟨pg.ne',F.2.2.1.1.ne',by omega⟩
      have rem : Low z (k+1) (∑ i ∈ (off p n).erase g, cell P Q n i) := by
        apply Low_sum
        intro i hi
        obtain ⟨diff,hi⟩ := mem_erase.mp hi
        obtain ⟨ne,pos,le⟩ := off_iff.mp hi
        rcases lt_or_gt_of_ne diff with h|h
        · unfold cell; rw [F.2.2.1.2.2.1 i ne (by omega) h,zero_mul];exact lowZero
        by_cases e : i=p+g
        · unfold cell; rw [e,pg0,zero_mul];exact lowZero
        apply (Rows_digitCell F.1) ne
        exact (Frame_noLower F) hk few (Nat.succ_pos k) lt pg (by omega) (by omega)
      have row := lowDigit (z:=z) (Nat.succ_pos k) (F.1.2.2.2.2.2 n)
      rw [(Rows_row F.1),if_pos (by omega),show n-p=(k+1)*p+g by omega,
        ←add_sum_erase _ _ mem,show cell P Q n g=Q.coeff ((k+1+1)*p) by simp [cell,n,F.2.2.1.2.2.2.1],
        ←add_assoc,←add_assoc,add_assoc (Q.coeff n)] at row
      have h := (Low_sub row) rem
      rw [add_sub_cancel_right] at h
      have shift := duoStep b main h
      convert shift using 1 <;> push_cast <;> ring

  have Four_onlyNegative {Q : ℝ[X]} {z : ℝ} {g v K n x y : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Four Q z K x y g v) (pr : Probe z K L)
      (ties : x+g+v=y) (top : tops Q z K = insert n (marks x y g v))
      (pos : 0 < signal L Q K n) (i : ℕ) (ne : i ≠ x+g) : 0 ≤ signal L Q K i := by
    by_contra! bad
    have mem := signal_mem pr f.1 bad.ne
    rw [top] at mem
    simp only [marks,mem_insert,mem_singleton] at mem
    rcases mem with h|h|h|h|h
    · exact bad.not_ge (h.symm ▸ pos.le)
    · rw [h,(Probe_entry pr) f.2.2.2.2.2.2.1] at bad;norm_num at bad
    · exact ne h
    · omega
    · rw [h,(Probe_entry pr) f.2.2.2.2.2.2.2.2.2] at bad;norm_num at bad

  have Rows_balance {P Q : ℝ[X]} {z : ℝ} {p K : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z K L) (kp : 0 < K)
      (m : ℕ) (nn : ∀ i, i ≠ m → 0 ≤ signal L Q K i) :
      (-1)^K * L (z * Q.coeff m) ≤ 0 := by
    have eq := pr.1 (lowDigit kp (r.2.2.2.2.2 (p+m)))
    rw [(Rows_row r),if_pos (by omega),Nat.add_sub_cancel_left,map_add,map_add,map_sum] at eq
    have a := nn (p+m) (by have := r.2.2.1;omega)
    have b : 0 ≤ (-1)^K * ∑ i ∈ off p (p+m), L (cell P Q (p+m) i) := by
      rw [Finset.mul_sum]
      apply sum_nonneg
      intro i hi
      obtain ⟨ne,_,le⟩ := off_iff.mp hi
      unfold cell
      rcases r.2.2.2.2.1 _ ne with h|h
      · rw [h,zero_mul,map_zero,mul_zero]
      · rw [h,one_mul]
        exact nn _ (by omega)
    unfold signal at a
    have t := congrArg (fun u : ℝ => (-1)^K * u) eq
    linarith only [t,a,b]

  have Frame_clash {P Q : ℝ[X]} {z : ℝ} {p g v k n : ℕ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (pr : Probe z (k+1) L) (kp : 0 < k)
      (hK : (minpoly ℚ z).natDegree = k+1+1)
      (zp : 0 < z) (zl : z < 1) (iz : IsIntegral ℤ z) (qn : ∀ i, 0 ≤ Q.coeff i)
      (few : (frac Q).card ≤ 4*(k+1))
      (lo : (k+1)*p < n) (hi : n < (k+1)*p+g) (pos : 0 < signal L Q (k+1) n) : False := by
    have sk : 0 < k+1 := Nat.succ_pos k
    have hk : k+1 < (minpoly ℚ z).natDegree := by omega
    have f := (Frame_four F) sk hk
    have out : n ∉ marks ((k+1)*p) (Q.natDegree-(k+1)*(P.natDegree-p)) g v := by
      simp only [marks,mem_insert,mem_singleton]
      have u := f.2.2.2.2.1
      intro h
      have e : n=Q.natDegree-(k+1)*(P.natDegree-p)-v := by omega
      rw [e,(Probe_shifted pr) f.2.2.2.2.2.2.2.2.1] at pos
      have h0 : 0 ≤ ((k+1:ℕ):ℝ) := by positivity
      linarith
    obtain ⟨ties,top,tight⟩ := (Frame_tied F) pr sk hK few out pos
    have idx := (Frame_identify F) pr (by omega) hk tight ties top lo hi pos
    subst n
    obtain ⟨u,w⟩ := (Frame_second F) zp zl qn (by omega) hk tight k (by omega)
    obtain ⟨c,hc⟩ := (Probe_carry pr) hK iz
    have pair := (Rows_peakRow F.1) F.2.2.1 pr sk lo hi
    rw [Nat.add_sub_cancel,Duo_read pr hc u] at pair
    have nonneg : 0 ≤ c := by
      have aux : (0:ℝ) < 1+c := by
        convert pos using 1
        unfold signal
        rw [show L (Q.coeff ((k+1)*p+p)) = - L (z*Q.coeff ((k+1)*p)) by
          rw [Duo_read pr hc u];linarith, Duo_read pr hc u]
        push_cast
        have sq : (-1:ℝ)^k*(-1)^k=1 := by rw [←mul_pow];simp
        rw [pow_succ]
        linear_combination -(1+(c:ℝ))*sq
      have a : (0:ℤ) < 1+c := by exact_mod_cast aux
      omega
    have last := (Rows_balance F.1) pr sk ((k+1)*p+g) ((Four_onlyNegative f) pr ties top pos)
    rw [Duo_read pr hc w] at last
    push_cast at last
    have sq : (-1:ℝ)^(k+1)*(-1)^(k+1)=1 := by rw [←mul_pow];simp
    have a : 0 < (k:ℝ) := by exact_mod_cast kp
    have b : 0 ≤ (c:ℝ) := by exact_mod_cast nonneg
    have neg : (k:ℝ)+(k+1)*c ≤ 0 := by
      convert last using 1
      linear_combination -((k:ℝ)+(k+1)*c)*sq
    nlinarith

  have reverse_count (Q : ℝ[X]) : (frac Q.reverse).card ≤ (frac Q).card := by
    apply card_le_card_of_injOn (revAt Q.natDegree)
    · intro i hi
      simpa only [Finset.mem_coe,frac_iff,coeff_reverse] using hi
    · intro i _ j _ e
      simpa only [revAt_invol] using congrArg (revAt Q.natDegree) e

  have Frameside {P Q : ℝ[X]} {p g v K n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (pr : Probe z K L) (kp : 0 < K)
      (pos : 0 < signal L Q K n) : K*p ≤ n := by
    by_contra! h
    exact (top_iff kp).mp (signal_mem pr kp pos.ne') ((Rows_below F.1) h)

  have Frame_count {P Q : ℝ[X]} {p g v k : ℕ} {z : ℝ} (F : Frame P Q z p g v) (kp : 0 < k)
      (hK : (minpoly ℚ z).natDegree = k+1+1)
      (zp : 0 < z) (zl : z < 1) (iz : IsIntegral ℤ z) (qn : ∀ i, 0 ≤ Q.coeff i) :
      4*(k+1) < (frac Q).card := by
    by_contra! few
    have sk : 0 < k+1 := Nat.succ_pos k
    have hk : k+1 < (minpoly ℚ z).natDegree := by omega
    obtain ⟨L,pr⟩ := separate hk
    have f := (Frame_four F) sk hk
    obtain ⟨n,out,pos⟩ := (Four_peak f) pr (by omega) ((Rows_sign F.1) pr sk hK)
    obtain ⟨ties,_,_⟩ := (Frame_tied F) pr sk hK few out pos
    simp only [marks,mem_insert,mem_singleton] at out
    have ll := Frameside F pr sk pos
    rcases lt_or_ge n ((k+1)*p+g) with lt|ge
    · exact (Frame_clash F) pr kp hK zp zl iz qn few (by omega) lt pos
    have sup : n ≤ Q.natDegree := le_natDegree_of_ne_zero
      (frac_iff.mp (mem_sdiff.mp (signal_mem pr sk pos.ne')).1).1
    have t : 0 < signal L Q.reverse (k+1) (Q.natDegree-n) := by
      unfold signal
      rwa [coeff_reverse,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self sup]
    have rr := Frameside (Frame_flip F) pr sk t
    exact Frame_clash (Frame_flip F) pr kp hK zp zl iz (fun i => by rw [coeff_reverse];exact qn _)
      ((reverse_count Q).trans few) (by omega) (by omega) t

  have count_of_degree {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (hp : P.Monic) (hq : Q.Monic)
      (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1) (pn : ∀ i, 0 ≤ P.coeff i)
      (qn : ∀ i, 0 ≤ Q.coeff i) (prod : ∀ i, (P*Q).coeff i=0 ∨ (P*Q).coeff i=1)
      (eq : P.coeff p=z) (other : ∀ i, i ≠ p → P.coeff i=0 ∨ P.coeff i=1)
      (zp : 0 < z) (zl : z < 1) (iz : IsIntegral ℤ z) (degree : 3 ≤ (minpoly ℚ z).natDegree) :
      let h := (minpoly ℚ z).natDegree
      4*(h-1)+1 ≤ (Q.support.filter fun i => Q.coeff i ≠ 1).card ∧
        ∃ g v, UnitGap P Q p g ∧ UnitGap P.reverse Q.reverse (P.natDegree-p) v ∧
          (h-1)*P.natDegree + max g v < Q.natDegree := by
    intro h
    have pp : 0 < p := Nat.pos_of_ne_zero (fun e => zl.ne (eq.symm.trans (e.symm ▸ p0)))
    have pd : p < P.natDegree := by
      apply (le_natDegree_of_ne_zero (show P.coeff p ≠ 0 by rw [eq];exact zp.ne')).lt_of_ne
      intro e
      exact zl.ne (eq.symm.trans (by rw [e];exact hp.leadingCoeff))
    have r : Rows P Q p z := ⟨p0,q0,pp,eq,other,prod⟩
    obtain ⟨g,v,F⟩ := (Rows_frame r) hp hq pd pn qn
    have h3 : 3 ≤ h := degree
    have ct := Frame_count F (k:=h-2) (by omega) (show h=h-2+1+1 by omega) zp zl iz qn
    rw [show h-2+1=h-1 by omega] at ct
    exact ⟨ct,g,v,F.2.2.1,F.2.2.2,Frame_size F (k:=h-1) (by omega) (show h-1<h by omega)⟩

  have real_roots {z : ℝ} (iz : IsIntegral ℚ z) (deg : (minpoly ℚ z).natDegree ≤ 2)
      (u : ℂ) (ru : aeval u (minpoly ℚ z) = 0) : u.im = 0 := by
    let f := minpoly ℚ z
    have rz : aeval (z:ℂ) f = 0 := by
      change aeval (algebraMap ℝ ℂ z) (minpoly ℚ z) = 0
      rw [aeval_algebraMap_apply,minpoly.aeval,map_zero]
    have d : 0 < f.natDegree := minpoly.natDegree_pos iz
    have e : f.natDegree ≤ 2 := deg
    have mon : f.coeff f.natDegree = 1 := (minpoly.monic iz).leadingCoeff
    change aeval u f=0 at ru
    rw [aeval_eq_sum_range] at rz ru
    rcases (show f.natDegree=1 ∨ f.natDegree=2 by omega) with h|h
    · rw [h] at mon rz ru
      simp only [sum_range_succ,sum_range_zero,zero_add,mon,one_smul,pow_one,pow_zero] at rz ru
      have eq : u=(z:ℂ) := by linear_combination ru - rz
      rw [eq,Complex.ofReal_im]
    · rw [h] at mon rz ru
      simp only [sum_range_succ,sum_range_zero,zero_add,mon,one_smul,pow_one,pow_zero] at rz ru
      simp only [Algebra.smul_def, show ∀ c : ℚ, algebraMap ℚ ℂ c=(c:ℂ) from fun c => rfl] at rz ru
      have eq : (u-z)*(u+z+(f.coeff 1:ℂ))=0 := by linear_combination ru-rz
      rcases mul_eq_zero.mp eq with q|q
      · rw [sub_eq_zero.mp q,Complex.ofReal_im]
      · simpa using congrArg Complex.im q

  have nine {P Q : ℝ[X]} {p : ℕ} {z : ℝ}
      (hp : P.Monic) (hq : Q.Monic) (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
      (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (prod : ∀ i, (P*Q).coeff i=0 ∨ (P*Q).coeff i=1)
      (eq : P.coeff p=z) (other : ∀ i, i ≠ p → P.coeff i=0 ∨ P.coeff i=1)
      (zp : 0 < z) (zl : z < 1) :
      let h := (minpoly ℚ z).natDegree
      let n := (Q.support.filter fun i => Q.coeff i ≠ 1).card
      3 ≤ h ∧ 9 ≤ n ∧ 4*(h-1)+1 ≤ n ∧
        ∃ g v, UnitGap P Q p g ∧ UnitGap P.reverse Q.reverse (P.natDegree-p) v ∧
          (h-1)*P.natDegree + max g v < Q.natDegree := by
    have iz : IsIntegral ℤ z := eq ▸ coeff_isIntegral hp hq prod p
    have deg : 3 ≤ (minpoly ℚ z).natDegree := by
      by_contra! lo
      have tr : ∀ i, ∀ u : ℂ, aeval u (minpoly ℚ (P.coeff i))=0 → u.im=0 := by
        intro i u
        by_cases ip : i=p
        · rw [ip,eq]
          exact real_roots (iz.tower_top (A:=ℚ)) (by omega) u
        rcases other i ip with h|h
        · simp [h,minpoly.zero];rintro rfl;exact Complex.zero_im
        · intro root
          rw [h,minpoly.one,map_sub,aeval_X,map_one] at root
          rw [sub_eq_zero.mp root,Complex.one_im]
      rcases zero_one_of_totally_real hp hq pn qn p0 q0 prod tr p with h|h <;> linarith
    obtain ⟨count,len⟩ := count_of_degree hp hq p0 q0 pn qn prod eq other zp zl iz deg
    exact ⟨deg,by omega,count,len⟩

  let Cubic (z : ℝ) (c a m : ℤ) : Prop :=
      ((minpoly ℚ z).natDegree = 3) ∧
      (0 < z) ∧
      (z < 1) ∧
      (z^3 + c*z^2 + a*z = (m:ℝ)) ∧
      (1 ≤ m)

  have Rows_nonreal {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (hp : P.Monic) (hq : Q.Monic)
      (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (zp : 0 < z) (zl : z < 1) :
      ∃ u : ℂ, aeval u (minpoly ℚ z)=0 ∧ u.im ≠ 0 := by
    by_contra! h
    have tr : ∀ i, ∀ u : ℂ, aeval u (minpoly ℚ (P.coeff i))=0 → u.im=0 := by
      intro i u
      by_cases ip : i=p
      · rw [ip,r.2.2.2.1]
        exact h u
      rcases r.2.2.2.2.1 i ip with t|t
      · simp [t,minpoly.zero];rintro rfl;exact Complex.zero_im
      · intro root
        rw [t,minpoly.one,map_sub,aeval_X,map_one] at root
        rw [sub_eq_zero.mp root,Complex.one_im]
    have := r.2.2.2.1
    rcases zero_one_of_totally_real hp hq pn qn r.1 r.2.1 r.2.2.2.2.2 tr p with h|h <;> linarith

  have norm_pos (z : ℝ) (a c m : ℤ) (zp : 0 < z) (u : ℂ) (im : u.im ≠ 0)
      (rz : z^3+c*z^2+a*z=(m:ℝ)) (ru : u^3+c*u^2+a*u=(m:ℂ)) :
      1 ≤ m := by
    have rz' : (z:ℂ)^3+c*(z:ℂ)^2+a*z=(m:ℂ) := by exact_mod_cast rz
    have h : (u-z)*(u^2+(z+c)*u+((z:ℂ)^2+c*z+a))=0 := by linear_combination ru-rz'
    have ne : u ≠ (z:ℂ) := by intro eq; exact im (by rw [eq,Complex.ofReal_im])
    have q := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
    have hi := congrArg Complex.im q
    have hr := congrArg Complex.re q
    simp only [pow_two,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.intCast_im,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.intCast_re,Complex.zero_im,
      Complex.zero_re] at hi hr
    have s : 2*u.re+z+(c:ℝ)=0 := by
      apply (mul_eq_zero.mp (show (2*u.re+z+(c:ℝ))*u.im=0 by linear_combination hi)).resolve_right im
    have v : z^2+c*z+(a:ℝ)=u.re^2+u.im^2 := by linear_combination hr-u.re*s
    have l : 0 < (m:ℝ) := by
      rw [←rz,show z^3+(c:ℝ)*z^2+a*z=z*(z^2+c*z+(a:ℝ)) by ring,v]
      exact mul_pos zp (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero im))
    have : 0 < m := by exact_mod_cast l
    omega

  have cubic_exists {z : ℝ} (iz : IsIntegral ℤ z) (zp : 0 < z) (zl : z < 1)
      (deg : (minpoly ℚ z).natDegree=3)
      (ne : ∃ u : ℂ, aeval u (minpoly ℚ z)=0 ∧ u.im ≠ 0) :
      ∃ c a m, Cubic z c a m := by
    obtain ⟨u,ru,im⟩ := ne
    have rz := minpoly.aeval ℚ z
    have mon : (minpoly ℚ z).coeff 3 = 1 := by
      rw [←deg]
      exact (minpoly.monic (iz.tower_top (A:=ℚ))).leadingCoeff
    rw [aeval_eq_sum_range,deg] at ru rz
    simp only [sum_range_succ,sum_range_zero,zero_add,mon,one_smul,pow_zero,pow_one] at ru rz
    let f := minpoly ℤ z
    let c := f.coeff 2
    let a := f.coeff 1
    let m := -f.coeff 0
    have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ iz
    simp [eq,coeff_map,Algebra.smul_def] at ru rz
    have r : z^3+c*z^2+a*z=(m:ℝ) := by
      unfold m c a f
      push_cast
      linear_combination rz
    have t : u^3+c*u^2+a*u=(m:ℂ) := by
      unfold m c a f
      push_cast
      linear_combination ru
    exact ⟨c,a,m,deg,zp,zl,r,norm_pos z a c m zp u im r t⟩

  let Lat (z x : ℝ) : Prop := ∃ i j k : ℤ, x = i+j*z+k*z^2

  have Lat_add {z x y : ℝ} (u : Lat z x) (v : Lat z y) : Lat z (x+y) := by
    obtain ⟨i,j,k,rfl⟩ := u
    obtain ⟨l,s,t,rfl⟩ := v
    exact ⟨i+l,j+s,k+t,by push_cast;ring⟩

  have Lat_sub {z x y : ℝ} (u : Lat z x) (v : Lat z y) : Lat z (x-y) := by
    obtain ⟨i,j,k,rfl⟩ := u
    obtain ⟨l,s,t,rfl⟩ := v
    exact ⟨i-l,j-s,k-t,by push_cast;ring⟩

  have Lat_step {z x : ℝ} {c a m : ℤ} (u : Lat z x) (C : Cubic z c a m) : Lat z (z*x) := by
    obtain ⟨i,j,k,rfl⟩ := u
    exact ⟨k*m,i-k*a,j-k*c,by push_cast;linear_combination (k:ℝ)*C.2.2.2.1⟩

  have lat_zero {z : ℝ} : Lat z 0 := ⟨0,0,0,by simp⟩

  have lat_digit {z x : ℝ} (t : x=0 ∨ x=1) : Lat z x := by
    rcases t with rfl|rfl
    · exact lat_zero
    exact ⟨1,0,0,by simp⟩

  have lat_sum {z : ℝ} (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ s, Lat z (f i)) :
      Lat z (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];exact lat_zero
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact Lat_add (h _ (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

  have Rows_lattice {P Q : ℝ[X]} {p : ℕ} {z : ℝ} {c a m : ℤ} (r : Rows P Q p z) (C : Cubic z c a m) (n : ℕ) : Lat z (Q.coeff n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have t := lat_digit (z:=z) (r.2.2.2.2.2 n)
      rw [(Rows_row r)] at t
      have u : Lat z (if p ≤ n then z * Q.coeff (n-p) else 0) := by
        split
        · exact Lat_step (ih _ (by have := r.2.2.1;omega)) C
        · exact lat_zero
      have v : Lat z (∑ i ∈ off p n, cell P Q n i) := by
        apply lat_sum
        intro i hi
        obtain ⟨np,nz,le⟩ := off_iff.mp hi
        unfold cell
        rcases r.2.2.2.2.1 i np with h|h
        · rw [h,zero_mul];exact lat_zero
        · rw [h,one_mul];exact ih _ (by omega)
      simpa using (Lat_sub t) ((Lat_add u) v)

  have intScale (L : (ℝ →ₗ[ℚ] ℝ)) (i : ℤ) (x : ℝ) : L (i*x) = (i:ℝ)*L x := by
    simpa using scale_apply L (i:ℚ) x

  have Probe_const {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) : L 1=0 := by simpa using (Probe_zero pr) (show 0 < 2 by decide)

  have Probe_first {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) : L z=0 := by simpa using (Probe_zero pr) (show 1 < 2 by decide)

  have Probe_integral {z x : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (v : Lat z x) : ∃ i : ℤ, L x = (i:ℝ) := by
    obtain ⟨i,j,k,rfl⟩ := v
    have l : L i=0 := by simpa [(Probe_const pr)] using intScale L i 1
    exact ⟨k,by rw [map_add,map_add,l,intScale,intScale,(Probe_first pr),pr.2];ring⟩

  have Probe_cube {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (C : Cubic z c a m) : L (z^3) = -(c:ℝ) := by
    have h := congrArg L C.2.2.2.1
    have l : L m=0 := by simpa [(Probe_const pr)] using intScale L m 1
    rw [map_add,map_add,intScale,intScale,pr.2,(Probe_first pr),l] at h
    linarith

  have Probe_digit {z x : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (e : x=0 ∨ x=1) : L x=0 := by
    rcases e with rfl|rfl
    · exact map_zero L
    exact (Probe_const pr)

  have Probe_digitZ {z x : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (e : x=0 ∨ x=1) : L (z*x)=0 := by
    rcases e with rfl|rfl <;> simp [(Probe_first pr)]

  have Probe_lift {z x : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (C : Cubic z c a m) (v : Lat z x)
      (lo : 0 ≤ x) (hi : x ≤ 1) (top : L x = 0) :
      (L (z*x) = -1 → x=1-z) ∧ (L (z*x) = 1 → x=z) := by
    obtain ⟨i,j,k,rfl⟩ := v
    have l : L i=0 := by simpa [(Probe_const pr)] using intScale L i 1
    rw [map_add,map_add,l,intScale,intScale,(Probe_first pr),pr.2] at top
    have hk : (k:ℝ)=0 := by linarith
    simp only [hk,zero_mul,add_zero] at lo hi ⊢
    rw [mul_add,mul_comm z (i:ℝ),show z*(j*z)=(j:ℝ)*z^2 by ring,map_add,intScale,intScale,
      (Probe_first pr),pr.2,mul_zero,zero_add,mul_one]
    have := C.2.1
    have := C.2.2.1
    constructor
    · intro e
      rw [e] at lo hi ⊢
      have t : 0 < i := by exact_mod_cast (show (0:ℝ) < i by linarith)
      have s : i < 2 := by exact_mod_cast (show (i:ℝ) < 2 by linarith)
      rw [show i=1 by omega];push_cast;ring
    · intro e
      rw [e] at lo hi ⊢
      have t : -1 < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
      have s : i < 1 := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
      rw [show i=0 by omega];simp

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1036-L1039 (via LTS Wiki)
  have eval_one_coeff_sum (P : ℝ[X]) :
      P.eval 1=∑ n ∈ P.support, P.coeff n := by
    rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum]

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1041-L1048 (via LTS Wiki)
  have binary_eval_one {P : ℝ[X]} (ph : ∀ i, P.coeff i=0 ∨ P.coeff i=1) :
      P.eval 1=(P.support.card:ℝ) := by
    rw [eval_one_coeff_sum]
    have equality : ∀ n ∈ P.support, P.coeff n=(1:ℝ) := by
      intro n mem
      exact (ph n).resolve_left (mem_support_iff.mp mem)
    rw [Finset.sum_congr rfl equality]
    simp

  have Cubic_mass {u N : ℕ} {z x : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (C : Cubic z c a m) (pr : Probe z 2 L) (eq : ((u:ℝ)+z)*x=(N:ℝ)) :
      x = L x * ((u:ℝ)^2 - (c+z)*u + (m:ℝ)/z) := by
    let M : ℤ := (u:ℤ)^3-c*u^2+a*u+m
    let y : ℝ := (u:ℝ)^2-(c+z)*u+(a+c*z+z^2)
    have prod : ((u:ℝ)+z)*y=(M:ℝ) := by
      unfold y M
      push_cast
      linear_combination C.2.2.2.1
    have h : (M:ℝ)*x=(N:ℝ)*y := by rw [←prod,←eq];ring
    have d (i : ℤ) : L i=0 := by simpa [(Probe_const pr)] using intScale L i 1
    have ly : L y = 1 := by
      have e : y = ((u:ℤ)^2-c*u+a:ℤ) + ((c-(u:ℤ):ℤ):ℝ)*z + z^2 := by
        unfold y;push_cast;ring
      rw [e,map_add,map_add,d,intScale,(Probe_first pr),pr.2];ring
    have h' := congrArg L h
    rw [intScale, show (N:ℝ)=((N:ℤ):ℝ) by simp,intScale,ly,mul_one,Int.cast_natCast] at h'
    have div : (m:ℝ)/z=(a:ℝ)+c*z+z^2 := by
      apply (div_eq_iff C.2.1.ne').mpr
      linear_combination -C.2.2.2.1
    rw [div]
    apply mul_left_cancel₀ (show (u:ℝ)+z ≠ 0 from (add_pos_of_nonneg_of_pos (by positivity) C.2.1).ne')
    change ((u:ℝ)+z)*x=((u:ℝ)+z)*(L x*y)
    rw [eq,←h',←prod];ring

  have Rows_mass {P Q : ℝ[X]} {p u : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (C : Cubic z c a m) (pr : Probe z 2 L)
      (eu : (units P p z).support.card=u) :
      Q.eval 1 = L (Q.eval 1) * ((u:ℝ)^2 - (c+z)*u + (m:ℝ)/z) ∧
      1 ≤ L (Q.eval 1) := by
    have up : P.eval 1=(u:ℝ)+z := by
      have hh := binary_eval_one (Rows_binary r)
      rw [eu] at hh;unfold units at hh;rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at hh
      exact sub_eq_iff_eq_add.mp hh
    have e := binary_eval_one r.2.2.2.2.2
    rw [eval_mul,up] at e
    refine ⟨(Cubic_mass C) pr e,?_⟩
    rw [eval_one_coeff_sum]
    have p1 := (Rows_sign r) pr (by decide) C.1
    simp only [signal,even_two.neg_one_pow,one_mul] at p1
    obtain ⟨k,hk⟩ := (Probe_integral pr) (lat_sum Q.support Q.coeff fun i _ => (Rows_lattice r) C i)
    rw [map_sum] at hk ⊢
    rw [hk] at p1 ⊢
    have kt : 0 < k := by exact_mod_cast p1
    exact_mod_cast (show 1 ≤ k by omega)

  have Cubic_trace {u : ℕ} {z x : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (C : Cubic z c a m) (hu : 3 ≤ u)
      (mass : x = L x * ((u:ℝ)^2 - (c+z)*u + (m:ℝ)/z))
      (pos : 1 ≤ L x) (cap : x ≤ 12-2*z) :
      0 ≤ c ∧ (c=0 → u=3) := by
    have lo : 3 ≤ (u:ℝ) := by exact_mod_cast hu
    have mm : 1 ≤ (m:ℝ) := by exact_mod_cast C.2.2.2.2
    have mp : 1 < (m:ℝ)/z := (lt_div_iff₀ C.2.1).mpr (by linarith [C.2.2.1])
    have bound : (u:ℝ)^2 - (c+z)*u + (m:ℝ)/z ≤ 12-2*z := by
      by_contra! out
      have nn : 0 < (u:ℝ)^2 - (c+z)*u + (m:ℝ)/z := by linarith [C.2.2.1]
      have le := mul_le_mul_of_nonneg_right pos nn.le
      rw [mass] at cap
      linarith
    constructor
    · by_contra! bad
      have l : (c:ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
      nlinarith [C.2.2.1,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr C.2.2.1.le)]
    intro e
    by_contra ne
    have h : (4:ℝ) ≤ u := by exact_mod_cast (show 4 ≤ u by omega)
    rw [e,Int.cast_zero] at bound
    nlinarith [C.2.2.1,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr C.2.2.1.le)]

  let pack (S T : Finset ℕ) (n : ℕ) := T.filter fun j => j ≤ n ∧ n-j ∈ S

  let ones (Q : ℝ[X]) := Q.support.filter fun j => Q.coeff j = 1

  have pack_iff {S T : Finset ℕ} {j n : ℕ} : j ∈ pack S T n ↔ j ∈ T ∧ j ≤ n ∧ n-j ∈ S := mem_filter

  have one_iff {Q : ℝ[X]} {i : ℕ} : i ∈ ones Q ↔ Q.coeff i=1 := by
    simp only [ones,mem_filter,Polynomial.mem_support_iff]
    exact ⟨fun h => h.2,fun e => ⟨by rw [e];norm_num,e⟩⟩

  have pack_prod (U Q : ℝ[X]) (bin : ∀ i, U.coeff i=0 ∨ U.coeff i=1) (n : ℕ) :
      (U*Q).coeff n = ∑ j ∈ pack U.support Q.support n, Q.coeff j := by
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have sub : pack U.support Q.support n ⊆ range (n+1) :=
      fun j hj => mem_range_succ_iff.mpr (pack_iff.mp hj).2.1
    rw [← sum_subset sub]
    · apply sum_congr rfl
      intro j hj
      rw [(bin _).resolve_left (Polynomial.mem_support_iff.mp (pack_iff.mp hj).2.2),mul_one]
    · intro j hj no
      by_cases m : j ∈ Q.support
      · have t : n-j ∉ U.support := fun h => no (pack_iff.mpr ⟨m,mem_range_succ_iff.mp hj,h⟩)
        rw [notMem_support_iff.mp t,mul_zero]
      · rw [notMem_support_iff.mp m,zero_mul]

  have Rows_pack_prod {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (n : ℕ) :
      (P*Q).coeff n =
        (∑ j ∈ pack (units P p z).support Q.support n, Q.coeff j) +
        if p ≤ n then z*Q.coeff (n-p) else 0 := by
    have e : P*Q=units P p z*Q + Polynomial.C z*(X^p*Q) := by unfold units; ring
    rw [e,coeff_add,pack_prod _ _ (Rows_binary r),coeff_C_mul,coeff_X_pow_mul']
    split <;> simp

  have Rows_pack_le {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (zp : 0 < z) (qn : ∀ j, 0 ≤ Q.coeff j) (n : ℕ) :
      ∑ j ∈ pack (units P p z).support Q.support n, Q.coeff j ≤ 1 := by
    have le : (P*Q).coeff n ≤ 1 := by rcases r.2.2.2.2.2 n with h|h <;> simp [h]
    rw [(Rows_pack_prod r)] at le
    exact le_trans (le_add_of_nonneg_right (by split;exact mul_nonneg zp.le (qn _);exact le_rfl)) le

  have Rows_partners {P Q : ℝ[X]} {p i : ℕ} {z : ℝ} (r : Rows P Q p z) (zp : 0 < z) (qn : ∀ j, 0 ≤ Q.coeff j)
      (hi : i ∈ ones Q) :
      let T := pack (units P p z).support Q.support (p+i)
      (∑ j ∈ T, Q.coeff j) = 1-z ∧ T ⊆ frac Q := by
    intro T
    have co := r.2.2.2.2.2 (p+i)
    rw [(Rows_pack_prod r),if_pos (Nat.le_add_right ..),Nat.add_sub_cancel_left,one_iff.mp hi,mul_one] at co
    have e : (∑ j ∈ T, Q.coeff j) = 1-z := by
      have nn : 0 ≤ ∑ j ∈ T, Q.coeff j := sum_nonneg fun j _ => qn j
      unfold T at nn ⊢
      rcases co with h|h <;> linarith
    refine ⟨e,?_⟩
    intro j hj
    apply frac_iff.mpr
    refine ⟨Polynomial.mem_support_iff.mp (pack_iff.mp hj).1,?_⟩
    have := single_le_sum (f:=Q.coeff) (fun i _ => qn i) hj
    linarith

  have Rows_disjoint {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (zp : 0 < z) (qn : ∀ j, 0 ≤ Q.coeff j) :
      (↑(ones Q) : Set ℕ).PairwiseDisjoint fun i => pack (units P p z).support Q.support (p+i) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro k hk ht
    obtain ⟨_,li,mi⟩ := pack_iff.mp hk
    obtain ⟨_,lj,mj⟩ := pack_iff.mp ht
    let n := p+i+j-k
    let T := pack (units P p z).support Q.support n
    have a : i ∈ T := pack_iff.mpr ⟨(mem_filter.mp hi).1,by unfold n;omega,
      by rw [show n-i=p+j-k by unfold n;omega];exact mj⟩
    have b : j ∈ T := pack_iff.mpr ⟨(mem_filter.mp hj).1,by unfold n;omega,
      by rw [show n-j=p+i-k by unfold n;omega];exact mi⟩
    have sub : ({i,j} : Finset ℕ) ⊆ T := by simp only [insert_subset_iff,singleton_subset_iff];exact ⟨a,b⟩
    have e := (sum_le_sum_of_subset_of_nonneg (f:=Q.coeff) sub (fun x _ _ => qn x)).trans ((Rows_pack_le r) zp qn n)
    rw [sum_pair ne,one_iff.mp hi,one_iff.mp hj] at e
    norm_num at e

  let clones (Q : ℝ[X]) (z : ℝ) := (frac Q).filter fun j => Q.coeff j=1-z

  let cost (Q : ℝ[X]) (z : ℝ) (j : ℕ) : ℝ :=
    1-Q.coeff j + if Q.coeff j=1-z then 1 else 0

  have per_unit {Q : ℝ[X]} {z : ℝ} {T : Finset ℕ} (zl : z < 1) (h : ∑ j ∈ T, Q.coeff j = 1-z) :
      1+z ≤ ∑ j ∈ T, cost Q z j := by
    have ne : 0 < T.card := by
      by_contra! c
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero c),sum_empty] at h
      linarith
    by_cases one : T.card=1
    · obtain ⟨j,rfl⟩ := card_eq_one.mp one
      rw [sum_singleton] at h ⊢
      unfold cost;rw [h,if_pos rfl];linarith
    have bound : (2:ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
    calc
      1+z ≤ ∑ j ∈ T, (1-Q.coeff j) := by rw [sum_sub_distrib,h];simp;linarith
      _ ≤ _ := sum_le_sum fun j _ => le_add_of_nonneg_right (by split <;> simp)

  have eval_split (Q : ℝ[X]) :
      Q.eval 1 = ((ones Q).card:ℝ) + ∑ j ∈ frac Q, Q.coeff j := by
    rw [eval_one_coeff_sum]
    have e : ∑ j ∈ ones Q, Q.coeff j = ((ones Q).card:ℝ) := by
      rw [Finset.sum_congr rfl (show ∀ j ∈ ones Q, Q.coeff j=(1:ℝ) from fun j h => one_iff.mp h)]
      simp
    rw [←e]
    exact (sum_filter_add_sum_filter_not Q.support (fun i => Q.coeff i=1) Q.coeff).symm

  have Rows_cap {P Q : ℝ[X]} {z : ℝ} {p : ℕ} (r : Rows P Q p z) (zp : 0 < z) (zl : z < 1)
      (qn : ∀ j, 0 ≤ Q.coeff j) (qu : ∀ j, Q.coeff j ≤ 1) :
      Q.eval 1 + (ones Q).card*z ≤ (frac Q).card + ((clones Q z).card:ℝ) := by
    let T := fun i => pack (units P p z).support Q.support (p+i)
    have sub : (ones Q).biUnion T ⊆ frac Q := by
      intro j hj
      obtain ⟨i,h,t⟩ := mem_biUnion.mp hj
      exact ((Rows_partners r) zp qn h).2 t
    have b : ∑ j ∈ (ones Q).biUnion T, cost Q z j ≤ ∑ j ∈ frac Q, cost Q z j := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro j _ _
      exact add_nonneg (sub_nonneg.mpr (qu j)) (by split <;> simp)
    have k : ((ones Q).card:ℝ)*(1+z) ≤ ∑ j ∈ frac Q, cost Q z j := by
      apply le_trans _ b
      rw [sum_biUnion ((Rows_disjoint r) zp qn)]
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=ones Q) (f:=fun _ => 1+z)
        (g:=fun i => ∑ j ∈ T i, cost Q z j) (fun i hi => per_unit zl ((Rows_partners r) zp qn hi).1))
    simp only [cost,sum_add_distrib,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at k
    rw [eval_split];unfold clones
    linarith

  have Rows_upper {P Q : ℝ[X]} {z : ℝ} {p : ℕ} (r : Rows P Q p z) (zp : 0 < z) (zl : z < 1)
      (qn : ∀ j, 0 ≤ Q.coeff j) (qu : ∀ j, Q.coeff j ≤ 1)
      (hq : Q.Monic) (ed : 0 < Q.natDegree) (few : (frac Q).card ≤ 9)
      (s : (clones Q z).card ≤ 3) : Q.eval 1 ≤ 12-2*z := by
    have t : ({0,Q.natDegree} : Finset ℕ) ⊆ ones Q := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨one_iff.mpr r.2.1,one_iff.mpr hq.leadingCoeff⟩
    have c := card_le_card t
    rw [card_pair ed.ne] at c
    have l : (2:ℝ) ≤ (ones Q).card := by exact_mod_cast c
    have u : ((frac Q).card:ℝ) ≤ 9 := by exact_mod_cast few
    have v : ((clones Q z).card:ℝ) ≤ 3 := by exact_mod_cast s
    linarith [(Rows_cap r) zp zl qn qu,mul_le_mul_of_nonneg_right l zp.le]

  have Probe_mem {Q : ℝ[X]} {i : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (h : L (Q.coeff i) ≠ 0) : i ∈ tops Q z 2 :=
    (top_iff (by decide : 0 < 2)).mpr (fun l => h (pr.1 l))

  have Probe_complement {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) : L (z*(1-z))= -1 := by
    rw [mul_sub,mul_one,←sq,map_sub,(Probe_first pr),pr.2];norm_num

  have Four_left_pair {Q : ℝ[X]} {g v x y : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Four Q z 1 x y g v) (pr : Probe z 2 L) :
      L (z*Q.coeff x) = -1 ∧ L (z*Q.coeff (x+g))=1 ∧ L (z*Q.coeff (y-v))=1 := by
    exact ⟨by simpa using (Probe_readNext pr) f.2.2.2.2.2.2.1,by simpa using (Probe_readNext pr) f.2.2.2.2.2.2.2.1,
      by simpa using (Probe_readNext pr) f.2.2.2.2.2.2.2.2.1⟩

  have Four_top_values {Q : ℝ[X]} {g v x y : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Four Q z 2 x y g v) (pr : Probe z 2 L) :
      L (Q.coeff x)=1 ∧ L (Q.coeff (x+g))= -2 ∧ L (Q.coeff (y-v))= -2 ∧ L (Q.coeff y)=1 := by
    exact ⟨by norm_num [(Probe_read pr) f.2.2.2.2.2.2.1],by norm_num [(Probe_read pr) f.2.2.2.2.2.2.2.1],
      by norm_num [(Probe_read pr) f.2.2.2.2.2.2.2.2.1],by norm_num [(Probe_read pr) f.2.2.2.2.2.2.2.2.2]⟩

  have Frame_fourOne {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} (F : Frame P Q z p g v) (C : Cubic z c a m) :
      Four Q z 1 p (Q.natDegree-(P.natDegree-p)) g v := by
    simpa using (Frame_four F) (by decide : 0 < 1) (by rw [C.1];decide)

  have Frame_fourTwo {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} (F : Frame P Q z p g v) (C : Cubic z c a m) :
      Four Q z 2 (2*p) (Q.natDegree-2*(P.natDegree-p)) g v :=
    (Frame_four F) (by decide) (by rw [C.1];decide)

  have Frame_fifth {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (C : Cubic z c a m) (pr : Probe z 2 L) :
      ∃ i, i ∉ marks (2*p) (Q.natDegree-2*(P.natDegree-p)) g v ∧ 0 < L (Q.coeff i) := by
    obtain ⟨i,ne,t⟩ := (Four_peak ((Frame_fourTwo F) C)) pr le_rfl ((Rows_sign F.1) pr (by decide) C.1)
    exact ⟨i,ne,by simpa [signal] using t⟩

  have Frame_lowcap {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (C : Cubic z c a m) (pr : Probe z 2 L)
      (few : (frac Q).card ≤ 9) : (below Q z 2).card ≤ 5 := by
    obtain ⟨i,ne,t⟩ := (Frame_fifth F) C pr
    have f := (Frame_fourTwo F) C
    have s := card_le_card (insert_subset ((Probe_mem pr) t.ne') (Four_top f))
    rw [card_insert_of_notMem ne,(Four_number f)] at s
    have := tops_add (Q:=Q) (z:=z) (K:=2)
    split at s <;> omega

  have Frame_cloneCap {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (C : Cubic z c a m) (pr : Probe z 2 L)
      (few : (frac Q).card ≤ 9) : (clones Q z).card ≤ 3 := by
    classical
    have f := (Frame_fourOne F) C
    have ind : p+g+v < Q.natDegree-(P.natDegree-p) := by
      simpa using (Frame_apart F) (by decide : 0 < 1) (by rw [C.1];decide)
    let x := p+g
    let y := Q.natDegree-(P.natDegree-p)-v
    have parts := (Four_left_pair f) pr
    have one (i : ℕ) (e : L (z*Q.coeff i)=1) : i ∉ clones Q z := by
      intro h
      rw [(mem_filter.mp h).2,(Probe_complement pr)] at e
      norm_num at e
    have sub : clones Q z ⊆ below Q z 2 := by
      intro i h
      obtain ⟨mem,eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem,eq.symm ▸ Low_sub (lowDigit (z:=z) (by decide : 0 < 2) (x:=1) (.inr rfl))
        (show Low z 2 z from ⟨X,by simp,by simp⟩)⟩
    have incl : marks p (Q.natDegree-(P.natDegree-p)) g v ⊆ below Q z 2 :=
      (Four_includeMarks f).trans sdiff_subset
    have ix : x ∈ below Q z 2 := incl (by simp [x,marks])
    have iy : y ∈ below Q z 2 := incl (by simp [y,marks])
    have count := card_le_card (insert_subset ix (insert_subset iy sub))
    have nx : x ∉ insert y (clones Q z) := by
      rw [mem_insert,not_or]
      exact ⟨by unfold x y;omega,one x parts.2.1⟩
    rw [card_insert_of_notMem nx,card_insert_of_notMem (one y parts.2.2)] at count
    have := (Frame_lowcap F) C pr few
    omega

  have Rows_unit_mem {P Q : ℝ[X]} {p i : ℕ} {z : ℝ} (r : Rows P Q p z) :
      i ∈ (units P p z).support ↔ i ≠ p ∧ P.coeff i = 1 := by
    rw [Polynomial.mem_support_iff,units_coeff]
    by_cases t : i=p
    · simp [t,r.2.2.2.1]
    rw [if_neg (Ne.symm t),sub_zero]
    rcases r.2.2.2.2.1 i t with h|h <;> simp [t,h]

  have Rows_unit_card {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) (zp : 0 < z) :
      (units P p z).support.card = P.support.card-1 := by
    have e : (units P p z).support=P.support.erase p := by
      ext i
      rw [(Rows_unit_mem r),mem_erase,Polynomial.mem_support_iff]
      by_cases t : i=p
      · simp [t]
      rcases r.2.2.2.2.1 i t with h|h <;> simp [t,h]
    rw [e,card_erase_of_mem (Polynomial.mem_support_iff.mpr (by rw [r.2.2.2.1];exact zp.ne'))]

  have Frame_span {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) (large : 3 ≤ (units P p z).support.card) :
      g+v ≤ P.natDegree := by
    by_contra! out
    have sub : (units P p z).support ⊆ {0,P.natDegree} := by
      intro i h
      obtain ⟨ip,hi⟩ := (Rows_unit_mem F.1).mp h
      have le : i ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hi];norm_num)
      by_contra ne
      simp only [mem_insert,mem_singleton] at ne
      rcases lt_or_ge i g with low|ge
      · have := F.2.2.1.2.2.1 i ip (by omega) low
        linarith
      · have b := F.2.2.2.2.2.1 (P.natDegree-i) (by omega) (by omega) (by omega)
        rw [coeff_reverse,revAt_le (Nat.sub_le ..),Nat.sub_sub_self le] at b
        linarith
    have b := card_le_card sub
    have p0 := F.1.2.2.1
    have pd := (Frame_pd F)
    rw [card_pair (by omega)] at b
    omega

  have Frame_triple {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) (hp : P.Monic)
      (three : (units P p z).support.card=3) : g+v=P.natDegree := by
    have le := (Frame_span F) three.ge
    have pg := F.2.2.1.1
    have pv := F.2.2.2.1
    have pd := (Frame_pd F)
    have pp := F.1.2.2.1
    have lo := F.2.2.2.2.1
    have vd := (Frame_vd F)
    by_contra bad
    have sub : ({0,g,P.natDegree-v,P.natDegree} : Finset ℕ) ⊆ (units P p z).support := by
      simp only [insert_subset_iff,singleton_subset_iff,(Rows_unit_mem F.1)]
      have b := F.2.2.2.2.2.2.1
      rw [coeff_reverse,revAt_le vd] at b
      exact ⟨⟨by omega,F.1.1⟩,⟨F.2.2.1.2.1,F.2.2.1.2.2.2.1⟩,⟨by omega,b⟩,⟨by omega,hp.leadingCoeff⟩⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),card_pair (by omega),three] at h
    omega

  have Frame_trace {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (C : Cubic z c a m) (pr : Probe z 2 L)
      (hp : P.Monic) (hq : Q.Monic) (qn : ∀ j, 0 ≤ Q.coeff j)
      (qu : ∀ j, Q.coeff j ≤ 1) (large : 4 ≤ P.support.card) (few : (frac Q).card ≤ 9) :
      0 ≤ c ∧ (c=0 → g+v=P.natDegree) := by
    have u : 3 ≤ (units P p z).support.card := by rw [(Rows_unit_card F.1) C.2.1];omega
    have ed : 0 < Q.natDegree := by have := ((Frame_fourTwo F) C).2.2.2.2.1;omega
    have bound := (Rows_upper F.1) C.2.1 C.2.2.1 qn qu hq ed few ((Frame_cloneCap F) C pr few)
    obtain ⟨mass,ps⟩ := (Rows_mass F.1) C pr rfl
    obtain ⟨nonneg,s⟩ := (Cubic_trace C) u mass ps bound
    exact ⟨nonneg,fun h => (Frame_triple F) hp (s h)⟩

  let Early (Q : ℝ[X]) (p g : ℕ) : Prop :=
    ∀ j, j < 2*p → j ≠ p → j ≠ p+g → Q.coeff j=0 ∨ Q.coeff j=1

  have Frame_base {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} (F : Frame P Q z p g v) (C : Cubic z c a m) :
      let S := marks p (Q.natDegree-(P.natDegree-p)) g v
      S ⊆ below Q z 2 ∧ S.card=4 ∧ 2*p < Q.natDegree-(P.natDegree-p)-v := by
    intro S
    have f := (Frame_fourOne F) C
    have ind : p+g+v < Q.natDegree-(P.natDegree-p) := by
      simpa using (Frame_apart F) (by decide : 0 < 1) (by rw [C.1];decide)
    have e := ((Frame_fourTwo F) C).2.2.2.2.2.1
    exact ⟨(Four_includeMarks f).trans sdiff_subset,by unfold S; rw [(Four_number f),if_neg ind.ne],by omega⟩

  have Frame_extraLow {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} (F : Frame P Q z p g v) (C : Cubic z c a m)
      (bad : ¬Early Q p g) :
      ∃ j, j ∈ below Q z 2 ∧ j ∉ marks p (Q.natDegree-(P.natDegree-p)) g v ∧ j < 2*p := by
    unfold Early at bad
    push Not at bad
    obtain ⟨j,l,jp,jg,a,b⟩ := bad
    have h : j ∈ below Q z 2 := mem_filter.mpr ⟨frac_iff.mpr ⟨a,b⟩,(Rows_below F.1) l⟩
    have le := ((Frame_base F) C).2.2
    exact ⟨j,h,by simp only [marks,mem_insert,mem_singleton];omega,l⟩

  have Frame_early {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} (F : Frame P Q z p g v) (C : Cubic z c a m)
      (tight : (below Q z 2).card ≤ 4) : Early Q p g := by
    by_contra bad
    obtain ⟨j,h,out,_⟩ := (Frame_extraLow F) C bad
    obtain ⟨sub,ct,_⟩ := (Frame_base F) C
    have m := card_le_card (insert_subset h sub)
    rw [card_insert_of_notMem out,ct] at m
    omega

  have Frame_side {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (C : Cubic z c a m) (pr : Probe z 2 L)
      (few : (frac Q).card ≤ 9) : Early Q p g ∨ Early Q.reverse (P.natDegree-p) v := by
    by_contra! bad
    obtain ⟨j,h,out,l⟩ := (Frame_extraLow F) C bad.1
    obtain ⟨i,b,ne,t⟩ := (Frame_extraLow (Frame_flip F)) C bad.2
    have pd := (Frame_pd F)
    have gt := ((Frame_fourTwo F) C).2.2.2.2.1
    have e : Q.natDegree-i ∈ below Q z 2 := by
      simp only [below,mem_filter,frac_iff,coeff_reverse,revAt_le (by omega : i ≤ Q.natDegree)] at b
      simpa only [below,mem_filter,frac_iff] using b
    rw [revDeg F.1.1,revDeg F.1.2.1,Nat.sub_sub_self pd.le] at ne
    have diff : Q.natDegree-i ∉ insert j (marks p (Q.natDegree-(P.natDegree-p)) g v) := by
      simp only [marks,mem_insert,mem_singleton] at ne ⊢
      have := ((Frame_fourTwo F) C).2.2.2.2.2.1
      omega
    obtain ⟨sub,ct,_⟩ := (Frame_base F) C
    have m := card_le_card (insert_subset e (insert_subset h sub))
    rw [card_insert_of_notMem diff,card_insert_of_notMem out,ct] at m
    have := (Frame_lowcap F) C pr few
    omega

  let A (L : (ℝ →ₗ[ℚ] ℝ)) (Q : ℝ[X]) (i : ℕ) := L (Q.coeff i)

  let W (L : (ℝ →ₗ[ℚ] ℝ)) (z : ℝ) (Q : ℝ[X]) (i : ℕ) := L (z*Q.coeff i)

  let hits (P Q : ℝ[X]) (p : ℕ) (z : ℝ) (n : ℕ) := pack (units P p z).support Q.support n

  have Rows_hits_iff {P Q : ℝ[X]} {p i n : ℕ} {z : ℝ} (r : Rows P Q p z) :
      i ∈ hits P Q p z n ↔ Q.coeff i ≠ 0 ∧ i ≤ n ∧ n-i ≠ p ∧ P.coeff (n-i)=1 := by
    unfold hits;rw [pack_iff,Polynomial.mem_support_iff,(Rows_unit_mem r)]

  have Rows_self {P Q : ℝ[X]} {p n : ℕ} {z : ℝ} (r : Rows P Q p z) (h : Q.coeff n ≠ 0) : n ∈ hits P Q p z n :=
    (Rows_hits_iff r).mpr ⟨h,le_rfl,by rw [Nat.sub_self];exact r.2.2.1.ne,by rw [Nat.sub_self,r.1]⟩

  have Frame_bound {P Q : ℝ[X]} {p g v i n : ℕ} {z : ℝ} (F : Frame P Q z p g v) (h : i ∈ hits P Q p z n) (ne : i ≠ n) :
      i+g ≤ n := by
    obtain ⟨_,le,t,b⟩ := (Rows_hits_iff F.1).mp h
    by_contra! l
    have := F.2.2.1.2.2.1 _ t (by omega) (by omega)
    linarith

  have Rows_topSum {P Q : ℝ[X]} {p n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z 2 L) (lo : p ≤ n) :
      ∑ i ∈ hits P Q p z n, A L Q i = -W L z Q (n-p) := by
    have eq := (Probe_digit pr) (r.2.2.2.2.2 n)
    rw [(Rows_pack_prod r),if_pos lo,map_add,map_sum] at eq
    exact eq_neg_of_add_eq_zero_left eq

  have Rows_lowSum {P Q : ℝ[X]} {p n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (r : Rows P Q p z) (pr : Probe z 2 L) (lo : p ≤ n) :
      ∑ i ∈ hits P Q p z n, W L z Q i = -L (z*(z*Q.coeff (n-p))) := by
    have eq := (Probe_digitZ pr) (r.2.2.2.2.2 n)
    rw [(Rows_pack_prod r),if_pos lo,mul_add,Finset.mul_sum,map_add,map_sum] at eq
    exact eq_neg_of_add_eq_zero_left eq

  have Frame_pairC {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (C : Cubic z c a m) (pr : Probe z 2 L)
      (qn : ∀ i, 0 ≤ Q.coeff i) (qu : ∀ i, Q.coeff i ≤ 1) :
      Q.coeff p = 1-z ∧ Q.coeff (p+g)=z := by
    have f := (Frame_fourOne F) C
    have low := (Four_left_pair f) pr
    have one := pr.1 ((Lead_low f.2.2.2.2.2.2.1) (by decide : 1 < 2))
    have two := pr.1 ((Lead_low f.2.2.2.2.2.2.2.1) (by decide : 1 < 2))
    exact ⟨((Probe_lift pr) C ((Rows_lattice F.1) C _) (qn _) (qu _) one).1 low.1,
      ((Probe_lift pr) C ((Rows_lattice F.1) C _) (qn _) (qu _) two).2 low.2.1⟩

  have Early_first {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (early : Early Q p g) (F : Frame P Q z p g v) (C : Cubic z c a m)
      (pr : Probe z 2 L) (qp : Q.coeff p=1-z) :
      W L z Q (2*p) ≤ -1-(c:ℝ) ∧ (p < g → W L z Q (2*p) = -1-(c:ℝ)) := by
    have f := (Frame_fourTwo F) C
    have mem := (Rows_self F.1) ((Lead_notDigit f.2.2.2.2.2.2.1) (by simp) f.1 f.2.1).1
    have sum := (Rows_lowSum F.1) pr (show p ≤ 2*p by omega)
    rw [←add_sum_erase _ _ mem,show 2*p-p=p by omega,qp,show z*(z*(1-z))=z^2-z^3 by ring,
      map_sub,pr.2,(Probe_cube pr) C] at sum
    have h (j : ℕ) (hj : j ∈ (hits P Q p z (2*p)).erase (2*p)) :
        0 ≤ W L z Q j ∧ (p < g → W L z Q j=0) := by
      obtain ⟨ne,incl⟩ := mem_erase.mp hj
      obtain ⟨_,le,nj,_⟩ := (Rows_hits_iff F.1).mp incl
      by_cases t : j=p+g
      · rw [t];unfold W;rw [(Four_left_pair ((Frame_fourOne F) C)) pr |>.2.1]
        exact ⟨zero_le_one,by omega⟩
      unfold W;rw [(Probe_digitZ pr) (early _ (by omega) (by omega) t)]
      exact ⟨le_rfl,fun _ => rfl⟩
    constructor
    · have t := sum_nonneg (s:=(hits P Q p z (2*p)).erase (2*p)) (f:=W L z Q) fun j hj => (h j hj).1
      linarith
    intro pg
    rw [sum_eq_zero (fun j hj => (h j hj).2 pg)] at sum
    linarith

  have Early_second {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (early : Early Q p g) (F : Frame P Q z p g v) (C : Cubic z c a m)
      (pr : Probe z 2 L) (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (qg : Q.coeff (p+g)=z) :
      W L z Q (2*p+g) + W L z Q (2*p) = (c:ℝ) := by
    have f := (Frame_fourTwo F) C
    have mem := (Rows_self F.1) ((Lead_notDigit f.2.2.2.2.2.2.2.1) (negNZ f.1) f.1 f.2.1).1
    have mem' : 2*p ∈ (hits P Q p z (2*p+g)).erase (2*p+g) := by
      have gp := F.2.2.1.1
      apply mem_erase.mpr
      exact ⟨by omega,(Rows_hits_iff F.1).mpr ⟨((Lead_notDigit f.2.2.2.2.2.2.1) (by simp) f.1 f.2.1).1,by omega,
        by rw [Nat.add_sub_cancel_left];exact F.2.2.1.2.1,
        by rw [Nat.add_sub_cancel_left];exact F.2.2.1.2.2.2.1⟩⟩
    have sum := (Rows_lowSum F.1) pr (show p ≤ 2*p+g by omega)
    rw [←add_sum_erase _ _ mem,←add_sum_erase _ _ mem',show 2*p+g-p=p+g by omega,qg,
      show z*(z*z)=z^3 by ring,(Probe_cube pr) C,neg_neg] at sum
    have van : ∑ j ∈ ((hits P Q p z (2*p+g)).erase (2*p+g)).erase (2*p), W L z Q j=0 := by
      apply sum_eq_zero
      intro j hj
      obtain ⟨ne,rem⟩ := mem_erase.mp hj
      obtain ⟨ne',hit⟩ := mem_erase.mp rem
      have bd := (Frame_bound F) hit ne'
      obtain ⟨_,_,np,hi⟩ := (Rows_hits_iff F.1).mp hit
      have hjp : j ≠ p := by
        rintro rfl
        rw [show 2*j+g-j=j+g by omega] at hi
        have gp := F.2.2.1.1
        exact C.2.1.ne' (qg.symm.trans (Rows_vanish F.1 (g:=j+g) pn qn (by omega) hi))
      exact (Probe_digitZ pr) (early j (by omega) hjp (by omega))
    rwa [van,add_zero] at sum

  have Early_forces {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (early : Early Q p g) (F : Frame P Q z p g v) (C : Cubic z c a m)
      (pr : Probe z 2 L) (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (qu : ∀ i, Q.coeff i ≤ 1) :
      (c:ℝ)+1 ≤ ∑ j ∈ hits P Q p z (3*p), A L Q j ∧
      (p < g → ∑ j ∈ hits P Q p z (3*p), A L Q j = (c:ℝ)+1) ∧
      ∑ j ∈ hits P Q p z (3*p+g), A L Q j ≤ -2*(c:ℝ)-1 := by
    obtain ⟨qp,qg⟩ := (Frame_pairC F) C pr qn qu
    obtain ⟨le,eq⟩ := (Early_first early) F C pr qp
    have b := (Early_second early) F C pr pn qn qg
    rw [(Rows_topSum F.1) pr (by omega : p ≤ 3*p),(Rows_topSum F.1) pr (by omega : p ≤ 3*p+g),
      show 3*p-p=2*p by omega,show 3*p+g-p=2*p+g by omega]
    exact ⟨by linarith,fun h => by linarith [eq h],by linarith⟩

  let Edge (P Q : ℝ[X]) (p g v : ℕ) (z : ℝ) (c a m : ℤ) (L : (ℝ →ₗ[ℚ] ℝ)) : Prop :=
      (Frame P Q z p g v) ∧
      (Cubic z c a m) ∧
      (Probe z 2 L) ∧
      (∀ i, 0 ≤ P.coeff i) ∧
      (∀ i, 0 ≤ Q.coeff i) ∧
      (∀ i, Q.coeff i ≤ 1) ∧
      ((frac Q).card ≤ 9) ∧
      (0 ≤ c) ∧
      (c=0 → g+v=P.natDegree)

  have Edge_flip {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) :
      Edge P.reverse Q.reverse (P.natDegree-p) v g z c a m L := by
    refine ⟨(Frame_flip E.1),E.2.1,E.2.2.1,?_,?_,?_,(reverse_count _).trans E.2.2.2.2.2.2.1,E.2.2.2.2.2.2.2.1,?_⟩
    · intro i;rw [coeff_reverse];exact E.2.2.2.1 _
    · intro i;rw [coeff_reverse];exact E.2.2.2.2.1 _
    · intro i;rw [coeff_reverse];exact E.2.2.2.2.2.1 _
    · intro h;rw [revDeg E.1.1.1,add_comm,E.2.2.2.2.2.2.2.2 h]

  have Edge_topcap {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) : (tops Q z 2).card ≤ 5 := by
    obtain ⟨sub,ct,_⟩ := (Frame_base E.1) E.2.1
    have := card_le_card sub
    have := tops_add (Q:=Q) (z:=z) (K:=2)
    have := E.2.2.2.2.2.2.1
    omega

  have Edge_negative {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) (early : Early Q p g) :
      ∃ i ∈ hits P Q p z (3*p+g), A L Q i < 0 := by
    by_contra! bad
    have nn := sum_nonneg bad
    have lo : (0:ℝ) ≤ c := by exact_mod_cast E.2.2.2.2.2.2.2.1
    have b := ((Early_forces early) E.1 E.2.1 E.2.2.1 E.2.2.2.1 E.2.2.2.2.1 E.2.2.2.2.2.1).2.2
    linarith

  let five (x y b r s : ℕ) : Finset ℕ := {s,r,x,y,b}

  let Shape (Q : ℝ[X]) (z : ℝ) (L : (ℝ →ₗ[ℚ] ℝ)) (x y b r s : ℕ) : Prop :=
      (x < y) ∧
      (y < b) ∧
      (A L Q x = 1) ∧
      (A L Q y = -2) ∧
      (A L Q b = 1) ∧
      (r ∉ ({x,y,b} : Finset ℕ)) ∧
      (0 < A L Q r) ∧
      (s ≠ y) ∧
      (A L Q s < 0) ∧
      (tops Q z 2 = five x y b r s)

  have Shape_diff {Q : ℝ[X]} {x y b r s : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x y b r s) : s ∉ ({r,x,y,b} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    have := f.2.2.2.2.2.2.2.2.1
    rintro (e|e|e|e)
    · rw [e] at this;exact (f.2.2.2.2.2.2.1.not_ge this.le)
    · rw [e,f.2.2.1] at this;norm_num at this
    · exact f.2.2.2.2.2.2.2.1 e
    · rw [e,f.2.2.2.2.1] at this;norm_num at this

  have Shape_card {Q : ℝ[X]} {x y b r s : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x y b r s) : (tops Q z 2).card=5 := by
    have := f.1
    have := f.2.1
    rw [f.2.2.2.2.2.2.2.2.2];unfold five;rw [card_insert_of_notMem (Shape_diff f),card_insert_of_notMem f.2.2.2.2.2.1,
      card_insert_of_notMem (by simp;omega),card_pair f.2.1.ne]

  have Edge_shape {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) (early : Early Q p g) :
      ∃ r s, Shape Q z L (2*p) (2*p+g) (Q.natDegree-2*(P.natDegree-p)) r s ∧
        s ∈ hits P Q p z (3*p+g) := by
    let x := 2*p
    let y := 2*p+g
    let b := Q.natDegree-2*(P.natDegree-p)
    have f := (Frame_fourTwo E.1) E.2.1
    obtain ⟨r,out,pos⟩ := (Frame_fifth E.1) E.2.1 E.2.2.1
    obtain ⟨s,hit,neg⟩ := (Edge_negative E) early
    obtain ⟨ax,ay,_,ab⟩ := (Four_top_values f) E.2.2.1
    have extra : r ∉ ({x,y,b} : Finset ℕ) := by
      simp only [marks,x,y,b,mem_insert,mem_singleton] at out ⊢
      intro h
      apply out
      rcases h with e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inr e))
    have away : s ≠ y := by have := ((Rows_hits_iff E.1.1).mp hit).2.2.1;unfold y;omega
    have diff : s ∉ ({r,x,y,b} : Finset ℕ) := by
      simp only [x,y,b,mem_insert,mem_singleton]
      unfold A at neg
      rintro (e|e|e|e)
      · rw [e] at neg;linarith
      · rw [e,ax] at neg;norm_num at neg
      · exact away e
      · rw [e,ab] at neg;norm_num at neg
    have xy : x < y := by have := f.2.2.1;unfold x y;omega
    have yb : y < b := f.2.2.2.2.1
    refine ⟨r,s,⟨xy,yb,ax,ay,ab,extra,pos,away,neg,?_⟩,hit⟩
    have sub : ({x,y,b} : Finset ℕ) ⊆ tops Q z 2 := by
      apply Subset.trans _ (Four_top f)
      simp [x,y,b,marks,insert_subset_iff]
    have le : five x y b r s ⊆ tops Q z 2 :=
      insert_subset ((Probe_mem E.2.2.1) neg.ne) (insert_subset ((Probe_mem E.2.2.1) pos.ne') sub)
    refine (eq_of_subset_of_card_le le ((Edge_topcap E).trans ?_)).symm
    unfold five;rw [card_insert_of_notMem diff,card_insert_of_notMem extra,
      card_insert_of_notMem (by simp;omega),card_pair yb.ne]

  have reverse_low (Q : ℝ[X]) (z : ℝ) : (below Q.reverse z 2).card ≤ (below Q z 2).card := by
    apply card_le_card_of_injOn (revAt Q.natDegree)
    · intro i hi
      simpa only [Finset.mem_coe,below,mem_filter,frac_iff,coeff_reverse] using hi
    · intro i _ j _ e
      simpa only [revAt_invol] using congrArg (revAt Q.natDegree) e

  have Edge_tightOf {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) (early : Early Q p g) :
      (below Q z 2).card ≤ 4 := by
    obtain ⟨r,s,h,_⟩ := (Edge_shape E) early
    have := (Shape_card h)
    have := tops_add (Q:=Q) (z:=z) (K:=2)
    have := E.2.2.2.2.2.2.1
    omega

  have Edge_tight {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) : (below Q z 2).card ≤ 4 := by
    rcases (Frame_side E.1) E.2.1 E.2.2.1 E.2.2.2.2.2.2.1 with h|h
    · exact (Edge_tightOf E) h
    · have t := (reverse_low Q.reverse z).trans ((Edge_tightOf (Edge_flip E)) h)
      rwa [revRev E.1.1.2.1] at t

  have Edge_early {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) : Early Q p g :=
    (Frame_early E.1) E.2.1 (Edge_tight E)

  have Shape_only {Q : ℝ[X]} {x y b r s n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x y b r s) (pr : Probe z 2 L) (h : A L Q n ≠ 0) :
      n=s ∨ n=r ∨ n=x ∨ n=y ∨ n=b := by
    have t := (Probe_mem pr) h
    simpa only [f.2.2.2.2.2.2.2.2.2,five,mem_insert,mem_singleton] using t

  have Shape_negative {Q : ℝ[X]} {x y b r s n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x y b r s) (pr : Probe z 2 L) (h : A L Q n < 0) :
      n=s ∨ n=y := by
    rcases (Shape_only f) pr h.ne with t|t|t|t|t
    · exact .inl t
    · rw [t] at h;exact (f.2.2.2.2.2.2.1.not_ge h.le).elim
    · rw [t,f.2.2.1] at h;norm_num at h
    · exact .inr t
    · rw [t,f.2.2.2.2.1] at h;norm_num at h

  have Shape_positive {Q : ℝ[X]} {x y b r s n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x y b r s) (pr : Probe z 2 L) (h : 0 < A L Q n) :
      n=r ∨ n=x ∨ n=b := by
    rcases (Shape_only f) pr h.ne' with t|t|t|t|t
    · rw [t] at h;exact (f.2.2.2.2.2.2.2.2.1.not_ge h.le).elim
    · exact .inl t
    · exact .inr (.inl t)
    · rw [t,f.2.2.2.1] at h;norm_num at h
    · exact .inr (.inr t)

  have Shape_net {Q : ℝ[X]} {x y b r s : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x y b r s) (pr : Probe z 2 L)
      (pos : 0 < ∑ i ∈ Q.support, signal L Q 2 i) : 0 < A L Q s + A L Q r := by
    have sub : tops Q z 2 ⊆ Q.support := sdiff_subset.trans (filter_subset ..)
    have h : ∑ i ∈ tops Q z 2, A L Q i = ∑ i ∈ Q.support, A L Q i :=
      sum_subset sub (fun i _ not => by_contra fun ne => not ((Probe_mem pr) ne))
    have t : 0 < ∑ i ∈ tops Q z 2, A L Q i := by rw [h];simpa [A,signal] using pos
    have := f.1
    have := f.2.1
    rw [f.2.2.2.2.2.2.2.2.2] at t;unfold five at t;rw [sum_insert (Shape_diff f),sum_insert f.2.2.2.2.2.1,sum_insert (by simp;omega),
       sum_pair f.2.1.ne,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1] at t
    linarith

  have Edge_large {P Q : ℝ[X]} {p g v b r s : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L)
      (f : Shape Q z L (2*p) (2*p+g) b r s) (hit : s ∈ hits P Q p z (3*p+g)) :
      A L Q s ≤ -2*(c:ℝ)-1 ∧ (c:ℝ)+1 < A L Q r := by
    have t := ((Early_forces (Edge_early E)) E.1 E.2.1 E.2.2.1 E.2.2.2.1 E.2.2.2.2.1 E.2.2.2.2.2.1).2.2
    rw [←add_sum_erase _ _ hit] at t
    have h : 0 ≤ ∑ j ∈ (hits P Q p z (3*p+g)).erase s, A L Q j := by
      apply sum_nonneg
      intro j hj
      obtain ⟨ne,m⟩ := mem_erase.mp hj
      by_contra! neg
      have eq := ((Shape_negative f) E.2.2.1 neg).resolve_left ne
      have := ((Rows_hits_iff E.1.1).mp m).2.2.1
      omega
    have net := (Shape_net f) E.2.2.1 ((Rows_sign E.1.1) E.2.2.1 (by decide) E.2.1.1)
    have nn : (0:ℝ) ≤ c := by exact_mod_cast E.2.2.2.2.2.2.2.1
    constructor <;> linarith

  have Probe_in_support {Q : ℝ[X]} {n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (h : A L Q n ≠ 0) : n ∈ Q.support :=
    ((sdiff_subset.trans (filter_subset ..)) : tops Q z 2 ⊆ Q.support) ((Probe_mem pr) h)

  have Edge_single {P Q : ℝ[X]} {p g v n : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) (l : n < 2*p+g) :
      ∑ j ∈ hits P Q p z n, A L Q j = A L Q n := by
    apply sum_eq_single n
    · intro j hj ne
      have bd := (Frame_bound E.1) hj ne
      exact E.2.2.1.1 ((Rows_below E.1.1) (by omega : j < 2*p))
    · intro no
      exact by_contra fun ne => no ((Rows_self E.1.1) (Polynomial.mem_support_iff.mp ((Probe_in_support E.2.2.1) ne)))

  have Edge_prefix {P Q : ℝ[X]} {p g v b r s : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L)
      (f : Shape Q z L (2*p) (2*p+g) b r s) (hit : s ∈ hits P Q p z (3*p+g)) :
      2*p+g < s := by
    by_contra! le
    have l := le.lt_of_ne f.2.2.2.2.2.2.2.1
    have ge : 2*p ≤ s := by
      by_contra! bad
      exact f.2.2.2.2.2.2.2.2.1.ne (E.2.2.1.1 ((Rows_below E.1.1) bad))
    have gt : 2*p < s := by
      refine ge.lt_of_ne ?_
      intro q
      have a := f.2.2.2.2.2.2.2.2.1
      rw [←q,f.2.2.1] at a
      norm_num at a
    have h := (Rows_topSum E.1.1) E.2.2.1 (show p ≤ s by omega)
    rw [(Edge_single E) l] at h
    have mul : 3*p ≤ s := by
      by_contra! lt
      have d := (Edge_early E) (s-p) (by omega) (by omega) (by omega)
      unfold W at h;rw [(Probe_digitZ E.2.2.1) d,neg_zero] at h
      exact f.2.2.2.2.2.2.2.2.1.ne h
    have pg : p < g := by omega
    have v := ((Early_forces (Edge_early E)) E.1 E.2.1 E.2.2.1 E.2.2.2.1 E.2.2.2.2.1 E.2.2.2.2.2.1).2.1 pg
    rw [(Edge_single E) (by omega)] at v
    have nn : (0:ℝ) ≤ c := by exact_mod_cast E.2.2.2.2.2.2.2.1
    have pos : 0 < A L Q (3*p) := by linarith
    have pp := E.1.1.2.2.1
    have yb := f.2.1
    have eq : 3*p=r := by have := (Shape_positive f) E.2.2.1 pos;omega
    rw [eq] at v
    exact ((Edge_large E) f hit).2.ne v.symm

  have Edge_location {P Q : ℝ[X]} {p g v b r s : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L)
      (f : Shape Q z L (2*p) (2*p+g) b r s) (big : 3*p < b) :
      r ≤ 3*p := by
    have low := ((Early_forces (Edge_early E)) E.1 E.2.1 E.2.2.1 E.2.2.2.1 E.2.2.2.2.1 E.2.2.2.2.2.1).1
    by_contra! bad
    have t : ∑ j ∈ hits P Q p z (3*p), A L Q j ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨_,le,a,_⟩ := (Rows_hits_iff E.1.1).mp hj
      by_contra! pos
      have := (Shape_positive f) E.2.2.1 pos
      omega
    have nn : (0:ℝ) ≤ c := by exact_mod_cast E.2.2.2.2.2.2.2.1
    linarith

  have Probe_reflect {Q : ℝ[X]} {n : ℕ} {z : ℝ} {L : (ℝ →ₗ[ℚ] ℝ)} (pr : Probe z 2 L) (h : A L Q n ≠ 0) :
      A L Q.reverse (Q.natDegree-n) = A L Q n := by
    have le := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp ((Probe_in_support pr) h))
    unfold A;rw [coeff_reverse,revAt_le (Nat.sub_le ..),Nat.sub_sub_self le]

  have Edge_impossible {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (E : Edge P Q p g v z c a m L) : False := by
    obtain ⟨r,s,f,hit⟩ := (Edge_shape E) (Edge_early E)
    obtain ⟨r',s',f',hit'⟩ := (Edge_shape (Edge_flip E)) (Edge_early (Edge_flip E))
    have left := (Edge_prefix E) f hit
    have right := (Edge_prefix (Edge_flip E)) f' hit'
    have pd := (Frame_pd E.1)
    have sn : A L Q.reverse (Q.natDegree-s) < 0 := by rw [(Probe_reflect E.2.2.1) f.2.2.2.2.2.2.2.2.1.ne];exact f.2.2.2.2.2.2.2.2.1
    have ord := (Shape_negative f') E.2.2.1 sn
    have er := (Four_top_values ((Frame_fourTwo E.1) E.2.1)) E.2.2.1 |>.2.2.1
    have eq : A L Q (Q.natDegree-2*(P.natDegree-p)-v) = -2 := er
    have t := (Shape_negative f) E.2.2.1 (eq.trans_lt (by norm_num))
    have idx : Q.natDegree-2*(P.natDegree-p)-v=s := by omega
    rw [idx] at eq
    have trace : c=0 := by
      have le := ((Edge_large E) f hit).1
      rw [eq] at le
      have : (c:ℝ) < 1 := by linarith
      have lt : c < 1 := by exact_mod_cast this
      have := E.2.2.2.2.2.2.2.1
      omega
    have wd := E.2.2.2.2.2.2.2.2 trace
    have big : 3*P.natDegree < Q.natDegree := by omega
    have ln := (Edge_location E) f (by omega)
    have rn := (Edge_location (Edge_flip E)) f' (by rw [revDeg E.1.1.1,revDeg E.1.1.2.1];omega)
    have rp : 0 < A L Q.reverse (Q.natDegree-r) := by rw [(Probe_reflect E.2.2.1) f.2.2.2.2.2.2.1.ne'];exact f.2.2.2.2.2.2.1
    have poss := (Shape_positive f') E.2.2.1 rp
    rw [revDeg E.1.1.1,revDeg E.1.1.2.1] at poss
    have extra := f.2.2.2.2.2.1
    simp only [mem_insert,mem_singleton] at extra
    omega

  have ten {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (hp : P.Monic) (hq : Q.Monic)
      (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
      (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (prod : ∀ i, (P*Q).coeff i=0 ∨ (P*Q).coeff i=1)
      (eq : P.coeff p=z) (other : ∀ i, i ≠ p → P.coeff i=0 ∨ P.coeff i=1)
      (zp : 0 < z) (zl : z < 1) (large : 4 ≤ P.support.card) :
      10 ≤ (Q.support.filter fun i => Q.coeff i ≠ 1).card := by
    by_contra! bad
    have few : (frac Q).card ≤ 9 := by unfold frac;omega
    obtain ⟨d,_,ct,_⟩ := nine hp hq p0 q0 pn qn prod eq other zp zl
    have deg : (minpoly ℚ z).natDegree=3 := by omega
    have pd : p < P.natDegree := by
      refine (le_natDegree_of_ne_zero (show P.coeff p ≠ 0 by rw [eq];exact zp.ne')).lt_of_ne ?_
      intro e
      exact zl.ne (eq.symm.trans (by rw [e];exact hp.leadingCoeff))
    have r : Rows P Q p z := ⟨p0,q0,Nat.pos_of_ne_zero (by intro e;rw [e,p0] at eq;linarith),eq,other,prod⟩
    have iz : IsIntegral ℤ z := eq ▸ coeff_isIntegral hp hq prod p
    obtain ⟨c,a,m,C⟩ := cubic_exists iz zp zl deg ((Rows_nonreal r) hp hq pn qn zp zl)
    obtain ⟨g,v,F⟩ := (Rows_frame r) hp hq pd pn qn
    obtain ⟨L,pr⟩ := separate (z:=z) (K:=2) (by omega)
    have qu := coeff_le_one hp qn pn (by rw [mul_comm];exact prod)
    obtain ⟨pos,tie⟩ := (Frame_trace F) C pr hp hq qn qu large few
    exact Edge_impossible (show Edge P Q p g v z c a m L from ⟨F,C,pr,pn,qn,qu,few,pos,tie⟩)

  have Rows_small {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} (r : Rows P Q p z) (hp : P.Monic) (pd : p < P.natDegree)
      (t : UnitGap P Q p g) (zp : 0 < z) (few : P.support.card ≤ 3) : g=P.natDegree := by
    have pp := r.2.2.1
    have gp := t.1
    have ng := t.2.1
    by_contra bad
    have sub : ({0,p,g,P.natDegree} : Finset ℕ) ⊆ P.support := by
      simp only [insert_subset_iff,singleton_subset_iff,Polynomial.mem_support_iff]
      rw [r.1,r.2.2.2.1,t.2.2.2.1,hp.coeff_natDegree]
      exact ⟨one_ne_zero,zp.ne',one_ne_zero,one_ne_zero⟩
    have b := card_le_card sub
    rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),card_pair bad] at b
    omega

  have Frame_tri {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) (hp : P.Monic)
      (zp : 0 < z) (few : P.support.card ≤ 3) : g=P.natDegree ∧ v=P.natDegree := by
    have l := (Rows_small F.1) hp (Frame_pd F) F.2.2.1 zp few
    refine ⟨l,?_⟩
    have b := F.2.2.2.2.2.2.1
    have d := (Frame_vd F)
    have e := F.2.2.2.2.1
    have pd := (Frame_pd F)
    have t := F.2.2.2.1
    rw [coeff_reverse,revAt_le d] at b
    by_contra ne
    have := F.2.2.1.2.2.1 (P.natDegree-v) (by omega) (by omega) (by omega)
    linarith

  have Frame_triRow {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} (F : Frame P Q z p g v) (gd : g=P.natDegree) (n : ℕ) :
      (P*Q).coeff n = Q.coeff n + ((if p≤n then z*Q.coeff (n-p) else 0) +
      if g≤n then Q.coeff (n-g) else 0) := by
    rw [(Rows_row F.1)]
    have zero (i : ℕ) (hi : i ∈ off p n) (ne : i ≠ g) : cell P Q n i=0 := by
      obtain ⟨neq,nz,_⟩ := off_iff.mp hi
      unfold cell
      rcases lt_or_gt_of_ne ne with l|l
      · rw [F.2.2.1.2.2.1 _ neq (by omega) l,zero_mul]
      rw [coeff_eq_zero_of_natDegree_lt (p:=P) (by omega : P.natDegree < i),zero_mul]
    by_cases le : g ≤ n
    · have h : g ∈ off p n := off_iff.mpr ⟨F.2.2.1.2.1,F.2.2.1.1.ne',le⟩
      rw [sum_eq_single_of_mem g h zero,if_pos le];unfold cell;rw [F.2.2.1.2.2.2.1,one_mul]
    · rw [if_neg le,sum_eq_zero (fun i hi => zero i hi (by have := (off_iff.mp hi).2.2;omega))]

  have Frame_triSteps {P Q : ℝ[X]} {p g v : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g v) (gd : g=P.natDegree) (C : Cubic z c a m)
      (pr : Probe z 2 L) (qn : ∀ i, 0 ≤ Q.coeff i) :
      A L Q (3*p)=(c:ℝ)+1 ∧ A L Q (3*p+g)= -3*(c:ℝ)-2 := by
    have pg : p < g := gd.symm ▸ (Frame_pd F)
    obtain ⟨a1,a2,_⟩ := (Rows_firstPair F.1) F.2.2.1 pg C.2.1 C.2.2.1 qn
    have t1 := (Probe_digitZ pr) (F.1.2.2.2.2.2 (2*p))
    have vanish : L (z*(if g ≤ 2*p then Q.coeff (2*p-g) else 0))=0 := by
      split
      · apply pr.1
        exact Low_step ((Rows_below F.1) (show 2*p-g < 1*p by omega))
      · simp
    rw [(Frame_triRow F) gd,if_pos (by omega : p ≤ 2*p),show 2*p-p=p by omega,a1,mul_add,mul_add,
      show z*(z*(1-z))=z^2-z^3 by ring,map_add,map_add,map_sub,vanish,pr.2,(Probe_cube pr) C] at t1
    have t2 := (Probe_digitZ pr) (F.1.2.2.2.2.2 (2*p+g))
    rw [(Frame_triRow F) gd,if_pos (by omega : p ≤ 2*p+g),if_pos (by omega : g ≤ 2*p+g),
      show 2*p+g-p=p+g by omega,Nat.add_sub_cancel,a2,mul_add,mul_add,
      show z*(z*z)=z^3 by ring,map_add,map_add,(Probe_cube pr) C] at t2
    have t3 := (Probe_digit pr) (F.1.2.2.2.2.2 (3*p))
    have van : L (if g ≤ 3*p then Q.coeff (3*p-g) else 0)=0 := by
      split
      · exact pr.1 ((Rows_below F.1) (show 3*p-g < 2*p by omega))
      · simp
    rw [(Frame_triRow F) gd,if_pos (by omega : p ≤ 3*p),show 3*p-p=2*p by omega,map_add,map_add,van] at t3
    have t4 := (Probe_digit pr) (F.1.2.2.2.2.2 (3*p+g))
    rw [(Frame_triRow F) gd,if_pos (by omega : p ≤ 3*p+g),if_pos (by omega : g ≤ 3*p+g),
      show 3*p+g-p=2*p+g by omega,Nat.add_sub_cancel,map_add,map_add] at t4
    unfold A
    constructor <;> linarith

  have Shape_third {Q : ℝ[X]} {g x b r n : ℕ} {z : ℝ} {c : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (f : Shape Q z L x (x+g) b r (b-g)) (pr : Probe z 2 L)
      (bneg : A L Q (b-g)= -2) (pos : 0 < ∑ i ∈ Q.support, signal L Q 2 i)
      (nx : x<n) (ny : n<x+g) (e : A L Q n=(c:ℝ)+1)
      (d : A L Q (n+g)= -3*(c:ℝ)-2) : n+g=b := by
    have net := (Shape_net f) pr pos
    rw [bneg] at net
    have yb := f.2.1
    by_contra bad
    by_cases nz : A L Q n=0
    · have one : A L Q (n+g)=1 := by linarith
      have eq : n+g=r := by have := (Shape_positive f) pr (one.symm ▸ (show (0:ℝ) < 1 by norm_num));omega
      rw [eq] at one
      linarith
    have er : n=r := by have := (Shape_only f) pr nz;omega
    rw [er] at e
    have small : A L Q (n+g) < -2 := by linarith
    rcases (Shape_negative f) pr (show A L Q (n+g) < 0 by linarith) with h|h
    · rw [h,bneg] at small;exact lt_irrefl _ small
    · omega

  have Frame_pick {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g g) (C : Cubic z c a m) (pr : Probe z 2 L)
      (few : (frac Q).card ≤ 9) (ne : 2*p+g+g ≠ Q.natDegree-2*(P.natDegree-p)) :
      ∃ r, Shape Q z L (2*p) (2*p+g) (Q.natDegree-2*(P.natDegree-p))
        r (Q.natDegree-2*(P.natDegree-p)-g) := by
    have f := (Frame_fourTwo F) C
    obtain ⟨r,out,pos⟩ := (Frame_fifth F) C pr
    obtain ⟨ax,ay,neg,ab⟩ := (Four_top_values f) pr
    obtain ⟨sub,ct,_⟩ := (Frame_base F) C
    have le := card_le_card sub
    have v := tops_add (Q:=Q) (z:=z) (K:=2)
    have cap : (tops Q z 2).card ≤ 5 := by omega
    have gp := F.2.2.1.1
    have big := f.2.2.2.2.1
    refine ⟨r,⟨by omega,big,ax,ay,ab,?_,pos,by omega,?_,?_⟩⟩
    · simp only [marks,mem_insert,mem_singleton] at out ⊢
      intro h
      apply out
      rcases h with e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inr e))
    · unfold A;rw [neg];norm_num
    · have e := insert_subset ((Probe_mem pr) pos.ne') (Four_top f)
      have eq := (eq_of_subset_of_card_le e (cap.trans (by rw [card_insert_of_notMem out,(Four_number f),if_neg ne]))).symm
      rw [eq]
      ext j
      simp only [five,marks,mem_insert,mem_singleton]
      simp only [or_comm,or_assoc]

  have Frame_need {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g g) (gd : g=P.natDegree) (C : Cubic z c a m)
      (pr : Probe z 2 L) (few : (frac Q).card ≤ 9) (qn : ∀ i, 0 ≤ Q.coeff i)
      (ne : 2*p+g+g ≠ Q.natDegree-2*(P.natDegree-p)) :
      3*p+g = Q.natDegree-2*(P.natDegree-p) := by
    obtain ⟨r,f⟩ := (Frame_pick F) C pr few ne
    obtain ⟨e,d⟩ := (Frame_triSteps F) gd C pr qn
    have pp := F.1.2.2.1
    have pd := (Frame_pd F)
    exact (Shape_third f) pr ((Four_top_values ((Frame_fourTwo F) C)) pr).2.2.1 ((Rows_sign F.1) pr (by decide) C.1)
      (by omega) (by omega) e d

  have Frame_noTri {P Q : ℝ[X]} {p g : ℕ} {z : ℝ} {c a m : ℤ} {L : (ℝ →ₗ[ℚ] ℝ)} (F : Frame P Q z p g g) (gd : g=P.natDegree) (C : Cubic z c a m)
      (pr : Probe z 2 L) (few : (frac Q).card ≤ 9) (qn : ∀ i, 0 ≤ Q.coeff i) : False := by
    have gd' : g=P.reverse.natDegree := by rw [revDeg F.1.1,gd]
    have rn : ∀ i, 0 ≤ Q.reverse.coeff i := by intro i;rw [coeff_reverse];exact qn _
    have pd := (Frame_pd F)
    have pp := F.1.2.2.1
    have big := ((Frame_fourTwo F) C).2.2.2.2.1
    have ne : 2*p+g+g ≠ Q.natDegree-2*(P.natDegree-p) := by
      intro tie
      have r := ((Frame_triSteps (Frame_flip F)) gd' C pr rn).1
      have l := ((Frame_triSteps F) gd C pr qn).2
      unfold A at r;rw [coeff_reverse,revAt_le (by omega : 3*(P.natDegree-p) ≤ Q.natDegree),
        show Q.natDegree-3*(P.natDegree-p)=3*p+g by omega] at r
      unfold A at l
      have t : 4*c = -3 := by exact_mod_cast (show 4*(c:ℝ)= -3 by linarith)
      omega
    have fw := (Frame_need F) gd C pr few qn ne
    have rev := (Frame_need (Frame_flip F)) gd' C pr ((reverse_count _).trans few) rn
      (by rw [revDeg F.1.1,revDeg F.1.2.1];omega)
    rw [revDeg F.1.1,revDeg F.1.2.1] at rev
    have hit := ((Four_top_values ((Frame_fourTwo F) C)) pr).1
    rw [show 2*p=g by omega,F.2.2.1.2.2.2.2,map_zero] at hit
    norm_num at hit

  have ten_all {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (hp : P.Monic) (hq : Q.Monic)
      (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
      (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (prod : ∀ i, (P*Q).coeff i=0 ∨ (P*Q).coeff i=1)
      (eq : P.coeff p=z) (other : ∀ i, i ≠ p → P.coeff i=0 ∨ P.coeff i=1)
      (zp : 0 < z) (zl : z < 1) :
      let h := (minpoly ℚ z).natDegree
      let n := (Q.support.filter fun i => Q.coeff i ≠ 1).card
      3 ≤ h ∧ 10 ≤ n ∧ 4*(h-1)+1 ≤ n ∧
        ∃ g v, UnitGap P Q p g ∧ UnitGap P.reverse Q.reverse (P.natDegree-p) v ∧
          (h-1)*P.natDegree + max g v < Q.natDegree := by
    obtain ⟨d,_,ct,len⟩ := nine hp hq p0 q0 pn qn prod eq other zp zl
    refine ⟨d,?_,ct,len⟩
    by_cases large : 4 ≤ P.support.card
    · exact ten hp hq p0 q0 pn qn prod eq other zp zl large
    by_contra! bad
    have few : (frac Q).card ≤ 9 := by unfold frac;omega
    have deg : (minpoly ℚ z).natDegree=3 := by omega
    have pd : p < P.natDegree := by
      refine (le_natDegree_of_ne_zero (show P.coeff p ≠ 0 by rw [eq];exact zp.ne')).lt_of_ne ?_
      intro e
      exact zl.ne (eq.symm.trans (by rw [e];exact hp.leadingCoeff))
    have r : Rows P Q p z := ⟨p0,q0,Nat.pos_of_ne_zero (by intro e;rw [e,p0] at eq;linarith),eq,other,prod⟩
    have iz : IsIntegral ℤ z := eq ▸ coeff_isIntegral hp hq prod p
    obtain ⟨c,a,m,C⟩ := cubic_exists iz zp zl deg ((Rows_nonreal r) hp hq pn qn zp zl)
    obtain ⟨g,v,F⟩ := (Rows_frame r) hp hq pd pn qn
    obtain ⟨L,pr⟩ := separate (z:=z) (K:=2) (by omega)
    obtain ⟨gd,vd⟩ := (Frame_tri F) hp zp (by omega)
    rw [gd,vd] at F
    exact (Frame_noTri F) rfl C pr few qn

  let normalized (S : Finset ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ[X] :=
    ∑ i ∈ S, C (f i)*X^(i-a)

  have restore {S : Finset ℕ} {a : ℕ} (w : ℕ → ℝ) (low : ∀ i ∈ S, a ≤ i) :
      X^a * normalized S w a = ∑ i ∈ S, C (w i)*X^i := by
    unfold normalized; rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_left_comm,←pow_add,Nat.add_sub_of_le (low i hi)]

  have digitsAt {S : Finset ℕ} {a : ℕ} (w : ℕ → ℝ) (low : ∀ i ∈ S, a ≤ i) (n : ℕ) :
      (normalized S w a).coeff n = if n+a ∈ S then w (n+a) else 0 := by
    rw [← coeff_X_pow_mul (normalized S w a) a n,restore w low]
    simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

  have norm_top {S : Finset ℕ} {a d : ℕ} (w : ℕ → ℝ) (low : ∀ i ∈ S, a ≤ i) (hd : d ∈ S)
      (high : ∀ i ∈ S, i ≤ d) (h : w d = 1) :
      (normalized S w a).Monic ∧ (normalized S w a).natDegree=d-a := by
    have le : (normalized S w a).natDegree ≤ d-a := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [digitsAt w low,if_neg]
      exact fun e => by have := high _ e;omega
    have one : (normalized S w a).coeff (d-a)=1 := by
      rw [digitsAt w low,Nat.sub_add_cancel (low _ hd),if_pos hd,h]
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ le one,
      natDegree_eq_of_le_of_coeff_ne_zero le (by rw [one];norm_num)⟩

  have norm_frac {B J : Finset ℕ} {b : ℕ} {w : ℕ → ℝ} (low : ∀ j ∈ B, b ≤ j)
      (hw : ∀ j ∈ B, (j ∈ J → 0 < w j ∧ w j < 1) ∧ (j ∉ J → w j = 1))
      (n : ℕ) (h : n ∈ frac (normalized B w b)) : n+b ∈ J := by
    rw [frac_iff,digitsAt w low] at h
    by_cases e : n+b ∈ B
    · rw [if_pos e] at h
      exact by_contra (fun no => h.2 ((hw _ e).2 no))
    · rw [if_neg e] at h
      exact (h.1 rfl).elim

  have unshift_prod {L B : Finset ℕ} {a b : ℕ} (f w : ℕ → ℝ) (low : ∀ i ∈ L, a ≤ i) (low' : ∀ j ∈ B, b ≤ j)
      (P Q : ℝ[X]) (p : P = ∑ i ∈ L, C (f i)*X^i) (q : Q = ∑ j ∈ B, C (w j)*X^j)
      (prod : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1) (n : ℕ) :
      (normalized L f a * normalized B w b).coeff n = 0 ∨
      (normalized L f a * normalized B w b).coeff n = 1 := by
    have eq : P*Q=X^(a+b)*(normalized L f a*normalized B w b) := by
      rw [p,q,←restore f low,←restore w low',pow_add];ring
    have h := prod (n+(a+b))
    rwa [eq,coeff_X_pow_mul] at h

  have far {P Q : ℝ[X]} {p g v H : ℕ} {t : ℝ} (r : Rows P Q p t) (hp : P.Monic) (hq : Q.Monic) (pd : p < P.natDegree)
      (he : H = (minpoly ℚ t).natDegree) (hh : 3 ≤ H)
      (bound : (H-1)*P.natDegree + max g v < Q.natDegree) :
      ∃ j ∈ frac Q, p+(H-2)*P.natDegree+g < j := by
    have rr := (Rows_rev r) hp hq pd
    have l := (Rows_power rr) 1
    rw [one_mul] at l
    have h1 : 1 < (minpoly ℚ t).natDegree := by omega
    obtain ⟨a,b⟩ := undo l (by simp) (by omega) h1
    have split : (H-1)*P.natDegree = (H-2)*P.natDegree+P.natDegree := by
      rw [← Nat.succ_mul,show (H-2).succ=H-1 by omega]
    exact ⟨_,frac_iff.mpr ((Lead_notDigit b) (by simp) (by omega) h1),by omega⟩

  have firstGap {Q : ℝ[X]} {g i a c : ℕ} {L : Finset ℕ} (t : ℝ) (ai : a < i) (amin : ∀ j ∈ L, a ≤ j)
      (cmin : ∀ j ∈ L.erase i, j ≠ a → c ≤ j)
      (u : UnitGap (normalized L (fun x => if x=i then t else 1) a) Q (i-a) g) :
      c-a ≤ g := by
    have q := u.2.2.2.1
    rw [digitsAt _ amin] at q
    have mem : g+a ∈ L := by
      by_contra not
      rw [if_neg not] at q
      norm_num at q
    have := u.2.1
    have := u.1
    have := cmin (g+a) (mem_erase.mpr ⟨by omega,mem⟩) (by omega)
    omega

  have extrema {i d e : ℕ} {L B J : Finset ℕ} (unq : ∀ u ∈ L, ∀ v ∈ B, (∀ x ∈ L, ∀ y ∈ B, x+y=u+v → x=u) ↔ u ≠ i ∧ v ∉ J)
      (hd : d ∈ L) (he : e ∈ B) (high : ∀ j ∈ L, j ≤ d) (high' : ∀ j ∈ B, j ≤ e) :
      d ≠ i ∧ e ∉ J := by
    apply (unq _ hd _ he).mp
    intro x hx y hy eq
    have := high x hx
    have := high' y hy
    omega

  have Rows_algebra {P Q : ℝ[X]} {p : ℕ} {z : ℝ} (r : Rows P Q p z) :
      Q.eval 1 ∈ (aeval (R:=ℤ) z).range := by
    let T := (aeval (R:=ℤ) z).range
    have digit {x : ℝ} (h : x=0 ∨ x=1) : x ∈ T := by
      rcases h with rfl|rfl
      · exact T.zero_mem
      · exact T.one_mem
    have zm : z ∈ T := ⟨X,aeval_X z⟩
    rw [eval_one_coeff_sum]
    have all (n : ℕ) : Q.coeff n ∈ T := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        have t := digit (r.2.2.2.2.2 n)
        rw [(Rows_row r)] at t
        have a : (if p ≤ n then z*Q.coeff (n-p) else 0) ∈ T := by
          split
          · exact T.mul_mem zm (ih _ (by have := r.2.2.1;omega))
          · exact T.zero_mem
        have b : ∑ i ∈ off p n, cell P Q n i ∈ T := by
          apply sum_mem
          intro i hi
          obtain ⟨ip,nz,le⟩ := off_iff.mp hi
          exact T.mul_mem (digit (r.2.2.2.2.1 _ ip)) (ih _ (by omega))
        simpa using T.sub_mem t (T.add_mem a b)
    exact sum_mem fun i _ => all i

  have Rows_divisor {P Q : ℝ[X]} {p u N : ℕ} {z : ℝ} (r : Rows P Q p z) (iz : IsIntegral ℤ z)
      (eq : ((u:ℝ)+z)*Q.eval 1=(N:ℝ)) :
      (minpoly ℤ z).eval (-(u:ℤ)) ∣ (N:ℤ) := by
    obtain ⟨f,hf⟩ := Rows_algebra r
    change aeval z f = Q.eval 1 at hf
    have h : aeval z ((C (N:ℤ) - (C (u:ℤ)+X)*f) : ℤ[X]) = 0 := by
      rw [map_sub,map_mul,map_add,aeval_X,hf,aeval_C,aeval_C]
      simpa using sub_eq_zero.mpr eq.symm
    have d := minpoly.isIntegrallyClosed_dvd iz h
    simpa using map_dvd (evalRingHom (-(u:ℤ))) d

  have arithCondition {L B J : Finset ℕ} {i a b : ℕ} {t : ℝ} {w : ℕ → ℝ}
      {P Q : ℝ[X]} (hi : i ∈ L) (sub : J ⊆ B)
      (bmin : ∀ j ∈ B, b ≤ j)
      (hw : ∀ j ∈ B, (j ∈ J → 0 < w j ∧ w j < 1) ∧ (j ∉ J → w j=1))
      (peq : P=normalized L (fun j => if j=i then t else 1) a) (qeq : Q=normalized B w b)
      (r : Rows P Q (i-a) t) (hp : P.Monic) (hq : Q.Monic)
      (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
      (ht : 0 < t) (lt : t < 1) (ed : 0 < Q.natDegree) (card : (frac Q).card ≤ J.card) :
      ∃ V N : ℕ, 2 ≤ V ∧ 0 < N ∧
        (minpoly ℤ t).eval (-((L.erase i).card:ℤ)) ∣ (N:ℤ) ∧
        (((L.erase i).card:ℝ)+t)*((V:ℝ)+∑ j ∈ J, w j)=N ∧
        (V:ℝ)*(1+t)+(∑ j ∈ J, w j) ≤ J.card+((J.filter fun j => w j=1-t).card:ℝ) := by
    have lp : P.eval 1=((L.erase i).card:ℝ)+t := by
      rw [peq];unfold normalized;rw [eval_finsetSum,←add_sum_erase _ _ hi]
      simp only [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
      rw [sum_congr rfl (show ∀ j ∈ L.erase i, (if j=i then t else 1)=(1:ℝ)
        from fun j h => if_neg (mem_erase.mp h).1)]
      simp [add_comm]
    have mq (j : ℕ) (hj : j ∈ frac Q) : j+b ∈ J := by
      rw [qeq] at hj
      exact norm_frac bmin hw j hj
    have wq (j : ℕ) (hj : j ∈ frac Q) : Q.coeff j=w (j+b) := by
      rw [qeq,digitsAt w bmin,if_pos (sub (mq j hj))]
    have lq : Q.eval 1=((ones Q).card:ℝ)+∑ j ∈ J, w j := by
      rw [eval_split]
      congr 1
      refine sum_bij (fun j _ => j+b) mq (fun _ _ _ _ h => Nat.add_right_cancel h) ?_ wq
      intro j hj
      have le := bmin j (sub hj)
      have hh := (hw _ (sub hj)).1 hj
      refine ⟨j-b,?_,Nat.sub_add_cancel le⟩
      rw [frac_iff,qeq,digitsAt w bmin,Nat.sub_add_cancel le,if_pos (sub hj)]
      exact ⟨hh.1.ne',hh.2.ne⟩
    have cc : (clones Q t).card ≤ (J.filter fun j => w j=1-t).card := by
      apply card_le_card_of_injOn (fun j => j+b)
      · intro j hj
        obtain ⟨h,eq⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mq _ h,(wq _ h).symm.trans eq⟩
      exact fun _ _ _ _ h => Nat.add_right_cancel h
    have pair : ({0,Q.natDegree} : Finset ℕ) ⊆ ones Q := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨one_iff.mpr r.2.1,one_iff.mpr hq.leadingCoeff⟩
    have lower := card_le_card pair
    rw [card_pair ed.ne] at lower
    have pp : 0 < ((P*Q).support.card) := by
      apply card_pos.mpr
      exact ⟨0,Polynomial.mem_support_iff.mpr (by simp [coeff_mul,r.1,r.2.1])⟩
    have iz : IsIntegral ℤ t := r.2.2.2.1 ▸ coeff_isIntegral hp hq r.2.2.2.2.2 (i-a)
    have prod := binary_eval_one r.2.2.2.2.2
    rw [eval_mul,lp] at prod
    refine ⟨_,_,lower,pp,Rows_divisor r iz prod,by rwa [←lq],?_⟩
    have qle := coeff_le_one hp qn pn (by rw [mul_comm];exact r.2.2.2.2.2)
    have bound := Rows_cap r ht lt qn qle
    rw [lq] at bound
    have h1 : ((frac Q).card:ℝ) ≤ J.card := by exact_mod_cast card
    have h2 : ((clones Q t).card:ℝ) ≤ (J.filter fun j => w j=1-t).card := by exact_mod_cast cc
    linarith

  intro i a c h b t L B J w hi sub ha hb bn ai amin bmin cmin eq ht lt unq hw prod H
  let f := fun j : ℕ => if j=i then t else 1
  let P := normalized L f a
  let Q := normalized B w b
  have l (j) (hj : j ∈ L) : a ≤ j := by
    by_cases ji : j=i
    · omega
    exact amin j (mem_erase.mpr ⟨ji,hj⟩)
  have ln : L.Nonempty := ⟨i,hi⟩
  have rn : B.Nonempty := ⟨b,hb⟩
  let d := L.max' ln
  let e := B.max' rn
  have hd : d ∈ L := max'_mem _ _
  have he : e ∈ B := max'_mem _ _
  have dl : ∀ j ∈ L, j ≤ d := fun j hj => le_max' L j hj
  have er : ∀ j ∈ B, j ≤ e := fun j hj => le_max' B j hj
  obtain ⟨di,ej⟩ := extrema unq hd he dl er
  obtain ⟨hp,dp⟩ := norm_top f l hd dl (by simp [f,di])
  obtain ⟨hq,dq⟩ := norm_top w bmin he er ((hw _ he).2 ej)
  have p0 : P.coeff 0=1 := by
    rw [digitsAt f l,zero_add,if_pos (mem_erase.mp ha).2]
    exact if_neg (mem_erase.mp ha).1
  have q0 : Q.coeff 0=1 := by rw [digitsAt w bmin,zero_add,if_pos hb,(hw _ hb).2 bn]
  have pn (n) : 0 ≤ P.coeff n := by
    rw [digitsAt f l]
    simp only [f]
    split_ifs <;> linarith
  have qn (n) : 0 ≤ Q.coeff n := by
    rw [digitsAt w bmin]
    split
    next h =>
      by_cases j : n+b ∈ J
      · exact ((hw _ h).1 j).1.le
      · rw [(hw _ h).2 j];exact zero_le_one
    next => exact le_rfl
  have bin (n : ℕ) : (P*Q).coeff n=0 ∨ (P*Q).coeff n=1 :=
    unshift_prod f w l bmin _ _ rfl rfl prod n
  have hit : P.coeff (i-a)=t := by
    rw [digitsAt f l,Nat.sub_add_cancel ai.le,if_pos hi]
    exact if_pos rfl
  have other (j) (ji : j ≠ i-a) : P.coeff j=0 ∨ P.coeff j=1 := by
    rw [digitsAt f l]
    by_cases m : j+a ∈ L
    · right;rw [if_pos m];exact if_neg (by omega)
    · left;rw [if_neg m]
  obtain ⟨deg,nine',size,g,v,ug,_,width⟩ := ten_all hp hq p0 q0 pn qn bin hit other ht lt
  have card : (frac Q).card ≤ J.card := by
    apply card_le_card_of_injOn (fun i => i+b)
    · exact fun j hj => norm_frac bmin hw j hj
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have pd : i-a < P.natDegree := by rw [dp];have := dl _ hi;omega
  have r : Rows P Q (i-a) t := ⟨p0,q0,by omega,hit,other,bin⟩
  have ed : 0 < Q.natDegree := lt_of_le_of_lt (Nat.zero_le _) width
  have ar := arithCondition hi sub bmin hw rfl rfl r hp hq pn qn ht lt ed card
  refine ⟨deg,nine'.trans card,size.trans card,ar,?_⟩
  have cgap := firstGap t ai l cmin ug
  obtain ⟨j,hj,big⟩ := far r hp hq pd (H:=H) rfl deg width
  intro u hu
  have le : u-a ≤ P.natDegree := by rw [dp]; exact Nat.sub_le_sub_right (dl _ (mem_erase.mp hu).2) _
  have scaled := Nat.mul_le_mul_left (H-2) le
  exact ⟨j+b,norm_frac bmin hw j hj,by omega⟩

end UnfairDepth

end

theorem main : H1 → H2 → OMA.R_arxiv_2209_09843_R2.H1 := by
  intro single several L B J i hi sub size unq t ht lt w hw sums
  have ne : J.Nonempty := card_pos.mp (by omega)
  let h := J.min' ne
  have hh : h ∈ J := min'_mem _ _
  have hmin : ∀ x ∈ J, h ≤ x := fun x hx => min'_le J x hx
  have bne : B.Nonempty := ⟨h,sub hh⟩
  let b := B.min' bne
  have hb : b ∈ B := min'_mem _ _
  have bmin : ∀ x ∈ B, b ≤ x := fun x hx => min'_le B x hx
  let S := L.erase i
  obtain ⟨p,hp,z,hz,ep⟩ := pred_exists hi unq (sub (max'_mem J ne))
  have ip : i < p := by
    have := le_max' J z hz
    have := (mem_erase.mp hp).1
    omega
  have right : ∃ p ∈ S, i < p := ⟨p,hp,ip⟩
  have sne : S.Nonempty := ⟨p,hp⟩
  let a := S.min' sne
  have ha : a ∈ S := min'_mem _ _
  have amin : ∀ u ∈ S, a ≤ u := fun u hu => min'_le S u hu
  obtain ⟨eq,bn,wh⟩ := corner hi sub unq hw sums ha hb hh amin bmin hmin
  have ai : a < i := by
    have := bmin h (sub hh)
    have := (mem_erase.mp ha).1
    omega
  have nc : (S.erase a).Nonempty := ⟨p,mem_erase.mpr ⟨by omega,hp⟩⟩
  let c := (S.erase a).min' nc
  have hc : c ∈ S.erase a := min'_mem _ _
  obtain ⟨ca,hcS⟩ := mem_erase.mp hc
  have ac : a < c := lt_of_le_of_ne (amin c hcS) ca.symm
  have cmin : ∀ u ∈ S, u ≠ a → c ≤ u :=
    fun u hu nua => min'_le _ _ (mem_erase.mpr ⟨nua,hu⟩)
  obtain ⟨j,hj,ej,wj⟩ := forcedPair sub unq sums ha hb hh hcS ac cmin hmin eq bn wh
  have frac : ∀ x ∈ J, 0 < w x ∧ w x < 1 := fun x hx => (hw x (sub hx)).1 hx
  have ni : i ∉ S := notMem_erase i L
  have depth := UnfairDepth.shifted hi sub ha hb bn ai amin bmin cmin eq ht lt unq hw
    (fun n => binary_of_rows sums n)
  have ap := finite_progression hi ai bne ht lt hw sums
  have sys := compress hi sub unq hw sums ht lt
  by_cases unique : ∀ u ∈ S, ∀ v ∈ J, u+v = i+h → u = a
  · obtain ⟨k,hk,ek,wk⟩ := squareRow hi sub unq sums ha hh wh unique
    have le := sliceBound hi sub hw sums hcS hj hk ej ek wj wk ht
    have gap := finite_gap hi ha hc ai amin cmin bne ht lt hw sums
    exact single S J i a c h j t w ni ha hcS hh hj ai ac cmin right hmin ej
      ht lt frac wh wj depth le ⟨k,hk,ek,wk⟩ gap ap sys
  · obtain ⟨bound,gap⟩ := gapRow hi sub unq ha hb ac cmin hmin eq unique
    exact several S J i a c h j t w ni ha hcS hh hj ai ac cmin right hmin ej
      ht lt frac wh wj depth bound gap ap sys

end OMA.R_arxiv_2209_09843_R2_H1_R1
