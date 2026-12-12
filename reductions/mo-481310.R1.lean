import OMAStatements.S_mo_481310

/-!
# Polynomial growth and mean displacement for A377362

Credit to @wtho704. The record obstruction of @marbin2050 (note #519376)
motivated the single-value question. The shifted Brun sieve is adapted from
@santiemanuel's solution of Erdos687.erdos_687.parts.iii.R1.H1, credited below.

Unconditionally a(i) ≤ (Ki)^(2s) for absolute constants K,s. At step n,
put b = K(n+1), z = b², y = z^s. Each prime p forbids at most one residue
for m in the test on m*a(n)+1. Sieving up to z leaves at least y/(4b)
choices, whereas the first n terms supply at most ns larger prime factors
by induction. Those factors and previously used values cannot cover the sifted set.

Let H(N) count holes in [1,N] left by the first N terms. Then H(N) is also
the count of terms above N in this prefix, of total log weight B(N).
If the sum of B(N) + H(N) log N over 1 ≤ N ≤ X is at most
K X + C X(X+1)/2, any finite list of permanently omitted values
1 < m₁ < ... < mₖ, with m₀ = 1, must satisfy
  ∑_{j=1}^k (mⱼ − mⱼ₋₁)/φ(mⱼ) ≤ C.

For neighbors b < m take primes m*x+1 with b*N < m*x ≤ m*N. A CRT sieve
retains a fraction arbitrarily close to one of each residue family, with
disjoint sets of x for different m. Each surviving prime divides an outlier
or corresponds to a distinct hole. An entry at x and a delayed negative
entry at ceil(mx/b) give signed Dirichlet series with a joint lower bound.
Two partial summations against the convex kernel n^(-s) suffice for the
mean bound. There is no need to find independent prime-rich windows at
the same cutoff.

By polynomial growth, any O(X²) bound on the sum of H(N) log N implies
a cofinite image, and a little-o bound implies surjectivity. In particular
an omission forces ∑_{i≤X} (min(a(i),X+1) − i)₊ ≥ ε X²/log X infinitely
often for some absolute ε > 0. In the cofinite case it also forces divergent
reciprocal mass of late arrivals on every progression of multiples.

A progression refinement: for any multiplier k and observation times T(N),
let U count the multiples k, 2k, ..., Nk missing from the first T(N) terms.
Let V count the distinct prime factors p > kN of that prefix with k ∣ p−1.
An eventual bound on the sum of (U+V) log N over N ≤ X by C X(X+1)/2 forces
  ∑_{j=1}^r k(mⱼ − mⱼ₋₁)/φ(k mⱼ) ≤ C.
Any fixed k and C force cofiniteness. One omission forces C ≥ max(1,k/(2φ(k))).
In fact for any proposed C there is a single k making this bound fail on
infinitely many scales simultaneously for ALL choices of T if a value is missed.
See amplified_gaps and unavoidable_progression.

For cofiniteness the factor count V can also be replaced by the number W
of indices i in the prefix with kN * gcd(a(i),k) < a(i). This disregards
even outliers up to 2kN for even k. Choose k=1 and T(N)=N to recover
U+W=2H(N). Both remaining steps can use any fixed k and any prefix lengths.
-/

namespace OMA.R_mo_481310_R1

open OMA.S_mo_481310
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

section Sieve
open scoped Classical

private lemma two_units_mod_prime {p m n : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hn : 0 < n) (hmp : m < p) (hnp : n < p) :
    (univ.filter (fun r : ZMod p =>
      IsUnit (m*r+1) ∧ IsUnit (n*r+1))).card = if m = n then p-1 else p-2 := by
  have hu (a : ℕ) (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha hap
  have hh (a : ZMod p) (ha : a ≠ 0) (r : ZMod p) :
      IsUnit (a*r+1) ↔ r ≠ -(a⁻¹) := by
    rw [isUnit_iff_ne_zero, Ne, Ne, add_eq_zero_iff_eq_neg]
    apply not_congr
    constructor
    · intro h; apply mul_left_cancel₀ ha; rw [h, mul_neg, mul_inv_cancel₀ ha]
    · intro h; rw [h, mul_neg, mul_inv_cancel₀ ha]
  let u := -((m:ZMod p)⁻¹)
  let v := -((n:ZMod p)⁻¹)
  have he : univ.filter (fun r : ZMod p => IsUnit (m*r+1) ∧ IsUnit (n*r+1)) =
      (univ.erase u).erase v := by
    ext r
    simp only [hh _ (hu m hm hmp), hh _ (hu n hn hnp), mem_filter, mem_univ, mem_erase, u, v]
    tauto
  have hc : (univ.erase u).card = p-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [he]
  split_ifs with h
  · subst n
    exact (congrArg card erase_idem).trans hc
  · have hne : v ≠ u := fun e => h (by
      have he' : (m : ZMod p) = n := inv_injective (neg_injective e.symm)
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hmp, Nat.mod_eq_of_lt hnp] using
        congrArg ZMod.val he')
    rw [card_erase_of_mem (mem_erase.2 ⟨hne,mem_univ _⟩),hc, Nat.sub_sub]

private lemma crt_pairs {p R : ℕ} [NeZero p] [NeZero R] (h : p.Coprime R) (m n : ℕ) :
    (univ.filter (fun r : ZMod (p*R) => IsUnit (m*r+1) ∧ IsUnit (n*r+1))).card =
      (univ.filter (fun r : ZMod p => IsUnit (m*r+1) ∧ IsUnit (n*r+1))).card *
      (univ.filter (fun r : ZMod R => IsUnit (m*r+1) ∧ IsUnit (n*r+1))).card := by
  let e := ZMod.chineseRemainder h
  have he (z : ZMod (p*R)) : IsUnit z ↔ IsUnit (e z) := by
    refine ⟨fun h => h.map e, fun h => ?_⟩
    simpa using h.map e.symm
  rw [← card_product]
  have hh (r : ZMod (p*R)) :
      r ∈ univ.filter (fun r : ZMod (p*R) => IsUnit (m*r+1) ∧ IsUnit (n*r+1)) ↔
      e r ∈ (univ.filter (fun r : ZMod p => IsUnit (m*r+1) ∧ IsUnit (n*r+1))) ×ˢ
        (univ.filter (fun r : ZMod R => IsUnit (m*r+1) ∧ IsUnit (n*r+1))) := by
    simp only [mem_filter, mem_product, mem_univ, true_and, he, map_add, map_mul, map_one,
      map_natCast, Prod.isUnit_iff, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_one, Prod.snd_one, Prod.fst_natCast, Prod.snd_natCast]
    tauto
  refine card_bij (fun r _ => e r) (fun r hr => (hh r).1 hr)
    (fun _ _ _ _ heq => e.injective heq) (fun y hy => ?_)
  exact ⟨e.symm y, (hh _).2 (by simpa using hy), e.apply_symm_apply y⟩

private lemma sieve_pairs {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ m < p ∧ n < p) (R : ℕ) [NeZero R]
    (hR : R = ∏ p ∈ s, p) :
    (univ.filter (fun r : ZMod R => IsUnit (m*r+1) ∧ IsUnit (n*r+1))).card =
      ∏ p ∈ s, (if m = n then p-1 else p-2) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    simp only [prod_empty] at hR
    subst R
    have hu (x : ZMod 1) : IsUnit x := by rw [show x = 1 from Subsingleton.elim _ _]; exact isUnit_one
    rw [filter_true_of_mem (fun r _ => ⟨hu _,hu _⟩), card_univ, ZMod.card, prod_empty]
  | @insert p s hp ih =>
    obtain ⟨hpr,hmp,hnp⟩ := hs p (mem_insert_self _ _)
    have hq (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hh
      exact (Nat.coprime_primes hpr (hq q hh).1).2 (by rintro rfl; exact hp hh)
    have : Fact p.Prime := ⟨hpr⟩
    let _ : NeZero (∏ q ∈ s, q) := ⟨(prod_pos (fun q hh => (hq q hh).1.pos)).ne'⟩
    rw [prod_insert hp] at hR
    subst R
    rw [crt_pairs hc, two_units_mod_prime hm hn hmp hnp, ih hq _ rfl,prod_insert hp]

private lemma totient_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hq (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hh
      exact (Nat.coprime_primes hpr (hq q hh)).2 (by rintro rfl; exact hp hh)
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul hc,Nat.totient_prime hpr,ih hq]

private lemma two_residue_loss (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (1 + ∑ p ∈ s, (1:ℝ)/p) * ∏ p ∈ s, ((p:ℝ) - 2) ≤ ∏ p ∈ s, ((p:ℝ)-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hp₁ : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hp₀ : (0:ℝ) < p := by linarith
    have hq (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hprod : 0 ≤ ∏ q ∈ s, ((q:ℝ)-2) := by
      apply prod_nonneg
      intro q h
      exact sub_nonneg.mpr (by exact_mod_cast (hq q h).two_le)
    let S := ∑ q ∈ s, (1:ℝ)/q
    have hS : 0 ≤ S := sum_nonneg (fun _ _ => by positivity)
    have he : (1 + (1/(p:ℝ) + S)) * (p-2:ℝ) ≤ (p-1) * (1 + S) := by
      have : 0 ≤ 1 / (p:ℝ) := by positivity
      nlinarith [one_div_mul_cancel hp₀.ne']
    rw [sum_insert hp, prod_insert hp, prod_insert hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he hprod).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hq) (by linarith))

private lemma large_sieve_primes (M : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ M < p) ∧ C ≤ ∑ p ∈ s, (1:ℝ)/p := by
  let B := ∑ i ∈ range (M+1), (1:ℝ)/i
  obtain ⟨S,hS⟩ : ∃ S : Finset Nat.Primes, C + B < ∑ p ∈ S, (1:ℝ)/(p:ℕ) := by
    by_contra! hh
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) hh)
  let X := S.image (Subtype.val : Nat.Primes → ℕ)
  refine ⟨X.filter (M < ·), ?_, ?_⟩
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.1 hp
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hx
    exact ⟨u.prop,hy⟩
  · have he : (∑ p ∈ X, (1:ℝ)/p) = ∑ p ∈ S, (1:ℝ)/(p:ℕ) :=
      sum_image (fun _ _ _ _ h => Subtype.ext h)
    rw [← he, ← sum_filter_add_sum_filter_not X (M < ·)] at hS
    have hle : ∑ p ∈ X.filter (fun p => ¬ M < p), (1:ℝ)/p ≤ B := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      exact fun p h => mem_range.mpr (Nat.lt_succ_of_le (not_lt.1 (mem_filter.1 h).2))
    linarith

set_option maxHeartbeats 700000 in
/-- A product of primes above all the slopes makes joint survival rare.
Remove every overlap and lose at most δ φ(R) classes at each slope. -/
private lemma sieve_modulus (S : Finset ℕ) (hs : ∀ m ∈ S, 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∃ g : ℕ → Finset (ZMod R),
      (∀ m ∈ S, m.Coprime R ∧ (1-δ) * R.totient ≤ ((g m).card : ℝ) ∧
        ∀ r ∈ g m, IsUnit (m*r+1)) ∧
      ∀ m ∈ S, ∀ n ∈ S, ∀ r ∈ g m, r ∈ g n → m=n := by
  obtain ⟨s,hp,ht⟩ := large_sieve_primes (S.sup id) ((S.card:ℝ) / δ)
  have hpr (p) (h : p ∈ s) := (hp p h).1
  have hlt (m) (hm : m ∈ S) (p) (h : p ∈ s) : m < p :=
    lt_of_le_of_lt (le_sup (f := id) hm) (hp p h).2
  let R := ∏ p ∈ s, p
  have hR : 0 < R := prod_pos fun p h => (hpr p h).pos
  let _ : NeZero R := ⟨hR.ne'⟩
  let T := ∏ p ∈ s, (p-2)
  have hl : ((S.card*T : ℕ):ℝ) ≤ δ * R.totient := by
    have h := two_residue_loss s hpr
    have hd : (T:ℝ) = ∏ p ∈ s, ((p:ℝ)-2) := by
      unfold T
      rw [Nat.cast_prod]
      exact prod_congr rfl fun p hh => by rw [Nat.cast_sub (hpr p hh).two_le, Nat.cast_ofNat]
    have he : (R.totient:ℝ) = ∏ p ∈ s, ((p:ℝ)-1) := by
      unfold R
      rw [totient_prod s hpr, Nat.cast_prod]
      exact prod_congr rfl fun p hh => by rw [Nat.cast_sub (hpr p hh).pos, Nat.cast_one]
    rw [← hd, ← he] at h
    have hh := (mul_le_mul_of_nonneg_right (by linarith only [ht] :
      (S.card:ℝ) / δ ≤ 1 + ∑ p ∈ s, (1:ℝ)/p) (Nat.cast_nonneg (α := ℝ) T)).trans h
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hh
    rw [Nat.cast_mul,mul_comm δ]
    exact hh
  let X := fun m : ℕ => univ.filter (fun r : ZMod R => IsUnit (m*r+1))
  let g := fun m : ℕ => X m \ ((S.erase m).biUnion X)
  refine ⟨R,hR,g,?_,?_⟩
  · intro m hm
    have hmc : m.Coprime R := by
      apply Nat.Coprime.prod_right
      exact fun p h => ((hpr p h).coprime_iff_not_dvd.2
        (Nat.not_dvd_of_pos_of_lt (hs m hm) (hlt m hm p h))).symm
    refine ⟨hmc, ?_, ?_⟩
    case refine_2 =>
      intro r hr
      have hx : r ∈ X m := (mem_sdiff.1 hr).1
      exact (mem_filter.1 hx).2
    have hc : (X m).card = R.totient := by
      have hh := sieve_pairs (hs m hm) (hs m hm) s
        (fun p h => ⟨hpr p h,hlt m hm p h,hlt m hm p h⟩) R rfl
      simpa [R,X,totient_prod s hpr] using hh
    have hd : (X m ∩ (S.erase m).biUnion X).card ≤ S.card*T := by
      have he : X m ∩ (S.erase m).biUnion X =
          (S.erase m).biUnion (fun n => X m ∩ X n) := by
        ext r
        simp only [mem_inter, mem_biUnion]
        grind
      rw [he]
      apply card_biUnion_le.trans
      apply le_trans (sum_le_card_nsmul _ _ T ?_)
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ card_erase_le
      · intro n hn
        obtain ⟨hne,hn⟩ := mem_erase.1 hn
        have hh := sieve_pairs (hs m hm) (hs n hn) s
          (fun p h => ⟨hpr p h,hlt m hm p h,hlt n hn p h⟩) R rfl
        have hX : X m ∩ X n =
            univ.filter (fun r : ZMod R => IsUnit (m*r+1) ∧ IsUnit (n*r+1)) := by
          ext; simp [X]
        rw [hX, hh]
        simp [hne.symm,T]
    have he := card_sdiff_add_card_inter (X m) ((S.erase m).biUnion X)
    have hu : R.totient ≤ (g m).card + S.card*T := by unfold g; omega
    have hu' : (R.totient : ℝ) ≤ (g m).card + ((S.card*T : ℕ):ℝ) := by exact_mod_cast hu
    linarith only [hu',hl]
  · intro m hm n hn r hr hr'
    by_contra hne
    exact (mem_sdiff.1 hr).2 (mem_biUnion.2
      ⟨n,mem_erase.2 ⟨Ne.symm hne,hn⟩,(mem_sdiff.1 hr').1⟩)
end Sieve

/-- If a cumulative sequence stays nonnegative, its increments are
at least -1 infinitely often. This disposes of the signed boundary term. -/
private lemma frequent_increment (A D : ℕ → ℝ)
    (hs : ∀ n, D (n+1) = D n + A (n+1)) (hd : ∀ n, 0 ≤ D n) :
    ∃ᶠ n : ℕ in atTop, -1 ≤ A n := by
  rw [frequently_atTop]
  intro N
  by_contra! h
  have hh (k : ℕ) : D (N+k) ≤ D N - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,hs,Nat.cast_add,Nat.cast_one]
      linarith only [h (N+k+1) (by omega),ih]
  obtain ⟨k,hk⟩ := exists_nat_gt (D N)
  linarith only [hk, hh k, hd (N+k)]

private lemma convex_weights (s : ℝ) (hs : 1 < s) (n : ℕ) :
    let w := fun i : ℕ => 1/(i:ℝ)^s
    w (n+2) - w (n+3) ≤ w (n+1) - w (n+2) := by
  intro w
  have mul : w (n+2) * w (n+2) ≤ w (n+1) * w (n+3) := by
    dsimp [w]
    rw [one_div_mul_one_div,one_div_mul_one_div,
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    push_cast
    nlinarith
  have inn (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  by_contra! h
  have hlt : (w (n+1) + w (n+3))^2 < (2 * w (n+2))^2 := by
    apply pow_lt_pow_left₀ (by linarith) (by linarith [inn (n+1),inn (n+3)]) (by decide)
  nlinarith only [hlt,mul,sq_nonneg (w (n+1) - w (n+3))]

/-- Twice partial-sum the signed coefficients. A linear bound is required
only on average over all cutoffs, since the kernel is decreasing and convex. -/
private lemma abel_mean (f : ℕ → ℝ) (hf : f 0 = 0) (C r : ℝ)
    (h : ∀ n : ℕ, (∑ j ∈ range n, ∑ i ∈ range (j+2), f i) ≤
      C*n + r * ∑ j ∈ range n, ((j:ℝ)+1))
    (s : ℝ) (hs : 1 < s) (hsum : Summable fun i : ℕ => f i / (i : ℝ)^s) :
    (∑' i : ℕ, f i / (i : ℝ)^s) ≤ (C+1) + r * ∑' i : ℕ, 1 / (i : ℝ)^s := by
  let w := fun i : ℕ => 1 / (i : ℝ)^s
  have hw0 : w 0 = 0 := by simp [w, Real.zero_rpow (show s ≠ 0 by linarith)]
  have hw1 : w 1 = 1 := by simp [w]
  have mono (n : ℕ) : w (n+2) ≤ w (n+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n+1 ≤ n+2 by omega))
      (by linarith)
  let A (n : ℕ) := C + r*n - ∑ i ∈ range (n+1), f i
  let D (n : ℕ) := ∑ j ∈ range n, A (j+1)
  have hd (n : ℕ) : 0 ≤ D n := by
    unfold D A
    rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,mul_comm (n:ℝ)]
    push_cast
    exact sub_nonneg.mpr (h n)
  have step (n : ℕ) : D (n+1) = D n + A (n+1) := sum_range_succ _ _
  have aux (n : ℕ) :
      (∑ i ∈ range (n+1), f i * w i) + A n * w (n+1) +
        D n * (w (n+1) - w (n+2)) ≤ C + r * ∑ i ∈ range (n+1), w i := by
    induction n with
    | zero => simp [A,D,hw0,hw1,hf]
    | succ n ih =>
      have drop := mul_le_mul_of_nonneg_left (convex_weights s hs n) (hd (n+1))
      change D (n+1) * (w (n+2) - w (n+3)) ≤ D (n+1) * (w (n+1) - w (n+2)) at drop
      have ha : A (n+1) = A n + r - f (n+1) := by
        unfold A
        rw [sum_range_succ _ (n+1),Nat.cast_add,Nat.cast_one]
        ring
      rw [step,ha] at drop
      rw [step,ha,sum_range_succ _ (n+1),sum_range_succ w (n+1)]
      linarith only [drop,ih]
  have right : Summable w := Real.summable_one_div_nat_rpow.mpr hs
  have left : Summable (fun n => f n * w n) := by
    simpa only [w, mul_one_div] using hsum
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have res := le_of_tendsto_of_tendsto_of_frequently
    (left.hasSum.tendsto_sum_nat.comp ht)
    (tendsto_const_nhds (x := C+1) |>.add ((right.hasSum.tendsto_sum_nat.comp ht).const_mul r))
    ((frequent_increment A D step hd).mono fun n hn => by
      have hb : w (n+1) ≤ 1 := by
        rw [show w (n+1) = 1/((n+1:ℕ):ℝ)^s by rfl,div_le_iff₀ (by positivity),one_mul]
        exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n+1 by omega)) (by linarith)
      have hnn : 0 ≤ w (n+1) := by unfold w; positivity
      have h1 := mul_le_mul_of_nonneg_right hn hnn
      have h2 := mul_nonneg (hd n) (sub_nonneg.mpr (mono n))
      simp only [Function.comp_apply]
      linarith only [h1,h2,hb,aux n])
  simpa only [w, mul_one_div] using res

/-- Finite exceptions to domination contribute only a constant to its sum. -/
private lemma mean_domination (f g : ℕ → ℝ) (he : ∀ᶠ i : ℕ in atTop, f i ≤ g i) :
    ∃ K : ℝ, ∀ n : ℕ, (∑ j ∈ range n, f (j+1)) ≤ K + ∑ j ∈ range n, g (j+1) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  let c (j : ℕ) := if j < B then |f (j+1)-g (j+1)| else 0
  have hc (j : ℕ) : 0 ≤ c j := by unfold c; split <;> simp
  refine ⟨∑ j ∈ range B, c j, fun n => ?_⟩
  rw [← sub_le_iff_le_add, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, c j := by
      apply sum_le_sum
      intro j hj
      unfold c
      split
      · exact le_abs_self _
      · exact sub_nonpos.mpr (hB _ (by omega))
    _ = ∑ j ∈ (range n).filter (· < B), c j := by
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by unfold c; split <;> simp_all
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun j _ _ => hc j)

private lemma mean_affine (f : ℕ → ℝ) {r : ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n, f (j+1)) ≤
      r * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∃ K : ℝ, ∀ n : ℕ, (∑ j ∈ range n, f (j+1)) ≤ K*n +
      r * ∑ j ∈ range n, ((j:ℝ)+1) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  let g (n : ℕ) := (∑ j ∈ range n, f (j+1)) - r * ∑ j ∈ range n, ((j:ℝ)+1)
  let K := ∑ j ∈ range B, |g j|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K,fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hm : K ≤ K*n := le_mul_of_one_le_right hk (by exact_mod_cast hn)
  rw [← sub_le_iff_le_add]
  by_cases h : B ≤ n
  · exact (sub_nonpos.mpr (hB n h)).trans (hk.trans hm)
  exact (le_abs_self (g n)).trans ((single_le_sum (f:=fun i => |g i|)
    (fun i _ => abs_nonneg _) (mem_range.mpr (not_le.mp h))).trans hm)

private lemma mean_transfer (f g : ℕ → ℝ) {c r : ℝ} (hc : 0 ≤ c)
    (he : ∀ᶠ i : ℕ in atTop, f i ≤ c * g i)
    (hg : ∃ K : ℝ, ∀ n : ℕ, (∑ j ∈ range n, g (j+1)) ≤
      K*n + r * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∃ L : ℝ, ∀ n : ℕ, (∑ j ∈ range n, f (j+1)) ≤
      L*n + c*r * ∑ j ∈ range n, ((j:ℝ)+1) := by
  obtain ⟨K,hK⟩ := hg
  obtain ⟨B,hB⟩ := mean_domination f (fun n => c * g n) he
  refine ⟨|B|+c*K, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hm := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B)
    (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have hb := hB n
  rw [← mul_sum] at hb
  exact hb.trans ((add_le_add hm (mul_le_mul_of_nonneg_left (hK n) hc)).trans_eq (by ring))

private lemma sum_affine (f : ℕ → ℝ) {C r : ℝ} (h : ∀ n : ℕ, f n ≤ C+r*n) :
    ∀ n : ℕ, (∑ j ∈ range n, f (j+1)) ≤ C*n + r * ∑ j ∈ range n, ((j:ℝ)+1) := by
  intro n
  have hsum := sum_le_sum (s:=range n) fun j _ => h (j+1)
  simpa only [Nat.cast_add,Nat.cast_one,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,mul_comm (n:ℝ) C] using hsum

/-- Remove the nonprime terms from the residue-class series at bounded cost. -/
private lemma unit_series {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
    let f (i : ℕ) := if i.Prime then residueClass a i else 0
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      Summable (fun i : ℕ => f i / (i:ℝ)^s) ∧
      (m.totient : ℝ)⁻¹ / (s-1) - C ≤ ∑' i : ℕ, f i / (i:ℝ)^s := by
  intro f
  let g (i : ℕ) := (if i.Prime then 0 else residueClass a i) / (i : ℝ)
  have hg : Summable g := summable_residueClass_non_primes_div a
  have hf (i : ℕ) : 0 ≤ f i := by
    unfold f
    split
    · exact residueClass_nonneg a i
    · exact le_rfl
  obtain ⟨B, hB⟩ := LSeries_residueClass_lower_bound ha
  refine ⟨(∑' i, g i) + B, fun s hs => ?_⟩
  have hfull : Summable fun i : ℕ => residueClass a i / (i : ℝ)^s :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs.1))
  have hprime : Summable fun i : ℕ => f i / (i : ℝ)^s :=
    hfull.of_nonneg_of_le (fun i => div_nonneg (hf _) (by positivity)) (fun i =>
      div_le_div_of_nonneg_right (by unfold f; split <;> first | exact le_rfl | exact residueClass_nonneg a i)
        (by positivity))
  have hbound : (∑' i : ℕ, residueClass a i / (i : ℝ)^s) ≤
      (∑' i : ℕ, f i / (i : ℝ)^s) + ∑' i, g i := by
    rw [← hprime.tsum_add hg]
    apply hfull.tsum_le_tsum _ (hprime.add hg)
    intro i
    by_cases hi : i.Prime
    · simp [f, g, hi]
    by_cases hi0 : i = 0
    · simp [hi0, f, g]
    simp only [f, g, if_neg hi, zero_div, zero_add]
    refine div_le_div_of_nonneg_left (residueClass_nonneg _ i)
      (by exact_mod_cast Nat.pos_of_ne_zero hi0) ?_
    calc
      (i : ℝ) = (i : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (i : ℝ) ^ s :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hi0) hs.1.le
  exact ⟨hprime, by linarith only [hB hs, hbound]⟩

/-- Transfer a single reduced class modulo mR to its parameter x. -/
private lemma affine_series {R : ℕ} [NeZero R] {m : ℕ} (hm : 2 ≤ m)
    (r : ZMod R) (hu : IsUnit (m*r+1)) :
    let f (x : ℕ) := if (m*x+1).Prime ∧ (x:ZMod R) = r then Real.log (m*x+1 : ℕ) else 0
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      Summable (fun x : ℕ => f x / ((m*x+1 : ℕ):ℝ)^s) ∧
      ((m*R).totient : ℝ)⁻¹ / (s-1) - C ≤ ∑' x : ℕ, f x / ((m*x+1 : ℕ):ℝ)^s := by
  intro f
  let p (x : ℕ) := m*x+1
  have hm₀ : 0 < m := by omega
  have : NeZero m := ⟨hm₀.ne'⟩
  let b : ZMod (m*R) := p r.val
  have hb : IsUnit b := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    refine Nat.Coprime.mul_right (Nat.Coprime.symm ?_) ?_
    · rw [show p r.val = m * r.val + 1 from rfl, Nat.coprime_mul_left_add_right]
      exact Nat.coprime_one_right _
    · apply (ZMod.isUnit_iff_coprime _ _).mp
      simpa only [p,Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_zmod_val]
        using hu
  let t (i : ℕ) := if i.Prime then residueClass b i else 0
  have he (x : ℕ) : t (p x) = f x := by
    have heq : (p x : ZMod (m*R)) = b ↔ (x:ZMod R) = r := by
      unfold b
      rw [ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_zmod_val r,
        ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      exact ⟨fun h => Nat.ModEq.mul_left_cancel' hm₀.ne' (Nat.ModEq.add_right_cancel' 1 h),
        fun h => (h.mul_left' m).add_right 1⟩
    change (if (p x).Prime then residueClass b (p x) else 0) =
      if (p x).Prime ∧ (x:ZMod R) = r then Real.log (p x) else 0
    by_cases h : (p x).Prime
    · simp [h, residueClass, Set.indicator, heq, vonMangoldt_apply_prime h]
    · simp [h]
  have hin : Function.Injective p :=
    fun _ _ h => Nat.mul_left_cancel hm₀ (Nat.add_right_cancel h)
  obtain ⟨C,hC⟩ := unit_series hb
  refine ⟨C,fun s hs => ?_⟩
  let w (i : ℕ) := t i / (i:ℝ)^s
  have hw : Function.support w ⊆ Set.range p := by
    intro i hi
    have h : (i:ZMod (m*R)) = b := by
      by_contra hn
      exact hi (by simp [w,t,residueClass, Set.indicator, hn])
    have hmod : i ≡ p r.val [MOD m] :=
      Nat.ModEq.of_dvd (dvd_mul_right _ _) ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
    have h1 : i % m = 1 := by
      simpa [Nat.ModEq,p,Nat.mod_eq_of_lt (show 1 < m from hm)] using hmod
    have he' := Nat.mod_add_div i m
    rw [h1,add_comm] at he'
    exact ⟨i/m,he'⟩
  have he' : (fun x : ℕ => f x / ((m*x+1 : ℕ):ℝ)^s) = w ∘ p :=
    funext fun x => by simp only [Function.comp_apply,w,he,p]
  rw [he']
  exact ⟨(hC s hs).1.comp_injective hin, (hC s hs).2.trans_eq (hin.tsum_eq hw).symm⟩

private lemma series_sum {ι : Type} (S : Finset ι) (F : ι → ℝ → ℕ → ℝ)
    (A : ι → ℝ) (h : ∀ m ∈ S, ∃ B : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      Summable (F m s) ∧ A m / (s-1) - B ≤ ∑' x, F m s x) :
    ∃ B : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      Summable (fun x => ∑ m ∈ S, F m s x) ∧
      (∑ m ∈ S, A m) / (s-1) - B ≤ ∑' x, ∑ m ∈ S, F m s x := by
  choose! C hC using h
  refine ⟨∑ m ∈ S, C m, fun s hs => ?_⟩
  have ht := hasSum_sum (f := fun m => F m s) (s := S)
    (a := fun m => ∑' x, F m s x) (fun m hm => (hC m hm s hs).1.hasSum)
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq,Finset.sum_div, ← sum_sub_distrib]
  exact sum_le_sum fun m hm => (hC m hm s hs).2

/-- Sum over surviving residues and use φ(mR) = φ(m) φ(R). -/
private lemma sieve_series {R : ℕ} [NeZero R] {m : ℕ} {δ : ℝ} (hm : 2 ≤ m)
    (g : Finset (ZMod R)) (hcop : m.Coprime R) (hg : (1-δ) * R.totient ≤ (g.card:ℝ))
    (hu : ∀ r ∈ g, IsUnit (m*r+1)) :
    let f (x : ℕ) := if (m*x+1).Prime ∧ (x:ZMod R) ∈ g then Real.log (m*x+1 : ℕ) else 0
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      Summable (fun x : ℕ => (m:ℝ) * (f x / ((m*x+1 : ℕ):ℝ)^s)) ∧
      (1-δ) * ((m:ℝ) / m.totient) / (s-1) - C ≤ ∑' x : ℕ, (m:ℝ) * (f x / ((m*x+1 : ℕ):ℝ)^s) := by
  intro f
  let w (r : ZMod R) (s : ℝ) (x : ℕ) :=
    (if (m*x+1).Prime ∧ (x:ZMod R) = r then Real.log (m*x+1 : ℕ) else 0) /
      ((m*x+1 : ℕ):ℝ)^s
  obtain ⟨C,hC⟩ := series_sum g w (fun _ => ((m*R).totient:ℝ)⁻¹)
    (fun r hr => affine_series hm r (hu r hr))
  have he (s : ℝ) (x : ℕ) : (∑ r ∈ g, w r s x) = f x / ((m*x+1 : ℕ):ℝ)^s := by
    unfold w f
    rw [← Finset.sum_div]
    by_cases h : (m*x+1).Prime
    · simp only [h, true_and, sum_ite_eq]
    · simp [h]
  have hφ : (1-δ) * ((m:ℝ) / m.totient) ≤ m * ∑ _r ∈ g, ((m*R).totient:ℝ)⁻¹ := by
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← div_eq_mul_inv]
    have hh : 0 < ((m*R).totient:ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (show 0 < m by omega) (NeZero.pos R))
    have ht : 0 < (m.totient:ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < m by omega)
    rw [le_div_iff₀ hh, Nat.totient_mul hcop, Nat.cast_mul]
    have he : (1-δ) * ((m:ℝ) / m.totient) * (m.totient * (R.totient:ℝ)) =
        m * ((1-δ) * R.totient) := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  refine ⟨m*C, fun s hs => ?_⟩
  have ht := hC s hs
  simp only [he] at ht
  refine ⟨ht.1.mul_left (m:ℝ), ?_⟩
  rw [tsum_mul_left]
  have aux := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_sub, ← mul_div_assoc] at aux
  exact (sub_le_sub_right (div_le_div_of_nonneg_right hφ (sub_nonneg.mpr hs.1.le)) _).trans aux

/-- The first integer time at which the window no longer contains x. -/
private lemma exit_times {m b : ℕ} (hb : 0 < b) (hbm : b < m) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ e 0 = 0 ∧
      ∀ x N : ℕ, e x ≤ N ↔ m*x ≤ b*N := by
  let e (x : ℕ) := (m*x+(b-1))/b
  have he (x N : ℕ) : e x ≤ N ↔ m*x ≤ b*N := by
    unfold e
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, mul_comm N b]
    omega
  have hm : StrictMono e := by
    intro x y hxy
    rw [← not_le, he]
    by_cases hx : e x = 0
    · rw [hx,mul_zero]
      exact (Nat.mul_pos (hb.trans hbm) (Nat.zero_le _ |>.trans_lt hxy)).not_ge
    have h : ¬ m*x ≤ b*(e x - 1) := (he x _).not.mp (by omega)
    rw [Nat.mul_sub,Nat.mul_one] at h
    have ht := Nat.mul_le_mul_left m (show x+1 ≤ y from hxy)
    rw [Nat.mul_succ] at ht
    omega
  exact ⟨e,hm.injective,Nat.eq_zero_of_le_zero ((he 0 0).2 (by simp)),he⟩

/-- Delay negative mass until a point has left the moving window. Since
q = b/m ≤ 1 and s > 1, the delayed negative mass cancels at least the
original contribution after multiplying coefficients by the s-th power. -/
private lemma interval_transform {m b : ℕ} (hb : 0 < b) (hbm : b < m)
    {s : ℝ} (hs : 1 < s) (W : ℕ → ℝ) (hsum : Summable W)
    (hw : ∀ x, 0 ≤ W x) (hw₀ : W 0 = 0) :
    ∃ v : ℕ → ℝ, Summable v ∧ v 0 = 0 ∧
      (∑' x, v x) = (1-(b:ℝ)/m)*(∑' x, W x) ∧
      ∀ N : ℕ, (∑ x ∈ range (N+1), v x * (x:ℝ)^s) ≤
        ∑ x ∈ (range (N+1)).filter (fun x => b*N < m*x), W x * (x:ℝ)^s := by
  obtain ⟨e,hin,he₀,he⟩ := exit_times hb hbm
  let q := (b:ℝ)/m
  have hm : (0:ℝ) < m := by exact_mod_cast hb.trans hbm
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := by rw [show q = (b:ℝ)/m from rfl,div_le_iff₀ hm,one_mul]; exact_mod_cast hbm.le
  let u := Function.extend e W (fun _ => 0)
  have hu (x : ℕ) : u (e x) = W x := hin.extend_apply _ _ x
  have hu₀ (x : ℕ) (hx : x ∉ Set.range e) : u x = 0 := Function.extend_apply' _ _ x hx
  have hu' : HasSum u (∑' x, W x) := by
    rw [← hin.hasSum_iff hu₀, show u ∘ e = W from funext hu]
    exact hsum.hasSum
  refine ⟨fun x => W x - q*u x, hsum.sub (hu'.summable.mul_left q), ?_, ?_, ?_⟩
  · have hz := hu 0
    rw [he₀, hw₀] at hz
    simp [hw₀,hz]
  · rw [hsum.tsum_sub (hu'.summable.mul_left q),tsum_mul_left,hu'.tsum_eq,sub_mul,one_mul]
  intro N
  let T := (range (N+1)).filter (fun x => ¬ b*N < m*x)
  have hsub : T.image e ⊆ range (N+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hy
    exact mem_range.2 (Nat.lt_succ_of_le ((he x N).2 (not_lt.1 (mem_filter.1 hx).2)))
  have h : (∑ x ∈ T, W x * (x:ℝ)^s) ≤ ∑ x ∈ range (N+1), q*u x * (x:ℝ)^s := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · rw [sum_image hin.injOn]
      apply sum_le_sum
      intro x hx
      rw [hu]
      have hx' : (x:ℝ) ≤ q * (e x:ℝ) := by
        rw [show q = (b:ℝ)/m from rfl,div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm (x:ℝ)]
        exact_mod_cast (he x _).mp le_rfl
      have hpow : (x:ℝ)^s ≤ q * (e x:ℝ)^s := by
        apply le_trans (Real.rpow_le_rpow (by positivity) hx' (by linarith : 0 ≤ s))
        rw [Real.mul_rpow hq (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hq hq' hs.le) (by positivity)
      rw [mul_comm q, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (hw x)
    · intro y _ _
      have hnn : 0 ≤ u y := by
        by_cases hy : y ∈ Set.range e
        · obtain ⟨x,rfl⟩ := hy
          rw [hu]; exact hw x
        · rw [hu₀ y hy]
      exact mul_nonneg (mul_nonneg hq hnn) (by positivity)
  simp only [sub_mul,sum_sub_distrib]
  rw [← sum_filter_add_sum_filter_not (range (N+1)) (fun x => b*N < m*x)
    (fun x => W x * (x:ℝ)^s)]
  exact sub_le_iff_le_add.mpr (add_le_add_right h _)

private lemma prime_weight_le {m x : ℕ} (hm : 2 ≤ m) {s : ℝ} (hss : s ∈ Set.Ioc 1 2)
    {f : ℝ} (hf : 0 ≤ f) :
    (m:ℝ) * (f / ((m*x+1 : ℕ):ℝ)^s) * (x:ℝ)^s ≤ f := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from le_trans (by decide) hm)
  have hs₀ : 0 ≤ s := by linarith [hss.1]
  have hb : (m:ℝ) * (x:ℝ)^s ≤ ((m*x+1 : ℕ):ℝ)^s := by
    calc
      _ ≤ (m:ℝ)^s * (x:ℝ)^s := mul_le_mul_of_nonneg_right
        ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hm' hss.1.le))
        (by positivity)
      _ = ((m:ℝ)*x)^s := (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show m*x ≤ m*x+1 by omega)) hs₀
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hb hf]

/-- A single interval contributes at least (1−δ)(m−b)/φ(m) to the pole. -/
private lemma gap_series {R : ℕ} [NeZero R] {m b : ℕ} {δ : ℝ} (hm : 2 ≤ m)
    (hb : 0 < b) (hbm : b < m)
    (g : Finset (ZMod R)) (hcop : m.Coprime R) (hg : (1-δ)*R.totient ≤ (g.card:ℝ))
    (hu : ∀ r ∈ g, IsUnit (m*r+1)) :
    let f (x : ℕ) := if (m*x+1).Prime ∧ (x:ZMod R) ∈ g then Real.log (m*x+1 : ℕ) else 0
    ∃ (C : ℝ) (V : ℝ → ℕ → ℝ), ∀ s ∈ Set.Ioc (1:ℝ) 2,
      Summable (V s) ∧
      (1-δ) * (((m:ℝ)-b) / m.totient) / (s-1) - C ≤ ∑' x, V s x ∧ V s 0 = 0 ∧
      ∀ N : ℕ, (∑ x ∈ range (N+1), V s x * (x:ℝ)^s) ≤
        ∑ x ∈ (range (N+1)).filter (fun x => b*N < m*x), f x := by
  intro f
  obtain ⟨C,hC⟩ := sieve_series hm g hcop hg hu
  let W (s : ℝ) (x : ℕ) := (m:ℝ) * (f x / ((m*x+1 : ℕ):ℝ)^s)
  have hf (x : ℕ) : 0 ≤ f x := by
    unfold f
    split
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m*x+1 by omega))
    · exact le_rfl
  have htr := fun s (hs : s ∈ Set.Ioc (1:ℝ) 2) => interval_transform hb hbm hs.1 (W s)
    (hC s hs).1 (fun x => mul_nonneg (by positivity) (div_nonneg (hf x) (by positivity)))
    (by simp [W,f])
  choose! V hV using htr
  let r := 1-(b:ℝ)/m
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hb.trans hbm
  have hr : 0 ≤ r := sub_nonneg.mpr (by rw [div_le_iff₀ hm₀,one_mul]; exact_mod_cast hbm.le)
  refine ⟨r*C,V,fun s hs => ?_⟩
  obtain ⟨hsum,hz,he,hN⟩ := hV s hs
  refine ⟨hsum,?_,hz,fun N => (hN N).trans (sum_le_sum fun x _ => prime_weight_le hm hs (hf x))⟩
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (hC s hs).2 hr
  have he' : r * ((1-δ) * ((m:ℝ)/m.totient)) =
      (1-δ)*(((m:ℝ)-b)/m.totient) := by
    have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hb.trans hbm)
    unfold r
    field_simp
  rw [mul_sub, ← mul_div_assoc,he'] at hh
  exact hh

private lemma dominated_slope (W : ℝ → ℕ → ℝ) (A B C r : ℝ)
    (hw : ∀ s ∈ Set.Ioc (1:ℝ) 2, Summable (W s) ∧ A / (s-1) - B ≤ ∑' x, W s x)
    (hw₀ : ∀ s ∈ Set.Ioc (1:ℝ) 2, W s 0 = 0)
    (hle : ∀ s ∈ Set.Ioc (1:ℝ) 2, ∀ n : ℕ,
      (∑ j ∈ range n, ∑ x ∈ range (j+2), W s x * (x:ℝ)^s) ≤
        C*n + r * ∑ j ∈ range n, ((j:ℝ)+1)) :
    A ≤ r := by
  have aux {s : ℝ} (hs : s ∈ Set.Ioc 1 2) :
      A ≤ (C+1+B) * (s-1) + r * ((s-1) * ∑' i : ℕ, 1 / (i : ℝ)^s) := by
    let f (x : ℕ) := W s x * (x:ℝ)^s
    have hf : f 0 = 0 := by simp [f,hw₀ s hs]
    have hsum : (fun x : ℕ => f x / (x:ℝ)^s) = W s := by
      funext x
      by_cases hx : x = 0
      · simp [hx,hw₀ s hs,hf]
      · exact mul_div_cancel_right₀ _ (by positivity)
    have ha := abel_mean f hf C r (hle s hs)
      s hs.1 (hsum.symm ▸ (hw s hs).1)
    rw [hsum] at ha
    have hd' := (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp
      ((hw s hs).2.trans ha))
    linarith only [hd']
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hlim.sub_const 1
  have lim := (ht.const_mul (C+1+B)).add
    (tendsto_sub_mul_tsum_nat_rpow.const_mul r)
  have he : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT one_lt_two
  simpa using ge_of_tendsto lim (he.mono fun _ hs => aux hs)

/-- The joint estimate is simultaneous in all m, with no prime number
theorem in short intervals or conjecture on prime tuples. -/
private lemma gap_slope {R : ℕ} [NeZero R] {S : Finset ℕ} {δ : ℝ}
    (hs : ∀ m ∈ S, 2 ≤ m) (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m ∧ b m < m)
    (g : ℕ → Finset (ZMod R))
    (hg : ∀ m ∈ S, m.Coprime R ∧ (1-δ) * R.totient ≤ ((g m).card : ℝ) ∧
      ∀ r ∈ g m, IsUnit (m*r+1)) (C r : ℝ)

    (h : ∀ n : ℕ, (∑ j ∈ range n, (∑ m ∈ S, ∑ x ∈ (range (j+2)).filter (fun x => b m*(j+1) < m*x),
        if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0)) ≤
      C*n + r * ∑ j ∈ range n, ((j:ℝ)+1)) :
    (1-δ) * (∑ m ∈ S, ((m:ℝ)-b m) / m.totient) ≤ r := by
  have htr := fun m (hm : m ∈ S) =>
    gap_series (hs m hm) (hb m hm).1 (hb m hm).2 (g m)
      (hg m hm).1 (hg m hm).2.1 (hg m hm).2.2
  dsimp only at htr
  choose! K V hV using htr
  obtain ⟨B,hB⟩ := series_sum S V (fun m => (1-δ) * (((m:ℝ)-b m) / m.totient))
    (fun m hm => ⟨K m,fun s hs => ⟨(hV m hm s hs).1, (hV m hm s hs).2.1⟩⟩)
  rw [← mul_sum] at hB
  apply dominated_slope _ _ B C r hB
  · exact fun s hs => sum_eq_zero fun m hm => (hV m hm s hs).2.2.1
  intro s hss n
  refine le_trans ?_ (h n)
  apply sum_le_sum
  intro j hj
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun m hm => (hV m hm s hss).2.2.2 (j+1)

private lemma greedy_injective (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) :
    Set.InjOn a (Set.Ici 1) := by
  have ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a j ≠ a i := by
    obtain _ | j := j
    · omega
    exact ((ha j (by omega)).1.2 i hi (by omega)).1
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (ne i j hi h he.symm).elim
  · exact h
  · exact (ne j i hj h he).elim

section ShiftedSieve
open Filter Finset Real

-- The reciprocal-prime estimate and shifted Brun sieve are due to @santiemanuel.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos687.erdos_687.parts.iii.R1.lean#L182-L437 (via LTS Wiki)
private lemma sum_by_parts_Icc (f a : ℕ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∑ k ∈ Icc k₁ k₂, (f (k + 1) - f k) * a k =
      f (k₂ + 1) * a k₂ - f k₁ * a k₁ +
        ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k) := by
  induction k₂, hk using Nat.le_induction with
  | base =>
    rw [Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k₁),
      Finset.sum_empty]
    ring
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ hm)]
    simp only [Nat.add_sub_cancel]
    ring

private lemma inv_le_log_sub_log {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hratio : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (k : ℝ)⁻¹ := by
    rw [hcast, sub_div, div_self hk_pos.ne', one_div]
  have hexp : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (-(k : ℝ)⁻¹) := by
    rw [hratio]
    linarith [Real.add_one_le_exp (-(k : ℝ)⁻¹)]
  have hlog := Real.log_le_log (div_pos hk1_pos hk_pos) hexp
  rw [Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_exp] at hlog
  linarith

private lemma sum_telescoping_Icc (g : ℕ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∑ k ∈ Icc (k₁ + 1) k₂, (g k - g (k - 1)) = g k₂ - g k₁ := by
  induction k₂, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k₁), Finset.sum_empty, sub_self]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hm), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma theta_sub_theta_eq (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ q ∈ (Ioc a b).filter Nat.Prime, Real.log (q : ℝ) := by
  have hθ (n : ℕ) : Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
    simp [Chebyshev.theta]
  rw [hθ b, hθ a]
  have hdisj : Disjoint ((Ioc 0 a).filter Nat.Prime) ((Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hp₂).1).1
    omega
  have hunion : (Ioc 0 b).filter Nat.Prime =
      (Ioc 0 a).filter Nat.Prime ∪ (Ioc a b).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpb⟩, hpp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨hp0, hpa⟩, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hpp⟩
    · rintro (⟨⟨hp0, hpa⟩, hpp⟩ | ⟨⟨hpa, hpb⟩, hpp⟩)
      · exact ⟨⟨hp0, hpa.trans hab⟩, hpp⟩
      · exact ⟨⟨by omega, hpb⟩, hpp⟩
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Elementary dyadic Chebyshev bound on the reciprocal prime sum over `(z, x]`. -/
private lemma sum_prime_inv_Ioc_le {z x : ℕ} (hz : 10 ≤ z) (hzx : z ≤ x) :
    ∑ q ∈ (Ioc z x).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      4 + 2 * Real.log ((Nat.log 2 x : ℝ) / (Nat.log 2 z : ℝ)) := by
  let k₁ := Nat.log 2 z
  let k₂ := Nat.log 2 x
  have hk₁3 : 3 ≤ k₁ := by
    dsimp [k₁]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 3 ≤ z)
  have hk₁₂ : k₁ ≤ k₂ := Nat.log_mono_right hzx
  have hz_ge : 2 ^ k₁ ≤ z := Nat.pow_log_le_self 2 (by omega)
  have hx_lt : x < 2 ^ (k₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  -- Cover `(Ioc z x).filter Nat.Prime` by dyadic blocks `(2^k, 2^(k+1)]`.
  let B : ℕ → Finset ℕ := fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hsub : (Ioc z x).filter Nat.Prime ⊆ (Icc k₁ k₂).biUnion B := by
    intro q hq
    rw [mem_filter, mem_Ioc] at hq
    have hq_lo : 2 ^ k₁ < q := lt_of_le_of_lt hz_ge hq.1.1
    have hq_hi : q ≤ 2 ^ (k₂ + 1) := le_of_lt (lt_of_le_of_lt hq.1.2 hx_lt)
    set k := Nat.log 2 (q - 1)
    have hq1_pos : q - 1 ≠ 0 := by
      have := hq.2.two_le
      omega
    have hk_lo : 2 ^ k < q := by
      have h : 2 ^ k ≤ q - 1 := Nat.pow_log_le_self 2 hq1_pos
      omega
    have hk_hi : q ≤ 2 ^ (k + 1) := by
      have h : q - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q - 1)
      omega
    have hk_ge : k₁ ≤ k := by
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hk_le : k ≤ k₂ := by
      by_contra hgt
      push Not at hgt
      have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_ge, hk_le⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, hq.2⟩⟩
  have hpw_B : (Icc k₁ k₂ : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    have hi := mem_Ioc.mp (mem_filter.mp hqi).1
    have hj := mem_Ioc.mp (mem_filter.mp hqj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hstep1 : ∑ q ∈ (Ioc z x).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      ∑ k ∈ Icc k₁ k₂, ∑ q ∈ B k, (q : ℝ)⁻¹ := by
    calc
      ∑ q ∈ (Ioc z x).filter Nat.Prime, (q : ℝ)⁻¹
          ≤ ∑ q ∈ (Icc k₁ k₂).biUnion B, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Icc k₁ k₂, ∑ q ∈ B k, (q : ℝ)⁻¹ :=
        Finset.sum_biUnion hpw_B
  let f : ℕ → ℝ := fun k => Chebyshev.theta ((2 ^ k : ℕ) : ℝ)
  let a : ℕ → ℝ := fun k => ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2)⁻¹
  have hblock (k : ℕ) (hk : k ∈ Icc k₁ k₂) :
      ∑ q ∈ B k, (q : ℝ)⁻¹ ≤ (f (k + 1) - f k) * a k := by
    have hk_ge3 : 3 ≤ k := le_trans hk₁3 (mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hden_pos : 0 < (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 := by positivity
    have hterm : ∀ q ∈ B k, (q : ℝ)⁻¹ ≤ Real.log (q : ℝ) * a k := by
      intro q hq
      have hq_lo : 2 ^ k < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.pos
      have h2k_le : (2 ^ k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo.le
      have hlog_le : (k : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ k : ℝ)) h2k_le
        rwa [Real.log_pow] at h
      have hmul : (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 ≤ (q : ℝ) * Real.log (q : ℝ) := by
        calc
          (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 = (2 ^ k : ℝ) * ((k : ℝ) * Real.log 2) := by ring
          _ ≤ (q : ℝ) * Real.log (q : ℝ) :=
            mul_le_mul h2k_le hlog_le (by positivity) hq_pos.le
      dsimp [a]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hq_pos hden_pos]
      linarith
    calc
      ∑ q ∈ B k, (q : ℝ)⁻¹ ≤ ∑ q ∈ B k, Real.log (q : ℝ) * a k := Finset.sum_le_sum hterm
      _ = (∑ q ∈ B k, Real.log (q : ℝ)) * a k := (Finset.sum_mul _ _ _).symm
      _ = (f (k + 1) - f k) * a k := by
        congr 1
        exact (theta_sub_theta_eq (2 ^ k) (2 ^ (k + 1))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))).symm
  have hstep2 : ∑ k ∈ Icc k₁ k₂, ∑ q ∈ B k, (q : ℝ)⁻¹ ≤
      f (k₂ + 1) * a k₂ - f k₁ * a k₁ +
        ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k) := by
    rw [← sum_by_parts_Icc f a hk₁₂]
    exact Finset.sum_le_sum hblock
  -- Bound the boundary terms.
  have hfk1_nn : 0 ≤ f k₁ * a k₁ :=
    mul_nonneg (Chebyshev.theta_nonneg _) (by dsimp [a]; positivity)
  have htop : f (k₂ + 1) * a k₂ ≤ 2 := by
    have hk2_ge3 : (3 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (le_trans hk₁3 hk₁₂)
    have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k₂ + 1) : ℕ) : ℝ)) (by positivity)
    have ha_nn : 0 ≤ a k₂ := by dsimp [a]; positivity
    have h1 : f (k₂ + 1) * a k₂ ≤ Real.log 4 * ((2 ^ (k₂ + 1) : ℕ) : ℝ) * a k₂ :=
      mul_le_mul_of_nonneg_right hθ ha_nn
    have hsimp : Real.log 4 * ((2 ^ (k₂ + 1) : ℕ) : ℝ) * a k₂ = 4 / (k₂ : ℝ) := by
      dsimp [a]
      rw [hlog4, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      have h2k_ne : (2 : ℝ) ^ k₂ ≠ 0 := by positivity
      have hk2_ne : (k₂ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [hsimp] at h1
    have h43 : 4 / (k₂ : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact h1.trans h43
  -- Bound the interior sum term-by-term.
  have hinterior : ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k) ≤
      2 + 2 * Real.log ((k₂ : ℝ) / (k₁ : ℝ)) := by
    have hterm (k : ℕ) (hk : k ∈ Icc (k₁ + 1) k₂) :
        f k * (a (k - 1) - a k) ≤
          2 * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) +
            4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
      have hk4 : 4 ≤ k := by
        have := (mem_Icc.mp hk).1
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpow1 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hadiff : a (k - 1) - a k =
          ((2 ^ k : ℝ) * Real.log 2)⁻¹ * (((k : ℝ) + 1) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) := by
        dsimp [a]
        have h2k1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        rw [← hpow1]
        field_simp
        rw [hcast1]
        ring
      have hadiff_nn : 0 ≤ a (k - 1) - a k := by
        rw [hadiff]
        positivity
      have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ k : ℕ) : ℝ)) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hθ hadiff_nn
      have hsimp : Real.log 4 * ((2 ^ k : ℕ) : ℝ) * (a (k - 1) - a k) =
          2 * (k : ℝ)⁻¹ + 4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
        rw [hadiff, hlog4, Nat.cast_pow, Nat.cast_ofNat]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        field_simp
        rw [hcast1]
        ring
      have hfk : f k * (a (k - 1) - a k) ≤
          2 * (k : ℝ)⁻¹ + 4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
        dsimp [f]
        exact hmul.trans_eq hsimp
      have hlog := inv_le_log_sub_log (by omega : 2 ≤ k)
      linarith
    calc
      ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k)
          ≤ ∑ k ∈ Icc (k₁ + 1) k₂,
              (2 * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) +
                4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) := Finset.sum_le_sum hterm
      _ = 2 * ∑ k ∈ Icc (k₁ + 1) k₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) -
            4 * ∑ k ∈ Icc (k₁ + 1) k₂, ((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hneg : ∑ k ∈ Icc (k₁ + 1) k₂, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) =
            -(∑ k ∈ Icc (k₁ + 1) k₂, ((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hneg]
        ring
      _ = 2 * (Real.log (k₂ : ℝ) - Real.log (k₁ : ℝ)) + 4 * ((k₁ : ℝ)⁻¹ - (k₂ : ℝ)⁻¹) := by
        rw [sum_telescoping_Icc (fun n => Real.log (n : ℝ)) hk₁₂,
          sum_telescoping_Icc (fun n => (n : ℝ)⁻¹) hk₁₂]
        ring
      _ ≤ 2 + 2 * Real.log ((k₂ : ℝ) / (k₁ : ℝ)) := by
        have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (show 0 < k₁ by omega)
        have hk2_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (show 0 < k₂ by omega)
        have hk1_3 : (3 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁3
        have hinv1 : (k₁ : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hk1_3
        have hinv2 : 0 ≤ (k₂ : ℝ)⁻¹ := by positivity
        rw [Real.log_div hk2_pos.ne' hk1_pos.ne']
        linarith
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos687.erdos_687.parts.iii.R1.H1.lean (via LTS Wiki)
-- Inline the two finite block predicates and specialize the final statement locally.
private lemma alternating_choose_sum {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
      have h := Nat.choose_succ_succ (n - 1) m
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
      exact h
    have hpas_r : (n.choose (m + 1) : ℝ) = ((n - 1).choose m : ℝ) + ((n - 1).choose (m + 1) : ℝ) := by
      exact_mod_cast hpas
    rw [hpas_r, pow_succ (-1 : ℝ) m]
    ring

private lemma alternating_powerset_eq (B : Finset ℕ) (M : ℕ) :
    ∑ D ∈ B.powerset.filter (fun D => D.card ≤ M), (-1 : ℝ) ^ D.card =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
  have hpart : B.powerset.filter (fun D => D.card ≤ M) =
      (Finset.range (M + 1)).biUnion (fun j => B.powersetCard j) := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hDB, hcard⟩
      exact ⟨D.card, by omega, hDB, rfl⟩
    · rintro ⟨j, hj, hDB, rfl⟩
      exact ⟨hDB, by omega⟩
  have hpw : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (fun j => B.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    have hi := (mem_powersetCard.mp hDi).2
    have hj := (mem_powersetCard.mp hDj).2
    exact hij (hi.symm.trans hj)
  rw [hpart, Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ D ∈ B.powersetCard j, (-1 : ℝ) ^ D.card =
      ∑ _D ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
    Finset.sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Icc a (b + 1) = insert (b + 1) (Icc a b) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

/-- Brun's combinatorial lower bound: for pairwise disjoint blocks `P 1, ..., P r` and
nondecreasing depths `1 ≤ b 1 ≤ b 2 ≤ ...`, restricting inclusion-exclusion to sets with
`|D ∩ (P 1 ∪ ⋯ ∪ P i)| ≤ 2 * b i - 1` yields a pointwise lower bound on `1_{B = ∅}`. -/
private lemma brun_pointwise_lower (P : ℕ → Finset ℕ) (b : ℕ → ℕ)
    (hb1 : 1 ≤ b 1) (hb_mono : ∀ i, 1 ≤ i → b i ≤ b (i + 1))
    (hdisj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j)) :
    ∀ (r : ℕ) (B : Finset ℕ), B ⊆ (Icc 1 r).biUnion P →
      ∑ D ∈ (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 r, (D ∩ (fun k => (Icc 1 k).biUnion P) j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) B.powerset),
        (-1 : ℝ) ^ D.card ≤ if B = ∅ then 1 else 0 := by
  have hb_ge1 : ∀ k, 1 ≤ k → 1 ≤ b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hb1
    | succ m hm ih => exact ih.trans (hb_mono m hm)
  intro r
  induction r with
  | zero =>
    intro B hB
    have hBe : B = ∅ := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hB
      exact Finset.subset_empty.mp hB
    subst hBe
    have hfilt : (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 0, (D ∩ (fun k => (Icc 1 k).biUnion P) j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) (∅ : Finset ℕ).powerset) = {∅} := by
      ext D
      simp
    rw [hfilt]
    simp
  | succ r ih =>
    intro B hB
    let Q : ℕ → Finset ℕ := fun k => (Icc 1 k).biUnion P
    have hQsucc : Q (r + 1) = Q r ∪ P (r + 1) := by
      dsimp [Q]
      rw [icc_succ_eq_insert (by omega : 1 ≤ r + 1), Finset.biUnion_insert,
        Finset.union_comm]
    have hQdisj : Disjoint (Q r) (P (r + 1)) := by
      rw [Finset.disjoint_left]
      intro x hxQ hxP
      rw [mem_biUnion] at hxQ
      obtain ⟨j, hj, hxj⟩ := hxQ
      have hj_mem := mem_Icc.mp hj
      exact Finset.disjoint_left.mp (hdisj j (r + 1) hj_mem.1 (by omega) (by omega)) hxj hxP
    let B' := B ∩ Q r
    let B₁ := B ∩ P (r + 1)
    have hB_union : B = B' ∪ B₁ := by
      ext x
      simp only [B', B₁, mem_union, mem_inter]
      constructor
      · intro hxB
        have hxQ := hB hxB
        change x ∈ Q (r + 1) at hxQ
        rw [hQsucc, mem_union] at hxQ
        rcases hxQ with h | h
        · exact Or.inl ⟨hxB, h⟩
        · exact Or.inr ⟨hxB, h⟩
      · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
    by_cases hB₁_empty : B₁ = ∅
    · have hBeq : B = B' := by rw [hB_union, hB₁_empty, Finset.union_empty]
      have hB_sub : B ⊆ Q r := by
        rw [hBeq]
        exact Finset.inter_subset_right
      have hfilt_eq :
          (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 (r + 1), (D ∩ Q j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) B.powerset) =
          (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 r, (D ∩ Q j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) B.powerset) := by
        ext D
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨hDB, hall⟩
          exact ⟨hDB, fun i hi => hall i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ r)⟩)⟩
        · rintro ⟨hDB, hall⟩
          refine ⟨hDB, fun i hi => ?_⟩
          have hi' := mem_Icc.mp hi
          by_cases hir : i ≤ r
          · exact hall i (mem_Icc.mpr ⟨hi'.1, hir⟩)
          · have hieq : i = r + 1 := by omega
            subst hieq
            have hDsub : D ⊆ Q r := hDB.trans hB_sub
            have hDQ : D ∩ Q (r + 1) = D := by
              rw [hQsucc]
              exact Finset.inter_eq_left.mpr (hDsub.trans Finset.subset_union_left)
            rw [hDQ]
            by_cases hr0 : r = 0
            · subst hr0
              have hDe : D = ∅ := by
                dsimp [Q] at hDsub
                rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hDsub
                exact Finset.subset_empty.mp hDsub
              subst hDe
              simp only [Finset.card_empty]
              exact Nat.zero_le _
            · have hr1 : 1 ≤ r := by omega
              have hDr := hall r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
              rw [Finset.inter_eq_left.mpr hDsub] at hDr
              have hbm := hb_mono r hr1
              omega
      change ∑ D ∈ (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 (r + 1), (D ∩ Q j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) B.powerset),
          (-1 : ℝ) ^ D.card ≤ _
      rw [hfilt_eq]
      exact ih B hB_sub
    · have hB₁_ne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₁_empty
      have hB_ne : B ≠ ∅ := by
        intro h
        obtain ⟨x, hx⟩ := hB₁_ne
        simp [B₁, h] at hx
      rw [if_neg hB_ne]
      let M := 2 * b (r + 1) - 1
      have hM_odd : (-1 : ℝ) ^ M = -1 := by
        have hbr1 : 1 ≤ b (r + 1) := hb_ge1 (r + 1) (by omega)
        have hMeq : M = 2 * (b (r + 1) - 1) + 1 := by dsimp [M]; omega
        rw [hMeq, pow_succ, pow_mul]
        norm_num
      let F_prev := (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 r, (D ∩ Q j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) B'.powerset)
      let F_full := (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 (r + 1), (D ∩ Q j).card ≤ 2 * b j - 1) (fun _ => Finset.decidableDforallFinset) B.powerset)
      let S_sig := F_prev.sigma fun D' => B₁.powerset.filter (fun D₁ => D₁.card ≤ M - D'.card)
      have hD'_le_M : ∀ D' ∈ F_prev, D'.card ≤ M := by
        intro D' hD'
        have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
        by_cases hr0 : r = 0
        · subst hr0
          dsimp [Q] at hD'sub
          rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hD'sub
          rw [Finset.subset_empty.mp hD'sub]
          simp [M]
        · have hr1 : 1 ≤ r := by omega
          have h := (mem_filter.mp hD').2 r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
          rw [Finset.inter_eq_left.mpr hD'sub] at h
          have hbm := hb_mono r hr1
          dsimp [M]
          omega
      have hbij : ∑ D ∈ F_full, (-1 : ℝ) ^ D.card =
          ∑ x ∈ S_sig, (-1 : ℝ) ^ (x.1 ∪ x.2).card := by
        refine (Finset.sum_nbij (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_sigma] at hx
          obtain ⟨hD', hD₁⟩ := hx
          have hD'p := mem_filter.mp hD'
          have hD₁p := mem_filter.mp hD₁
          have hD'B' : x.1 ⊆ B' := mem_powerset.mp hD'p.1
          have hD₁B₁ : x.2 ⊆ B₁ := mem_powerset.mp hD₁p.1
          have hdisj_x : Disjoint x.1 x.2 :=
            Disjoint.mono (hD'B'.trans Finset.inter_subset_right)
              (hD₁B₁.trans Finset.inter_subset_right) hQdisj
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
          · rw [hB_union]
            exact Finset.union_subset_union hD'B' hD₁B₁
          · have hi' := mem_Icc.mp hi
            by_cases hir : i ≤ r
            · have hQi_sub : Q i ⊆ Q r :=
                Finset.biUnion_subset_biUnion_of_subset_left P
                  (Finset.Icc_subset_Icc_right hir)
              have hdisj_2 : Disjoint x.2 (Q i) :=
                (Disjoint.mono (hD₁B₁.trans Finset.inter_subset_right) hQi_sub hQdisj.symm)
              have hinter : (x.1 ∪ x.2) ∩ Q i = x.1 ∩ Q i := by
                rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_2,
                  Finset.union_empty]
              rw [hinter]
              exact hD'p.2 i (mem_Icc.mpr ⟨hi'.1, hir⟩)
            · have hieq : i = r + 1 := by omega
              subst hieq
              have hsub_Q : x.1 ∪ x.2 ⊆ Q (r + 1) := by
                rw [hQsucc]
                exact Finset.union_subset_union (hD'B'.trans Finset.inter_subset_right)
                  (hD₁B₁.trans Finset.inter_subset_right)
              rw [Finset.inter_eq_left.mpr hsub_Q, Finset.card_union_of_disjoint hdisj_x]
              have h1 := hD'_le_M x.1 hD'
              have h2 : x.2.card ≤ M - x.1.card := hD₁p.2
              change x.1.card + x.2.card ≤ M
              omega
        · intro x hx y hy hxy
          rw [mem_coe, mem_sigma] at hx hy
          have hx1 : x.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hx.1).1).trans Finset.inter_subset_right
          have hx2 : x.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hx.2).1).trans Finset.inter_subset_right
          have hy1 : y.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hy.1).1).trans Finset.inter_subset_right
          have hy2 : y.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hy.2).1).trans Finset.inter_subset_right
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q r) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQdisj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQdisj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P (r + 1)) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQdisj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQdisj),
              Finset.empty_union] using this
          exact Sigma.ext heq1 (heq_of_eq heq2)
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDB : D ⊆ B := mem_powerset.mp hDp.1
          let D' := D ∩ Q r
          let D₁ := D ∩ P (r + 1)
          have hD_eq : D' ∪ D₁ = D := by
            ext z
            simp only [D', D₁, mem_union, mem_inter]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              have hzQ : z ∈ Q (r + 1) := hB (hDB hz)
              rw [hQsucc, mem_union] at hzQ
              rcases hzQ with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
          have hD'mem : D' ∈ F_prev := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), fun i hi => ?_⟩
            have hi' := mem_Icc.mp hi
            have hQi_sub : Q i ⊆ Q r :=
              Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hi'.2)
            have hinter : D' ∩ Q i = D ∩ Q i := by
              dsimp [D']
              rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQi_sub]
            rw [hinter]
            exact hDp.2 i (mem_Icc.mpr ⟨hi'.1, hi'.2.trans (Nat.le_succ r)⟩)
          have hD₁mem : D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card) := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), ?_⟩
            have hdisj_D : Disjoint D' D₁ :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hQdisj
            have htot := hDp.2 (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hDQ : D ∩ Q (r + 1) = D := Finset.inter_eq_left.mpr (hDB.trans hB)
            rw [hDQ, ← hD_eq, Finset.card_union_of_disjoint hdisj_D] at htot
            change D₁.card ≤ M - D'.card
            dsimp [M]
            omega
          exact ⟨⟨D', D₁⟩, mem_coe.mpr (mem_sigma.mpr ⟨hD'mem, hD₁mem⟩), hD_eq⟩
        · intro _ _
          rfl
      change ∑ D ∈ F_full, (-1 : ℝ) ^ D.card ≤ 0
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_nonpos fun D' hD' => ?_
      have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
      have hfactor : ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card),
          (-1 : ℝ) ^ (D' ∪ D₁).card =
          (-1 : ℝ) ^ D'.card *
            ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card), (-1 : ℝ) ^ D₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
        have hD₁sub : D₁ ⊆ P (r + 1) :=
          (mem_powerset.mp (mem_filter.mp hD₁).1).trans Finset.inter_subset_right
        have hdisj_D : Disjoint D' D₁ := Disjoint.mono hD'sub hD₁sub hQdisj
        rw [Finset.card_union_of_disjoint hdisj_D, pow_add]
      rw [hfactor, alternating_powerset_eq,
        alternating_choose_sum (Finset.card_pos.mpr hB₁_ne), ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (hD'_le_M D' hD'), hM_odd]
      have hnn : (0 : ℝ) ≤ ((B₁.card - 1).choose (M - D'.card) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Counting elements of `[1, y]` in a fixed residue class modulo `d > 0` has error at most `1`. -/
private lemma count_modEq_Icc_error {d : ℕ} (hd : 0 < d) (k y : ℕ) :
    |(((Icc 1 y).filter fun m => m ≡ k [MOD d]).card : ℝ) - (y : ℝ) / (d : ℝ)| ≤ 1 := by
  let r := k % d
  let r' := if r = 0 then d else r
  have hr_lt : r < d := Nat.mod_lt k hd
  have hr'1 : 1 ≤ r' := by
    dsimp [r', r]
    split_ifs <;> omega
  have hr'd : r' ≤ d := by
    dsimp [r', r]
    split_ifs <;> omega
  have hr'mod : r' % d = r := by
    dsimp [r', r]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt hr_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hyr : y < r'
  · have hemp : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      have hmod : m % d = r := hm.2
      have hm_lt : m < d := by omega
      have hmr : m = r := by rwa [Nat.mod_eq_of_lt hm_lt] at hmod
      dsimp [r'] at hyr
      split_ifs at hyr with h0
      · omega
      · omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    rw [div_le_one hd_pos]
    exact_mod_cast (show y ≤ d by omega)
  · push Not at hyr
    let q := (y - r') / d
    have hcard : ((Icc 1 y).filter fun m => m ≡ k [MOD d]).card = q + 1 := by
      have himg : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) =
          (Finset.range (q + 1)).image (fun j => j * d + r') := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hm1, hmy⟩, hmod⟩
          have hmd : m % d = r := hmod
          have hmr' : r' ≤ m := by
            by_contra hlt
            push Not at hlt
            have hm_lt_d : m < d := by omega
            have := Nat.mod_eq_of_lt hm_lt_d
            dsimp [r'] at hlt
            split_ifs at hlt with h0 <;> omega
          have hdvd : d ∣ m - r' := by
            have h1 : m ≡ r' [MOD d] := hmod.trans (Nat.ModEq.symm (by
              change r' % d = k % d
              exact hr'mod))
            exact (Nat.modEq_iff_dvd' hmr').mp h1.symm
          obtain ⟨j, hj⟩ := hdvd
          have hmeq : j * d + r' = m := by
            rw [Nat.mul_comm]
            omega
          refine ⟨j, ?_, hmeq⟩
          have hj_le : j ≤ q := by
            dsimp [q]
            exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
          omega
        · rintro ⟨j, hj, rfl⟩
          have hj_le : j ≤ q := by omega
          have hmul : j * d ≤ y - r' := by
            have hqmul : q * d ≤ y - r' := Nat.div_mul_le_self (y - r') d
            exact (Nat.mul_le_mul_right d hj_le).trans hqmul
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          change (j * d + r') % d = k % d
          rw [Nat.mul_add_mod_self_right, hr'mod]
      rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        have := Nat.add_right_cancel h
        exact Nat.eq_of_mul_eq_mul_right hd this), Finset.card_range]
    rw [hcard, abs_le]
    have hlo_nat : q * d ≤ y := (Nat.div_mul_le_self (y - r') d).trans (Nat.sub_le y r')
    have hhi_nat : y < (q + 2) * d := by
      have hlt : y - r' < (q + 1) * d := by
        dsimp [q]
        rw [Nat.add_mul, Nat.one_mul]
        have hdm : ((y - r') / d) * d + (y - r') % d = y - r' := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod (y - r') d
        have := Nat.mod_lt (y - r') hd
        omega
      rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hlo : (q : ℝ) ≤ (y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast hlo_nat
    have hhi : (y : ℝ) / (d : ℝ) ≤ (q : ℝ) + 2 := by
      rw [div_le_iff₀ hd_pos]
      have : (y : ℝ) < ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hhi_nat
      push_cast at this
      linarith
    push_cast
    constructor <;> linarith

private lemma finset_prod_dvd_of_nat_coprime {D : Finset ℕ} {n : ℕ}
    (hcop : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id))
    (hdvd : ∀ p ∈ D, p ∣ n) : (∏ p ∈ D, p) ∣ n := by
  induction D using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have hcop_s : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      hcop.mono fun x hx => Finset.mem_coe.mpr (Finset.mem_cons_of_mem (Finset.mem_coe.mp hx))
    have hs_dvd : (∏ p ∈ s, p) ∣ n := ih hcop_s (fun p hp => hdvd p (Finset.mem_cons_of_mem hp))
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_cons_self a s)
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
          (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hp))
          (fun heq => has (heq ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Chinese remainder theorem count of simultaneous residue hits in `[1, y]`. -/
private lemma crt_count_sub_div_le_one {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime)
    (a : ℕ → ℕ) (y : ℕ) :
    |(((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
      (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤ 1 := by
  let d := ∏ p ∈ D, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hD p hp).pos
  have hs : ∀ p ∈ D, id p ≠ 0 := fun p hp => (hD p hp).ne_zero
  have pp : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hD p hp) (hD q hq)).2 hpq
  let k := Nat.chineseRemainderOfFinset a id D hs pp
  have hfilt : ((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]) =
      ((Icc 1 y).filter fun m => m ≡ (k : ℕ) [MOD d]) := by
    ext m
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hm
      have hmk : ∀ p ∈ D, m ≡ (k : ℕ) [MOD p] := fun p hp => (hm p hp).trans (k.2 p hp).symm
      rcases le_total (k : ℕ) m with hle | hle
      · apply Nat.ModEq.symm
        apply (Nat.modEq_iff_dvd' hle).mpr
        refine finset_prod_dvd_of_nat_coprime pp fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hmk p hp).symm
      · apply (Nat.modEq_iff_dvd' hle).mpr
        refine finset_prod_dvd_of_nat_coprime pp fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hmk p hp)
    · intro hmd p hp
      have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
      exact (hmd.of_dvd hpd).trans (k.2 p hp)
  have hprod : (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹) = (y : ℝ) / (d : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    dsimp [d]
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hfilt, hprod]
  exact count_modEq_Icc_error hd_pos k y

private lemma eulerProd_eq_powerset_sum (S : Finset ℕ) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
  have h1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ p ∈ S, (-(p : ℝ)⁻¹ + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma eulerProd_pos_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith

private lemma eulerProd_ge_inv {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ)⁻¹ ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have htele : ∏ n ∈ Icc 2 z, (1 - (n : ℝ)⁻¹) = (z : ℝ)⁻¹ := by
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      push_cast
      field_simp
      ring
  rw [← htele]
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ Icc 2 z := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1
      have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn2
      linarith
    · intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      linarith
  have hpos : 0 ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2).le
  calc
    (∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹)) *
        (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
        ≤ 1 * (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right hle1 hpos
    _ = _ := one_mul _

private lemma one_sub_inv_inv_le_exp_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  set u : ℝ := (p : ℝ)⁻¹
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hu_pos : 0 < u := inv_pos.mpr hp_pos
  have hu_le : u ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    simpa [u, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
  have h1u_pos : 0 < 1 - u := by linarith
  have hquad : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp h1u_pos.le)
  rw [inv_eq_one_div, div_le_iff₀ h1u_pos]
  linarith

/-- Rankin's trick bound on the tail of reciprocal products over subsets of size `≥ m`. -/
private lemma brun_tail_bound (Q : Finset ℕ) (m : ℕ) :
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
  have h1 : ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ)) *
        ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
    rw [Finset.mul_sum]
    calc
      ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
          ≤ ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card),
              Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hmD : (m : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (mem_filter.mp hD).2
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul, mul_one,
          ← mul_assoc, ← Real.exp_add]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) :=
          Real.one_le_exp (by linarith)
        have hprod_nn : 0 ≤ ∏ p ∈ D, (p : ℝ)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
        calc
          ∏ p ∈ D, (p : ℝ)⁻¹ = 1 * ∏ p ∈ D, (p : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) * ∏ p ∈ D, (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hexp_ge1 hprod_nn
      _ ≤ ∑ D ∈ Q.powerset, Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
        positivity
  have h2 : ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) =
      ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) := by
    have hadd := Finset.prod_add (fun p : ℕ => Real.exp 1 * (p : ℝ)⁻¹) (fun _ => (1 : ℝ)) Q
    have hcomm : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) =
        ∏ p ∈ Q, (Real.exp 1 * (p : ℝ)⁻¹ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, hadd]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.prod_const_one, mul_one]
  have h3 : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) ≤
      Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p _; linarith [Real.add_one_le_exp (Real.exp 1 * (p : ℝ)⁻¹)]
  calc
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
        ≤ Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) :=
      h1.trans (mul_le_mul_of_nonneg_left (h2.le.trans h3) (by positivity))
    _ = Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := (Real.exp_add _ _).symm

/-- Distinct finite sets of primes have distinct products. -/
private lemma prime_finset_prod_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (P.powerset : Set (Finset ℕ)) := by
  intro D₁ hD₁ D₂ hD₂ heq
  have hD₁p : ∀ p ∈ D₁, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₁) hp)
  have hD₂p : ∀ p ∈ D₂, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₂) hp)
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₂, q := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₁p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₂p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₁p p hp).ne_one
    rwa [hpeq]
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₁, q := by
      rw [heq]
      exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₂p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₁p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₂p p hp).ne_one
    rwa [hpeq]

/-- Summation by parts bound for Brun's dyadic block exponents. -/
private lemma brun_dyadic_weight_bound (b K : ℕ) :
    ∀ r : ℕ, 1 ≤ r →
      ((2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1)) +
        ∑ i ∈ Icc 1 (r - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
      (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    have hm1 : 1 ≤ m := hm
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : m ∉ Icc 1 (m - 1) := by
      simp only [mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have hsum_eq : ∑ i ∈ Icc 1 (m - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
        (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (m - 1) -
          ((2 * b + 2 * K * m : ℝ) / (2 : ℝ) ^ (m - 1)) := by
      linarith
    rw [hsum_eq, hpow]
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma geom_half_sum_le_one (r : ℕ) :
    ∑ i ∈ Icc 1 r, ((1 / 2 : ℝ) ^ i) ≤ 1 := by
  have heq : ∀ n : ℕ, ∑ i ∈ Icc 1 n, ((1 / 2 : ℝ) ^ i) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, pow_succ]
      ring
  rw [heq r]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith

private lemma pow_four_div_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 / 256 ≤ Real.exp x := by
  have h1 : x / 4 ≤ 1 + x / 4 := by linarith
  have h2 : 1 + x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h3 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
  rw [← Real.exp_nat_mul] at h3
  have hexp : (4 : ℕ) * (x / 4) = x := by push_cast; ring
  rw [hexp] at h3
  have hpow : (x / 4) ^ 4 = x ^ 4 / 256 := by ring
  rwa [hpow] at h3

/-- Reciprocal prime sum over `(cut, z]` for Brun's doubly-exponential cutoff `cut i`. -/
private lemma brun_block_recip_sum_le {z i : ℕ} (hz : 16 ≤ z) (hi : 1 ≤ i) :
    let L := Nat.log 2 z + 1
    let c := min z (2 ^ (L / 2 ^ i))
    ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤ 18 + 2 * (i : ℝ) := by
  intro L c
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have hc_eq : c = 2 ^ (L / 2 ^ i) := by
    dsimp [c]
    apply min_eq_right
    have hdiv : L / 2 ^ i ≤ L - 1 := by
      have h2i : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hq : L / 2 ^ i ≤ L / 2 := Nat.div_le_div_left h2i (by norm_num)
      omega
    have h1 : 2 ^ (L / 2 ^ i) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hdiv
    have h2 : 2 ^ (L - 1) ≤ z := by
      have hsub : L - 1 = Nat.log 2 z := Nat.add_sub_cancel _ 1
      rw [hsub]
      exact Nat.pow_log_le_self 2 (by omega)
    exact h1.trans h2
  have hc_le_z : c ≤ z := min_le_left _ _
  by_cases hc10 : 10 ≤ c
  · have hbase := sum_prime_inv_Ioc_le hc10 hc_le_z
    have hlogc : Nat.log 2 c = L / 2 ^ i := by
      rw [hc_eq, Nat.log_pow (by norm_num : 1 < 2)]
    have hlogc_ge3 : 3 ≤ Nat.log 2 c :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 3 ≤ c)
    have hratio : (Nat.log 2 z : ℝ) / (Nat.log 2 c : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      have hlogc_pos : (0 : ℝ) < (Nat.log 2 c : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 c by omega)
      rw [div_le_iff₀ hlogc_pos]
      have hnat : Nat.log 2 z ≤ 2 ^ (i + 1) * Nat.log 2 c := by
        rw [hlogc, pow_succ, Nat.mul_assoc]
        have hdm := Nat.div_add_mod L (2 ^ i)
        have hmod := Nat.mod_lt L (Nat.two_pow_pos i)
        have hq1 : 1 ≤ L / 2 ^ i := by omega
        have hL_le : L ≤ 2 ^ i * (L / 2 ^ i + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have h2q : L / 2 ^ i + 1 ≤ 2 * (L / 2 ^ i) := by omega
        have h1 : L ≤ 2 ^ i * (2 * (L / 2 ^ i)) := hL_le.trans (Nat.mul_le_mul_left _ h2q)
        exact (Nat.le_succ (Nat.log 2 z)).trans h1
      exact_mod_cast hnat
    have hlogz_pos : (0 : ℝ) < (Nat.log 2 z : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 z by omega)
    have hlogc_pos : (0 : ℝ) < (Nat.log 2 c : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 c by omega)
    have hlog_mono : Real.log ((Nat.log 2 z : ℝ) / (Nat.log 2 c : ℝ)) ≤
        Real.log ((2 : ℝ) ^ (i + 1)) :=
      Real.log_le_log (div_pos hlogz_pos hlogc_pos) hratio
    rw [Real.log_pow] at hlog_mono
    have hlog_le : ((i + 1 : ℕ) : ℝ) * Real.log 2 ≤ (i : ℝ) + 1 := by
      push_cast
      nlinarith
    linarith
  · push Not at hc10
    have hdiv_le3 : L / 2 ^ i ≤ 3 := by
      by_contra hgt
      push Not at hgt
      have hpow : 2 ^ 4 ≤ 2 ^ (L / 2 ^ i) := Nat.pow_le_pow_right (by norm_num) hgt
      rw [← hc_eq] at hpow
      omega
    have hL_lt : L < 2 ^ (i + 2) := by
      have hdm := Nat.div_add_mod L (2 ^ i)
      have hmod := Nat.mod_lt L (Nat.two_pow_pos i)
      have hmul : 2 ^ i * (L / 2 ^ i) ≤ 2 ^ i * 3 := Nat.mul_le_mul_left _ hdiv_le3
      have hpow : 2 ^ (i + 2) = 2 ^ i * 4 := by rw [pow_add]; norm_num
      omega
    have hsplit : (Ioc c z).filter Nat.Prime ⊆
        (range 11).filter Nat.Prime ∪ (Ioc 10 z).filter Nat.Prime := by
      intro q hq
      rw [mem_filter, mem_Ioc] at hq
      rw [mem_union, mem_filter, mem_filter, mem_range, mem_Ioc]
      by_cases hq10 : q ≤ 10
      · exact Or.inl ⟨by omega, hq.2⟩
      · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have hdisj_sp : Disjoint ((range 11).filter Nat.Prime) ((Ioc 10 z).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := mem_range.mp (mem_filter.mp hp1).1
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hsum_split : ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤
        ∑ q ∈ (range 11).filter Nat.Prime, (q : ℝ)⁻¹ +
          ∑ q ∈ (Ioc 10 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
      calc
        ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹
            ≤ ∑ q ∈ (range 11).filter Nat.Prime ∪ (Ioc 10 z).filter Nat.Prime, (q : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)
        _ = _ := Finset.sum_union hdisj_sp
    have hsmall : ∑ q ∈ (range 11).filter Nat.Prime, (q : ℝ)⁻¹ ≤ 10 := by
      calc
        ∑ q ∈ (range 11).filter Nat.Prime, (q : ℝ)⁻¹
            ≤ ∑ _q ∈ (range 11).filter Nat.Prime, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.one_le
          exact inv_le_one_of_one_le₀ hq1
        _ = (((range 11).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ 10 := by
          have hcard : ((range 11).filter Nat.Prime).card ≤ 10 := by decide
          exact_mod_cast hcard
    have hbig := sum_prime_inv_Ioc_le
      (show 10 ≤ 10 by norm_num) (by omega : 10 ≤ z)
    have hlog10 : Nat.log 2 10 = 3 := by decide
    have hratio : (Nat.log 2 z : ℝ) / (Nat.log 2 10 : ℝ) ≤ (2 : ℝ) ^ (i + 2) := by
      rw [hlog10]
      have h1 : (Nat.log 2 z : ℝ) ≤ (2 : ℝ) ^ (i + 2) := by
        have : Nat.log 2 z ≤ 2 ^ (i + 2) := by dsimp [L] at hL_lt; omega
        exact_mod_cast this
      have h2 : (Nat.log 2 z : ℝ) / (3 : ℝ) ≤ (Nat.log 2 z : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by norm_num)
      exact h2.trans h1
    have hlogz_pos : (0 : ℝ) < (Nat.log 2 z : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 z by omega)
    have hlog10_pos : (0 : ℝ) < (Nat.log 2 10 : ℝ) := by rw [hlog10]; norm_num
    have hlog_mono : Real.log ((Nat.log 2 z : ℝ) / (Nat.log 2 10 : ℝ)) ≤
        Real.log ((2 : ℝ) ^ (i + 2)) :=
      Real.log_le_log (div_pos hlogz_pos hlog10_pos) hratio
    rw [Real.log_pow] at hlog_mono
    have hlog_le : ((i + 2 : ℕ) : ℝ) * Real.log 2 ≤ (i : ℝ) + 2 := by
      push_cast
      nlinarith
    linarith

/-- Product bound for every divisor set `D` retained in Brun's combinatorial sieve. -/
private lemma brun_prod_le {z b K : ℕ} (hz : 16 ≤ z) (_hb : 1 ≤ b)
    (D : Finset ℕ) (hD_sub : D ⊆ (range (z + 1)).filter Nat.Prime)
    (hD_brun :
      let L := Nat.log 2 z + 1
      let r := Nat.log 2 L + 1
      let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
      ∀ i ∈ Icc 1 r, (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i) - 1) :
    ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := by
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [cut]
      rw [if_pos rfl]
      split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]
      rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hcut_le_pow : ∀ i : ℕ, cut i ≤ 2 ^ (L / 2 ^ i) := by
    intro i
    dsimp [cut]
    split_ifs with h0
    · subst h0
      rw [pow_zero, Nat.div_one]
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z)
    · exact min_le_right _ _
  have hP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint P := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega)
      omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega)
      omega
  have hP_union : ∀ k ≤ r, (Icc 1 k).biUnion P = (Ioc (cut k) z).filter Nat.Prime := by
    intro k hk
    induction k with
    | zero =>
      simp [cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert,
        hm (by omega)]
      ext p
      simp only [P, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hD_part : D = (Icc 1 r).biUnion (fun i => D ∩ P i) := by
    have hfull : (range (z + 1)).filter Nat.Prime = (Icc 1 r).biUnion P := by
      rw [hP_union r le_rfl, hcut_r]
      ext p
      simp only [mem_filter, mem_range, mem_Ioc]
      constructor
      · rintro ⟨hpz, hpp⟩
        exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
      · rintro ⟨⟨_, hpz⟩, hpp⟩
        exact ⟨by omega, hpp⟩
    rw [← Finset.inter_biUnion, ← hfull, Finset.inter_eq_left.mpr hD_sub]
  have hDP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint (fun i => D ∩ P i) := by
    intro i hi j hj hij
    rw [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hP_disj hi hj hij)
  have hprod_bound : ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := by
    conv_lhs => rw [hD_part]
    rw [Finset.prod_biUnion hDP_disj, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    calc
      ∏ p ∈ D ∩ P i, p ≤ ∏ _p ∈ D ∩ P i, 2 ^ (L / 2 ^ (i - 1)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp_le : p ≤ cut (i - 1) := (mem_Ioc.mp (mem_filter.mp (mem_inter.mp hp).2).1).2
        exact hp_le.trans (hcut_le_pow (i - 1))
      _ = (2 ^ (L / 2 ^ (i - 1))) ^ (D ∩ P i).card := Finset.prod_const _
      _ = 2 ^ ((D ∩ P i).card * (L / 2 ^ (i - 1))) := by rw [← pow_mul, Nat.mul_comm]
  -- Bound the natural-number exponent via summation by parts in `ℝ`.
  let N : ℕ → ℝ := fun k => ((D ∩ (Ioc (cut k) z).filter Nat.Prime).card : ℝ)
  have hN0 : N 0 = 0 := by simp [N, cut]
  have hN_step : ∀ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) = N i - N (i - 1) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have hdisj_i : Disjoint (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) (D ∩ P i) := by
      rw [← hP_union (i - 1) (by omega), Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_inter.mp hp1).2
      have h2 := (mem_inter.mp hp2).2
      rw [mem_biUnion] at h1
      obtain ⟨j, hj, hpj⟩ := h1
      have hj' := mem_Icc.mp hj
      exact Finset.disjoint_left.mp
        (hP_disj (mem_coe.mpr (mem_Icc.mpr ⟨hj'.1, by omega⟩)) (mem_coe.mpr hi) (by omega)) hpj h2
    have hunion_i : D ∩ (Ioc (cut i) z).filter Nat.Prime =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) ∪ (D ∩ P i) := by
      rw [← hP_union i hi'.2, ← hP_union (i - 1) (by omega)]
      have hIcc : Icc 1 i = insert i (Icc 1 (i - 1)) := by
        ext j
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, Finset.biUnion_insert, Finset.inter_union_distrib_left, Finset.union_comm]
    have hcard_add : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime).card + (D ∩ P i).card := by
      rw [hunion_i, Finset.card_union_of_disjoint hdisj_i]
    have hcard_r : N i = N (i - 1) + ((D ∩ P i).card : ℝ) := by
      dsimp [N]
      exact_mod_cast hcard_add
    linarith
  have hN_le : ∀ i ∈ Icc 1 r, N i ≤ (2 * b + 2 * K * i : ℝ) := by
    intro i hi
    have h : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i) - 1 := hD_brun i hi
    have hle : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i) :=
      h.trans (Nat.sub_le _ _)
    have hle_r : N i ≤ ((2 * (b + K * i) : ℕ) : ℝ) := by
      dsimp [N]
      exact_mod_cast hle
    push_cast at hle_r
    linarith
  have hexp_real : ((∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) : ℕ) : ℝ) ≤
      ((2 * b + 4 * K) * L : ℝ) := by
    push_cast
    have h1 : ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤
        ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hN_step i hi]
      have hnn : 0 ≤ N i - N (i - 1) := by rw [← hN_step i hi]; exact Nat.cast_nonneg _
      have hdiv : ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (i - 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self L (2 ^ (i - 1))
      exact mul_le_mul_of_nonneg_left hdiv hnn
    have hsbp : ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
        (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) := by
      have htele : ∀ n : ℕ, 1 ≤ n →
          ∑ i ∈ Icc 1 n, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
          (L : ℝ) * (N n / (2 : ℝ) ^ (n - 1) + ∑ i ∈ Icc 1 (n - 1), N i / (2 : ℝ) ^ i) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp [hN0]; ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
          have hsub : m + 1 - 1 = m := by omega
          rw [hsub]
          have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          have hnotmem : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnotmem]
          have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [hpow]
          have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp
          ring
      exact htele r hr_ge1
    have h2 : N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
        (2 * b + 4 * K : ℝ) := by
      have hterm1 : N r / (2 : ℝ) ^ (r - 1) ≤ (2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1) :=
        div_le_div_of_nonneg_right (hN_le r (mem_Icc.mpr ⟨hr_ge1, le_rfl⟩)) (by positivity)
      have hterm2 : ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
          ∑ i ∈ Icc 1 (r - 1), (2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := mem_Icc.mp hi
        exact div_le_div_of_nonneg_right (hN_le i (mem_Icc.mpr ⟨hi'.1, by omega⟩)) (by positivity)
      have hident := brun_dyadic_weight_bound b K r hr_ge1
      have hKnn : (0 : ℝ) ≤ (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by positivity
      linarith
    calc
      ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ)
          ≤ (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) :=
        h1.trans_eq hsbp
      _ ≤ (L : ℝ) * (2 * b + 4 * K : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
      _ = ((2 * b + 4 * K) * L : ℝ) := by ring
  have hexp_nat : ∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) ≤ (2 * b + 4 * K) * L := by
    exact_mod_cast hexp_real
  have h2L_le : 2 ^ L ≤ z ^ 2 := by
    have h1 : 2 ^ (Nat.log 2 z) ≤ z := Nat.pow_log_le_self 2 (by omega)
    dsimp [L]
    rw [pow_succ, sq]
    nlinarith
  calc
    ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := hprod_bound
    _ ≤ 2 ^ ((2 * b + 4 * K) * L) := Nat.pow_le_pow_right (by norm_num) hexp_nat
    _ = (2 ^ L) ^ (2 * b + 4 * K) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (z ^ 2) ^ (2 * b + 4 * K) := Nat.pow_le_pow_left h2L_le _
    _ = z ^ (4 * b + 8 * K) := by rw [← pow_mul]; congr 1; ring

private theorem shifted_brun :
  ∀ δ : ℝ, 0 < δ → ∀ s₀ : ℕ, ∃ s : ℕ, s₀ ≤ s ∧ 2 ≤ s ∧
    ∀ᶠ z : ℕ in Filter.atTop, ∀ y : ℕ, z ^ s ≤ y → ∀ a : ℕ → ℕ,
      (1 - δ / (s : ℝ) ^ 3) * (y : ℝ) *
        (∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) ≤
      (((Finset.Icc 1 y).filter fun m =>
        ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card : ℝ) := by
  intro δ hδ s₀
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (2 + Real.exp 1)
  let K : ℕ := K₀ + 1
  let A : ℝ := 18 * (K₀ : ℝ)
  let C₁ : ℝ := (24 + 16 * (K : ℝ)) ^ 3
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge (32 * Real.exp A * C₁ / δ)
  let b : ℕ := max 1 (max s₀ (b₀ + 1))
  have hb1 : 1 ≤ b := le_max_left _ _
  have hbs₀ : s₀ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbb₀ : b₀ + 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  let s : ℕ := 8 * b + 16 * K + 4
  refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_⟩
  obtain ⟨Z₁, hZ₁⟩ := exists_nat_ge (2 * (s : ℝ) ^ 3 / δ)
  rw [eventually_atTop]
  refine ⟨max 16 (Z₁ + 1), fun z hz y hzy a => ?_⟩
  have hz16 : 16 ≤ z := le_trans (le_max_left _ _) hz
  have hzZ₁ : Z₁ + 1 ≤ z := le_trans (le_max_right _ _) hz
  let P_all := (range (z + 1)).filter Nat.Prime
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  let Q : ℕ → Finset ℕ := fun i => (Ioc (cut i) z).filter Nat.Prime
  let bf : ℕ → ℕ := fun i => b + K * i
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [cut]
      rw [if_pos rfl]
      split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]
      rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hP_disj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j) := by
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega)
      omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega)
      omega
  have hQ_eq : ∀ k ≤ r, (Icc 1 k).biUnion P = Q k := by
    intro k hk
    induction k with
    | zero => simp [Q, cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert,
        hm (by omega)]
      ext p
      simp only [P, Q, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hP_all_eq : P_all = (Icc 1 r).biUnion P := by
    rw [hQ_eq r le_rfl]
    dsimp [P_all, Q]
    rw [hcut_r]
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
    · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
  -- Define Brun's retained divisor family `D_brun ⊆ P_all.powerset`.
  let D_brun := (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 r, (D ∩ Q j).card ≤ 2 * bf j - 1) (fun _ => Finset.decidableDforallFinset) P_all.powerset)
  -- Step 1: Pointwise Brun lower bound summed over `m ∈ Icc 1 y`.
  have hstep1 :
      ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) ≤
      (((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card : ℝ) := by
    let B : ℕ → Finset ℕ := fun m => P_all.filter (fun p => m ≡ a p [MOD p])
    have hsurv : (((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card : ℝ) =
        ∑ m ∈ Icc 1 y, (if B m = ∅ then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext m
      simp only [B, P_all, mem_filter, Finset.eq_empty_iff_forall_notMem, mem_range]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h p ⟨⟨hpz, hpp⟩, hmod⟩
        exact h p (by omega) hpp hmod
      · intro h p hpz hpp hmod
        exact h p ⟨⟨by omega, hpp⟩, hmod⟩
    rw [hsurv]
    have hpt : ∀ m ∈ Icc 1 y,
        ∑ D ∈ D_brun, (if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0) ≤
          if B m = ∅ then (1 : ℝ) else 0 := by
      intro m _
      have hBm_sub : B m ⊆ (Icc 1 r).biUnion P := by
        rw [← hP_all_eq]
        exact Finset.filter_subset _ _
      have hfilt_eq : D_brun.filter (fun D => ∀ p ∈ D, m ≡ a p [MOD p]) =
          (@Finset.filter (Finset ℕ) (fun D => ∀ j ∈ Icc 1 r, (D ∩ (fun k => (Icc 1 k).biUnion P) j).card ≤ 2 * bf j - 1) (fun _ => Finset.decidableDforallFinset) (B m).powerset) := by
        ext D
        simp only [D_brun, B, mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨hDP, hDb⟩, hDm⟩
          refine ⟨fun p hp => mem_filter.mpr ⟨hDP hp, hDm p hp⟩, fun i hi => ?_⟩
          rw [hQ_eq i (mem_Icc.mp hi).2]
          exact hDb i hi
        · rintro ⟨hDB, hDb⟩
          refine ⟨⟨fun p hp => (mem_filter.mp (hDB hp)).1, fun i hi => ?_⟩,
            fun p hp => (mem_filter.mp (hDB hp)).2⟩
          rw [← hQ_eq i (mem_Icc.mp hi).2]
          exact hDb i hi
      rw [← Finset.sum_filter, hfilt_eq]
      exact brun_pointwise_lower P bf (by dsimp [bf]; omega)
        (fun i _ => by dsimp [bf]; rw [Nat.mul_succ]; omega) hP_disj r (B m) hBm_sub
    have hswap :
        ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) =
        ∑ m ∈ Icc 1 y, ∑ D ∈ D_brun,
          if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_comm]
    rw [hswap]
    exact Finset.sum_le_sum hpt
  -- Step 2: Apply CRT approximation to every retained divisor `D ∈ D_brun`.
  have hstep2 :
      (y : ℝ) * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) -
        (D_brun.card : ℝ) ≤
      ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
    have hdiff : ∀ D ∈ D_brun,
        (y : ℝ) * ((-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) - 1 ≤
          (-1 : ℝ) ^ D.card *
            (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
      intro D hD
      have hDp : ∀ p ∈ D, p.Prime := fun p hp =>
        (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
      have hcrt := crt_count_sub_div_le_one hDp a y
      have hmul_abs :
          |(-1 : ℝ) ^ D.card *
            ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
              (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hcrt
      have hlo := (abs_le.mp hmul_abs).1
      linarith
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  -- Step 3: Bound the truncation tail `|V(z) - ∑_{D ∈ D_brun} (-1)^|D| w(D)|`.
  let V : ℕ → ℝ := fun u => ∏ p ∈ (range (u + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
  have hVz_pos : 0 < V z := eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2
  have htrunc :
      |V z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
        Real.exp (A - 2 * (b : ℝ)) * V z := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    -- Partition `P_all.powerset \ D_brun` by the first violated block `i ∈ Icc 1 r`.
    let Bad : ℕ → Finset (Finset ℕ) := fun i =>
      @Finset.filter (Finset ℕ) (fun D =>
        (∀ j ∈ Ico 1 i, (D ∩ Q j).card ≤ 2 * bf j - 1) ∧ 2 * bf i ≤ (D ∩ Q i).card) (fun _ => @instDecidableAnd _ _ Finset.decidableDforallFinset inferInstance) P_all.powerset
    have hBad_pw : (Icc 1 r : Set ℕ).PairwiseDisjoint Bad := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      have h1 := (mem_filter.mp hDi).2
      have h2 := (mem_filter.mp hDj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := h2.1 i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hlt⟩)
        have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
        omega
      · have := h1.1 j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hgt⟩)
        have hbf1 : 1 ≤ bf j := by dsimp [bf]; omega
        omega
    have hBad_eq : P_all.powerset \ D_brun = (Icc 1 r).biUnion Bad := by
      ext D
      simp only [Finset.mem_sdiff, mem_biUnion, D_brun, Bad, mem_filter]
      constructor
      · rintro ⟨hDP, hnot⟩
        let S := (Icc 1 r).filter fun i => 2 * bf i ≤ (D ∩ Q i).card
        have hS_ne : S.Nonempty := by
          by_contra hnone
          rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnone
          refine hnot ⟨hDP, fun i hi => ?_⟩
          have hni := hnone i
          simp only [S, mem_filter, hi, true_and, not_le] at hni
          omega
        let i := S.min' hS_ne
        have hi_mem : i ∈ S := Finset.min'_mem S hS_ne
        have hi_p := mem_filter.mp hi_mem
        refine ⟨i, hi_p.1, hDP, fun j hj => ?_, hi_p.2⟩
        have hj' := mem_Ico.mp hj
        have hj_not : j ∉ S := fun hjS =>
          (not_le_of_gt hj'.2) (Finset.min'_le S j hjS)
        have hj_icc : j ∈ Icc 1 r := mem_Icc.mpr ⟨hj'.1, hj'.2.le.trans (mem_Icc.mp hi_p.1).2⟩
        simp only [S, mem_filter, hj_icc, true_and, not_le] at hj_not
        omega
      · rintro ⟨i, hi, hDP, _, hviol⟩
        refine ⟨hDP, fun h => ?_⟩
        have hle := h.2 i hi
        have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
        omega
    have hdiff_eq : V z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
        ∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [show V z = ∑ D ∈ P_all.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) from
        eulerProd_eq_powerset_sum P_all, ← Finset.sum_sdiff hsub_D, add_sub_cancel_right,
        hBad_eq, Finset.sum_biUnion hBad_pw]
    rw [hdiff_eq]
    have hterm_i : ∀ i ∈ Icc 1 r,
        |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
          Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * V z := by
      intro i hi
      have hi' := mem_Icc.mp hi
      let P_lo := (range (cut i + 1)).filter Nat.Prime
      have hQ_sub : Q i ⊆ P_all := by
        intro p hp
        rw [mem_filter, mem_Ioc] at hp
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp.2⟩
      have hPlo_sub : P_lo ⊆ P_all := by
        intro p hp
        rw [mem_filter, mem_range] at hp
        have hcz : cut i ≤ z := hcut_anti (Nat.zero_le i)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp.2⟩
      have hQP_disj : Disjoint (Q i) P_lo := by
        rw [Finset.disjoint_left]
        intro p hpQ hpL
        have h1 := (mem_Ioc.mp (mem_filter.mp hpQ).1).1
        have h2 := mem_range.mp (mem_filter.mp hpL).1
        omega
      have hQP_union : Q i ∪ P_lo = P_all := by
        ext p
        simp only [Q, P_lo, P_all, mem_union, mem_filter, mem_Ioc, mem_range]
        have hcz : cut i ≤ z := hcut_anti (Nat.zero_le i)
        constructor
        · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
        · rintro ⟨h1, hp⟩
          by_cases hpc : p ≤ cut i
          · exact Or.inr ⟨by omega, hp⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
      let A_i := @Finset.filter (Finset ℕ) (fun D₁ =>
        (∀ j ∈ Ico 1 i, (D₁ ∩ Q j).card ≤ 2 * bf j - 1) ∧ 2 * bf i ≤ D₁.card) (fun _ => @instDecidableAnd _ _ Finset.decidableDforallFinset inferInstance) (Q i).powerset
      -- Factor `Bad i` as `A_i ×ˢ P_lo.powerset`.
      have hfac : ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
          (∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)) * V (cut i) := by
        rw [show V (cut i) = ∑ D₂ ∈ P_lo.powerset, (-1 : ℝ) ^ D₂.card * (∏ p ∈ D₂, (p : ℝ)⁻¹) from
          eulerProd_eq_powerset_sum P_lo, Finset.sum_mul_sum, ← Finset.sum_product']
        refine (Finset.sum_nbij (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_product] at hx
          obtain ⟨hD₁, hD₂⟩ := hx
          have hD₁p := mem_filter.mp hD₁
          have hD₁Q : x.1 ⊆ Q i := mem_powerset.mp hD₁p.1
          have hD₂L : x.2 ⊆ P_lo := mem_powerset.mp hD₂
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun j hj => ?_, ?_⟩
          · rw [← hQP_union]
            exact Finset.union_subset_union hD₁Q hD₂L
          · have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            have hdisj2 : Disjoint x.2 (Q j) := Disjoint.mono hD₂L hQj_sub hQP_disj.symm
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.1 j hj
          · have hdisj2 : Disjoint x.2 (Q i) := Disjoint.mono_left hD₂L hQP_disj.symm
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hD₁Q,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_product] at hx hy
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hy1 : y.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hy.1).1
          have hy2 : y.2 ⊆ P_lo := mem_powerset.mp hy.2
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q i) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQP_disj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQP_disj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P_lo) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQP_disj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQP_disj),
              Finset.empty_union] using this
          exact Prod.ext heq1 heq2
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDP : D ⊆ P_all := mem_powerset.mp hDp.1
          let D₁ := D ∩ Q i
          let D₂ := D ∩ P_lo
          have hDeq : D₁ ∪ D₂ = D := by
            rw [← Finset.inter_union_distrib_left, hQP_union, Finset.inter_eq_left.mpr hDP]
          have hD₁mem : D₁ ∈ A_i := by
            refine mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, fun j hj => ?_, hDp.2.2⟩
            have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            dsimp [D₁]
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQj_sub]
            exact hDp.2.1 j hj
          have hD₂mem : D₂ ∈ P_lo.powerset := mem_powerset.mpr Finset.inter_subset_right
          exact ⟨(D₁, D₂), mem_coe.mpr (mem_product.mpr ⟨hD₁mem, hD₂mem⟩), hDeq⟩
        · intro x hx
          rw [mem_product] at hx
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hdisj : Disjoint x.1 x.2 := Disjoint.mono hx1 hx2 hQP_disj
          rw [Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_union hdisj]
          ring
      rw [hfac, abs_mul, abs_of_pos (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2)]
      have hAi_le : |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| ≤
          ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
            (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
        calc
          |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)|
              ≤ ∑ D₁ ∈ A_i, |(-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ D₁ ∈ A_i, (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
            refine Finset.sum_congr rfl fun D₁ _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          _ ≤ ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
                (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity)
            intro D₁ hD₁
            have h := mem_filter.mp hD₁
            exact mem_filter.mpr ⟨h.1, h.2.2⟩
      -- Bound `V (cut i) ≤ Real.exp (2 * S_i) * V z`.
      let S_i := ∑ q ∈ Q i, (q : ℝ)⁻¹
      have hV_ratio : V (cut i) ≤ Real.exp (2 * S_i) * V z := by
        have hVsplit : V z = V (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) := by
          dsimp [V]
          rw [show (range (z + 1)).filter Nat.Prime = Q i ∪ P_lo from hQP_union.symm,
            Finset.prod_union hQP_disj, mul_comm]
        have hQprod_pos : 0 < ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) :=
          eulerProd_pos_finset _ fun _ hq => (mem_filter.mp hq).2
        have hQinv : (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ ≤ Real.exp (2 * S_i) := by
          rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
          apply Finset.prod_le_prod
          · intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.two_le
            have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
            exact inv_nonneg.mpr (by linarith)
          · intro q hq
            exact one_sub_inv_inv_le_exp_two (mem_filter.mp hq).2.two_le
        rw [hVsplit]
        calc
          V (cut i) = V (cut i) * ((∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ *
              (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
            rw [inv_mul_cancel₀ hQprod_pos.ne', mul_one]
          _ ≤ V (cut i) * (Real.exp (2 * S_i) * (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
            gcongr
            exact (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2).le
          _ = Real.exp (2 * S_i) * (V (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹)) := by ring
      have hS_i : S_i ≤ 18 + 2 * (i : ℝ) := by
        have hcut_eq : cut i = min z (2 ^ (L / 2 ^ i)) := if_neg (by omega)
        dsimp [S_i, Q]
        rw [hcut_eq]
        exact brun_block_recip_sum_le hz16 hi'.1
      have htail := brun_tail_bound (Q i) (2 * bf i)
      have hcomb_exp : -(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i ≤
          A - 2 * (b : ℝ) - 2 * (i : ℝ) := by
        have hS_nn : 0 ≤ S_i := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : (2 + Real.exp 1) * S_i ≤ (K₀ : ℝ) * (18 + 2 * (i : ℝ)) :=
          mul_le_mul hK₀ hS_i hS_nn (by positivity)
        have hbf_cast : ((2 * bf i : ℕ) : ℝ) = 2 * (b : ℝ) + 2 * ((K₀ : ℝ) + 1) * (i : ℝ) := by
          dsimp [bf, K]
          push_cast
          ring
        rw [hbf_cast]
        dsimp [A]
        linarith
      have hexp_half : Real.exp (-2 * (i : ℝ)) ≤ (1 / 2 : ℝ) ^ i := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he_le : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        have hpow : Real.exp (-2 * (i : ℝ)) = (Real.exp (-2 : ℝ)) ^ i := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [hpow]
        exact pow_le_pow_left₀ (by positivity) he_le i
      calc
        |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| * V (cut i)
            ≤ Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i) * (Real.exp (2 * S_i) * V z) := by
          exact mul_le_mul (hAi_le.trans htail) hV_ratio
            (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2).le (by positivity)
        _ = Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i) * V z := by
          rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (A - 2 * (b : ℝ) - 2 * (i : ℝ)) * V z := by
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb_exp) hVz_pos.le
        _ = Real.exp (A - 2 * (b : ℝ)) * Real.exp (-2 * (i : ℝ)) * V z := by
          rw [← Real.exp_add]
          congr 2
          ring
        _ ≤ Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * V z := by
          have h1 := mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
          exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
    calc
      |∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)|
          ≤ ∑ i ∈ Icc 1 r, |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Icc 1 r, Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * V z :=
        Finset.sum_le_sum hterm_i
      _ = Real.exp (A - 2 * (b : ℝ)) * (∑ i ∈ Icc 1 r, (1 / 2 : ℝ) ^ i) * V z := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (A - 2 * (b : ℝ)) * 1 * V z := by
        have h1 := mul_le_mul_of_nonneg_left (geom_half_sum_le_one r)
          (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
        exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
      _ = Real.exp (A - 2 * (b : ℝ)) * V z := by rw [mul_one]
  -- Step 4: Bound `D_brun.card ≤ z ^ (4 * b + 8 * K)` using `brun_prod_le`.
  have hD_card : D_brun.card ≤ z ^ (4 * b + 8 * K) := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    have hinj : Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ)) :=
      (prime_finset_prod_injOn P_all fun _ hp => (mem_filter.mp hp).2).mono
        (Finset.coe_subset.mpr hsub_D)
    have hmaps : Set.MapsTo (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ))
        (Icc 1 (z ^ (4 * b + 8 * K)) : Set ℕ) := by
      intro D hD
      rw [mem_coe] at hD ⊢
      have hDp := mem_filter.mp hD
      have hDsub : D ⊆ P_all := mem_powerset.mp hDp.1
      have hpos : 1 ≤ ∏ p ∈ D, p :=
        Finset.prod_pos fun p hp => (mem_filter.mp (hDsub hp)).2.pos
      have hle : ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := brun_prod_le hz16 hb1 D hDsub hDp.2
      exact mem_Icc.mpr ⟨hpos, hle⟩
    have hle := Finset.card_le_card_of_injOn (fun D : Finset ℕ => ∏ p ∈ D, p) hmaps hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  -- Step 5: Verify both error terms are at most `(δ / (2 * s ^ 3)) * y * V z`.
  have herr_trunc : Real.exp (A - 2 * (b : ℝ)) ≤ δ / (2 * (s : ℝ) ^ 3) := by
    have hs_le : (s : ℝ) ≤ (24 + 16 * (K : ℝ)) * (b : ℝ) := by
      have hb1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      dsimp [s]
      push_cast
      nlinarith
    have hs3_le : (s : ℝ) ^ 3 ≤ C₁ * (b : ℝ) ^ 3 := by
      dsimp [C₁]
      calc
        (s : ℝ) ^ 3 ≤ ((24 + 16 * (K : ℝ)) * (b : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 3
        _ = (24 + 16 * (K : ℝ)) ^ 3 * (b : ℝ) ^ 3 := mul_pow _ _ 3
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hexp_ge : (2 * (b : ℝ)) ^ 4 / 256 ≤ Real.exp (2 * (b : ℝ)) :=
      pow_four_div_le_exp (by positivity)
    have h1 : Real.exp (A - 2 * (b : ℝ)) ≤ 16 * Real.exp A / (b : ℝ) ^ 4 := by
      rw [Real.exp_sub, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 16 * Real.exp A * ((2 * (b : ℝ)) ^ 4 / 256) = Real.exp A * (b : ℝ) ^ 4 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 16 * Real.exp A)]
    have hb_ge : 32 * Real.exp A * C₁ / δ ≤ (b : ℝ) := by
      have h1' : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show b₀ ≤ b by omega)
      exact hb₀.trans h1'
    have h2 : 16 * Real.exp A / (b : ℝ) ^ 4 ≤ δ / (2 * (s : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkey : 32 * Real.exp A * C₁ ≤ δ * (b : ℝ) := by
        rw [mul_comm δ]
        exact (div_le_iff₀ hδ).mp hb_ge
      have hkey2 : 32 * Real.exp A * (C₁ * (b : ℝ) ^ 3) ≤ δ * (b : ℝ) ^ 4 := by
        calc
          32 * Real.exp A * (C₁ * (b : ℝ) ^ 3) = (32 * Real.exp A * C₁) * (b : ℝ) ^ 3 := by ring
          _ ≤ (δ * (b : ℝ)) * (b : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hkey (by positivity)
          _ = δ * (b : ℝ) ^ 4 := by ring
      have hkey3 : 32 * Real.exp A * (s : ℝ) ^ 3 ≤ 32 * Real.exp A * (C₁ * (b : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hs3_le (by positivity)
      linarith
    exact h1.trans h2
  have herr_crt : (D_brun.card : ℝ) ≤ (δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hVz_ge : (z : ℝ)⁻¹ ≤ V z := eulerProd_ge_inv (by omega)
    have hD_le_z : (D_brun.card : ℝ) ≤ (z : ℝ)⁻¹ * ((y : ℝ) * V z) := by
      have hpow_nat : z ^ (4 * b + 8 * K) * z ^ 2 ≤ z ^ s := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by dsimp [s]; omega)
      have hpow_y : ((z ^ (4 * b + 8 * K) : ℕ) : ℝ) * ((z : ℝ) ^ 2) ≤ (y : ℝ) := by
        exact_mod_cast hpow_nat.trans hzy
      have hcard_r : (D_brun.card : ℝ) ≤ ((z ^ (4 * b + 8 * K) : ℕ) : ℝ) := by
        exact_mod_cast hD_card
      have hcard_y : (D_brun.card : ℝ) ≤ (z : ℝ)⁻¹ * ((y : ℝ) * (z : ℝ)⁻¹) := by
        have h1 : (D_brun.card : ℝ) * (z : ℝ) ^ 2 ≤ (y : ℝ) :=
          (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans hpow_y
        have h2 : (D_brun.card : ℝ) ≤ (y : ℝ) / (z : ℝ) ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr h1
        have h3 : (y : ℝ) / (z : ℝ) ^ 2 = (z : ℝ)⁻¹ * ((y : ℝ) * (z : ℝ)⁻¹) := by
          field_simp
        rwa [h3] at h2
      have h4 : (z : ℝ)⁻¹ * ((y : ℝ) * (z : ℝ)⁻¹) ≤ (z : ℝ)⁻¹ * ((y : ℝ) * V z) := by
        gcongr
      exact hcard_y.trans h4
    have hz_ge : 2 * (s : ℝ) ^ 3 / δ ≤ (z : ℝ) := by
      have h1 : (Z₁ : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show Z₁ ≤ z by omega)
      exact hZ₁.trans h1
    have hinv_le : (z : ℝ)⁻¹ ≤ δ / (2 * (s : ℝ) ^ 3) := by
      have hs3_pos : (0 : ℝ) < 2 * (s : ℝ) ^ 3 := by dsimp [s]; positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hz_pos hs3_pos, one_mul, mul_comm δ]
      exact (div_le_iff₀ hδ).mp hz_ge
    exact hD_le_z.trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))
  -- Final assembly.
  have hmain_lo : (1 - δ / (2 * (s : ℝ) ^ 3)) * V z ≤
      ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
    have h1 := (abs_le.mp htrunc).2
    have h2 : Real.exp (A - 2 * (b : ℝ)) * V z ≤ (δ / (2 * (s : ℝ) ^ 3)) * V z :=
      mul_le_mul_of_nonneg_right herr_trunc hVz_pos.le
    linarith
  have hmain_mul : (1 - δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) ≤
      (y : ℝ) * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) := by
    have h := mul_le_mul_of_nonneg_left hmain_lo (Nat.cast_nonneg y)
    linarith
  have hcomb : (1 - δ / (s : ℝ) ^ 3) * (y : ℝ) * V z ≤
      (y : ℝ) * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) - (D_brun.card : ℝ) := by
    have hs_eq : (1 - δ / (s : ℝ) ^ 3) * (y : ℝ) * V z =
        (1 - δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) -
          (δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) := by
      ring
    rw [hs_eq]
    linarith
  exact hcomb.trans (hstep2.trans hstep1)

end ShiftedSieve

section Growth

/-- After squaring the Euler product, each odd prime can pay for both
itself and the preceding even integer in a telescoping product. -/
private lemma euler_square {z : ℕ} (hz : 2 ≤ z) :
    let V := ∏ p ∈ (range (z+1)).filter Nat.Prime, (1-(p:ℝ)⁻¹)
    0 < V ∧ 1 ≤ 4*(z:ℝ)*V^2 := by
  let f := fun (z : ℕ) => ∏ p ∈ (range (z+1)).filter Nat.Prime, (1-(p:ℝ)⁻¹)
  have aux : 1 ≤ 4*((z:ℝ)-1+(z%2:ℕ))*f z^2 := by
    induction z,hz using Nat.le_induction with
    | base => norm_num [f,show (range (2+1)).filter Nat.Prime = {2} by decide]
    | succ n hn ih =>
      have step : f (n+1) = f n * (if (n+1).Prime then 1-((n:ℝ)+1)⁻¹ else 1) := by
        unfold f
        simp only [prod_filter,prod_range_succ, Nat.cast_add,Nat.cast_one]
      rw [step]
      rcases Nat.mod_two_eq_zero_or_one n with he | he
      · rw [he,Nat.cast_zero,add_zero] at ih
        rw [show (n+1)%2 = 1 by omega,Nat.cast_one,Nat.cast_add,Nat.cast_one]
        have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
        by_cases h : (n+1).Prime
        · rw [if_pos h,mul_pow,← mul_assoc, mul_right_comm]
          have he' : (n:ℝ)-1 ≤ ((n:ℝ)+1)*(1-((n:ℝ)+1)⁻¹)^2 := by
            field_simp
            linarith
          apply ih.trans
          nlinarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg (f n))]
        · rw [if_neg h,mul_one]
          exact ih.trans (by nlinarith [sq_nonneg (f n)])
      · have hp : ¬ (n+1).Prime := by
          intro hp
          have hd : 2 ∣ n+1 := by omega
          have := (Nat.dvd_prime hp).1 hd
          omega
        rw [if_neg hp,mul_one,show (n+1)%2 = 0 by omega,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
        rw [he,Nat.cast_one] at ih
        linarith
  intro V
  refine ⟨?_,aux.trans ?_⟩
  · apply prod_pos
    intro p hp
    have hx : (1:ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.one_lt
    exact sub_pos.2 (inv_lt_one_of_one_lt₀ hx)
  · have h : ((z%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show z%2 ≤ 1 by omega)
    exact mul_le_mul_of_nonneg_right (by linarith : 4*((z:ℝ)-1+(z%2:ℕ)) ≤ 4*(z:ℝ)) (sq_nonneg _)

private lemma euler_scaled {b : ℕ} (hb : 2 ≤ b) :
    1 ≤ 2*(b:ℝ)*(∏ p ∈ (range (b^2+1)).filter Nat.Prime, (1-(p:ℝ)⁻¹)) := by
  obtain ⟨h1,h2⟩ := euler_square (z := b^2) (by nlinarith)
  rw [Nat.cast_pow] at h2
  let V := ∏ p ∈ (range (b^2+1)).filter Nat.Prime, (1-(p:ℝ)⁻¹)
  change 1 ≤ 2*(b:ℝ)*V
  by_contra! h
  have h0 : 0 ≤ 2*(b:ℝ)*V := by unfold V; positivity
  have := mul_lt_mul_of_pos_right h (show 0 < 1 + 2*(b:ℝ)*V by linarith)
  unfold V at this
  nlinarith only [this,h2]

private lemma big_factors {x z s : ℕ} (hx : 0 < x) (hz : 1 < z) (h : x ≤ z^s) :
    (x.primeFactors.filter (z < ·)).card ≤ s := by
  let T := x.primeFactors.filter (z < ·)
  have hd : (∏ p ∈ T, p) ∣ x :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have hpow : z^T.card ≤ ∏ p ∈ T, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (mem_filter.1 hp).2.le
  exact (Nat.pow_le_pow_iff_right hz).1 (hpow.trans ((Nat.le_of_dvd hx hd).trans h))

private lemma many_safe :
    ∃ s Z : ℕ, 2 ≤ s ∧ ∀ b : ℕ, Z ≤ b → 2 ≤ b → ∀ r : ℕ → ℕ,
      let z := b^2
      let y := z^s
      y ≤ 4*b*((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬(m ≡ r p [MOD p])).card := by
  obtain ⟨s,_,hs,h⟩ := shifted_brun 1 zero_lt_one 2
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 h
  refine ⟨s,Z,hs,?_⟩
  intro b hb hb2 r z y
  have hz : Z ≤ z := by unfold z; nlinarith
  let V := ∏ p ∈ (range (z+1)).filter Nat.Prime, (1-(p:ℝ)⁻¹)
  have hV : 0 < V := (euler_square (z := z) (show 2 ≤ z by unfold z; nlinarith)).1
  have hsc : 1 ≤ 2*(b:ℝ)*V := euler_scaled hb2
  have hs2 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h0 : (1:ℝ)/2 ≤ 1-1/(s:ℝ)^3 := by
    have hh : (2:ℝ)^3 ≤ (s:ℝ)^3 := by gcongr
    have hh' : 1/(s:ℝ)^3 ≤ 1/2 := by gcongr; linarith
    linarith
  have h1 := hZ z hz y le_rfl r
  let S := (Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬(m ≡ r p [MOD p])
  have h2 : (1:ℝ)/2*y*V ≤ S.card := by
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (by positivity)) hV.le
  have h3 : (y:ℝ) ≤ 4*b*S.card := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) b),
      mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (α:=ℝ) y)]
  exact_mod_cast h3

private lemma blocked_residues (x : ℕ) :
    ∃ r : ℕ → ℕ, ∀ p : ℕ, p.Prime → ∀ m : ℕ, p ∣ m*x+1 → m ≡ r p [MOD p] := by
  classical
  refine ⟨fun p => if h : ∃ m : ℕ, p ∣ m*x+1 then h.choose else 0,?_⟩
  intro p hp m hm
  let : Fact p.Prime := ⟨hp⟩
  have hex : ∃ m : ℕ, p ∣ m*x+1 := ⟨m,hm⟩
  simp only [dif_pos hex]
  have van (t : ℕ) (ht : p ∣ t*x+1) : (t:ZMod p) * x + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 ht
  have hx : (x:ZMod p) ≠ 0 := by
    intro h
    have := van m hm
    simp [h] at this
  exact (ZMod.natCast_eq_natCast_iff ..).1
    (mul_right_cancel₀ hx (add_right_cancel ((van m hm).trans (van _ hex.choose_spec).symm)))

private lemma large_modulus_bound (k : ℕ) {z p y : ℕ} (hz : 1 < z) (hp : z < p)
    (hy : z ≤ y) :
    z * ((Icc 1 y).filter fun m => m ≡ k [MOD p]).card ≤ 2*y := by
  have hcount := (abs_le.mp (count_modEq_Icc_error (d:=p) (by omega) k y)).2
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hzp : (z:ℝ) ≤ p := by exact_mod_cast hp.le
  have hzy : (z:ℝ) ≤ y := by exact_mod_cast hy
  have hquot : (y:ℝ)/p ≤ (y:ℝ)/z := by gcongr
  have hquot' : 1 ≤ (y:ℝ)/z := (one_le_div hz0).2 hzy
  have h : (((Icc 1 y).filter fun m => m ≡ k [MOD p]).card : ℝ) ≤ 2*(y:ℝ)/z := by
    rw [mul_div_assoc]
    linarith
  have hh := (le_div_iff₀ hz0).mp h
  rw [mul_comm] at hh
  exact_mod_cast hh

private lemma large_union_bound {z y : ℕ} (hz : 1 < z) (hy : z ≤ y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, z < p) (r : ℕ → ℕ) :
    z * (P.biUnion fun p => (Icc 1 y).filter fun m => m ≡ r p [MOD p]).card ≤
      P.card * (2*y) := by
  refine (Nat.mul_le_mul_left z card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  simpa using (Finset.sum_le_sum fun p hp => large_modulus_bound (r p) hz (hP p hp) hy)

/-- At most n*s large primes arise from the first n values under the induction
hypothesis. Each forbids at most one residue class. -/
private lemma small_eligible {a : ℕ → ℕ} {n b s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hb : 2 ≤ b) (hbn : 16*n*s ≤ b)
    (hprev : ∀ i ∈ Icc 1 n, 0 < a i ∧ a i ≤ (b^2)^s)
    (hsafe : ∀ r : ℕ → ℕ, (b^2)^s ≤ 4*b*((Icc 1 ((b^2)^s)).filter fun m =>
      ∀ p ≤ b^2, p.Prime → ¬(m ≡ r p [MOD p])).card) :
    ∃ m : ℕ, Eligible a n m ∧ m ≤ (b^2)^s := by
  let z := b^2
  let y := z^s
  have hz : 1 < z := by unfold z; nlinarith
  have hy : z ≤ y := Nat.le_self_pow (by omega) z
  have hy0 : 0 < y := by omega
  have hlen : (Icc 1 n).card = n := by simp
  obtain ⟨r,hr⟩ := blocked_residues (a n)
  let S := (Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬(m ≡ r p [MOD p])
  let A := (Icc 1 n).image a
  let P := (Icc 1 n).biUnion fun i => (a i).primeFactors.filter (z < ·)
  let B := P.biUnion fun p => (Icc 1 y).filter fun m => m ≡ r p [MOD p]
  have hsc : y ≤ 4*b*S.card := hsafe r
  have hA : A.card ≤ n := card_image_le.trans_eq hlen
  have hP : P.card ≤ n*s := by
    rw [← hlen]
    exact card_biUnion_le_card_mul _ _ _ fun i hi =>
      big_factors (hprev i hi).1 hz (hprev i hi).2
  have hB : z*B.card ≤ n*s*(2*y) := by
    refine (large_union_bound hz hy P ?_ r).trans (Nat.mul_le_mul_right _ hP)
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).2
  have hadd : (A ∪ B).card ≤ n+B.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right hA _)
  have hsub : ¬ S ⊆ A ∪ B := by
    intro h
    have hmul := Nat.mul_le_mul_left z ((card_le_card h).trans hadd)
    have hzn : z*n ≤ y*n*s :=
      (Nat.mul_le_mul_right n hy).trans (Nat.le_mul_of_pos_right _ (by omega))
    have h1 : b^2*S.card ≤ 3*y*n*s := by
      change z*S.card ≤ _
      nlinarith only [hmul,hzn,hB]
    have h2 := Nat.mul_le_mul_left b hsc
    have h3 := Nat.mul_le_mul_left y hbn
    have h4 : 0 < y*n*s := by positivity
    nlinarith only [h1,h2,h3,h4]
  obtain ⟨m,hm,hm'⟩ := not_subset.mp hsub
  obtain ⟨hmy,hsieve⟩ := mem_filter.mp hm
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hmy
  refine ⟨m,⟨hm1,?_⟩,hm2⟩
  intro i hi hin
  have hii := mem_Icc.mpr ⟨hi,hin⟩
  refine ⟨fun he => hm' (mem_union_left _ (mem_image.mpr ⟨i,hii,he.symm⟩)),?_⟩
  change Nat.Coprime (m * a n + 1) (a i)
  by_contra hc
  obtain ⟨p,hp,hpm,hpi⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hres := hr p hp m hpm
  have hpz : z < p := lt_of_not_ge fun hle => hsieve p hle hp hres
  have hpP : p ∈ P := mem_biUnion.mpr ⟨i,hii,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpi,(hprev i hii).1.ne'⟩,hpz⟩⟩
  exact hm' (mem_union_right _ (mem_biUnion.mpr ⟨p,hpP,mem_filter.mpr ⟨hmy,hres⟩⟩))

/-- A uniform polynomial bound for every history generated by the rule.
The exponent s and the lower cutoff in K come from the shifted Brun sieve. -/
theorem polynomial_growth :
    ∃ s K : ℕ, 2 ≤ s ∧ 2 ≤ K ∧
      ∀ a : ℕ → ℕ, a 1 = 1 →
        (∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) →
        ∀ i : ℕ, 1 ≤ i → 0 < a i ∧ a i ≤ ((K*i)^2)^s := by
  obtain ⟨s,Z,hs,hZ⟩ := many_safe
  let K := Z + 16*s
  have hK : 2 ≤ K := by unfold K; omega
  refine ⟨s,K,hs,hK,?_⟩
  intro a h₁ ha i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hKi : K ≤ K*i := Nat.le_mul_of_pos_right _ hi
    have hb : 2 ≤ K*i := hK.trans hKi
    have hbZ : Z ≤ K*i := le_trans (by unfold K; omega) hKi
    rcases i with _ | n
    · omega
    by_cases hn : n = 0
    · subst n
      simp only [zero_add,h₁,mul_one]
      exact ⟨by decide,Nat.one_le_pow _ _ (by positivity)⟩
    have hn' : 1 ≤ n := by omega
    have hbn : 16*n*s ≤ K*(n+1) := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul (show 16*s ≤ K by unfold K; omega) (Nat.le_succ _)
    have hprev : ∀ j ∈ Icc 1 n, 0 < a j ∧ a j ≤ ((K*(n+1))^2)^s := by
      intro j hj
      obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj
      obtain ⟨hpos,hup⟩ := ih j (by omega) hj1
      refine ⟨hpos,hup.trans ?_⟩
      gcongr
      omega
    obtain ⟨m,hm,hml⟩ := small_eligible hn' hs hb hbn hprev (hZ _ hbZ hb)
    exact ⟨(ha _ hn').1.1, ((ha n hn').2 hm).trans hml⟩

theorem uniform_exponent :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ a : ℕ → ℕ, a 1 = 1 →
      (∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) →
      ∀ᶠ N : ℕ in atTop, ∀ i ∈ Icc 1 N, a i ≤ N^d := by
  obtain ⟨s,K,hs,hK,hpol⟩ := polynomial_growth
  refine ⟨4*s,by omega,?_⟩
  intro a h₁ ha
  filter_upwards [eventually_ge_atTop K] with N hN i hi
  refine (hpol a h₁ ha i (mem_Icc.mp hi).1).2.trans ?_
  have hKi : K*i ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul hN (mem_Icc.mp hi).2
  rw [pow_mul,show (4:ℕ) = 2*2 by decide,pow_mul]
  gcongr

/-- Count outliers by counting the holes in the first N integers. -/
theorem holes_eq_outliers {a : ℕ → ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1)))
    (h₁ : a 1 = 1) (N : ℕ) :
    ((Icc 1 N) \ ((Icc 1 N).image a)).card = ((Icc 1 N).filter (fun i => N < a i)).card := by
  let U := Icc 1 N
  let V := U.filter (fun i => a i ≤ N)
  have hpos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
    rcases i with _ | i
    · omega
    by_cases h : i = 0
    · simp [h,h₁]
    exact (ha i (by omega)).1.1
  have heq : U \ (U.image a) = U \ (V.image a) := by
    refine Finset.ext fun x => ?_
    rw [Finset.mem_sdiff,Finset.mem_sdiff]
    simp only [Finset.mem_image, V, Finset.mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun ⟨i,hi,he⟩ => h ⟨i,hi.1,he⟩⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun ⟨i,hi,he⟩ => h ⟨i,⟨hi,he.symm ▸ (mem_Icc.mp hx).2⟩,he⟩⟩
  have hsub : V.image a ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨hpos i (mem_Icc.mp hi1).1,hi2⟩
  have hj : Set.InjOn a (V : Set ℕ) :=
    (greedy_injective a ha).mono fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1
  change (U \ (U.image a)).card = _
  rw [heq,card_sdiff_of_subset hsub,card_image_of_injOn hj]
  have he := card_filter_add_card_filter_not (s:=U) (p:=fun i => a i ≤ N)
  simp only [not_le] at he
  unfold V U
  exact Nat.sub_eq_of_eq_add' he.symm

end Growth

private lemma large_successor (a : ℕ → ℕ) (hi : Set.InjOn a (Set.Ici 1)) (m : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B < a n → m < a (n+1) := by
  have hf : Function.Injective (fun n : ℕ => a (n+1)) := fun i j he =>
    Nat.succ.inj (hi (show i+1 ∈ Set.Ici 1 by simp) (show j+1 ∈ Set.Ici 1 by simp) he)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hf.nat_tendsto_atTop.eventually_gt_atTop m)
  refine ⟨(range M).sup a, fun n hn => hM n ?_⟩
  exact le_of_not_gt fun h => (not_le_of_gt hn) (le_sup (f := a) (mem_range.mpr h))

/-- Split a prime block according to whether the product of outliers absorbs p.
Each prime in the first part is charged to its full logarithm, only once. -/
private lemma log_charge {a : ℕ → ℕ} {T P : Finset ℕ} {L : ℝ}
    (hT : ∀ i ∈ T, 0 < a i) (hP : ∀ p ∈ P, Nat.Prime p)
    (hL : 0 ≤ L) (hlog : ∀ p ∈ P, Real.log p ≤ L)
    (hcard : (P.filter (fun p => ¬ p ∣ ∏ i ∈ T, a i)).card ≤ T.card) :
    (∑ p ∈ P, Real.log p) ≤ (∑ i ∈ T, Real.log (a i)) + T.card * L := by
  let D := ∏ i ∈ T, a i
  let U := P.filter (fun p => p ∣ D)
  let W := P.filter (fun p => ¬ p ∣ D)
  have hU (p : ℕ) (hp : p ∈ U) : Nat.Prime p := hP p (mem_filter.mp hp).1
  have hd : (∏ p ∈ U, p) ∣ D :=
    prod_primes_dvd D (fun p hp => (hU p hp).prime) (fun p hp => (mem_filter.mp hp).2)
  have hle : (∏ p ∈ U, (p : ℝ)) ≤ ∏ i ∈ T, (a i : ℝ) := by
    have hb := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (prod_pos hT) hd)
    simpa only [D, Nat.cast_prod] using hb
  have hh : (∑ p ∈ U, Real.log p) ≤ ∑ i ∈ T, Real.log (a i) := by
    have hu : ∀ p ∈ U, 0 < (p : ℝ) := fun p hp => by exact_mod_cast (hU p hp).pos
    have ht : ∀ i ∈ T, 0 < (a i : ℝ) := fun i hi => by exact_mod_cast hT i hi
    rw [← Real.log_prod (fun p hp => (hu p hp).ne'),
      ← Real.log_prod (fun i hi => (ht i hi).ne')]
    exact Real.log_le_log (prod_pos hu) hle
  have hw : (∑ p ∈ W, Real.log p) ≤ T.card * L := by
    have h := sum_le_card_nsmul W (fun p => Real.log p) L
      (fun p hp => hlog p (mem_filter.mp hp).1)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (W.card : ℝ) ≤ T.card) hL)
  rw [← sum_filter_add_sum_filter_not P (fun p => p ∣ D)]
  exact add_le_add hh hw

private lemma disjoint_blocks {S : Finset ℕ} (hs : ∀ m ∈ S, 2 ≤ m)
    (b : ℕ → ℕ) (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) (N : ℕ) :
    Set.InjOn (fun z : ℕ × ℕ => z.1*z.2+1)
      (↑((S ×ˢ range (N+1)).filter (fun z => b z.1*N < z.1*z.2)) : Set (ℕ × ℕ)) := by
  have hlt (m n x y : ℕ) (hm : m ∈ S) (hn : n ∈ S)
      (hx : x < N+1) (hy : b n*N < n*y) (hmn : m < n) : m*x+1 < n*y+1 := by
    exact Nat.succ_lt_succ ((Nat.mul_le_mul (hsep m hm n hn hmn)
      (Nat.le_of_lt_succ hx)).trans_lt hy)
  rintro ⟨m,x⟩ hm ⟨n,y⟩ hn he
  simp only [mem_coe,mem_filter,mem_product,mem_range] at hm hn
  change m*x+1 = n*y+1 at he
  rcases lt_trichotomy m n with h | h | h
  · exact ((hlt m n x y hm.1.1 hn.1.1 hm.1.2 hn.2 h).ne he).elim
  · subst n
    have := hs m hm.1.1
    exact Prod.ext rfl (Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel he))
  · exact ((hlt n m y x hn.1.1 hm.1.1 hn.1.2 hm.2 h).ne he.symm).elim

/-- The projection onto the parameter x is injective because of sieving.
It sends primes that divide no outlier to holes in the prefix. -/
private lemma simultaneous_holes {a : ℕ → ℕ} {N B R : ℕ} {S : Finset ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    (hpos : ∀ i, 1 ≤ i → 0 < a i)
    (hs : ∀ m ∈ S, 2 ≤ m)
    (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (hB : ∀ i, B < a i → S.sup id < a (i+1)) (hN : S.sup id * B ≤ N)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m)
    (g : ℕ → Finset (ZMod R))
    (hd : ∀ m ∈ S, ∀ n ∈ S, ∀ r ∈ g m, r ∈ g n → m=n) :
    let I := Icc 1 N
    let T := I.filter (fun i => N < a i)
    let p := fun z : ℕ × ℕ => z.1*z.2+1
    let D := (S ×ˢ range (N+1)).filter (fun z =>
      b z.1*N < z.1*z.2 ∧ (p z).Prime ∧ (z.2:ZMod R) ∈ g z.1)
    ((D.image p).filter (fun u => ¬ u ∣ ∏ i ∈ T, a i)).card ≤ T.card := by
  intro I T p D
  have hi := greedy_injective a ha
  have hcard : (I \ I.image a).card ≤ T.card := by
    have hsub : (I \ T).image a ⊆ I ∩ I.image a := by
      intro y hy
      obtain ⟨i, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hiI, hiT⟩ := mem_sdiff.mp hx
      refine mem_inter.mpr ⟨mem_Icc.mpr ⟨hpos i (mem_Icc.mp hiI).1, ?_⟩,
        mem_image_of_mem a hiI⟩
      exact le_of_not_gt fun h => hiT (mem_filter.mpr ⟨hiI, h⟩)
    have hc := card_le_card hsub
    have hj : Set.InjOn a (↑(I \ T) : Set ℕ) :=
      hi.mono fun i h => (mem_Icc.mp (mem_sdiff.mp h).1).1
    rw [card_image_of_injOn hj] at hc
    have ht := card_sdiff_add_card_eq_card (show T ⊆ I from filter_subset _ _)
    have hs := card_sdiff_add_card_inter I (I.image a)
    omega
  rw [filter_image]
  refine card_image_le.trans ((card_le_card_of_injOn Prod.snd (t := I \ I.image a) ?_ ?_).trans hcard)
  · rintro ⟨m,x⟩ hx
    simp only [mem_coe,mem_filter,mem_product,mem_range,p,D] at hx
    obtain ⟨⟨⟨hm,hxn⟩,hx,hp,_⟩,hnd⟩ := hx
    have hle : m ≤ S.sup id := le_sup (f := id) hm
    have hxN := (Nat.le_mul_of_pos_left N (hb m hm)).trans_lt hx
    have hpn : N < m*x+1 := by omega
    have hxb : B < x := by
      by_contra! h
      exact (not_le_of_gt hxN) ((Nat.mul_le_mul hle h).trans hN)

    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨show 1 ≤ x by omega,Nat.le_of_lt_succ hxn⟩, ?_⟩
    intro hmem
    obtain ⟨i, hiI, hiq⟩ := mem_image.mp hmem
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hiI
    change a i = x at hiq
    have hel : Eligible a i m := by
      refine ⟨by have := hs m hm; omega, fun j hj hj' => ⟨(hmiss m hm j hj).symm, ?_⟩⟩
      rw [hiq]
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hjT : j ∈ T := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hj, hj'.trans hi₂⟩, hpn.trans_le (Nat.le_of_dvd (hpos j hj) h)⟩
      exact hnd (h.trans (dvd_prod_of_mem a hjT))
    have hbound : m ≤ S.sup id := le_sup (f := id) hm
    exact (not_le_of_gt (hB i (by omega))) (((ha i hi₁).2 hel).trans hbound)
  · rintro ⟨m,x⟩ hx ⟨n,y⟩ hy he
    change x = y at he
    subst y
    simp only [mem_coe,mem_filter,mem_product,D] at hx hy
    exact Prod.ext (hd m hx.1.1.1 n hy.1.1.1 _ hx.1.2.2.2 hy.1.2.2.2) rfl

/-- The projection onto primes is injective because the intervals are
disjoint. Charge primes to outliers by multiplicativity and to holes by size. -/
private lemma sieve_block {a : ℕ → ℕ} {R : ℕ} {S : Finset ℕ}
    (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    (hs : ∀ m ∈ S, 2 ≤ m)
    (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n)
    (g : ℕ → Finset (ZMod R))
    (hd : ∀ m ∈ S, ∀ n ∈ S, ∀ r ∈ g m, r ∈ g n → m=n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => b m*N < m*x),
        if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0) ≤
        (1+δ) * ∑ i ∈ (Icc 1 N).filter (fun i => N < a i),
          (Real.log (a i) + Real.log N) := by
  have hpos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
    rcases i with _ | i
    · omega
    by_cases h : i = 0
    · simp [h, h₁]
    exact (ha i (by omega)).1.1
  obtain ⟨B,hB⟩ := large_successor a (greedy_injective a ha) (S.sup id)
  let M := S.sup id + 1
  have hM : 0 < M := Nat.succ_pos _
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (S.sup id * B), eventually_ge_atTop 1,
    ht.eventually_ge_atTop (Real.log ((M+M:ℕ):ℝ) / δ)] with N hN hn hlog
  let T := (Icc 1 N).filter (fun i => N < a i)
  let p := fun z : ℕ × ℕ => z.1*z.2+1
  let D := (S ×ˢ range (N+1)).filter (fun z =>
      b z.1*N < z.1*z.2 ∧ (p z).Prime ∧ (z.2:ZMod R) ∈ g z.1)
  let P := D.image p
  have he : (∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => b m*N < m*x),
        if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0) =
      ∑ u ∈ P, Real.log u := by
    have hj : Set.InjOn p (↑D : Set (ℕ × ℕ)) :=
      (disjoint_blocks hs b hsep N).mono (fun z hz =>
        mem_filter.2 ⟨(mem_filter.1 hz).1,(mem_filter.1 hz).2.1⟩)
    unfold P D
    rw [sum_image hj,sum_filter,sum_product]
    apply sum_congr rfl
    intro m hm
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    simp only [p,ite_and]
  rw [he]
  let L := Real.log ((M*N+M : ℕ) : ℝ)
  have hT (i : ℕ) (hi : i ∈ T) : 0 < a i := Nat.zero_le N |>.trans_lt (mem_filter.mp hi).2
  have hP (u : ℕ) (hu : u ∈ P) : Nat.Prime u := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hz).2.2.1
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M*N+M by omega))
  have hlogP (u : ℕ) (hu : u ∈ P) : Real.log u ≤ L := by
    apply Real.log_le_log (by exact_mod_cast (hP u hu).pos)
    obtain ⟨⟨m,x⟩,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hm,hx⟩ := mem_product.mp (mem_filter.mp hz).1
    have hle : m ≤ M := (le_sup (f := id) hm).trans (Nat.le_succ _)
    exact_mod_cast Nat.add_le_add (Nat.mul_le_mul hle (Nat.le_of_lt_succ (mem_range.1 hx))) hM
  have hh := log_charge hT hP hL hlogP (simultaneous_holes ha hpos hs hmiss hB hN b hb g hd)
  have hma : M*N + M ≤ (M+M)*N := by
    rw [Nat.add_mul M M N]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
  have hl : L ≤ (1+δ) * Real.log N := by
    calc
      L ≤ Real.log (((M+M:ℕ):ℝ) * N) := Real.log_le_log
        (by exact_mod_cast (show 0 < M*N+M by omega)) (by exact_mod_cast hma)
      _ = Real.log ((M+M:ℕ):ℝ) + Real.log N :=
        Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by linarith only [(div_le_iff₀ hδ).mp hlog]
  refine hh.trans ?_
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  have hnn : 0 ≤ Real.log (a i) := Real.log_nonneg (by exact_mod_cast hT i hi)
  nlinarith only [hl,mul_nonneg hδ.le hnn]

private lemma bound_all (f : ℕ → ℝ) {r : ℝ}
    (he : ∀ᶠ n : ℕ in atTop, f n ≤ r*n) :
    ∃ K : ℝ, ∀ n : ℕ, f n ≤ K + r*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let K := ∑ n ∈ range N, |f n-r*n|
  have hK : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K,fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_add_of_nonneg_left hK)
  rw [← sub_le_iff_le_add]
  exact (le_abs_self _).trans (single_le_sum (f := fun n : ℕ => |f n-r*n|)
    (fun _ _ => abs_nonneg _) (mem_range.2 (not_le.1 hn)))

/-- Mean cost of any finite family of gaps. Both the outlier logarithm and
the cost log N of a hole are retained. -/
theorem omission_gaps_mean {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {C : ℝ}
    (hC : ∃ K : ℝ, ∀ n : ℕ,
      (∑ j ∈ range n, ∑ i ∈ (Icc 1 (j+1)).filter (fun i => j+1 < a i),
        (Real.log (a i) + Real.log (j+1:ℕ))) ≤
      K*n + C * ∑ j ∈ range n, ((j:ℝ)+1))
    (S : Finset ℕ) (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m ∧ b m < m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) :
    (∑ m ∈ S, ((m:ℝ)-b m) / m.totient) ≤ C := by
  let A := ∑ m ∈ S, ((m:ℝ)-b m) / m.totient
  have hs (m : ℕ) (hm : m ∈ S) : 2 ≤ m := by have := hb m hm; omega
  have aux (δ : ℝ) (hδ : 0 < δ) : (1-δ) * A ≤ (1+δ)*C := by
    obtain ⟨R,hR,g,hg,hd⟩ := sieve_modulus S (fun m hm => lt_of_lt_of_le (by decide) (hs m hm)) hδ
    have : NeZero R := ⟨hR.ne'⟩
    let f (N : ℕ) := ∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => b m*N < m*x),
      if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0

    let cost (N : ℕ) := ∑ i ∈ (Icc 1 N).filter (fun i => N < a i),
      (Real.log (a i) + Real.log N)
    obtain ⟨K,hK⟩ := mean_transfer f cost (c:=1+δ) (r:=C) (by positivity)
      (sieve_block h₁ ha hs hmiss b (fun m hm => (hb m hm).1) hsep g hd hδ) hC
    exact gap_slope hs b hb g hg K _ hK
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const A)
    (((tendsto_const_nhds (x := (1:ℝ))).add ht).mul_const C)
    (eventually_mem_nhdsWithin.mono fun x hx => aux x hx)
  simpa using h

/-- The original pointwise log bound is a sufficient special case. -/
theorem omission_gaps {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {C : ℝ}
    (hC : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ (Icc 1 N).filter (fun i => N < a i), Real.log (a i)) ≤ C * N)
    (S : Finset ℕ) (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m ∧ b m < m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) :
    (∑ m ∈ S, ((m:ℝ)-b m) / m.totient) ≤ 2*C := by
  obtain ⟨K,hK⟩ := bound_all _ hC
  have h := sum_affine _ hK
  apply omission_gaps_mean h₁ ha _ S hmiss b hb hsep
  refine mean_transfer (fun N => ∑ i ∈ (Icc 1 N).filter (fun i => N < a i),
    (Real.log (a i) + Real.log N)) (fun N => ∑ i ∈ (Icc 1 N).filter (fun i => N < a i),
    Real.log (a i)) (c:=2) (r:=C) (by norm_num) ?_ ⟨K,h⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hl : Real.log N ≤ Real.log (a i) := Real.log_le_log (by positivity)
    (by exact_mod_cast (mem_filter.mp hi).2.le)
  linarith

/-- The singleton case. -/
theorem obstruction {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, 1 ≤ i → a i ≠ m)
    {c : ℝ} (hsmall : 2*c < ((m : ℝ)-1) / m.totient) :
    ∃ᶠ N : ℕ in atTop, c * N <
      ∑ i ∈ (Icc 1 N).filter (fun i => N < a i), Real.log (a i) := by
  by_contra h
  rw [not_frequently] at h
  have hC := h.mono fun _ hn => not_lt.1 hn
  have hg := omission_gaps h₁ ha hC {m} (by simpa using hmiss) (fun _ => 1)
    (by simpa using (show 1 < m from hm)) (by simp)
  exact hsmall.not_ge (by simpa using hg)

/-- Any set of omissions with neighboring ratios at least 2 has weight at most 4C. -/
theorem separated_omissions {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {C : ℝ}
    (hb : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ (Icc 1 N).filter (fun i => N < a i), Real.log (a i)) ≤ C * N)
    (S : Finset ℕ) (hs : ∀ m ∈ S, 2 ≤ m)
    (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → 2*m ≤ n) :
    (∑ m ∈ S, (m:ℝ) / m.totient) ≤ 4*C := by
  let b (m : ℕ) := m/2
  have hg := omission_gaps h₁ ha hb S hmiss b
    (fun m hm => by have := hs m hm; unfold b; omega)
    (fun m hm n hn hmn => by have := hsep m hm n hn hmn; unfold b; omega)
  have hl : (∑ m ∈ S, (m:ℝ)/m.totient) ≤ 2* (∑ m ∈ S, ((m:ℝ)-b m)/m.totient) := by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have h : 2*(b m : ℝ) ≤ m := by exact_mod_cast (show 2*b m ≤ m by unfold b; omega)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith only [hg,hl]

private lemma cofinite_of_bounded_gaps {a : ℕ → ℕ} {C : ℝ}
    (h : ∀ (S : Finset ℕ), (∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m) →
      ∀ b : ℕ → ℕ, (∀ m ∈ S, 0 < b m ∧ b m < m) →
        (∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) →
        (∑ m ∈ S, ((m:ℝ)-b m) / m.totient) ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m := by
  by_contra he
  rw [eventually_atTop] at he
  push Not at he
  have many (k : ℕ) : ∃ S : Finset ℕ, S.card = k ∧ (∀ m ∈ S, 2 ≤ m) ∧
      (∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m) ∧ (∀ m ∈ S, ∀ n ∈ S, m < n → 2*m ≤ n) := by
    induction k with
    | zero => exact ⟨∅,by simp⟩
    | succ k ih =>
      obtain ⟨S,hk,hs,hm,hsp⟩ := ih
      obtain ⟨y,hy,hmiss⟩ := he (2*S.sup id+2)
      have hle (m : ℕ) (hm : m ∈ S) : m ≤ S.sup id := le_sup (f := id) hm
      have hny : y ∉ S := fun h => by have := hle y h; omega
      refine ⟨insert y S,by rw [card_insert_of_notMem hny,hk],?_,?_,?_⟩
      · intro m hm
        rcases mem_insert.1 hm with rfl | h
        · omega
        · exact hs m h
      · intro m hm'
        rcases mem_insert.1 hm' with rfl | h
        · exact hmiss
        · exact hm m h
      · intro m hm' n hn hmn
        rcases mem_insert.1 hm' with rfl | h
        · have := hle n (mem_of_mem_insert_of_ne hn hmn.ne')
          omega
        rcases mem_insert.1 hn with rfl | h'
        · have := hle m h
          omega
        exact hsp m h n h' hmn

  obtain ⟨k,hk⟩ := exists_nat_gt (2*C)
  obtain ⟨S,hcard,hs,hmiss,hsep⟩ := many k
  let b (m : ℕ) := m/2
  have hg := h S hmiss b
    (fun m hm => by have := hs m hm; unfold b; omega)
    (fun m hm n hn hmn => by have := hsep m hm n hn hmn; unfold b; omega)
  refine (not_le_of_gt hk) (le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)))
  rw [← hcard,show (S.card:ℝ) = ∑ _m ∈ S, (1:ℝ) by simp,mul_sum]
  apply sum_le_sum
  intro m hm
  have hm' := hs m hm
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  rw [← mul_div_assoc,le_div_iff₀ ht,one_mul]
  have ht' : (m.totient:ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hhalf : 2*(b m : ℝ) ≤ m := by exact_mod_cast (show 2*b m ≤ m by unfold b; omega)
  linarith

/-- Any finite linear bound suffices for the image to contain every sufficiently
large positive integer. -/
theorem cofinite_of_linear_bound {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {C : ℝ}
    (hb : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ (Icc 1 N).filter (fun i => N < a i), Real.log (a i)) ≤ C * N) :
    ∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m := by
  exact cofinite_of_bounded_gaps (omission_gaps h₁ ha hb)

/-- The single progression estimate is also independent of the greedy sequence. -/
theorem weighted_progression (m : ℕ) (hm : 2 ≤ m) (c : ℝ)
    (hc : c < ((m : ℝ) - 1) / m.totient) :
    ∃ᶠ N : ℕ in atTop, c * N <
      ∑ p ∈ (Ioc N (m*N+m)).filter (fun p => p.Prime ∧ p % m = 1), Real.log p := by
  by_contra h
  rw [not_frequently] at h
  obtain ⟨C,hC⟩ := bound_all _ (h.mono fun _ hn => not_lt.1 hn)
  let S : Finset ℕ := {m}
  let g : ℕ → Finset (ZMod 1) := fun _ => univ
  have hu (z : ZMod 1) : IsUnit z := by
    rw [show z = 1 from Subsingleton.elim _ _]; exact isUnit_one
  have hl := gap_slope (δ := 0) (S := S) (fun a ha => (mem_singleton.mp ha).symm ▸ hm)
    (fun _ => 1) (by simpa [S] using (show 1 < m from hm)) g
    (fun a _ => ⟨Nat.coprime_one_right _, by simp [g], fun _ _ => hu _⟩) C c
  apply hc.not_ge
  suffices (1-0:ℝ) * (∑ a ∈ S, ((a:ℝ)-(↑(1:ℕ):ℝ)) / a.totient) ≤ c by simpa [S] using this
  apply hl
  apply sum_affine (fun N => ∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => 1*N < m*x),
    if (m*x+1).Prime ∧ (x:ZMod 1) ∈ g m then Real.log (m*x+1 : ℕ) else 0)
  intro N
  apply le_trans _ (hC N)
  let p (x : ℕ) := m*x+1
  let T := (range (N+1)).filter (fun x => N < m*x ∧ (m*x+1).Prime)
  have hin : Function.Injective p :=
    fun _ _ h => Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel h)
  have he : (∑ x ∈ (range (N+1)).filter (fun x => 1*N < m*x),
      if (m*x+1).Prime ∧ (x:ZMod 1) ∈ g m then Real.log (m*x+1 : ℕ) else 0) =
      ∑ u ∈ T.image p, Real.log u := by
    rw [sum_image hin.injOn]
    simp only [T,p,g,mem_univ,and_true,one_mul,sum_filter,ite_and]
  rw [sum_singleton, he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u h
    obtain ⟨x,hx,rfl⟩ := mem_image.1 h
    obtain ⟨hxN,hNx,hp⟩ := mem_filter.1 hx
    have hxm := Nat.mul_le_mul_left m (Nat.le_of_lt_succ (mem_range.1 hxN))
    unfold p
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩,hp,
      by simp [Nat.mod_eq_of_lt (show 1 < m from hm)]⟩
  · intro u hu _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hu).2.1.pos)

private lemma multiples_of_cofinite {a : ℕ → ℕ}
    (he : ∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m) :
    ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, 0 < m → L ∣ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  exact ⟨N+1,Nat.succ_pos _,fun m hm hd => hN m ((Nat.le_succ N).trans (Nat.le_of_dvd hm hd))⟩

theorem progression_in_image_of_bound {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {C : ℝ}
    (hb : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ (Icc 1 N).filter (fun i => N < a i), Real.log (a i)) ≤ C * N) :
    ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, 0 < m → L ∣ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m :=
  multiples_of_cofinite (cofinite_of_linear_bound h₁ ha hb)

/-- Dirichlet's reciprocal-prime divergence in the class 1 mod q, without a
logarithm in the numerator. The normalized von Mangoldt series is dominated
on the primes by the hypothetical summable majorant 1/p. -/
theorem progression_reciprocals {q : ℕ} (hq : 2 ≤ q) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n%q = 1 then (1:ℝ)/n else 0) := by
  intro hsum
  have : NeZero q := ⟨by omega⟩
  let a : ZMod q := 1
  let g (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n:ℝ)
  let h (n : ℕ) := if n.Prime ∧ n%q = 1 then (1:ℝ)/n else 0
  let F (s : ℝ) (n : ℕ) := (s-1) * (residueClass a n / (n:ℝ)^s)
  have near : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioc (1:ℝ) 2 := Ioc_mem_nhdsGT one_lt_two
  have hg : Summable g := summable_residueClass_non_primes_div a
  have hh : Summable h := hsum
  have bound : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ n, ‖F s n‖ ≤ h n + g n := by
    filter_upwards [near] with s hs n
    have hs₀ := sub_pos.mpr hs.1
    have hs₁ : s - 1 ≤ 1 := by linarith [hs.2]
    have hf : 0 ≤ F s n :=
      mul_nonneg hs₀.le (div_nonneg (residueClass_nonneg _ _) (by positivity))
    rw [Real.norm_of_nonneg hf]
    by_cases hn : n = 0
    · simp [F,h,g,hn]
    have hn₀ : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : (0:ℝ) < (n:ℝ)^s := by positivity
    by_cases hp : n.Prime
    · have he : (n : ZMod q) = a ↔ n % q = 1 := by
        simpa only [a, Nat.cast_one, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < q by omega)]
          using ZMod.natCast_eq_natCast_iff n 1 q
      by_cases hm : n % q = 1
      · simp only [F,h,g,hp,hm,and_self,if_true,zero_div,add_zero]
        have hm' : residueClass a n = Real.log n := by
          simp [residueClass, Set.indicator, he.mpr hm, vonMangoldt_apply_prime hp]
        rw [hm', ← mul_div_assoc, div_le_div_iff₀ hpow hn₀, one_mul]
        have he' := Real.add_one_le_exp (Real.log n * (s-1))
        rw [← Real.rpow_def_of_pos hn₀, Real.rpow_sub hn₀, Real.rpow_one] at he'
        rw [← le_div_iff₀ hn₀]
        linarith
      · simp [F,h,g,hp,hm,residueClass,Set.indicator,he]
    simp only [F,h,g,hp,false_and,if_false,zero_add]
    apply le_trans (mul_le_of_le_one_left
      (div_nonneg (residueClass_nonneg _ _) hpow.le) hs₁)
    exact div_le_div_of_nonneg_left (residueClass_nonneg _ _) hn₀
      (by simpa using (Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ n by exact_mod_cast Nat.pos_of_ne_zero hn) hs.1.le))
  have point (n : ℕ) : Tendsto (fun s : ℝ => F s n) (𝓝[>] 1) (𝓝 (0:ℝ)) := by
    by_cases hn : n = 0
    · simp [F, hn]
    have hn₀ : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have ht : ContinuousAt (fun s : ℝ => F s n) 1 := by
      unfold F
      exact (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (Real.continuousAt_const_rpow hn₀.ne') (by positivity))
    simpa only [show F 1 n = 0 by simp [F]] using ht.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have ht := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0:ℝ))
    (hh.add hg) point bound
  obtain ⟨B,hB⟩ := LSeries_residueClass_lower_bound (show IsUnit a from isUnit_one)
  have hi : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using t.sub_const 1
  have lim : (q.totient:ℝ)⁻¹ ≤ 0 := by
    have hd := ht.add (hi.const_mul B)
    simp only [tsum_zero, mul_zero, add_zero] at hd
    refine ge_of_tendsto hd (near.mono fun s hs => ?_)
    have he := (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp (hB hs))
    unfold F
    rw [tsum_mul_left]
    linarith only [he]
  have hpos : (0:ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  exact (inv_pos.mpr hpos).not_ge lim

/-- An omitted m and a full progression force a divergent reciprocal sum
of values that arrive only after a term larger than m times their size.
Even restricting the values to any chosen multiples does not help. -/
theorem late_multiples {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {L : ℕ} (hL : 0 < L) (hall : ∀ x : ℕ, 0 < x → L ∣ x → ∃ i, 1 ≤ i ∧ a i = x)
    {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, 1 ≤ i → a i ≠ m)
    {k : ℕ} (hk : k ≤ m) {r : ℕ} (hr : 0 < r) :
    ¬ Summable (fun x : {x : ℕ // r ∣ x ∧
      ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ a i = x ∧ k*x < a j} => (1:ℝ) / (x:ℕ)) := by
  intro hsum
  have hpos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
    rcases i with _ | i
    · omega
    by_cases h : i = 0
    · simp [h,h₁]
    exact (ha i (by omega)).1.1
  obtain ⟨B,hB⟩ := large_successor a (greedy_injective a ha) m
  let q := m*(L*r)
  have hq : 2 ≤ q := hm.trans (Nat.le_mul_of_pos_right m (by positivity))
  let P := {p : ℕ | p.Prime ∧ p % q = 1 ∧ m*B+1 < p}
  let X := {x : ℕ | r ∣ x ∧ ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ a i = x ∧ k*x < a j}
  have info (p : P) :
      (p:ℕ)/m ∈ X ∧ (p:ℕ) = m*((p:ℕ)/m)+1 ∧ 0 < (p:ℕ)/m := by
    obtain ⟨hp,hres,hle⟩ := p.property
    let t := L*r*((p:ℕ)/q)
    have he : (p:ℕ) = m*t+1 := by
      have h := Nat.mod_add_div (p:ℕ) q
      rw [hres, add_comm] at h
      dsimp only [t]
      rw [← mul_assoc m]
      exact h.symm
    have hd : (p:ℕ)/m = t := by
      rw [he,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (show 1 < m by omega),add_zero]
    have ht : B < t := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    have ht₀ : 0 < t := by omega
    rw [hd]
    refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, ?_⟩,he,ht₀⟩
    obtain ⟨i,hi,hia⟩ := hall t ht₀ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    by_contra! hnone
    have hel : Eligible a i m := by
      refine ⟨by omega, fun j hj hj' => ⟨(hmiss j hj).symm, ?_⟩⟩
      rw [hia, ← he]
      apply hp.coprime_iff_not_dvd.mpr
      intro hdiv
      have hle' := Nat.le_of_dvd (hpos j hj) hdiv
      have hj'' : j < i := by
        rcases hj'.eq_or_lt with e | h
        · have := Nat.le_mul_of_pos_left t (show 0 < m by omega)
          rw [e,hia] at hle'
          omega
        · exact h
      have hkt := Nat.mul_le_mul_right t hk
      exact (not_le_of_gt (show k*t < a j by omega)) (hnone i j hj hj'' hia)
    exact (not_le_of_gt (hB i (by omega))) ((ha i hi).2 hel)
  let f (p : P) : X := ⟨(p:ℕ)/m, (info p).1⟩
  have hinj : Function.Injective f := by
    intro p u heq
    have e : (p:ℕ)/m = (u:ℕ)/m := congrArg Subtype.val heq
    exact Subtype.ext ((info p).2.1.trans
      ((congrArg (fun t => m*t+1) e).trans (info u).2.1.symm))
  have hsmall : Summable (fun p : P => (1:ℝ)/(p:ℕ)) := by
    apply (hsum.comp_injective hinj).of_nonneg_of_le (fun p => by positivity)
    intro p
    apply one_div_le_one_div_of_le
    · exact_mod_cast (info p).2.2
    · exact_mod_cast (Nat.div_le_self (p:ℕ) m)
  apply progression_reciprocals hq
  have hs := (summable_subtype_iff_indicator (s := P) (f := fun p : ℕ => (1:ℝ)/p)).mp hsmall
  apply hs.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (m*B+1)] with p hp
  simp only [P, Set.indicator, Set.mem_ofPred_eq, hp, and_true]
  split <;> simp

/-- If a linear tail bound holds, any missing value forces a divergent
reciprocal sum of late arrivals, in every set of positive multiples. -/
theorem drop_obstruction {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {C : ℝ}
    (hb : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ (Icc 1 N).filter (fun i => N < a i), Real.log (a i)) ≤ C * N)
    {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, 1 ≤ i → a i ≠ m)
    {r : ℕ} (hr : 0 < r) :
    ¬ Summable (fun x : {x : ℕ // r ∣ x ∧
      ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ a i = x ∧ m*x < a j} => (1:ℝ) / (x:ℕ)) := by
  obtain ⟨L,hL,hall⟩ := progression_in_image_of_bound h₁ ha hb
  exact late_multiples h₁ ha hL hall hm hmiss le_rfl hr

/-- The gap bound in terms of the number of holes alone.
Any eventually valid polynomial exponent can be used here. -/
theorem omission_gaps_holes {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {d : ℕ} (hd : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Icc 1 N, a i ≤ N^d)
    {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n, (((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card:ℝ) * Real.log (j+1:ℕ)) ≤
      C * ∑ j ∈ range n, ((j:ℝ)+1))
    (S : Finset ℕ) (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m ∧ b m < m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) :
    (∑ m ∈ S, ((m:ℝ)-b m) / m.totient) ≤ ((d:ℝ)+1)*C := by

  let H (N : ℕ) := (((Icc 1 N) \ ((Icc 1 N).image a)).card:ℝ) * Real.log N
  let T (N : ℕ) := (Icc 1 N).filter (fun i => N < a i)
  let cost (N : ℕ) := ∑ i ∈ T N, (Real.log (a i) + Real.log N)
  apply omission_gaps_mean h₁ ha _ S hmiss b hb hsep
  refine mean_transfer cost H (c:=(d:ℝ)+1) (r:=C) (by positivity) ?_ (mean_affine H hC)
  filter_upwards [hd,eventually_ge_atTop 1] with N hN hN1
  unfold H cost T
  rw [holes_eq_outliers ha h₁,← nsmul_eq_mul,← sum_const,mul_sum]
  apply sum_le_sum
  intro i hi
  have hpos : 0 < a i := lt_trans (by omega : 0 < N) (mem_filter.mp hi).2
  have hl : Real.log (a i) ≤ Real.log ((N:ℝ)^d) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hN i (mem_filter.mp hi).1)
  rw [Real.log_pow] at hl
  linarith

/-- A fixed positive lower bound on the mean number of holes, on infinitely
many scales, whenever there is a permanent omission. -/
theorem holes_obstruction {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {d : ℕ} (hd : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Icc 1 N, a i ≤ N^d)
    {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, 1 ≤ i → a i ≠ m)
    {c : ℝ} (hc : ((d:ℝ)+1)*c < ((m:ℝ)-1)/m.totient) :
    ∃ᶠ n : ℕ in atTop, c * (∑ j ∈ range n, ((j:ℝ)+1)) <
      ∑ j ∈ range n, (((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card:ℝ) * Real.log (j+1:ℕ) := by
  by_contra h
  rw [not_frequently] at h
  have hg := omission_gaps_holes h₁ ha hd (C:=c) (h.mono fun _ hn => not_lt.1 hn)
    {m} (by simpa using hmiss) (fun _ => 1) (by simpa using (show 1 < m from hm)) (by simp)
  exact hc.not_ge (by simpa using hg)

/-- The area under the graph of the hole count equals the total positive
displacement when values are capped at n+1. -/
theorem displacement_identity {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) (n : ℕ) :
    (∑ j ∈ range n, ((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card) =
    ∑ i ∈ Icc 1 n, (min (a i) (n+1) - i) := by
  let f (i j : ℕ) := if i ≤ j+1 ∧ j+1 < a i then 1 else 0
  have row (j : ℕ) (hj : j ∈ range n) :
      ((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card = ∑ i ∈ Icc 1 n, f i j := by
    rw [holes_eq_outliers ha h₁]
    have he : ((Icc 1 (j+1)).filter (fun i => j+1 < a i)) =
        (Icc 1 n).filter (fun i => i ≤ j+1 ∧ j+1 < a i) := by
      refine Finset.ext fun i => ?_
      simp only [mem_filter,mem_Icc]
      have := mem_range.mp hj
      omega
    rw [he]
    simp [f]
  have col (i : ℕ) (hi : i ∈ Icc 1 n) :
      (∑ j ∈ range n, f i j) = min (a i) (n+1) - i := by
    have he : (range n).filter (fun j => i ≤ j+1 ∧ j+1 < a i) =
        Ico (i-1) (min (a i) (n+1) - 1) := by
      refine Finset.ext fun j => ?_
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    have := (mem_Icc.mp hi).1
    simp only [f,← sum_filter,he,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
    omega
  rw [sum_congr rfl row,sum_comm]
  exact sum_congr rfl col

private lemma log_area_bound (a : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n, (((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card:ℝ) * Real.log (j+1:ℕ)) ≤
    (∑ j ∈ range n, (((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card:ℝ)) * Real.log n := by
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj))

private lemma triangular_real (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1)) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_add,Nat.cast_one]
    ring

/-- Any omitted value forces large aggregate positive displacement on
infinitely many scales, even after capping the values at the cutoff. -/
theorem displacement_obstruction :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℕ → ℕ, a 1 = 1 →
      (∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) →
      (∃ m : ℕ, 0 < m ∧ ∀ i, 1 ≤ i → a i ≠ m) →
      ∃ᶠ n : ℕ in atTop, ε * (n:ℝ)^2 <
        ((∑ i ∈ Icc 1 n, (min (a i) (n+1) - i) : ℕ) : ℝ) * Real.log n := by
  obtain ⟨d,_,hd⟩ := uniform_exponent
  let c := 1/(2*((d:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/2,by positivity,?_⟩
  rintro a h₁ ha ⟨m,hm,hmiss⟩
  have hm' : 2 ≤ m := by have := hmiss 1 le_rfl; omega
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hr : 1 ≤ ((m:ℝ)-1)/m.totient := by
    rw [le_div_iff₀ ht,one_mul,le_sub_iff_add_le]
    exact_mod_cast (show m.totient + 1 ≤ m from Nat.totient_lt m hm')
  have hc' : ((d:ℝ)+1)*c < 1 := by unfold c; field_simp; linarith
  refine (holes_obstruction h₁ ha (hd a h₁ ha) hm' hmiss (hc'.trans_le hr)).mono ?_
  intro n hn
  rw [← displacement_identity h₁ ha,Nat.cast_sum]
  rw [triangular_real] at hn
  exact lt_of_le_of_lt (by nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) n)] :
    c/2*(n:ℝ)^2 ≤ c*((n:ℝ)*(n+1)/2)) (hn.trans_le (log_area_bound a n))

/-- A quadratic bound for the cumulative log-weighted hole count forces
every sufficiently large integer to occur in the sequence. -/
theorem cofinite_of_mean_holes {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1)))
    {C : ℝ} (hC : ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n, (((Icc 1 (j+1)) \ ((Icc 1 (j+1)).image a)).card:ℝ) * Real.log (j+1:ℕ)) ≤
      C * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨d,_,hd⟩ := uniform_exponent
  exact cofinite_of_bounded_gaps (omission_gaps_holes h₁ ha (hd a h₁ ha) hC)

/-- Watch an arbitrary prefix t of the greedy sequence. Compare it with the
first N multiples of k. A surviving prime p=s*x+1, where s/k is omitted,
either occurs as a prime factor of the prefix or forces k*x to be absent. -/
private lemma progression_block {a : ℕ → ℕ} {R : ℕ} {S : Finset ℕ}
    (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    (hs : ∀ m ∈ S, 2 ≤ m)
    {k : ℕ} (hk : 0 < k)
    (hmiss : ∀ m ∈ S, ∃ u : ℕ, 1 < u ∧ m = u*k ∧ ∀ i, 1 ≤ i → a i ≠ u)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, k ≤ b m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n)
    (g : ℕ → Finset (ZMod R))
    (hd : ∀ m ∈ S, ∀ n ∈ S, ∀ r ∈ g m, r ∈ g n → m=n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ,

      let I := Icc 1 t
      let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
      let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
      (∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => b m*N < m*x),
        if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0) ≤
        (1+δ) * (((U.card+V.card:ℕ):ℝ) * Real.log N) := by
  have hpos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
    rcases i with _ | i
    · omega
    by_cases h : i = 0
    · simp [h, h₁]
    exact (ha i (by omega)).1.1
  obtain ⟨B,hB⟩ := large_successor a (greedy_injective a ha) (S.sup id)
  let M := S.sup id + 1
  have hM : 0 < M := Nat.succ_pos _
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (S.sup id * B), eventually_ge_atTop 1,
    ht.eventually_ge_atTop (Real.log ((M+M:ℕ):ℝ) / δ)] with N hN hn hlog
  intro t I U V
  let p := fun z : ℕ × ℕ => z.1*z.2+1
  let D := (S ×ˢ range (N+1)).filter (fun z =>
      b z.1*N < z.1*z.2 ∧ (p z).Prime ∧ (z.2:ZMod R) ∈ g z.1)
  let P := D.image p
  have he : (∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => b m*N < m*x),
        if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0) =
      ∑ u ∈ P, Real.log u := by
    have hj : Set.InjOn p (↑D : Set (ℕ × ℕ)) :=
      (disjoint_blocks hs b hsep N).mono (fun z hz =>
        mem_filter.2 ⟨(mem_filter.1 hz).1,(mem_filter.1 hz).2.1⟩)
    unfold P D
    rw [sum_image hj,sum_filter,sum_product]
    apply sum_congr rfl
    intro m hm
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    simp only [p,ite_and]
  rw [he]
  let L := Real.log ((M*N+M : ℕ) : ℝ)
  have hP (u : ℕ) (hu : u ∈ P) : Nat.Prime u := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hz).2.2.1
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M*N+M by omega))
  have hlogP (u : ℕ) (hu : u ∈ P) : Real.log u ≤ L := by
    apply Real.log_le_log (by exact_mod_cast (hP u hu).pos)
    obtain ⟨⟨m,x⟩,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hm,hx⟩ := mem_product.mp (mem_filter.mp hz).1
    have hle : m ≤ M := (le_sup (f := id) hm).trans (Nat.le_succ _)
    exact_mod_cast Nat.add_le_add (Nat.mul_le_mul hle (Nat.le_of_lt_succ (mem_range.1 hx))) hM
  have hma : M*N + M ≤ (M+M)*N := by
    rw [Nat.add_mul M M N]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
  have hl : L ≤ (1+δ) * Real.log N := by
    calc
      L ≤ Real.log (((M+M:ℕ):ℝ) * N) := Real.log_le_log
        (by exact_mod_cast (show 0 < M*N+M by omega)) (by exact_mod_cast hma)
      _ = Real.log ((M+M:ℕ):ℝ) + Real.log N :=
        Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by linarith only [(div_le_iff₀ hδ).mp hlog]

  have hcart : (P \ V).card ≤ U.card := by
    have heq : P \ V = (D.filter fun z => p z ∉ V).image p := by
      rw [← filter_image (p := fun u => u ∉ V)]
      exact Finset.ext fun u => by simp [P]
    rw [heq]
    refine card_image_le.trans (card_le_card_of_injOn Prod.snd ?_ ?_)
    · rintro ⟨m,x⟩ hx
      simp only [mem_coe,mem_filter,mem_product,mem_range,p,D] at hx
      obtain ⟨⟨⟨hm,hxn⟩,hx,hp,_⟩,hnd⟩ := hx
      have hle : m ≤ S.sup id := le_sup (f := id) hm
      have hxN := (Nat.mul_le_mul_right N (hb m hm)).trans_lt hx
      have hxb : B < x := by
        by_contra! h
        exact (not_le_of_gt ((Nat.le_mul_of_pos_left N hk).trans_lt hxN))
          ((Nat.mul_le_mul hle h).trans hN)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨show 1 ≤ x by omega,Nat.le_of_lt_succ hxn⟩,?_⟩
      intro hmem
      obtain ⟨i,hiI,hiq⟩ := mem_image.mp hmem
      obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hiI
      change a i = k*x at hiq
      obtain ⟨u,hu,he,hmu⟩ := hmiss m hm
      have hu' : u ≤ m := he.symm ▸ Nat.le_mul_of_pos_right u hk
      have hel : Eligible a i u := by
        refine ⟨by omega, fun j hj hj' => ⟨(hmu j hj).symm, ?_⟩⟩
        rw [hiq,← mul_assoc,← he]
        apply hp.coprime_iff_not_dvd.mpr
        intro h
        exact hnd (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hj,hj'.trans hi₂⟩,
          Nat.mem_primeFactors.mpr ⟨hp,h,(hpos j hj).ne'⟩⟩,hxN.trans (Nat.lt_succ_self _),by
            rw [Nat.add_sub_cancel,he]
            exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩)
      have hbig : B < a i := hiq.symm ▸ hxb.trans_le (Nat.le_mul_of_pos_left x hk)
      exact (not_le_of_gt (hB i hbig)) (((ha i hi₁).2 hel).trans (hu'.trans hle))
    · rintro ⟨m,x⟩ hx ⟨n,y⟩ hy hxy
      change x = y at hxy
      subst y
      simp only [mem_coe,mem_filter,mem_product,D] at hx hy
      exact Prod.ext (hd m hx.1.1.1 n hy.1.1.1 _ hx.1.2.2.2 hy.1.2.2.2) rfl
  have hc : P.card ≤ U.card + V.card := by
    have he' := card_sdiff_add_card_inter P V
    have hi : (P ∩ V).card ≤ V.card := card_le_card inter_subset_right
    omega
  have hw := sum_le_card_nsmul P (fun u => Real.log u) L hlogP
  rw [nsmul_eq_mul] at hw
  refine hw.trans ?_
  rw [mul_left_comm (1+δ)]
  exact mul_le_mul (by exact_mod_cast hc) hl hL (by positivity)

/-- The scaled slopes are u*k where u is permanently missing. T is an
arbitrary prefix length at each N. Its two costs are the absent multiples of
k and the distinct prime factors p of the prefix with p > k*N and k ∣ p-1. -/
theorem progression_gaps {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {k : ℕ} (hk : 0 < k) {T : ℕ → ℕ} {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
       ((U.card+V.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1))
    (S : Finset ℕ)
    (hmiss : ∀ m ∈ S, ∃ u : ℕ, 1 < u ∧ m = u*k ∧ ∀ i, 1 ≤ i → a i ≠ u)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, k ≤ b m ∧ b m < m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) :
    (∑ m ∈ S, ((m:ℝ)-b m) / m.totient) ≤ C := by
  let A := ∑ m ∈ S, ((m:ℝ)-b m) / m.totient
  have hs (m : ℕ) (hm : m ∈ S) : 2 ≤ m := by have := hb m hm; omega
  have aux (δ : ℝ) (hδ : 0 < δ) : (1-δ) * A ≤ (1+δ)*C := by
    obtain ⟨R,hR,g,hg,hd⟩ := sieve_modulus S (fun m hm => lt_of_lt_of_le (by decide) (hs m hm)) hδ
    have : NeZero R := ⟨hR.ne'⟩
    let f (N : ℕ) := ∑ m ∈ S, ∑ x ∈ (range (N+1)).filter (fun x => b m*N < m*x),
      if (m*x+1).Prime ∧ (x:ZMod R) ∈ g m then Real.log (m*x+1 : ℕ) else 0

    let cost (N : ℕ) :=
      let I := Icc 1 (T N)
      let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
      let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
      ((U.card+V.card:ℕ):ℝ) * Real.log N
    have hcost := mean_affine cost (r:=C) hC
    obtain ⟨K,hK⟩ := mean_transfer f cost (c:=1+δ) (r:=C) (by positivity)
      ((progression_block h₁ ha hs hk hmiss b (fun m hm => (hb m hm).1)
        hsep g hd hδ).mono fun N hN => hN (T N)) hcost
    exact gap_slope hs b (fun m hm => ⟨hk.trans_le (hb m hm).1,(hb m hm).2⟩) g hg K _ hK
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const A)
    (((tendsto_const_nhds (x := (1:ℝ))).add ht).mul_const C)
    (eventually_mem_nhdsWithin.mono fun x hx => aux x hx)
  simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a110074.R1.lean#L133-L143 (via LTS Wiki)
private theorem totient_mul_le (b a : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    by_cases h : p ∣ a*b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      gcongr
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le ..) ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-392622.lean#L101-L147 (via LTS Wiki)
private lemma exists_large_totient_ratio (A : ℝ) (hA : 0 < A) :
    ∃ B : ℕ, 3 ≤ B ∧ A * (B.totient : ℝ) < (B : ℝ) := by
  classical
  have hdiv : ∃ N : ℕ, Real.log A <
      ∑ p ∈ (range N).filter Nat.Prime, (p : ℝ)⁻¹ := by
    by_contra! h
    apply not_summable_one_div_on_primes
    refine summable_of_sum_range_le (c := Real.log A) (fun n => Set.indicator_nonneg (fun p _ => by positivity) n)
      (fun N => ?_)
    simpa [sum_filter, Set.indicator_apply, one_div] using h N
  obtain ⟨N, hN⟩ := hdiv
  let L := max N 3
  let B := primorial L
  have hB : 0 < (B : ℝ) := by exact_mod_cast primorial_pos L
  have hsum : Real.log A < ∑ p ∈ Nat.primesLE L, (p : ℝ)⁻¹ := by
    refine hN.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    obtain ⟨hpN, hpp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_lt (mem_range.mp hpN)).trans (le_max_left _ _), hpp⟩
  have hprod :
      (∏ p ∈ Nat.primesLE L, (1 - (p : ℝ)⁻¹)) ≤
        Real.exp (-(∑ p ∈ Nat.primesLE L, (p : ℝ)⁻¹)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
    · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
  have hsmall : (∏ p ∈ Nat.primesLE L, (1 - (p : ℝ)⁻¹)) < A⁻¹ := by
    refine hprod.trans_lt ?_
    rw [← Real.exp_log hA, ← Real.exp_neg, Real.exp_lt_exp]
    linarith
  have hφ := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors B)
  push_cast at hφ
  change (B.totient : ℝ) = (B : ℝ) * ∏ p ∈ (primorial L).primeFactors, (1 - (p : ℝ)⁻¹)
    at hφ
  rw [primeFactors_primorial] at hφ
  refine ⟨B, ?_, ?_⟩
  · have hb := primorial_mono (le_max_right N (3 : ℕ))
    change 3 ≤ primorial (max N 3)
    norm_num [show primorial 3 = 6 by decide] at hb
    omega
  · rw [hφ, mul_left_comm]
    apply mul_lt_of_lt_one_right hB
    have hh := (lt_div_iff₀ hA).mp (show (∏ p ∈ Nat.primesLE L, (1 - (p : ℝ)⁻¹)) < 1 / A by
      rw [one_div]
      exact hsmall)
    simpa only [mul_comm] using hh

/-- An arbitrary positive multiplier k and an arbitrary observation time T(N)
suffice to control all the gaps in the original set of omissions. -/
theorem amplified_gaps {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {k : ℕ} (hk : 0 < k) {T : ℕ → ℕ} {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
       ((U.card+V.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1))
    (S : Finset ℕ) (hmiss : ∀ m ∈ S, ∀ i, 1 ≤ i → a i ≠ m)
    (b : ℕ → ℕ) (hb : ∀ m ∈ S, 0 < b m ∧ b m < m)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m < n → m ≤ b n) :
    (∑ m ∈ S, ((m:ℝ)-b m)*k / (m*k).totient) ≤ C := by

  let f (m : ℕ) := m*k
  let c (s : ℕ) := b (s/k)*k
  have hf : Function.Injective f := fun _ _ h => Nat.mul_right_cancel hk h
  have he (m : ℕ) : c (f m) = b m*k := by simp [c,f,Nat.mul_div_cancel _ hk]
  have hmiss' (s : ℕ) (hs : s ∈ S.image f) :
      ∃ u : ℕ, 1 < u ∧ s = u*k ∧ ∀ i, 1 ≤ i → a i ≠ u := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    have hh := hb u hu
    exact ⟨u,by omega,rfl,hmiss u hu⟩
  have hc (s : ℕ) (hs : s ∈ S.image f) : k ≤ c s ∧ c s < s := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    rw [he]
    exact ⟨Nat.le_mul_of_pos_left _ (hb u hu).1,Nat.mul_lt_mul_of_pos_right (hb u hu).2 hk⟩
  have hc' (s : ℕ) (hs : s ∈ S.image f) (t : ℕ) (ht : t ∈ S.image f) (hlt : s < t) :
      s ≤ c t := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    rw [he]
    have huv : u < v := lt_of_not_ge fun h => hlt.not_ge (Nat.mul_le_mul_right k h)
    exact Nat.mul_le_mul_right _ (hsep _ hu _ hv huv)
  have hh := progression_gaps h₁ ha hk (T:=T) hC (S.image f) hmiss' c hc hc'
  rw [sum_image hf.injOn] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro m _
  rw [he]
  simp only [f,Nat.cast_mul,sub_mul]

theorem cofinite_of_progression {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {k : ℕ} (hk : 0 < k) {T : ℕ → ℕ} {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
       ((U.card+V.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m := by
  apply cofinite_of_bounded_gaps (C:=C)
  intro S hmiss b hb hsep
  refine le_trans ?_ (amplified_gaps h₁ ha hk (T:=T) hC S hmiss b hb hsep)
  apply sum_le_sum
  intro m hm
  have hmb := hb m hm
  have hmp : 0 < m := by omega
  have ht : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hmp
  have htk : 0 < ((m*k).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hmp hk)
  have hbound : ((m*k).totient:ℝ) ≤ (k:ℝ)*m.totient := by
    exact_mod_cast (show (m*k).totient ≤ k*m.totient by rw [mul_comm m]; exact totient_mul_le _ _)
  rw [div_le_div_iff₀ ht htk,mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr (by exact_mod_cast hmb.2.le))

/-- Every omitted m forces a cost of at least one and at least
k/(2*φ(k)), regardless of the choice of prefix. -/
theorem progression_lower_bound {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {k : ℕ} (hk : 0 < k) {T : ℕ → ℕ} {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
       ((U.card+V.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1))
    {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, 1 ≤ i → a i ≠ m) :
    1 ≤ C ∧ (k:ℝ) ≤ 2*C*k.totient := by
  have hh := amplified_gaps h₁ ha hk (T:=T) hC {m} (by simpa using hmiss)
    (fun _ => 1) (by simpa using (show 1 < m from hm)) (by simp)
  simp only [sum_singleton,Nat.cast_one] at hh
  have hmp : 0 < m := by omega
  have ht : 0 < ((m*k).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hmp hk)
  have h1 : 1 ≤ ((m:ℝ)-1)*k / (m*k).totient := by
    rw [le_div_iff₀ ht,one_mul,mul_comm _ (k:ℝ)]
    have h0 : ((m*k).totient:ℝ) ≤ (k:ℝ)*m.totient := by
      exact_mod_cast (show (m*k).totient ≤ k*m.totient by rw [mul_comm m]; exact totient_mul_le _ _)
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [le_sub_iff_add_le]
    exact_mod_cast (show m.totient+1 ≤ m from Nat.totient_lt m hm)
  have hC' := h1.trans hh
  have hmk : ((m*k).totient:ℝ) ≤ (m:ℝ)*k.totient := by exact_mod_cast totient_mul_le k m
  have h2 := ((div_le_iff₀ ht).mp hh).trans (mul_le_mul_of_nonneg_left hmk (by linarith))
  refine ⟨hC',le_of_mul_le_mul_left ?_ (show (0:ℝ) < m by positivity)⟩
  have h3 : (2:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith only [h2,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) k)]

/-- Given any cost threshold, choose a multiplier before the history is
specified. An omission forces the threshold to be exceeded on infinitely
many scales, simultaneously for all choices of observation times. -/
theorem unavoidable_progression (C : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ a : ℕ → ℕ, a 1 = 1 →
      (∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1))) →
      (∃ m : ℕ, 0 < m ∧ ∀ i, 1 ≤ i → a i ≠ m) →
      ∃ᶠ n : ℕ in atTop, ∀ T : ℕ → ℕ, C * (∑ j ∈ range n, ((j:ℝ)+1)) <
        (∑ j ∈ range n,
          (let N := j+1
           let I := Icc 1 (T N)
           let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
           let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
           ((U.card+V.card:ℕ):ℝ) * Real.log N)) := by
  classical
  obtain ⟨k,hk,hr⟩ := exists_large_totient_ratio (2*|C|+1) (by positivity)
  have hk0 : 0 < k := by omega
  refine ⟨k,hk0,?_⟩
  rintro a h₁ ha ⟨m,hm,hmiss⟩
  have hm' : 2 ≤ m := by have := hmiss 1 le_rfl; omega
  let D (N t : ℕ) :=
    let I := Icc 1 t
    let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
    let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
    U.card + V.card
  have best (N : ℕ) : ∃ t : ℕ, ∀ u : ℕ, D N t ≤ D N u := by
    have h : ∃ c, ∃ t, D N t = c := ⟨D N 0,0,rfl⟩
    obtain ⟨t,ht⟩ := Nat.find_spec h
    exact ⟨t,fun u => ht.le.trans (Nat.find_min' h ⟨u,rfl⟩)⟩
  choose T hT using best
  have hfreq : ∃ᶠ n : ℕ in atTop, C * (∑ j ∈ range n, ((j:ℝ)+1)) <
      ∑ j ∈ range n, (D (j+1) (T (j+1)):ℝ) * Real.log (j+1:ℕ) := by
    by_contra h
    rw [not_frequently] at h
    have hl := (progression_lower_bound h₁ ha hk0 (T:=T) (C:=C)
      (h.mono fun _ hn => not_lt.1 hn) hm' hmiss).2
    have hle : 2*C ≤ 2*|C|+1 := by linarith [le_abs_self C]
    exact hr.not_ge (hl.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  refine hfreq.mono fun n hn U => hn.trans_le ?_
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos j)))
  exact_mod_cast hT (j+1) (U (j+1))

/-- A prime above k*N cannot divide the gcd with k. This counts only
outliers whose size after cancelling this gcd is still above the cutoff. -/
theorem adjusted_outliers {a : ℕ → ℕ} {k N t d : ℕ} (hk : 0 < k) (hN : 2 ≤ N)
    (ha : ∀ i ∈ Icc 1 t, 0 < a i ∧ a i ≤ (k*N)^d) :
    (((Icc 1 t).biUnion (fun i => (a i).primeFactors)).filter (k*N < ·)).card ≤
      ((Icc 1 t).filter (fun i => k*N*(a i).gcd k < a i)).card * d := by
  let J := (Icc 1 t).filter (fun i => k*N*(a i).gcd k < a i)
  let P (i : ℕ) := (a i).primeFactors.filter (k*N < ·)
  have hz : 1 < k*N := lt_of_lt_of_le hN (Nat.le_mul_of_pos_left _ hk)
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul J P d (fun i hi =>
    big_factors (ha i (mem_filter.mp hi).1).1 hz (ha i (mem_filter.mp hi).1).2))
  intro p hp
  obtain ⟨hpi,hlarge⟩ := mem_filter.mp hp
  obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp hpi
  obtain ⟨hpr,hdv,_⟩ := Nat.mem_primeFactors.mp hp'
  have hg : 0 < (a i).gcd k := Nat.gcd_pos_of_pos_right _ hk
  have hgp : (a i).gcd k < p :=
    (Nat.gcd_le_right _ hk).trans_lt ((Nat.le_mul_of_pos_right k (by omega : 0 < N)).trans_lt hlarge)
  have hcop : p.Coprime ((a i).gcd k) :=
    hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)
  have hd : p * (a i).gcd k ∣ a i := hcop.mul_dvd_of_dvd_of_dvd hdv (Nat.gcd_dvd_left _ _)
  have hbig := (Nat.mul_lt_mul_of_pos_right hlarge hg).trans_le (Nat.le_of_dvd (ha i hi).1 hd)
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hbig⟩,mem_filter.mpr ⟨hp',hlarge⟩⟩

/-- At most k²N positive integers have height x/gcd(x,k) at most kN.
A very long prefix must therefore already have more than N exceptions. -/
private lemma many_adjusted_outliers {a : ℕ → ℕ} {k N t : ℕ} (hk : 0 < k)
    (hj : Set.InjOn a (Set.Ici 1)) (hpos : ∀ i, 1 ≤ i → 0 < a i)
    (hl : (k*k+1)*N < t) :
    N ≤ ((Icc 1 t).filter (fun i => k*N*(a i).gcd k < a i)).card := by
  let I := Icc 1 t
  let W := I.filter (fun i => k*N*(a i).gcd k < a i)
  have hsub : (I \ W).image a ⊆ Icc 1 (k*k*N) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi1,hi2⟩ := mem_sdiff.mp hi
    have hu : a i ≤ k*N*(a i).gcd k :=
      le_of_not_gt fun h => hi2 (mem_filter.mpr ⟨hi1,h⟩)
    exact mem_Icc.mpr ⟨hpos _ (mem_Icc.mp hi1).1,hu.trans
      ((Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hk)).trans_eq (by ring))⟩
  have hj' : Set.InjOn a (I \ W : Finset ℕ) :=
    hj.mono fun i hi => (mem_Icc.mp (mem_sdiff.mp hi).1).1
  have hc := card_le_card hsub
  rw [card_image_of_injOn hj'] at hc
  have hd := card_sdiff_add_card_eq_card (show W ⊆ I from filter_subset _ _)
  have ht : I.card = t := by simp [I]
  rw [ht] at hd
  rw [Nat.add_mul,one_mul] at hl
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  change N ≤ W.card
  omega

private lemma remove_intercept (f : ℕ → ℝ) {r : ℝ}
    (h : ∃ K : ℝ, ∀ n : ℕ, (∑ j ∈ range n, f (j+1)) ≤
      K*n + r * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n, f (j+1)) ≤
      C * ∑ j ∈ range n, ((j:ℝ)+1) := by
  obtain ⟨K,hK⟩ := h
  refine ⟨|K|+r,Eventually.of_forall fun n => ?_⟩
  have ht : (n:ℝ) ≤ ∑ j ∈ range n, ((j:ℝ)+1) := by
    simpa using sum_le_sum (s:=range n) (f:=fun _ : ℕ => (1:ℝ))
      (g:=fun j : ℕ => (j:ℝ)+1) (fun i _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [add_mul]
  exact (hK n).trans (add_le_add_left (mul_le_mul (le_abs_self K) ht
    (Nat.cast_nonneg _) (abs_nonneg _)) _)

/-- One can bound the prime cost using only the number of terms above
the cutoff after division by their gcd with k. -/
theorem adjust_observation_times {a : ℕ → ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {s K : ℕ} (hs : 2 ≤ s)
    (hpol : ∀ i : ℕ, 1 ≤ i → 0 < a i ∧ a i ≤ ((K*i)^2)^s)
    {k : ℕ} (hk : 0 < k) {T : ℕ → ℕ} {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let W := I.filter (fun i => k*N*(a i).gcd k < a i)
       ((U.card+W.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∃ T' : ℕ → ℕ, ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T' N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
       ((U.card+V.card:ℕ):ℝ) * Real.log N)) ≤ C' * ∑ j ∈ range n, ((j:ℝ)+1) := by
  let T' (N : ℕ) := if T N ≤ (k*k+1)*N then T N else 0
  let U (N t : ℕ) := (Icc 1 N).filter (fun x => k*x ∉ (Icc 1 t).image a)
  let W (N : ℕ) := (Icc 1 (T N)).filter (fun i => k*N*(a i).gcd k < a i)
  let V (N t : ℕ) := ((Icc 1 t).biUnion fun i => (a i).primeFactors).filter
    (fun p => k*N < p ∧ k ∣ p-1)
  let f (N : ℕ) := ((((U N (T' N)).card+(V N (T' N)).card):ℕ):ℝ)*Real.log N
  let g (N : ℕ) := ((((U N (T N)).card+(W N).card):ℕ):ℝ)*Real.log N
  let d := 4*s
  have hd : 1 ≤ d := by unfold d; omega
  refine ⟨T',remove_intercept f (mean_transfer f g (c:=(d:ℝ)) (by positivity)
    ?_ (mean_affine g (r:=C) hC))⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (K*(k*k+1))] with N hN hK
  unfold f g
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  norm_cast
  by_cases hl : T N ≤ (k*k+1)*N
  · have hup (i : ℕ) (hi : i ∈ Icc 1 (T N)) : 0 < a i ∧ a i ≤ (k*N)^d := by
      obtain ⟨hp,hi'⟩ := hpol i (mem_Icc.mp hi).1
      have hiK : K*i ≤ (k*N)^2 := by
        calc
          K*i ≤ K*((k*k+1)*N) := Nat.mul_le_mul_left _ ((mem_Icc.mp hi).2.trans hl)
          _ = K*(k*k+1)*N := by ring
          _ ≤ N*N := Nat.mul_le_mul_right _ hK
          _ ≤ (k*N)^2 := by
            rw [sq]
            exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hk) (Nat.le_mul_of_pos_left _ hk)
      refine ⟨hp,hi'.trans ?_⟩
      unfold d
      rw [pow_mul,show (4:ℕ) = 2*2 by decide,pow_mul]
      gcongr
    have hv : (V N (T N)).card ≤ (W N).card*d := by
      refine (card_le_card ?_).trans (adjusted_outliers hk hN hup)
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    rw [show T' N = T N from if_pos hl,Nat.mul_add,Nat.mul_comm d (W N).card]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hd) hv
  · have hw : N ≤ (W N).card := many_adjusted_outliers hk (greedy_injective a ha)
      (fun i hi => (hpol i hi).1) (lt_of_not_ge hl)
    have hu : (U N 0).card ≤ N := (card_filter_le _ _).trans_eq (by simp)
    rw [show T' N = 0 from if_neg hl,show V N 0 = ∅ by simp [V],card_empty,add_zero]
    exact (hu.trans (hw.trans (Nat.le_add_left _ _))).trans (Nat.le_mul_of_pos_left _ hd)

/-- Mere boundedness of the averaged count on a single progression
suffices for the image to be cofinite. -/
theorem cofinite_of_adjusted_counts {a : ℕ → ℕ} (h₁ : a 1 = 1)
    (ha : ∀ n : ℕ, 1 ≤ n → IsLeast {x : ℕ | Eligible a n x} (a (n+1)))
    {k : ℕ} (hk : 0 < k) {T : ℕ → ℕ} {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let W := I.filter (fun i => k*N*(a i).gcd k < a i)
       ((U.card+W.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1)) :
    ∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨s,K,hs,_,hp⟩ := polynomial_growth
  obtain ⟨T',C',hC'⟩ := adjust_observation_times ha hs (hp a h₁ ha) hk (T:=T) hC
  exact cofinite_of_progression h₁ ha hk (T:=T') hC'

/-- A quadratic bound on the sum of the log-weighted adjusted counts
for one progression. There is no upper limit on the constant. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) →
    ∃ k : ℕ, 0 < k ∧ ∃ T : ℕ → ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n,
      (let N := j+1
       let I := Icc 1 (T N)
       let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
       let W := I.filter (fun i => k*N*(a i).gcd k < a i)
       ((U.card+W.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1)

/-- Only in the cofinite case, a subcritical prime count on one progression
or summable reciprocal mass of late arrivals on one progression. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Eligible a n m} (a (n+1))) →
    (∀ᶠ m : ℕ in atTop, ∃ i, 1 ≤ i ∧ a i = m) →
    (∃ k : ℕ, 0 < k ∧ ∃ T : ℕ → ℕ, ∃ C : ℝ, (C < 1 ∨ 2*C*k.totient < k) ∧
      ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
        (let N := j+1
         let I := Icc 1 (T N)
         let U := (Icc 1 N).filter (fun x => k*x ∉ I.image a)
         let V := (I.biUnion fun i => (a i).primeFactors).filter (fun p => k*N < p ∧ k ∣ p-1)
         ((U.card+V.card:ℕ):ℝ) * Real.log N)) ≤ C * ∑ j ∈ range n, ((j:ℝ)+1)) ∨
    ∃ k N r : ℕ, 0 < r ∧ Ico 1 k ⊆ (Icc 1 N).image a ∧
      Summable (fun x : {x : ℕ // r ∣ x ∧
        ∃ i j : ℕ, 1 ≤ j ∧ j < i ∧ a i = x ∧ k*x < a j} => (1:ℝ) / (x:ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_481310.main := by
  intro hp hg a h₁ ha m hm
  by_contra! hmiss
  have hm' : 2 ≤ m := by
    have := hmiss 1 le_rfl
    omega
  obtain ⟨u,hu,T,C,hC⟩ := hp a h₁ ha
  have hf := cofinite_of_adjusted_counts h₁ ha hu (T:=T) hC
  rcases hg a h₁ ha hf with ⟨k,hk,T',D,hd,he⟩ | ⟨k,N,r,hr,hk,hsum⟩
  · obtain ⟨h1,h2⟩ := progression_lower_bound h₁ ha hk (T:=T') he hm' hmiss
    exact hd.elim (not_lt.mpr h1) (not_lt.mpr h2)
  have hkm : k ≤ m := by
    by_contra! h
    obtain ⟨i,hi,hi'⟩ := mem_image.mp (hk (mem_Ico.mpr ⟨hm,h⟩))
    exact hmiss i (mem_Icc.mp hi).1 hi'
  obtain ⟨L,hL,hall⟩ := multiples_of_cofinite hf
  exact late_multiples h₁ ha hL hall hm' hmiss hkm hr hsum

end OMA.R_mo_481310_R1
