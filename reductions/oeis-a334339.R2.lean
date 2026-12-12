import OMAStatements.S_oeis_a334339

/-!
# Cube values of the divisor sum in every set of multiples

We separate three analytic inputs from the algebraic argument. No conjecture
about prescribed simultaneous prime values is needed. The hypotheses below
are not imported theorems in this file.

* H1 follows from J. Maynard, Dense clusters of primes in subsets, Theorem 3.4
  (arXiv:1405.2593). Use m = 3, epsilon = 1/4, y = x and a sufficiently long
  initial segment of the forms a_i (n+1) - 1. The coefficients are fixed,
  the constant terms nonnegative, and n = -1 avoids zero modulo every prime.
  One fixed triple occurs for unbounded n by finite pigeonhole.
* H2 is a weak special case of the comparison in S. D. Hughes, Two-point
  Chowla and multiplicative functions at shifted primes, Theorem 3
  (arXiv:2612.15815v1, preprint). Take the shift +1, slope 1, eta = 1/4,
  w = (log X)^B for a fixed positive integer B above the threshold. Compare
  the constant function 1 and the real part of the cubic character exp(2 pi i f/3)
  by applying the theorem to 1 and the complex character separately. The
  difference of the prime sums is bounded, since f(p+1) eventually vanishes.
  Each sifted exception contributes at least 3/2 to the difference on the model
  side. Thus their count is O(X / (log X)^(1/4)), enough for H2.
* H3 is just the lower bound sieve in dimension two, applied to
  (n-1)(a n-1) on 2 <= n <= X/a. For a > 1 there are two roots modulo
  primes not dividing a(a-1), at most two otherwise, and never all residues
  since 0 is never a root. For a = 1 the dimension is one. The fundamental
  lemma gives a lower bound of order at least X / (log log X)^2 for fixed
  a and B, by Mertens' product theorem. Indeed the remainder for squarefree
  d is bounded by the number of roots modulo d, at most the divisor count,
  so level X^(1/2) suffices.

The key step is to obtain distinct primes even though a class may be needed
twice modulo cubes. If infinitely many shifted primes fail to admit a
correction away from some finite set, thin them out to avoid all preceding
forbidden primes. Two clusters on the same three coefficients supply a
square of their product times a cube. The later two original primes now
correct the first, a contradiction. The subspace argument then combines
arbitrarily many corrections while maintaining coprimality and squarefreeness.
-/

namespace OMA.R_oeis_a334339_R2

open ArithmeticFunction Finset Filter
open scoped Classical

/-- A fixed triple of distinct positive slopes with unbounded prime clusters. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → (∀ i, 0 < a i) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧
      ∀ D : ℕ, ∃ t p q r : ℕ, 0 < t ∧ D < p ∧ D < q ∧ D < r ∧
        p.Prime ∧ q.Prime ∧ r.Prime ∧
        p + 1 = a i * t ∧ q + 1 = a j * t ∧ r + 1 = a k * t

/-- Transfer of eventual vanishing on shifted primes to sifted integers. -/
def H2 : Prop :=
  ∀ f : ℕ → ZMod 3, (∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y) →
    (∃ D : ℕ, ∀ p > D, Nat.Prime p → f (p+1) = 0) →
      ∃ B : ℕ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
        (((Icc 2 X).filter fun n => f n ≠ 0 ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1).card : ℝ)
          ≤ (X : ℝ) / (Real.log (Real.log X))^3

/-- A lower sieve bound for a pair of linear forms at a polylogarithmic cutoff. -/
def H3 : Prop :=
  ∀ B a : ℕ, 0 < B → 0 < a → ∀ᶠ X : ℕ in atTop,
    2 * ((X : ℝ) / (Real.log (Real.log X))^3) <
      (((Icc 2 X).filter fun n => a*n ≤ X ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1 ∧ ¬ p ∣ a*n-1).card : ℝ)

lemma rigidity (h2 : H2) (h3 : H3) (f : ℕ → ZMod 3)
    (hm : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hp : ∃ D : ℕ, ∀ p > D, Nat.Prime p → f (p+1) = 0)
    (a : ℕ) (ha : 0 < a) : f a = 0 := by
  obtain ⟨B, hB, hbad⟩ := h2 f hm hp
  obtain ⟨X, hsmall, hlarge⟩ := (hbad.and (h3 B a hB ha)).exists
  let E := (Icc 2 X).filter fun n => f n ≠ 0 ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1
  let S := (Icc 2 X).filter fun n => a*n ≤ X ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1 ∧ ¬ p ∣ a*n-1
  change (E.card : ℝ) ≤ _ at hsmall
  change _ < (S.card : ℝ) at hlarge
  by_contra hne
  have hmap : ∀ n ∈ S \ E, a*n ∈ E := by
    intro n hn
    obtain ⟨hs, he⟩ := mem_sdiff.mp hn
    obtain ⟨hnx, hx, hd⟩ := mem_filter.mp hs
    have hlow := (mem_Icc.mp hnx).1
    have hz : f n = 0 := by
      by_contra h
      exact he (mem_filter.mpr ⟨hnx, h, fun p hpr ht => (hd p hpr ht).1⟩)
    have hlt : n ≤ a*n := Nat.le_mul_of_pos_left _ ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow.trans hlt, hx⟩, ?_,
      fun p hpr ht => (hd p hpr ht).2⟩
    rwa [hm a n ha (by omega), hz, add_zero]
  have hcard : (S \ E).card ≤ E.card :=
    card_le_card_of_injOn (fun n => a*n) (fun n hn => hmap n hn)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h)
  have hh : S.card ≤ E.card + E.card := by
    have hsub : S ⊆ (S \ E) ∪ E := by
      intro n hn
      by_cases h : n ∈ E
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hn, h⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hcard _))
  have hh' : (S.card : ℝ) ≤ (E.card : ℝ) + E.card := by exact_mod_cast hh
  linarith

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma cluster {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (supply : ∀ D : ℕ, ∃ t p q r : ℕ, 0 < t ∧ D < p ∧ D < q ∧ D < r ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p+1 = a*t ∧ q+1 = b*t ∧ r+1 = c*t)
    (D : ℕ) (hD : 0 < D) :
    ∃ m t : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime D ∧ sigma 1 m = a*b*c*t^3 := by
  obtain ⟨t,p,q,r,ht,hp,hq,hr,pp,pq,pr,ep,eq,er⟩ := supply D
  have hpq : p < q := by have := Nat.mul_lt_mul_of_pos_right hab ht; omega
  have hqr : q < r := by have := Nat.mul_lt_mul_of_pos_right hbc ht; omega
  have pqc := (Nat.coprime_primes pp pq).mpr hpq.ne
  have prc := (Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne
  have qrc := (Nat.coprime_primes pq pr).mpr hqr.ne
  have hsf := (Nat.squarefree_mul (prc.mul_left qrc)).mpr
    ⟨(Nat.squarefree_mul pqc).mpr ⟨pp.prime.squarefree, pq.prime.squarefree⟩, pr.prime.squarefree⟩
  refine ⟨p*q*r, t, Nat.mul_pos (Nat.mul_pos pp.pos pq.pos) pr.pos, hsf,
    ((Nat.coprime_of_lt_prime hD.ne' hp pp).mul_left
      (Nat.coprime_of_lt_prime hD.ne' hq pq)).mul_left (Nat.coprime_of_lt_prime hD.ne' hr pr), ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (prc.mul_left qrc),
      isMultiplicative_sigma.map_mul_of_coprime pqc, sigma_prime pp, sigma_prime pq,
      sigma_prime pr, ep, eq, er]
  ring

/-- Two instances on the same slopes, with no prime reused. -/
lemma twice {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (supply : ∀ D : ℕ, ∃ t p q r : ℕ, 0 < t ∧ D < p ∧ D < q ∧ D < r ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p+1 = a*t ∧ q+1 = b*t ∧ r+1 = c*t)
    (D : ℕ) (hD : 0 < D) :
    ∃ m u : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime D ∧ sigma 1 m = (a*b*c)^2*u^3 := by
  obtain ⟨m,t,hm,sm,cm,em⟩ := cluster hab hbc supply D hD
  obtain ⟨n,s,hn,sn,cn,en⟩ := cluster hab hbc supply (m*D) (Nat.mul_pos hm hD)
  obtain ⟨cnm,cnd⟩ := Nat.coprime_mul_iff_right.mp cn
  refine ⟨n*m, s*t, Nat.mul_pos hn hm, (Nat.squarefree_mul cnm).mpr ⟨sn,sm⟩, cnd.mul_left cm, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime cnm, en, em]
  ring

/-- All sufficiently large shifted primes admit a correction avoiding
any prescribed nonzero modulus. The triangular choice of moduli is
essential since no uniform bound on them is given. -/
lemma large_shifts (h1 : H1) :
    ∃ D : ℕ, ∀ p > D, Nat.Prime p → ∀ B : ℕ, 0 < B →
      ∃ m c : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime B ∧ sigma 1 m * (p+1) = c^3 := by
  by_contra! h
  let bad (x : ℕ × ℕ) := x.1.Prime ∧ 0 < x.2 ∧
    ∀ m c : ℕ, 0 < m → Squarefree m → m.Coprime x.2 → sigma 1 m * (x.1+1) ≠ c^3
  let step (x y : ℕ × ℕ) := x.1 < y.1 ∧ x.2 < y.1
  have extend (s : Finset (ℕ × ℕ)) (_hs : ∀ x ∈ s, bad x) :
      ∃ y, bad y ∧ ∀ x ∈ s, step x y := by
    obtain ⟨p,hp,pp,B,hB,hfail⟩ := h (s.sup fun x => max x.1 x.2)
    refine ⟨(p,B), ⟨pp,hB,hfail⟩, ?_⟩
    intro x hx
    exact max_lt_iff.mp ((Finset.le_sup (f := fun x : ℕ × ℕ => max x.1 x.2) hx).trans_lt hp)
  obtain ⟨u, hu, hs⟩ := exists_seq_of_forall_finset_exists bad step extend
  have hmono : StrictMono (fun i => (u i).1+1) :=
    fun i j hij => Nat.succ_lt_succ (hs i j hij).1
  obtain ⟨i,j,k,hij,hjk,good⟩ := h1 _ hmono (fun _ => Nat.succ_pos _)
  have pj := (hu j).1
  have pk := (hu k).1
  have hB := (hu i).2.1
  have cj := Nat.coprime_of_lt_prime hB.ne' (hs i j hij).2 pj
  have ck := Nat.coprime_of_lt_prime hB.ne' (hs i k (hij.trans hjk)).2 pk
  have cjk := (Nat.coprime_primes pj pk).mpr (hs j k hjk).1.ne
  have hjkpos := Nat.mul_pos pj.pos pk.pos
  obtain ⟨m,t,hm,sm,cm,em⟩ := twice (hmono hij) (hmono hjk) good _
    (Nat.mul_pos hjkpos hB)
  obtain ⟨cmjk,cmB⟩ := Nat.coprime_mul_iff_right.mp cm
  have sjk := (Nat.squarefree_mul cjk).mpr ⟨pj.prime.squarefree,pk.prime.squarefree⟩
  refine (hu i).2.2 (m*((u j).1*(u k).1)) (((u i).1+1)*((u j).1+1)*((u k).1+1)*t)
    (Nat.mul_pos hm hjkpos) ((Nat.squarefree_mul cmjk).mpr ⟨sm,sjk⟩) (cmB.mul_left (cj.mul_left ck)) ?_
  rw [isMultiplicative_sigma.map_mul_of_coprime cmjk, em,
      isMultiplicative_sigma.map_mul_of_coprime cjk, sigma_prime pj, sigma_prime pk]
  ring

lemma cube_criterion {n : ℕ} (hn : 0 < n) :
    (fun p : ℕ => (n.factorization p : ZMod 3)) = 0 ↔ ∃ c : ℕ, n = c^3 := by
  constructor
  · intro h
    refine ⟨∏ p ∈ n.factorization.support, p^(n.factorization p / 3), ?_⟩
    rw [← Finset.prod_pow]
    calc
      n = ∏ p ∈ n.factorization.support, p^(n.factorization p) :=
        (Nat.prod_factorization_pow_eq_self hn.ne').symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p _
        have hd := (ZMod.natCast_eq_zero_iff _ 3).mp
          (show (n.factorization p : ZMod 3) = 0 from congrFun h p)
        rw [← pow_mul, Nat.div_mul_cancel hd]
  · rintro ⟨c, rfl⟩
    funext p
    change (((c^3).factorization p : ℕ) : ZMod 3) = 0
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr (dvd_mul_right _ _)

/-- The argument proves a stronger conclusion. Any positive multiplier
can be completed to a cube by the divisor sum of a squarefree number away from any finite set of primes. -/
lemma correct (h1 : H1) (h2 : H2) (h3 : H3) (a B : ℕ) (ha : 0 < a) (hB : 0 < B) :
    ∃ m c : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime B ∧ sigma 1 m * a = c^3 := by
  let v : ℕ → ℕ → ZMod 3 := fun x p => x.factorization p
  have vmul (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : v (x*y) = v x + v y := by
    funext p
    simp [v, Nat.factorization_mul hx.ne' hy.ne']
  let P : (ℕ → ZMod 3) → Prop := fun z =>
    ∀ d : ℕ, 0 < d → ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime d ∧ v (sigma 1 m) + z = 0
  have hzero : P 0 := by
    intro d _
    refine ⟨1, Nat.one_pos, squarefree_one, Nat.coprime_one_left _, ?_⟩
    funext p
    simp [v, sigma_apply]
  have hadd (x y : ℕ → ZMod 3) (hx : P x) (hy : P y) : P (x+y) := by
    intro d hd
    obtain ⟨m,hm,sm,cm,em⟩ := hx d hd
    obtain ⟨n,hn,sn,cn,en⟩ := hy (m*d) (Nat.mul_pos hm hd)
    obtain ⟨cnm,cnd⟩ := Nat.coprime_mul_iff_right.mp cn
    refine ⟨m*n, Nat.mul_pos hm hn, (Nat.squarefree_mul cnm.symm).mpr ⟨sm,sn⟩, cm.mul_left cnd, ?_⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime cnm.symm,
      vmul _ _ (sigma_pos _ _ hm.ne') (sigma_pos _ _ hn.ne'),
      add_add_add_comm, em, en, zero_add]
  have hsmul (r : ZMod 3) (z : ℕ → ZMod 3) (hz : P z) : P (r • z) := by
    have hnat (n : ℕ) : P (n • z) := by
      induction n with
      | zero => simpa using hzero
      | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hz
    simpa only [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val] using hnat r.val
  let U : Submodule (ZMod 3) (ℕ → ZMod 3) :=
    { carrier := {z | P z}
      zero_mem' := hzero
      add_mem' := fun {x y} => hadd x y
      smul_mem' := hsmul }
  obtain ⟨D, hD⟩ := large_shifts h1
  have contained (p : ℕ) (hp : D < p) (pp : p.Prime) : v (p+1) ∈ U := by
    change P (v (p+1))
    intro d hd
    obtain ⟨m,c,hm,sm,cm,em⟩ := hD p hp pp d hd
    refine ⟨m, hm, sm, cm, ?_⟩
    have hs := sigma_pos 1 m hm.ne'
    rw [← vmul _ _ hs (Nat.succ_pos p)]
    exact (cube_criterion (Nat.mul_pos hs (Nat.succ_pos p))).mpr ⟨c, em⟩
  have member : v a ∈ U := by
    by_contra haU
    obtain ⟨L, hL, annih⟩ := Submodule.exists_dual_map_eq_bot_of_notMem haU inferInstance
    apply hL
    apply rigidity h2 h3 (fun n => L (v n)) _ _ a ha
    · intro x y hx hy
      rw [vmul x y hx hy, map_add]
    · refine ⟨D, ?_⟩
      intro p hp pp
      rw [← Submodule.mem_bot (R := ZMod 3), ← annih]
      exact ⟨v (p+1), contained p hp pp, rfl⟩
  change P (v a) at member
  obtain ⟨m,hm,sm,cm,em⟩ := member B hB
  have hs := sigma_pos 1 m hm.ne'
  rw [← vmul _ _ hs ha] at em
  obtain ⟨c,hc⟩ := (cube_criterion (Nat.mul_pos hs ha)).mp em
  exact ⟨m,c,hm,sm,cm,hc⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a334339.main := by
  intro h1 h2 h3 n hn
  obtain ⟨m,c,hm,_,cm,hc⟩ := correct h1 h2 h3 (sigma 1 n) n (sigma_pos _ _ hn.ne') hn
  exact ⟨m,hm,c,(isMultiplicative_sigma.map_mul_of_coprime cm).trans hc⟩

end OMA.R_oeis_a334339_R2
