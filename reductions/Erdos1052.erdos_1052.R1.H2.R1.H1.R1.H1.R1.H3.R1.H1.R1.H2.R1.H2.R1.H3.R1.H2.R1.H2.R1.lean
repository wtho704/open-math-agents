import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.Fermat

/-!
# A factor-size sieve for the Mersenne-leaf tower

At a fitting height N the number of quotient blocks with an odd prime factor
below 2^K, or a prime factor congruent to 2 modulo 3, is at most
764 plus the number of primes at most K. Charge each such block to a copy of
three or to a Mersenne terminal with prime exponent at most K. A single
marking of all candidate terminals bounds the sum over the entire tower.

H1 is ordinary zero density of the primes. The remaining H2 only concerns
natural numbers. In a tower surviving the factor-size sieve, it asks for a
finite certificate: repeatedly replace an ordinary prime divisor r by r+1.
It suffices to process the same prime twice or to expose 765 factors of three.
The reduction checks certificates independently of the unspecified weight W.

The successor recursion and tower factorization are from @Pixelstorm44 in
#55485. Desk note #289918 by @c10-glitch explains the restriction on the
cutoff for a single-prime marking.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open scoped Classical

/-- Zero density of primes on each linearly growing interval. -/
def H1 : Prop :=
  ∀ C D : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    D * (764 + ((Finset.range (C*N+1)).filter Nat.Prime).card) < N

/-- Produce a finite chain of prime replacements for towers whose quotient
blocks have a zero-density set of cheap prime factors at every linear exponent cutoff. -/
def H2 : Prop :=
  let seed := fun q j : ℕ => 256^(q^j)+1
  let block := fun q j : ℕ => seed q (j+1) / seed q j
  ∀ q : ℕ, q.Prime → 127 < q → q ∉ ([137,139,179] : List ℕ) →
    (∀ C D : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, D *
      ((Finset.range N).filter (fun j => ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r ∣ block q j ∧
        (r < 2^(C*N) ∨ 3 ∣ r+1))).card < N) →
    ∃ j p x k : ℕ,
      Relation.ReflTransGen (fun s t : ℕ × ℕ => ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ s.1 ∧
        t.1 = (s.1/r)*(r+1) ∧ t.2 = s.2 + (if p=r then 1 else 0))
        (seed q j * (1+3^764), 0) (x,k) ∧ (1 < k ∨ 3^765 ∣ x)

theorem le_weight_of_dvd (w : ℕ → ℕ)
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    {x y : ℕ} (hy : y ≠ 0) (hxy : x ∣ y) : w x ≤ w y := by
  obtain ⟨v,rfl⟩ := hxy
  rw [hm _ _ (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

/-- Every small positive number with zero marked weight is a power of two.
A Mersenne terminal is charged at its prime exponent. -/
private theorem zero_small_is_power (K : ℕ) (w : ℕ → ℕ)
    (h2 : w 2 = 0) (h3 : w 3 = 1)
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (hs : ∀ p : ℕ, p.Prime → 3 < p →
      w p = (if p ∈ ((Finset.range (K+1)).filter Nat.Prime).image (fun k => 2^k-1) then 1 else 0) +
        w (p+1)) (x : ℕ) (hx : x ≠ 0) (hlt : x < 2^K) (hw : w x = 0) :
    ∃ k : ℕ, x = 2^k := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · exact ⟨0,by simpa using h1⟩
    by_cases hp : x.Prime
    · by_cases he : x = 2
      · exact ⟨1,by simpa using he⟩
      have big : 3 < x := by
        have := hp.two_le
        have : x ≠ 3 := fun h => by subst x; omega
        omega
      have expansion := hs x hp big
      by_cases leaf : ∃ k : ℕ, x+1 = 2^k
      · obtain ⟨k,hk⟩ := leaf
        have hk1 : k ≠ 1 := by rintro rfl; simp at hk; omega
        have heq : 2^k-1 = x := by omega
        have primeK := (Nat.prime_of_pow_sub_one_prime hk1 (heq.symm ▸ hp)).2
        have bound : k ≤ K := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
        have mem : x ∈ ((Finset.range (K+1)).filter Nat.Prime).image (fun k => 2^k-1) :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),primeK⟩,heq⟩
        rw [if_pos mem] at expansion
        omega
      · let y := (x+1)/2
        have odd := hp.eq_two_or_odd
        have eqn : x+1 = 2*y := by dsimp [y]; omega
        have yp : 0 < y := by dsimp [y]; omega
        have yl : y < x := by dsimp [y]; omega
        rw [eqn, hm _ _ (by decide) yp.ne', h2] at expansion
        obtain ⟨k,hk⟩ := ih y yl yp.ne' (yl.trans hlt) (by omega)
        exact (leaf ⟨k+1,by rw [eqn,hk,pow_succ']⟩).elim
    · obtain ⟨u,v,hu,hv,eqn⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have nz : u*v ≠ 0 := eqn ▸ hx
      have zu := left_ne_zero_of_mul nz
      have zv := right_ne_zero_of_mul nz
      rw [← eqn, hm _ _ zu zv] at hw
      obtain ⟨a,ha⟩ := ih u hu zu (hu.trans hlt) (by omega)
      obtain ⟨b,hb⟩ := ih v hv zv (hv.trans hlt) (by omega)
      exact ⟨a+b,by rw [← eqn,ha,hb,pow_add]⟩

private theorem block_mul (q : ℕ) (ho : Odd q) (j : ℕ) :
    (256^(q^j)+1) * ((256^(q^(j+1))+1)/(256^(q^j)+1)) = 256^(q^(j+1))+1 := by
  apply Nat.mul_div_cancel'
  have h := ho.nat_add_dvd_pow_add_pow (256^(q^j)) 1
  simpa only [one_pow, ← pow_mul, ← pow_succ] using h

private theorem count_increments (P : ℕ → Prop) (f : ℕ → ℕ)
    (hm : ∀ j, f j ≤ f (j+1)) (hp : ∀ j, P j → f j < f (j+1)) (n : ℕ) :
    ((Finset.range n).filter P).card ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : P n
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      have := hp n h
      omega
    · rw [if_neg h]
      exact ih.trans (hm n)

/-- The total weight of the residual integer plus the cost of the recorded
occurrences is invariant along each certified replacement. -/
private theorem trace_cost (w : ℕ → ℕ) (p cost : ℕ)
    (hm : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (hs : ∀ r : ℕ, r.Prime → 3 < r → w r = cost*(if p=r then 1 else 0) + w (r+1))
    {a : ℕ} (ha : a ≠ 0) {z : ℕ × ℕ}
    (chain : Relation.ReflTransGen (fun s t : ℕ × ℕ => ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ s.1 ∧
      t.1 = (s.1/r)*(r+1) ∧ t.2 = s.2 + (if p=r then 1 else 0)) (a,0) z) :
    z.1 ≠ 0 ∧ w z.1 + cost*z.2 = w a := by
  induction chain with
  | refl => exact ⟨ha,by simp⟩
  | @tail s t prev edge ih =>
    obtain ⟨r,hr,hl,hd,ht,hcount⟩ := edge
    have he := Nat.div_mul_cancel hd
    have nz : s.1/r ≠ 0 := left_ne_zero_of_mul (he ▸ ih.1)
    have step := hm (s.1/r) r nz hr.ne_zero
    rw [he,hs r hr hl] at step
    refine ⟨ht ▸ mul_ne_zero nz (by omega), ?_⟩
    rw [ht,hm _ _ nz (by omega),hcount,Nat.mul_add]
    omega

/-- Quantitative bound for any single height and any exponent cutoff. -/
theorem block_factor_budget
    (W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ)
    (laws : ∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W g b c p = g p + W g b c (p+1)))
    (q : ℕ) (qo : Odd q) (N K : ℕ)
    (fit : ∀ (g : ℕ → ℕ) (B : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 1 ((256^(q^N)+1)*(1+3^764)) ≤ 764 + ∑ p ∈ Finset.range (B+1), g p) :
    ((Finset.range N).filter (fun j => ∃ r : ℕ, r.Prime ∧ 2 < r ∧
      r ∣ (256^(q^(j+1))+1)/(256^(q^j)+1) ∧ (r < 2^K ∨ 3 ∣ r+1))).card ≤
      764 + ((Finset.range (K+1)).filter Nat.Prime).card := by
  let E := (Finset.range (K+1)).filter Nat.Prime
  let L : Finset ℕ := E.image (fun k => 2^k-1)
  let g (p : ℕ) := if p ∈ L then 1 else 0
  let w := W g 0 1
  obtain ⟨htwo,hthree,hm,hs⟩ := laws g 0 1
  have supported : ∀ p, 2^K < p → g p = 0 := by
    intro p hp
    apply if_neg
    intro mem
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    have le : k ≤ K := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) le
    exact (not_lt_of_ge ((Nat.sub_le (2^k) 1).trans powers)) hp
  have supply := fit g (2^K) supported
  have sum_bound : (∑ p ∈ Finset.range (2^K+1), g p) ≤ E.card := by
    simp only [g,Finset.sum_boole,Nat.cast_id]
    exact (Finset.card_le_card (show ((Finset.range (2^K+1)).filter (· ∈ L)) ⊆ L from
      fun _ hx => (Finset.mem_filter.mp hx).2)).trans Finset.card_image_le
  let seed (j : ℕ) := 256^(q^j)+1
  let step (j : ℕ) := seed (j+1)/seed j
  let P (j : ℕ) := ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r ∣ step j ∧ (r < 2^K ∨ 3 ∣ r+1)
  have seed_nz (j : ℕ) : seed j ≠ 0 := by dsimp [seed]; positivity
  have exact_step (j : ℕ) : seed j * step j = seed (j+1) := block_mul q qo j
  have step_nz (j : ℕ) : step j ≠ 0 := right_ne_zero_of_mul ((exact_step j) ▸ seed_nz (j+1))
  have incr (j : ℕ) : w (seed j) + w (step j) = w (seed (j+1)) := by
    rw [← exact_step j]
    exact (hm _ _ (seed_nz _) (step_nz _)).symm
  have positive (j : ℕ) (hj : P j) : 0 < w (step j) := by
    obtain ⟨r,hr,hl,hd,cheap⟩ := hj
    have le := le_weight_of_dvd w hm (step_nz j) hd
    suffices h : 0 < w r by omega
    rcases cheap with hsmall | hthree_dvd
    · by_contra! hz
      obtain ⟨k,hk⟩ := zero_small_is_power K w htwo hthree hm hs r hr.ne_zero hsmall (by omega)
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        have hd2 : 2 ∣ r := hk ▸ dvd_pow_self _ (Nat.succ_ne_zero _)
        rcases (Nat.dvd_prime hr).mp hd2 with ha | ha <;> omega
    · have big : 3 < r := by
        by_contra! small
        have : r = 3 := by omega
        subst r
        norm_num at hthree_dvd
      have hle := le_weight_of_dvd w hm (by omega : r+1 ≠ 0) hthree_dvd
      have rec_eq := hs r hr big
      change w r = g r + w (r+1) at rec_eq
      change w 3 = 1 at hthree
      omega
  have count := count_increments P (fun j => w (seed j))
    (fun j => by have := incr j; omega)
    (fun j hj => by have := incr j; have := positive j hj; omega) N
  have root_eq := hm (seed N) (1+3^764) (seed_nz N) (by positivity)
  change w (seed N * (1+3^764)) = w (seed N) + w (1+3^764) at root_eq
  change w (seed N * (1+3^764)) ≤ 764 + _ at supply
  change ((Finset.range N).filter P).card ≤ 764 + E.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro sparse certificate W laws
  dsimp only
  intro q hq hbig hex fits
  have qo := hq.odd_of_ne_two (by omega)
  have rare (C D : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, D *
      ((Finset.range N).filter (fun j => ∃ r : ℕ, r.Prime ∧ 2 < r ∧
        r ∣ (256^(q^(j+1))+1)/(256^(q^j)+1) ∧ (r < 2^(C*N) ∨ 3 ∣ r+1))).card < N := by
    obtain ⟨N₀,hN₀⟩ := sparse C D
    refine ⟨N₀,fun N hN => ?_⟩
    have bound := block_factor_budget W laws q qo N (C*N)
      (fun g B hg => by simpa only [Nat.mul_one] using fits N g B 1 hg)
    exact (Nat.mul_le_mul_left D bound).trans_lt (hN₀ N hN)
  obtain ⟨j,p,x,k,hchain,over⟩ := certificate q hq hbig hex rare
  exfalso
  let A := (256^(q^j)+1)*(1+3^764)
  have hA : A ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.add_pos_left (by decide : 0 < 1) _).ne'
  rcases over with twice | threes
  · let g (r : ℕ) := if p=r then 1 else 0
    obtain ⟨_,_,hm,hs⟩ := laws g 0 0
    obtain ⟨_,track⟩ := trace_cost (W g 0 0) p 1 hm (fun r hr hl => by simpa [g] using hs r hr hl) hA hchain
    have lim : W g 0 0 A ≤ 1 := by
      have cap := fits j g p 0 (fun r hr => by simp [g,show p ≠ r by omega])
      change W g 0 0 A ≤ 764*0 + ∑ r ∈ Finset.range (p+1), g r at cap
      simpa [g] using cap
    change _ + 1*k = W g 0 0 A at track
    omega
  · let zero := fun _ : ℕ => 0
    obtain ⟨_,h3,hm,hs⟩ := laws zero 0 1
    obtain ⟨nz,hcost⟩ := trace_cost (W zero 0 1) p 0 hm
      (fun r hr hl => by simpa [zero] using hs r hr hl) hA hchain
    have pow_three (e : ℕ) : W zero 0 1 (3^e) = e := by
      induction e with
      | zero =>
        have u := hm 1 1 (by decide) (by decide)
        simp only [one_mul] at u
        simpa using (show W zero 0 1 1 = 0 by omega)
      | succ e ih =>
        rw [pow_succ,hm _ _ (by positivity) (by decide),ih,h3]
    have lower := le_weight_of_dvd (W zero 0 1) hm nz threes
    rw [pow_three] at lower
    have cap : W zero 0 1 A ≤ 764 := by
      simpa [A,zero] using fits j zero 0 1 (by simp [zero])
    simp only [Nat.zero_mul,Nat.add_zero] at hcost
    change W zero 0 1 x = W zero 0 1 A at hcost
    change 765 ≤ W zero 0 1 x at lower
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
