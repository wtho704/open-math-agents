import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3
import Mathlib

/-!
# Repeated and simple odd primes in a unitary perfect number

We use the Subbarao–Warren unitary product identity from the ancestor reduction.
The finite square-factor product estimate below uses a rational telescoping bound
above 999. The odd factors of exponent at least two are bounded by a product
of factors 1 + 1/p². Replacing an exponent of two by one multiplies this by
p(p+1)/(p²+1), a decreasing function for p ≥ 3. If 3 has exponent two and
5 is simple, the divisibility budget for 3 allows just one more simple prime
congruent to two modulo three. The sharpest eight-prime comparison uses
5, 7, 11, 13, 31, 37, 43 and 61. It gives an upper bound below 1.999911
for an abundance which must equal two.

Counting the powers of two in the same components then rules out every
2-adic valuation below thirteen. The final reduction separates odd square
divisors of a single component from common prime divisors of two components.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3_H1_R1
open Finset

theorem base_one (p : ℕ) : 1≤(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p := by dsimp; exact le_add_of_nonneg_right (by positivity)
theorem local_one (p a : ℕ) : 1≤(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p a := by dsimp; exact le_add_of_nonneg_right (by positivity)

theorem boost_one {p : ℕ} (hp : 1≤p) : 1≤(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p := by
  have h : (1:ℚ)≤p := by exact_mod_cast hp
  dsimp
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem boost_antitone {p q : ℕ} (p3 : 3≤p) (ord : p≤q) : (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) q≤(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p := by
  have h : (3:ℚ)≤p := by exact_mod_cast p3
  have pq : (p:ℚ)≤q := by exact_mod_cast ord
  dsimp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have coeff : 0≤(p:ℚ)*q-p-q-1 := by
    have := mul_nonneg (by linarith : 0≤(p:ℚ)-2) (by linarith : 0≤(q:ℚ)-2)
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr pq) coeff]

/-- A gap of two between consecutive odd primes gives a rational telescoping bound. -/
theorem tail_square_product (T : Finset ℕ) (L : ℕ) (lpos : 0<L) (lodd : Odd L)
    (large : ∀ p∈T, L<p ∧ Odd p) :
    (∏ p∈T, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p) ≤ (2*(L:ℚ)+1)/(2*L) := by
  classical
  induction T using Finset.strongInductionOn generalizing L with
  | _ T ih =>
    by_cases nonempty : T.Nonempty
    · let m := T.min' nonempty
      have hm : m∈T := Finset.min'_mem _ _
      obtain ⟨ml,mOdd⟩ := large m hm
      have gapN : L+2 ≤ m := by obtain ⟨i,hi⟩ := lodd; obtain ⟨j,hj⟩ := mOdd; omega
      have tail := ih (T.erase m) (Finset.erase_ssubset hm) m (by omega) mOdd (by
        intro p hp
        exact ⟨lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hp))
          (Finset.ne_of_mem_erase hp).symm,(large p (Finset.mem_of_mem_erase hp)).2⟩)
      rw [← Finset.mul_prod_erase T (fun p => (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p) hm]
      apply (mul_le_mul_of_nonneg_left tail (by dsimp; positivity)).trans
      have mm : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
      have ll : (0:ℚ) < L := by exact_mod_cast lpos
      have gap : (L:ℚ)+2 ≤ m := by exact_mod_cast gapN
      dsimp only
      field_simp
      nlinarith [mul_nonneg (by linarith : 0≤(m:ℚ)-2-L) (sq_nonneg ((m:ℚ)+1))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.prod_empty]
      have ll : (0:ℚ) < L := by exact_mod_cast lpos
      rw [le_div_iff₀ (by positivity)]; linarith

/- Sifting by the primes through 17 and bounding the tail gives 3041/2500. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem odd_square_product (T : Finset ℕ) (prime : ∀ p∈T, p.Prime ∧ 3≤p) :
    (∏ p∈T, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p) ≤ 3041/2500 := by
  let small : Finset ℕ := (Finset.range 1000).filter (fun p => 3≤p ∧
    ∀ q ∈ ([2,3,5,7,11,13,17] : List ℕ), q∣p → q=p)
  have cert : (2500*1999)*(∏ p∈small, (p^2+1)) ≤ (3041*1998)*(∏ p∈small, p^2) := by
    dsimp only [small]
    decide +kernel
  have nz {p : ℕ} (hp : p∈small) : 0<(p:ℚ) := by
    have := (Finset.mem_filter.mp hp).2.1
    exact_mod_cast (show 0<p by omega)
  have low : (∏ p∈small, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p)*((1999:ℚ)/1998) ≤ 3041/2500 := by
    have frac : (∏ p∈small, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p) =
        (∏ p∈small, ((p:ℚ)^2+1))/(∏ p∈small, (p:ℚ)^2) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      dsimp
      field_simp [ne_of_gt (nz hp)]
    rw [frac]
    have dp : 0<(∏ p∈small, (p:ℚ)^2) := Finset.prod_pos fun p hp => pow_pos (nz hp) _
    have h : (2500*1999:ℚ)*(∏ p∈small, ((p:ℚ)^2+1)) ≤ (3041*1998)*(∏ p∈small, (p:ℚ)^2) := by
      exact_mod_cast cert
    field_simp
    linarith
  let A := T.filter (·≤999)
  have sub : A ⊆ small := by
    intro p hp
    obtain ⟨mem,bound⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,pb⟩ := prime p mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pb,?_⟩
    intro q hq dv
    have qprime : q.Prime := (by decide : ∀ q ∈ ([2,3,5,7,11,13,17]:List ℕ), Nat.Prime q) q hq
    exact (Nat.prime_dvd_prime_iff_eq qprime pp).mp dv
  have up := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p=>(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p) sub
    (fun p _ => (by dsimp; positivity)) (fun p _ _ => base_one p)
  have tail := tail_square_product (T\A) 999 (by decide) (by decide) (by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,lo⟩ := prime p mem
    refine ⟨?_,pr.odd_of_ne_two (by omega)⟩
    by_contra! smallp
    exact out (Finset.mem_filter.mpr ⟨mem,smallp⟩))
  have partition := Finset.prod_sdiff (f:=fun p=>(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p) (Finset.filter_subset (·≤999) T)
  change (∏ p∈T\A, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p)*(∏ p∈A, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p)=_ at partition
  rw [←partition,mul_comm]
  change _ ≤ (2*(999:ℚ)+1)/(2*999) at tail
  norm_num only [show 2*(999:ℚ)=1998 by norm_num,show (1998:ℚ)+1=1999 by norm_num] at tail
  exact (mul_le_mul up tail (Finset.prod_nonneg fun p _ => (le_trans zero_le_one (base_one p)))
    (Finset.prod_nonneg fun p _ => le_trans zero_le_one (base_one p))).trans low

/-- Include 3 and 17 at their actual upper weights, even when 17 is absent. -/
theorem adjusted_square_product (T : Finset ℕ) (prime : ∀ p∈T, p.Prime ∧ 3≤p) (d f : ℕ) :
    (∏ p∈T, (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (if p=3 then d else if p=17 then f else 2)) ≤
      (3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17) := by
  let U := (T.erase 3).erase 17
  let V := insert 3 (insert 17 U)
  have n3 : 3∉U := by simp [U]
  have n17 : 17∉U := by simp [U]
  have sub : T ⊆ V := by
    intro p hp
    by_cases h : p=3 <;> by_cases g : p=17 <;> simp_all [V,U]
  have pv : ∀ p∈V, p.Prime ∧ 3≤p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · decide
    · rcases Finset.mem_insert.mp hp with rfl|hp
      · decide
      · exact prime p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  let W := fun p : ℕ => (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (if p=3 then d else if p=17 then f else 2)
  have up := Finset.prod_le_prod_of_subset_of_one_le (f:=W) sub
    (fun p _ => (by dsimp [W]; positivity)) (fun p _ _ => local_one ..)
  have eq : (∏ p∈U, W p) = ∏ p∈U, (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 : p≠3 := fun e => n3 (e ▸ hp)
    have hp17 : p≠17 := fun e => n17 (e ▸ hp)
    simp [W,hp3,hp17]
  have cap := odd_square_product V pv
  dsimp only [V] at up cap
  rw [Finset.prod_insert (by simp [n3]),Finset.prod_insert n17,eq] at up
  rw [Finset.prod_insert (by simp [n3]),Finset.prod_insert n17] at cap
  change _ ≤ W 3*(W 17*_) at up
  have w3 : W 3=(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d := by simp [W]
  have w17 : W 17=(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f := by simp [W]
  rw [w3,w17] at up
  apply up.trans
  have mult := mul_le_mul_of_nonneg_left cap (show 0 ≤ ((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17) by dsimp; positivity)
  calc
    _ = ((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
        ((fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3*((fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17*(∏ p∈U,(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p))) := by dsimp only; ring
    _ ≤ _ := mult.trans_eq (by ring)



theorem exponent_total {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (h2 : r≠2) :
    (∑ p∈n.primeFactors, (1+p^n.factorization p).factorization r) = n.factorization r := by
  have h := congrArg (fun x : ℕ => x.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
  change (∏ p∈n.primeFactors, (1+p^n.factorization p)).factorization r = (2*n).factorization r at h
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hu.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dv => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp dv)),
    zero_add] at h
  exact h

theorem source_budget {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (h2 : r≠2)
    {A : Finset ℕ} (sub : A⊆n.primeFactors) :
    (∑ p∈A, (1+p^n.factorization p).factorization r) ≤ n.factorization r := by
  rw [←exponent_total hu hr h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem source_pair {n r p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (h2 : r≠2) (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) (h : p≠q) :
    (1+p^n.factorization p).factorization r + (1+q^n.factorization q).factorization r ≤
      n.factorization r := by
  have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  simpa [Finset.sum_pair h] using source_budget hu hr h2 sub

theorem source_triple {n r p q t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (h2 : r≠2) (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) (ht : t∈n.primeFactors)
    (pq : p≠q) (pt : p≠t) (qt : q≠t) :
    (1+p^n.factorization p).factorization r + (1+q^n.factorization q).factorization r +
      (1+t^n.factorization t).factorization r ≤ n.factorization r := by
  have sub : ({p,q,t}:Finset ℕ)⊆n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  simpa [Finset.sum_insert, pq,pt,qt,add_assoc] using source_budget hu hr h2 sub

theorem simple_data {p n : ℕ} (hp : p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) :
    p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := Finset.mem_filter.mp hp

theorem simple_lower {p n : ℕ} (hp : p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) (e : 2≤n.factorization 3) :
    p.Prime ∧ 5≤p := by
  obtain ⟨mem,h2,exp⟩ := simple_data hp
  have pr := Nat.prime_of_mem_primeFactors mem
  have lo := pr.two_le
  refine ⟨pr,?_⟩
  have h3 : p≠3 := by rintro rfl; omega
  have h4 : p≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pr
  omega

theorem valuation_lower {r x t : ℕ} (pr : r.Prime) (x0 : x≠0) (dv : r^t∣x) :
    t≤x.factorization r := (pr.pow_dvd_iff_le_factorization x0).mp dv

theorem missing_at_three {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 3=3) :
    5∉(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n ∨ 11∉(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n ∨ 17∉(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n := by
  by_contra! bad
  obtain ⟨h5,_,v5⟩ := simple_data bad.1
  obtain ⟨h11,_,v11⟩ := simple_data bad.2.1
  obtain ⟨h17,_,v17⟩ := simple_data bad.2.2
  have b := source_triple hu Nat.prime_three (by decide) h5 h11 h17 (by decide) (by decide) (by decide)
  rw [v5,v11,v17,e] at b
  have h1 := valuation_lower (x:=1+5^1) (t:=1) Nat.prime_three (by decide) (by decide)
  have h2 := valuation_lower (x:=1+11^1) (t:=1) Nat.prime_three (by decide) (by decide)
  have h3 := valuation_lower (x:=1+17^1) (t:=2) Nat.prime_three (by decide) (by decide)
  omega

theorem restrictions_at_two {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 3=2)
    (h5 : 5∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) :
    (∀ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, p%5≠4) ∧
    (∀ p∈n.primeFactors, p=17 → 3≤n.factorization p) ∧
    (∀ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, ∀ q∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, p≠5 → q≠5 → p%3=2 → q%3=2 → p=q) := by
  obtain ⟨mem5,_,v5⟩ := simple_data h5
  have mem3 : 3∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have pr5 : Nat.Prime 5 := by decide
  have v35 : 1≤(1+3^n.factorization 3).factorization 5 := by rw [e]; exact valuation_lower pr5 (by decide) (by decide)
  have v53 : 1≤(1+5^n.factorization 5).factorization 3 := by rw [v5]; exact valuation_lower Nat.prime_three (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · intro p hp hm
    obtain ⟨mem,_,v⟩ := simple_data hp
    have np : 3≠p := by rintro rfl; omega
    have b := source_pair hu pr5 (by decide) mem3 mem np
    rw [v5,v,pow_one] at b
    have h := pr5.factorization_pos_of_dvd (show 1+p≠0 by omega) (show 5∣1+p by omega)
    omega
  · rintro p h17 rfl
    have pos := (Nat.prime_of_mem_primeFactors h17).factorization_pos_of_dvd hu.2.ne' (Nat.dvd_of_mem_primeFactors h17)
    by_contra! small
    rcases (show n.factorization 17=1 ∨ n.factorization 17=2 by omega) with v|v
    · have b := source_pair hu Nat.prime_three (by decide) mem5 h17 (by decide)
      rw [v,e] at b
      have := valuation_lower (x:=1+17^1) (t:=2) Nat.prime_three (by decide) (by decide)
      omega
    · have b := source_pair hu pr5 (by decide) mem3 h17 (by decide)
      rw [v,v5] at b
      have := valuation_lower (x:=1+17^2) (t:=1) pr5 (by decide) (by decide)
      omega
  · intro p hp q hq p5 q5 pm qm
    by_contra pq
    obtain ⟨mp,_,vp⟩ := simple_data hp
    obtain ⟨mq,_,vq⟩ := simple_data hq
    have b := source_triple hu Nat.prime_three (by decide) mem5 mp mq (Ne.symm p5) (Ne.symm q5) pq
    rw [vp,vq,pow_one,pow_one,e] at b
    have hp3 := Nat.prime_three.factorization_pos_of_dvd (show 1+p≠0 by omega) (show 3∣1+p by omega)
    have hq3 := Nat.prime_three.factorization_pos_of_dvd (show 1+q≠0 by omega) (show 3∣1+q by omega)
    omega


theorem local_decreasing {p a b : ℕ} (h : 1≤p) (ab : a≤b) : (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p b≤(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p a := by
  have one : (1:ℚ)≤p := by exact_mod_cast h
  have pos : 0<(p:ℚ) := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ one ab)) _

theorem simple_factor {p : ℕ} (hp : 0<p) : (fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) p*(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p=(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p 1 := by
  have pos : 0<(p:ℚ) := by exact_mod_cast hp
  dsimp
  field_simp

theorem exponent_two_bound {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (card : 2≤S.card) :
    ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card+1≤n.factorization 2 := by
  have ds : Disjoint S ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨pr,_,sq⟩ := (hs p).mp hp
    have lo := (pr.pow_dvd_iff_le_factorization hu.2.ne').mp sq
    have hi := (Finset.mem_filter.mp h).2.2
    omega
  have sub : S∪((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) ⊆ ((fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨pr,h2,sq⟩ := (hs p).mp h
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hu.2.ne'⟩,h2⟩
    · have hh := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hh.1,hh.2.1⟩
  have part := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint ds] at part
  have cap := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hu
  rw [Nat.factorization_def n Nat.prime_two]
  dsimp only at part ⊢
  omega

theorem abundance_bound {n d f : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (two : 2∈n.primeFactors) (lo : 2≤n.factorization 3) (hd : d≤n.factorization 3)
    (hf : f=2 ∨ (∀ p∈n.primeFactors, p=17 → 3≤n.factorization p) ∧ f=3) :
    2≤(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 (n.factorization 2)*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*
      ((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*(∏ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) := by
  have oddpos : ∀ p∈(fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n, p.Prime ∧ 3≤p := by
    intro p hp
    obtain ⟨mem,hn⟩ := Finset.mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    have := pr.two_le
    exact ⟨pr,by omega⟩
  have eqp : (∏ p∈n.primeFactors,(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (n.factorization p))=2 := by
    have hn0 : (n:ℚ)≠0 := by exact_mod_cast hu.2.ne'
    have num : (∏ p∈n.primeFactors, (1+(p:ℚ)^n.factorization p))=2*n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
    have den : (∏ p∈n.primeFactors, (p:ℚ)^n.factorization p)=n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hu.2.ne'
    have eq : ∀ p∈n.primeFactors, (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (n.factorization p)=
        (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      intro p hp
      have pos : 0<(p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      dsimp
      field_simp
      ring
    rw [Finset.prod_congr rfl eq, Finset.prod_div_distrib,num,den]
    field_simp
  have odd_eq : n.primeFactors.erase 2=(fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n := by ext p; simp only [Finset.mem_erase,Finset.mem_filter]; tauto
  rw [←Finset.mul_prod_erase _ _ two,odd_eq] at eqp
  let low := fun p : ℕ => if p=3 then d else if p=17 then f else 2
  let extra := fun p : ℕ => if p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n then (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p else 1
  have point : ∀ p∈(fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n, (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (n.factorization p) ≤ (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (low p)*extra p := by
    intro p hp
    obtain ⟨m,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,p3⟩ := oddpos p hp
    have pos := pr.factorization_pos_of_dvd hu.2.ne' (Nat.dvd_of_mem_primeFactors m)
    by_cases hs : p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n
    · have one := (Finset.mem_filter.mp hs).2.2
      have np : p≠3 := by rintro rfl; omega
      have l : low p=2 := by
        dsimp [low]; rw [if_neg np]
        by_cases ne : p=17
        · rcases hf with f2|⟨h17,_⟩
          · simp [f2]
          · have := h17 p m ne; omega
        · simp [ne]
      rw [one,l]; simp only [extra,if_pos hs]; exact (simple_factor (by omega)).ge
    · have b : 2≤n.factorization p := by
        by_contra! small
        exact hs (Finset.mem_filter.mpr ⟨m,hn,by omega⟩)
      have l : low p≤n.factorization p := by
        dsimp [low]
        split_ifs with a b17
        · simpa [a] using hd
        · rcases hf with rfl|⟨h17,rfl⟩
          · exact b
          · exact h17 p m b17
        · exact b
      simp only [extra,if_neg hs,mul_one]
      exact local_decreasing (by omega) l
  have prod := Finset.prod_le_prod (s:=(fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n)
    (f:=fun p=>(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (n.factorization p)) (g:=fun p=>(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) p (low p)*extra p)
    (fun p _=> le_trans zero_le_one (local_one p _)) point
  have sub : ((fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n).filter (·∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n)=(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n := by
    ext p; simp only [Finset.mem_filter]; tauto
  have extrac : (∏ p∈(fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n,extra p)=∏ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p := by
    dsimp only [extra]
    rw [←Finset.prod_filter,sub]
  rw [Finset.prod_mul_distrib,extrac] at prod
  have up := adjusted_square_product ((fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n) oddpos d f
  have mult := mul_le_mul_of_nonneg_right up (Finset.prod_nonneg (s:=(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) (fun p _ => by dsimp; positivity))
  have final := mul_le_mul_of_nonneg_left (prod.trans mult) (le_trans zero_le_one (local_one 2 (n.factorization 2)))
  rw [eqp] at final
  simpa only [mul_assoc] using final

theorem template_bound {J B : Finset ℕ} {k t : ℕ} (size : J.card≤k) (t3 : 3≤t)
    (valid : ∀ p∈B, 3≤p ∧ p≤t) (cover : ∀ p∈J, p<t → p∈B) :
    (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) ≤ ((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t)^k * ∏ p∈B,((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t) := by
  let g := fun p : ℕ => if p∈B then (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t else 1
  have wt := boost_one (p:=t) (by omega)
  have wtpos : 0< (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t := by linarith
  have point : ∀ p∈J, (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p≤ (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t*g p := by
    intro p hp
    by_cases h : p∈B
    · simp only [g,if_pos h]
      exact le_of_eq (by field_simp)
    · simp only [g,if_neg h,mul_one]
      exact boost_antitone t3 (by by_contra! small; exact h (cover p hp small))
  have prod := Finset.prod_le_prod (s:=J) (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) (g:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t*g p)
    (fun p _=>by dsimp; positivity) point
  rw [Finset.prod_mul_distrib,Finset.prod_const] at prod
  have subset : J.filter (·∈B) ⊆ B := fun _ hp => (Finset.mem_filter.mp hp).2
  have up := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t) subset
    (fun p _=>by dsimp; positivity) (by
      intro p hp _
      rw [le_div_iff₀ wtpos,one_mul]
      exact boost_antitone (valid p hp).1 (valid p hp).2)
  have pg : (∏ p∈J,g p)≤(∏ p∈B,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t) := by
    dsimp only [g]
    rw [←Finset.prod_filter]
    exact up
  apply prod.trans
  exact mul_le_mul (pow_le_pow_right₀ wt size) pg
    (Finset.prod_nonneg fun p _ => by dsimp [g]; split <;> positivity) (by positivity)


/-- A repeated odd prime divides one component twice or divides two distinct components. -/
theorem repeated_sources {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (odd : r≠2) :
    r^2∣n ↔ (∃ p∈n.primeFactors, r^2∣1+p^n.factorization p) ∨
      (∃ p∈n.primeFactors, ∃ q∈n.primeFactors, p≠q ∧ r∣1+p^n.factorization p ∧ r∣1+q^n.factorization q) := by
  let w := fun p : ℕ => (1+p^n.factorization p).factorization r
  have total : (∑ p∈n.primeFactors,w p)=n.factorization r := exponent_total hu pr odd
  have sq (p : ℕ) : r^2∣1+p^n.factorization p ↔ 2≤w p :=
    pr.pow_dvd_iff_le_factorization (by positivity)
  have single (p : ℕ) : r∣1+p^n.factorization p ↔ 1≤w p := by
    simpa using (pr.pow_dvd_iff_le_factorization (k:=1) (by positivity : 1+p^n.factorization p≠0))
  rw [pr.pow_dvd_iff_le_factorization hu.2.ne']
  constructor
  · intro repeated
    by_cases any_square : ∃ p∈n.primeFactors, r^2∣1+p^n.factorization p
    · exact .inl any_square
    right
    by_contra no_pair
    have pos : ∃ p∈n.primeFactors, w p≠0 := by
      by_contra! all_zero
      rw [Finset.sum_eq_zero (fun p hp => all_zero p hp)] at total
      omega
    obtain ⟨p,hp,wp⟩ := pos
    have others : ∀ q∈n.primeFactors, q≠p → w q=0 := by
      intro q hq ne
      by_contra nq
      exact no_pair ⟨p,hp,q,hq,ne.symm,(single p).mpr (by omega),(single q).mpr (by omega)⟩
    rw [Finset.sum_eq_single p others (fun h => (h hp).elim)] at total
    exact any_square ⟨p,hp,(sq p).mpr (by omega)⟩
  · rintro (⟨p,hp,h⟩|⟨p,hp,q,hq,ne,dv1,dv2⟩)
    · exact ((sq p).mp h).trans ((Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hp).trans_eq total)
    · have bud := source_pair hu pr odd hp hq ne
      change w p+w q≤n.factorization r at bud
      have p1 := (single p).mp dv1
      have q1 := (single q).mp dv2
      omega

/-- The two source counts are disjoint and add up to the full repeated-prime count. -/
theorem count_repeated_sources {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) :
    S.card=(n.primeFactors.filter (fun r => r≠2 ∧ ∃ p∈n.primeFactors, r^2∣1+p^n.factorization p)).card+
      (n.primeFactors.filter (fun r => r≠2 ∧ (∀ p∈n.primeFactors, ¬r^2∣1+p^n.factorization p) ∧
        ∃ p∈n.primeFactors, ∃ q∈n.primeFactors, p≠q ∧ r∣1+p^n.factorization p ∧ r∣1+q^n.factorization q)).card := by
  classical
  let U := n.primeFactors.filter (fun r => r≠2 ∧ ∃ p∈n.primeFactors, r^2∣1+p^n.factorization p)
  let V := n.primeFactors.filter (fun r => r≠2 ∧ (∀ p∈n.primeFactors, ¬r^2∣1+p^n.factorization p) ∧
      ∃ p∈n.primeFactors, ∃ q∈n.primeFactors, p≠q ∧ r∣1+p^n.factorization p ∧ r∣1+q^n.factorization q)
  have equal : S=U∪V := by
    ext r
    rw [hs,Finset.mem_union]
    simp only [U,V,Finset.mem_filter]
    constructor
    · rintro ⟨pr,h2,dv⟩
      have mem := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self r (by decide : 2≠0)).trans dv,hu.2.ne'⟩
      have cases := (repeated_sources hu pr h2).mp dv
      by_cases square : ∃ p∈n.primeFactors, r^2∣1+p^n.factorization p
      · exact .inl ⟨mem,h2,square⟩
      · exact .inr ⟨mem,h2,fun p hp h => square ⟨p,hp,h⟩,cases.resolve_left square⟩
    · rintro (⟨mem,h2,square⟩|⟨mem,h2,_,pair⟩)
      · have pr := Nat.prime_of_mem_primeFactors mem
        exact ⟨pr,h2,(repeated_sources hu pr h2).mpr (.inl square)⟩
      · have pr := Nat.prime_of_mem_primeFactors mem
        exact ⟨pr,h2,(repeated_sources hu pr h2).mpr (.inr pair)⟩
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro r hr hs'
    obtain ⟨p,hp,h⟩ := (Finset.mem_filter.mp hr).2.2
    exact (Finset.mem_filter.mp hs').2.2.1 p hp h
  exact (congrArg Finset.card equal).trans (Finset.card_union_of_disjoint disj)


/-- Replace the possible extra prime congruent to two modulo three by eleven. -/
theorem restricted_simple_product {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3=2) (five : 5∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) :
    ∃ J : Finset ℕ, J.card=((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card ∧
      (∀ p∈J, p.Prime ∧ 5≤p ∧ (p=5 ∨ p=11 ∨ (p%3=1 ∧ p%5≠4))) ∧
      (∏ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)≤∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p := by
  obtain ⟨m5,_,unique⟩ := restrictions_at_two hu he five
  have prime := fun p (hp : p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) => simple_lower hp (show 2≤n.factorization 3 by omega)
  have good {p : ℕ} (hp : p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) (no : ¬(p≠5 ∧ p%3=2)) :
      p.Prime ∧ 5≤p ∧ (p=5 ∨ p=11 ∨ (p%3=1 ∧ p%5≠4)) := by
    obtain ⟨pr,lo⟩ := prime p hp
    refine ⟨pr,lo,?_⟩
    by_cases h : p=5
    · exact .inl h
    have nd : ¬ 3∣p := fun dv => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dv)
    exact .inr (.inr ⟨by omega,m5 p hp⟩)
  by_cases exists_bad : ∃ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, p≠5 ∧ p%3=2
  · obtain ⟨q,hq,q5,qm⟩ := exists_bad
    let T := ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).erase q
    have clean : ∀ p∈T, ¬(p≠5 ∧ p%3=2) := by
      intro p hp bad
      have hv := Finset.mem_erase.mp hp
      exact hv.1 (unique p hv.2 q hq bad.1 q5 bad.2 qm)
    have fresh : 11∉T := fun h => clean 11 h ⟨by decide,by decide⟩
    refine ⟨insert 11 T,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh]
      exact Finset.card_erase_add_one hq
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|h
      · decide
      · exact good (Finset.mem_of_mem_erase h) (clean p h)
    · have lo : 11≤q := by
        obtain ⟨pr,p5⟩ := prime q hq
        have tab : ∀ i : Fin 11, (i:ℕ).Prime → 5≤(i:ℕ) → (i:ℕ)%3=2 → (i:ℕ)=5 := by decide
        by_contra! h
        exact q5 (tab ⟨q,h⟩ pr p5 qm)
      rw [Finset.prod_insert fresh, ← Finset.mul_prod_erase ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) (fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) hq]
      exact mul_le_mul_of_nonneg_right (boost_antitone (by decide) lo) (Finset.prod_nonneg (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) fun p _ => by dsimp; positivity)
  · refine ⟨(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n,rfl,?_,le_rfl⟩
    exact fun p hp => good hp (fun bad => exists_bad ⟨p,hp,bad⟩)

/-- Test a sharp finite list of allowed small primes against the abundance 2. -/
theorem test_template {J B : Finset ℕ} {k t u d f : ℕ} (size : J.card≤k) (t3 : 3≤t)
    (valid : ∀ p∈B, 3≤p ∧ p≤t) (cover : ∀ p∈J, p<t → p∈B)
    (numeric : (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 u*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t)^k * ∏ p∈B,((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t))<2) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 u*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
        (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (template_bound size t3 valid cover)
    (by dsimp; positivity)) numeric

theorem small_0 {J : Finset ℕ} (size : J.card≤0) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 1*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 5, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈(∅:Finset ℕ) := by decide +kernel
  apply test_template (t:=5) (B:=(∅:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem small_1 {J : Finset ℕ} (size : J.card≤1) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 2*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 5, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈({5}:Finset ℕ) := by decide +kernel
  apply test_template (t:=5) (B:=({5}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem small_2 {J : Finset ℕ} (size : J.card≤2) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 3*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 7, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈({5,7}:Finset ℕ) := by decide +kernel
  apply test_template (t:=7) (B:=({5,7}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem small_3 {J : Finset ℕ} (size : J.card≤3) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 4*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 11, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈({5,7,11}:Finset ℕ) := by decide +kernel
  apply test_template (t:=11) (B:=({5,7,11}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem small_4 {J : Finset ℕ} (size : J.card≤4) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 5*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 13, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈({5,7,11,13}:Finset ℕ) := by decide +kernel
  apply test_template (t:=13) (B:=({5,7,11,13}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem small_5 {J : Finset ℕ} (size : J.card≤5) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 6*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 17, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈({5,7,11,13,17}:Finset ℕ) := by decide +kernel
  apply test_template (t:=17) (B:=({5,7,11,13,17}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem three_large {J : Finset ℕ} (size : J.card≤8) (valid : ∀ p∈J, p.Prime ∧ 5≤p) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 7*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 4/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 29, let p : ℕ := i.val; (p.Prime ∧ 5≤p) → p∈({5,7,11,13,17,19,23,29}:Finset ℕ) := by decide +kernel
  apply test_template (t:=29) (B:=({5,7,11,13,17,19,23,29}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem three_missing_5 {J : Finset ℕ} (size : J.card≤8) (valid : ∀ p∈J, p.Prime ∧ 5≤p ∧ p≠5) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 7*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 3/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 31, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p≠5) → p∈({7,11,13,17,19,23,29,31}:Finset ℕ) := by decide +kernel
  apply test_template (t:=31) (B:=({7,11,13,17,19,23,29,31}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem three_missing_11 {J : Finset ℕ} (size : J.card≤8) (valid : ∀ p∈J, p.Prime ∧ 5≤p ∧ p≠11) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 7*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 3/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 31, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p≠11) → p∈({5,7,13,17,19,23,29,31}:Finset ℕ) := by decide +kernel
  apply test_template (t:=31) (B:=({5,7,13,17,19,23,29,31}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem three_missing_17 {J : Finset ℕ} (size : J.card≤8) (valid : ∀ p∈J, p.Prime ∧ 5≤p ∧ p≠17) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 7*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 3/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 31, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p≠17) → p∈({5,7,11,13,19,23,29,31}:Finset ℕ) := by decide +kernel
  apply test_template (t:=31) (B:=({5,7,11,13,19,23,29,31}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem two_missing_five {J : Finset ℕ} (size : J.card≤8) (valid : ∀ p∈J, p.Prime ∧ 5≤p ∧ p≠5) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 7*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 31, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p≠5) → p∈({7,11,13,17,19,23,29,31}:Finset ℕ) := by decide +kernel
  apply test_template (t:=31) (B:=({7,11,13,17,19,23,29,31}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem two_dense_7 {J : Finset ℕ} (size : J.card≤7) (valid : ∀ p∈J, p.Prime ∧ 5≤p ∧ (p=5 ∨ p=11 ∨ (p%3=1 ∧ p%5≠4))) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 7*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 3/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 43, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ (p=5 ∨ p=11 ∨ (p%3=1 ∧ p%5≠4))) → p∈({5,7,11,13,31,37,43}:Finset ℕ) := by decide +kernel
  apply test_template (t:=43) (B:=({5,7,11,13,31,37,43}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel

theorem two_dense_8 {J : Finset ℕ} (size : J.card≤8) (valid : ∀ p∈J, p.Prime ∧ 5≤p ∧ (p=5 ∨ p=11 ∨ (p%3=1 ∧ p%5≠4))) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 9*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 3/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*
      (∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)<2 := by
  have table : ∀ i : Fin 61, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ (p=5 ∨ p=11 ∨ (p%3=1 ∧ p%5≠4))) → p∈({5,7,11,13,31,37,43,61}:Finset ℕ) := by decide +kernel
  apply test_template (t:=61) (B:=({5,7,11,13,31,37,43,61}:Finset ℕ)) size (by decide) (by decide)
    (fun p hp ht => table ⟨p,ht⟩ (valid p hp))
  decide +kernel



theorem nine_simple_primes {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (card : 2≤S.card) (three : 3∈S) :
    9≤((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card := by
  have a := exponent_two_bound hu hs card
  have e2 := (Nat.prime_three.pow_dvd_iff_le_factorization hu.2.ne').mp ((hs 3).mp three).2.2
  have mem2 : 2∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have valid : ∀ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, p.Prime ∧ 5≤p := fun _ hp => simple_lower hp e2
  have lower {u d f : ℕ} {J : Finset ℕ} (ua : u≤n.factorization 2) (de : d≤n.factorization 3)
      (fe : f=2 ∨ (∀ p∈n.primeFactors, p=17 → 3≤n.factorization p) ∧ f=3)
      (dom : (∏ p∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)≤∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) :
      2≤(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 u*(3041/2500)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 d/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3)*((fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 f/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17)*(∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) := by
    apply (abundance_bound hu mem2 e2 de fe).trans
    have loc := local_decreasing (p:=2) (by decide) ua
    have wpos {T : Finset ℕ} : 0≤∏ p∈T,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p := Finset.prod_nonneg (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) fun p _=>by dsimp; positivity
    apply mul_le_mul _ dom wpos
    · dsimp; positivity
    · gcongr
  by_contra size
  have k8 : ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card≤8 := Nat.le_of_lt_succ (Nat.lt_of_not_ge size)
  by_cases small : ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card≤5
  · generalize h : ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card=k at small
    interval_cases k
    · have up := small_0 h.le valid
      exact (not_lt_of_ge (lower (u:=1) (by omega) e2 (.inl rfl) le_rfl)) up
    · have up := small_1 h.le valid
      exact (not_lt_of_ge (lower (u:=2) (by omega) e2 (.inl rfl) le_rfl)) up
    · have up := small_2 h.le valid
      exact (not_lt_of_ge (lower (u:=3) (by omega) e2 (.inl rfl) le_rfl)) up
    · have up := small_3 h.le valid
      exact (not_lt_of_ge (lower (u:=4) (by omega) e2 (.inl rfl) le_rfl)) up
    · have up := small_4 h.le valid
      exact (not_lt_of_ge (lower (u:=5) (by omega) e2 (.inl rfl) le_rfl)) up
    · have up := small_5 h.le valid
      exact (not_lt_of_ge (lower (u:=6) (by omega) e2 (.inl rfl) le_rfl)) up
  have a7 : 7≤n.factorization 2 := by omega
  by_cases high : 4≤n.factorization 3
  · have up := three_large k8 valid
    exact (not_lt_of_ge (lower a7 high (.inl rfl) le_rfl)) up
  have miss {p : ℕ} (h : p∉(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) : ∀ q∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n, q.Prime ∧ 5≤q ∧ q≠p := by
    intro q hq
    exact ⟨(valid q hq).1,(valid q hq).2,fun e => h (e ▸ hq)⟩
  by_cases e3 : n.factorization 3=3
  · have need := lower a7 e3.ge (f:=2) (.inl rfl) (J:=(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) le_rfl
    rcases missing_at_three hu e3 with m|m|m
    · exact (not_lt_of_ge need) (three_missing_5 k8 (miss m))
    · exact (not_lt_of_ge need) (three_missing_11 k8 (miss m))
    · exact (not_lt_of_ge need) (three_missing_17 k8 (miss m))
  have e : n.factorization 3=2 := by omega
  by_cases five : 5∈(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n
  · obtain ⟨J,sizeJ,prime,dom⟩ := restricted_simple_product hu e five
    have f3 := (restrictions_at_two hu e five).2.1
    by_cases below : J.card≤7
    · exact (not_lt_of_ge (lower a7 e2 (.inr ⟨f3,rfl⟩) dom)) (two_dense_7 below prime)
    · exact (not_lt_of_ge (lower (u:=9) (by omega) e2 (.inr ⟨f3,rfl⟩) dom))
        (two_dense_8 (by omega) prime)
  · exact (not_lt_of_ge (lower a7 e2 (.inl rfl) le_rfl)) (two_missing_five k8 (miss five))

/-- Counting two, the repeated primes and the simple primes gives twelve distinct primes. -/
theorem twelve_distinct_primes {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (card : 2≤S.card) (three : 3∈S) :
    12≤n.primeFactors.card := by
  have nine := nine_simple_primes hu hs card three
  have a := exponent_two_bound hu hs card
  have mem2 : 2∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have ds : Disjoint S ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n) := by
    apply Finset.disjoint_left.mpr
    intro p h h'
    obtain ⟨pr,_,dv⟩ := (hs p).mp h
    have exp := (pr.pow_dvd_iff_le_factorization hu.2.ne').mp dv
    have one := (simple_data h').2.2
    omega
  have sub : S∪(fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n⊆n.primeFactors.erase 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hp|hp
    · obtain ⟨pr,ne,dv⟩ := (hs p).mp hp
      exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans dv,hu.2.ne'⟩⟩
    · exact Finset.mem_erase.mpr ⟨(simple_data hp).2.1,(simple_data hp).1⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint ds] at count
  have total := Finset.card_erase_add_one mem2
  omega


/-- Each odd component consumes one factor of two. A simple prime congruent to three
modulo four consumes another, and one congruent to seven modulo eight consumes a third. -/
theorem two_budget {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (rep : 2≤S.card) :
    ((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).card+1+(((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).filter (fun p=>p%4=3)).card+(((fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n).filter (fun p=>p%8=7)).card
      ≤ n.factorization 2 := by
  classical
  let O := (fun n : ℕ => Finset.filter (fun p => p≠2) (Nat.primeFactors n)) n
  let J := (fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n
  let U := J.filter (fun p=>p%4=3)
  let V := J.filter (fun p=>p%8=7)
  let w := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have hnonempty {p : ℕ} (hp : p∈J) : p∈O := by
    have m := simple_data hp
    exact Finset.mem_filter.mpr ⟨m.1,m.2.1⟩
  have usub {p : ℕ} (v : p∈V) : p∈U := by
    obtain ⟨j,res⟩ := Finset.mem_filter.mp v
    exact Finset.mem_filter.mpr ⟨j,by omega⟩
  have ds : Disjoint S J := by
    apply Finset.disjoint_left.mpr
    intro p hp hj
    obtain ⟨pr,_,dv⟩ := (hs p).mp hp
    have hi := (pr.pow_dvd_iff_le_factorization hu.2.ne').mp dv
    have one := (simple_data hj).2.2
    omega
  have supp : S∪J⊆O := by
    intro p hp
    rcases Finset.mem_union.mp hp with rep|simple
    · obtain ⟨pr,ne,dv⟩ := (hs p).mp rep
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans dv,hu.2.ne'⟩,ne⟩
    · exact hnonempty simple
  have lower := Finset.card_le_card supp
  rw [Finset.card_union_of_disjoint ds] at lower
  have total : (∑ p∈n.primeFactors,w p)=1+n.factorization 2 := by
    have h := congrArg (fun x : ℕ => x.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
    change (∏ p∈n.primeFactors,(1+p^n.factorization p)).factorization 2=(2*n).factorization 2 at h
    rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,Nat.factorization_mul (by decide) hu.2.ne',
      Finsupp.add_apply,Nat.prime_two.factorization_self] at h
    exact h
  have point : ∀ p∈O, (1:ℕ)+(if p∈U then 1 else 0)+(if p∈V then 1 else 0)≤w p := by
    intro p hp
    by_cases v : p∈V
    · rw [if_pos (usub v),if_pos v]
      obtain ⟨j,m⟩ := Finset.mem_filter.mp v
      dsimp [w]
      rw [(simple_data j).2.2,pow_one]
      exact valuation_lower Nat.prime_two (by omega) (by change 8∣1+p; omega)
    by_cases u : p∈U
    · rw [if_pos u,if_neg v]
      obtain ⟨j,m⟩ := Finset.mem_filter.mp u
      dsimp [w]
      rw [(simple_data j).2.2,pow_one]
      exact valuation_lower Nat.prime_two (by omega) (by change 4∣1+p; omega)
    · rw [if_neg u,if_neg v]
      obtain ⟨hpr,ne⟩ := Finset.mem_filter.mp hp
      have odd := (Nat.prime_of_mem_primeFactors hpr).odd_of_ne_two ne
      have dv : 2∣1+p^n.factorization p := by
        rw [add_comm,←even_iff_two_dvd];exact (odd.pow).add_one
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) dv
  have trim (A : Finset ℕ) (hA : A⊆O) : (∑ p∈O, if p∈A then 1 else 0)=A.card := by
    rw [←Finset.sum_filter]
    have h : O.filter (·∈A)=A := by ext p; simp only [Finset.mem_filter]; exact ⟨And.right,fun a=>⟨hA a,a⟩⟩
    simp [h]
  have bound := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,mul_one,
    trim U (fun p hp=>hnonempty (Finset.mem_filter.mp hp).1),
    trim V (fun p hp=>hnonempty (Finset.mem_filter.mp hp).1)] at bound
  have sub : O⊆n.primeFactors := Finset.filter_subset _ _
  have upper := (Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => Nat.zero_le _)).trans_eq total
  change J.card+1+U.card+V.card≤n.factorization 2
  omega

theorem mod_four_test {G E C D : Finset ℕ} {g e t u : ℕ} (gs : G.card≤g) (es : E.card≤e)
    (t3 : 3≤t) (u3 : 3≤u) (validg : ∀ p∈C, 3≤p ∧ p≤t) (valide : ∀ p∈D, 3≤p ∧ p≤u)
    (cg : ∀ p∈G, p<t → p∈C) (ce : ∀ p∈E, p<u → p∈D)
    (num : (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t)^g * ∏ p∈C,((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t))*
      (((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) u)^e * ∏ p∈D,((fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) u)))<2) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p))<2 := by
  have gg := template_bound gs t3 validg cg
  have ee := template_bound es u3 valide ce
  apply lt_of_le_of_lt _ num
  apply mul_le_mul_of_nonneg_left _ (by dsimp; positivity)
  exact mul_le_mul gg ee (Finset.prod_nonneg (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) fun _ _=>by dsimp; positivity)
    (by apply mul_nonneg (by dsimp; positivity); exact Finset.prod_nonneg (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p/(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) t) fun _ _=>by dsimp; positivity)

theorem mod_four_no_extra {G E : Finset ℕ} (gs : G.card≤11) (es : E.card≤0)
    (vg : ∀ p∈G, p.Prime ∧ 5≤p ∧ p%4=1) (ve : ∀ p∈E, p.Prime ∧ 5≤p ∧ False) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p))<2 := by
  have cg : ∀ i : Fin 97, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%4=1) → p∈({5,13,17,29,37,41,53,61,73,89,97}:Finset ℕ) := by decide +kernel
  have ce : ∀ i : Fin 5, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ False) → p∈(∅:Finset ℕ) := by decide +kernel
  apply mod_four_test (C:=({5,13,17,29,37,41,53,61,73,89,97}:Finset ℕ)) (D:=(∅:Finset ℕ)) (t:=97) (u:=5) gs es
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp ht=>cg ⟨p,ht⟩ (vg p hp)) (fun p hp ht=>ce ⟨p,ht⟩ (ve p hp))
  decide +kernel

theorem mod_four_one_low {G E : Finset ℕ} (gs : G.card≤9) (es : E.card≤1)
    (vg : ∀ p∈G, p.Prime ∧ 5≤p ∧ p%4=1) (ve : ∀ p∈E, p.Prime ∧ 5≤p ∧ p%8=3) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p))<2 := by
  have cg : ∀ i : Fin 73, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%4=1) → p∈({5,13,17,29,37,41,53,61,73}:Finset ℕ) := by decide +kernel
  have ce : ∀ i : Fin 11, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%8=3) → p∈({11}:Finset ℕ) := by decide +kernel
  apply mod_four_test (C:=({5,13,17,29,37,41,53,61,73}:Finset ℕ)) (D:=({11}:Finset ℕ)) (t:=73) (u:=11) gs es
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp ht=>cg ⟨p,ht⟩ (vg p hp)) (fun p hp ht=>ce ⟨p,ht⟩ (ve p hp))
  decide +kernel

theorem mod_four_one_high {G E : Finset ℕ} (gs : G.card≤8) (es : E.card≤1)
    (vg : ∀ p∈G, p.Prime ∧ 5≤p ∧ p%4=1) (ve : ∀ p∈E, p.Prime ∧ 5≤p ∧ p%8=7) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p))<2 := by
  have cg : ∀ i : Fin 61, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%4=1) → p∈({5,13,17,29,37,41,53,61}:Finset ℕ) := by decide +kernel
  have ce : ∀ i : Fin 7, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%8=7) → p∈({7}:Finset ℕ) := by decide +kernel
  apply mod_four_test (C:=({5,13,17,29,37,41,53,61}:Finset ℕ)) (D:=({7}:Finset ℕ)) (t:=61) (u:=7) gs es
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp ht=>cg ⟨p,ht⟩ (vg p hp)) (fun p hp ht=>ce ⟨p,ht⟩ (ve p hp))
  decide +kernel

theorem mod_four_two_low {G E : Finset ℕ} (gs : G.card≤7) (es : E.card≤2)
    (vg : ∀ p∈G, p.Prime ∧ 5≤p ∧ p%4=1) (ve : ∀ p∈E, p.Prime ∧ 5≤p ∧ p%8=3) :
    (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p))<2 := by
  have cg : ∀ i : Fin 53, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%4=1) → p∈({5,13,17,29,37,41,53}:Finset ℕ) := by decide +kernel
  have ce : ∀ i : Fin 19, let p : ℕ := i.val; (p.Prime ∧ 5≤p ∧ p%8=3) → p∈({11,19}:Finset ℕ) := by decide +kernel
  apply mod_four_test (C:=({5,13,17,29,37,41,53}:Finset ℕ)) (D:=({11,19}:Finset ℕ)) (t:=53) (u:=19) gs es
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp ht=>cg ⟨p,ht⟩ (vg p hp)) (fun p hp ht=>ce ⟨p,ht⟩ (ve p hp))
  decide +kernel


theorem thirteen_twos {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (rep : 2≤S.card) (h3 : 3∈S) :
    13≤n.factorization 2 := by
  classical
  let J := (fun n : ℕ => Finset.filter (fun p => p≠2 ∧ (Nat.factorization n) p=1) (Nat.primeFactors n)) n
  let E := J.filter (fun p=>p%4=3)
  let F := J.filter (fun p=>p%8=7)
  let G := J\E
  have nine : 9≤J.card := nine_simple_primes hu hs rep h3
  have bud : J.card+1+E.card+F.card≤n.factorization 2 := two_budget hu hs rep
  have e2 := (Nat.prime_three.pow_dvd_iff_le_factorization hu.2.ne').mp ((hs 3).mp h3).2.2
  have two : 2∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have ratio := abundance_bound (d:=2) (f:=2) hu two e2 e2 (.inl rfl)
  have r3 : (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 3 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 3=1 := by decide +kernel
  have r17 : (fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 17 2/(fun p : ℕ => (1:ℚ)+1/(p:ℚ)^2) 17=1 := by decide +kernel
  rw [r3,r17,mul_one,mul_one] at ratio
  have eSub : E⊆J := Finset.filter_subset _ _
  have mul : (∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)=∏ p∈J,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p := Finset.prod_sdiff eSub
  have rem : G.card+E.card=J.card := Finset.card_sdiff_add_card_eq_card eSub
  have a10 : 10≤n.factorization 2 := by omega
  have low : 2≤(fun (p a : ℕ) => (1:ℚ)+1/(p:ℚ)^a) 2 10*(3041/2500)*((∏ p∈G,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)*(∏ p∈E,(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p)) := by
    rw [mul]
    apply ratio.trans
    have m := local_decreasing (p:=2) (by decide) a10
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (f:=fun p=>(fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) p) fun _ _=>by dsimp; positivity)
    exact mul_le_mul_of_nonneg_right m (by norm_num)
  have gpos : ∀ p∈G, p.Prime ∧ 5≤p ∧ p%4=1 := by
    intro p hp
    obtain ⟨j,nin⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,lb⟩ := simple_lower j e2
    have ne : p%4≠3 := fun res => nin (Finset.mem_filter.mpr ⟨j,res⟩)
    have nd : ¬2∣p := fun dv => (show 2≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv)
    exact ⟨pr,lb,by omega⟩
  have edata : ∀ p∈E, p.Prime ∧ 5≤p ∧ p%4=3 := by
    intro p hp
    obtain ⟨j,m⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,lb⟩ := simple_lower j e2
    exact ⟨pr,lb,m⟩
  by_contra small
  have top : n.factorization 2≤12 := by omega
  by_cases zero : E.card=0
  · exact (not_lt_of_ge low) (mod_four_no_extra (by omega) zero.le gpos (by
      intro p hp; have := Finset.card_pos.mpr ⟨p,hp⟩; omega))
  by_cases fox : F.Nonempty
  · obtain ⟨q,hq⟩ := fox
    have fp : 0<F.card := Finset.card_pos.mpr ⟨q,hq⟩
    obtain ⟨jq,mq⟩ := Finset.mem_filter.mp hq
    have qe : q∈E := Finset.mem_filter.mpr ⟨jq,by omega⟩
    have one : E.card=1 := by omega
    have only : E={q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨qe,by
      intro z hz
      exact (Finset.card_le_one.mp one.le) z hz q qe⟩
    apply (not_lt_of_ge low) (mod_four_one_high (by omega) one.le gpos ?_)
    intro p hp
    have data := edata p hp
    have eq : p=q := by simpa [only] using hp
    exact ⟨data.1,data.2.1,eq ▸ mq⟩
  have lower : ∀ p∈E, p.Prime ∧ 5≤p ∧ p%8=3 := by
    intro p hp
    obtain ⟨pr,lb,m⟩ := edata p hp
    have ne : p%8≠7 := fun j => fox ⟨p,Finset.mem_filter.mpr ⟨eSub hp,j⟩⟩
    exact ⟨pr,lb,by omega⟩
  by_cases one : E.card≤1
  · exact (not_lt_of_ge low) (mod_four_one_low (by omega) one gpos lower)
  · exact (not_lt_of_ge low) (mod_four_two_low (by omega) (by omega) gpos lower)

/-- A statement directly in terms of divisibility, with no auxiliary choice of a finite set. -/
theorem two_odd_squares {n q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (nine : 9∣n)
    (pr : q.Prime) (large : 5≤q) (square : q^2∣n) :
    8192∣n ∧ 12≤n.primeFactors.card ∧
      9≤(n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)).card := by
  let S := n.primeFactors.filter (fun p=>p≠2 ∧ p^2∣n)
  have hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
    intro p
    constructor
    · intro h
      obtain ⟨hp,ne,dv⟩ := Finset.mem_filter.mp h
      exact ⟨Nat.prime_of_mem_primeFactors hp,ne,dv⟩
    · rintro ⟨pp,ne,dv⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans dv,hu.2.ne'⟩,ne,dv⟩
  have h3 : 3∈S := (hs 3).mpr ⟨Nat.prime_three,by decide,nine⟩
  have hq : q∈S := (hs q).mpr ⟨pr,by omega,square⟩
  have size : 2≤S.card := Finset.one_lt_card.mpr ⟨3,h3,q,hq,by omega⟩
  exact ⟨(Nat.prime_two.pow_dvd_iff_le_factorization (k:=13) hu.2.ne').mpr (thirteen_twos hu hs size h3),
    twelve_distinct_primes hu hs size h3,nine_simple_primes hu hs size h3⟩
/-- Bound the odd primes whose square divides an individual unitary factor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    8192 ∣ n →
    9 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    (n.primeFactors.filter (fun r => r≠2 ∧ ∃ p∈n.primeFactors, r^2∣1+p^n.factorization p)).card ≤ K

/-- Bound the remaining odd primes which divide two distinct unitary factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    8192 ∣ n →
    9 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    (n.primeFactors.filter (fun r => r≠2 ∧ (∀ p∈n.primeFactors, ¬r^2∣1+p^n.factorization p) ∧
      ∃ p∈n.primeFactors, ∃ q∈n.primeFactors, p≠q ∧ r∣1+p^n.factorization p ∧ r∣1+q^n.factorization q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3.H1 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B,?_⟩
  intro n hu S hs size _ three e five seven _
  have nine := nine_simple_primes hu hs size three
  have two : 8192∣n := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=13) hu.2.ne').mpr (thirteen_twos hu hs size three)
  rw [count_repeated_sources hu hs]
  exact Nat.add_le_add (ha n hu S hs size three e five seven two nine)
    (hb n hu S hs size three e five seven two nine)

/-- Each source count is at most the original budget, so the split preserves uniformity. -/
theorem children_of_parent (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3.H1) : H1 ∧ H2 := by
  obtain ⟨K,hK⟩ := h
  constructor <;> refine ⟨K,?_⟩ <;> intro n hu S hs size three e five seven _ _
  all_goals
    have budget := hK n hu S hs size (fun bad => (by decide : ¬128≤3) (bad.1 3 three).1)
      three e five seven (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3.source_count hu hs three S.card le_rfl)
    have counts := count_repeated_sources hu hs
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3_H1_R1
