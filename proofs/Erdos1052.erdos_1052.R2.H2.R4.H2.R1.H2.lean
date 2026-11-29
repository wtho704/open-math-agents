import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

/-!
For every fixed odd prime, some prime power fails the multiplicative tests in
the fixed-core reduction of Erdős 1052. Along the tower, a bounded excess in
the dyadic expansion would eventually force equality at every layer. Long
gaps in possible Mersenne exponents rule out that equality.

The successor forest and its valuation tests come from R2.H2.R4.H1.R1.
The geometric Mersenne tail estimate is adapted from R2.H2.R11.
-/

namespace PrimePowerTowers1052
open Finset

theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1+p = 2*((1+p)/2) := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1+p)/2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t,ha]
      by_cases hb : b = 0
      · simp [t,hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t,hp.ne_zero,Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T,htwo,?_,?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t,hn]
  · intro p hp h
    have hh : (1+p)/2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1+p)/2))
    simp only [t,if_neg hh]
    exact Nat.mul_assoc p 2 _

theorem valuation_test (T : ℕ →* ℕ) (hnz : ∀ n, n ≠ 0 → T n ≠ 0) (r : ℕ) :
    ∃ g : ℕ →* ℕ, ∀ n, n ≠ 0 → g n = 2 ^ (T n).factorization r := by
  let g (n : ℕ) := if n = 0 then 0 else 2 ^ (T n).factorization r
  refine ⟨{ toFun := g, map_one' := by simp [g], map_mul' := ?_ }, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [g,ha]
    by_cases hb : b = 0
    · simp [g,hb]
    simp [g,ha,hb,mul_ne_zero ha hb, Nat.factorization_mul (hnz _ ha) (hnz _ hb),pow_add]
  · intro n hn
    exact if_neg hn

theorem dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1+p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1+n)/2) (by omega)
      omega
    · obtain ⟨d,hd,hd2,hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d*(n/d) := he.symm
           _ ≤ f d * f (n/d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

private theorem powers_separated {q r : ℕ} (hqr : q < r)
    (hq : ∃ b : ℕ, q + 1 = 2 ^ b) (hr : ∃ b : ℕ, r + 1 = 2 ^ b) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨e, he⟩ := hr
  have hbe : b < e := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show e ≤ b by omega)
    omega
  have hh : 2 ^ (b + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hbe
  rw [pow_succ, ← hb, ← he] at hh
  omega

/- The cutoff `x` need not be a power of two. For an empty set the estimate
still requires `x>2` so that the proposed upper bound is nonnegative. -/
theorem mersenne_tail (R : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (hlo : ∀ q ∈ R, x ≤ q + 1) (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤ 4 / ((x : ℚ) - 2) := by
  suffices main : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 2 < y →
      (∀ q ∈ T, y ≤ q + 1) → (∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) →
      ∑ q ∈ T, 2 / ((q : ℚ) - 1) ≤ 4 / ((y : ℚ) - 2) from
    main _ R x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro T y hcard hy hmin hpure
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hnext : ∀ r ∈ T.erase q, 2 * (q + 1) ≤ r + 1 := by
      intro r hr
      have hrT := Finset.mem_of_mem_erase hr
      have hle : q ≤ r := Finset.min'_le T r hrT
      have hlt : q < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      exact powers_separated hlt (hpure q hq) (hpure r hrT)
    have hyq := hmin q hq
    have hi := ih (T.erase q) (2 * (q + 1))
      (by rw [Finset.card_erase_of_mem hq, hcard]; rfl) (by omega) hnext
      (fun p hp => hpure p (Finset.mem_of_mem_erase hp))
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    have hyq' : (y : ℚ) ≤ q + 1 := by exact_mod_cast hyq
    have hq' : (0 : ℚ) < q - 1 := by linarith
    have hhalf : 4 / (((2 * (q + 1) : ℕ) : ℚ) - 2) ≤ 2 / ((q : ℚ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) hq']
      linarith
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / ((q : ℚ) - 1) + ∑ r ∈ T.erase q, 2 / ((r : ℚ) - 1) ≤
          2 / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) :=
        add_le_add le_rfl (hi.trans hhalf)
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/-- Each odd prime occurrence contributes its reciprocal predecessor. -/
private def weight (p : ℕ) : ℚ := if 2 < p then 1 / ((p : ℚ) - 1) else 0

/-- A terminal odd prime has only twos as successors. -/
private noncomputable def terminal (p : ℕ) : ℚ := by
  classical
  exact if ∃ k : ℕ, p + 1 = 2 ^ k then 2 * weight p else 0

private def factorSum (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).sum
private def factorGain (n : ℕ) : ℚ :=
  (n.primeFactorsList.map (fun p : ℕ => if 2 < p then 1 + 1 / (p : ℚ) else 1)).prod

private theorem sum_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (w : ℕ → ℚ) :
    factorSum w (u*v) = factorSum w u + factorSum w v := by
  unfold factorSum
  rw [((Nat.perm_primeFactorsList_mul hu hv).map w).sum_eq]
  simp

private theorem gain_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    factorGain (u*v) = factorGain u * factorGain v := by
  unfold factorGain
  rw [((Nat.perm_primeFactorsList_mul hu hv).map _).prod_eq]
  simp

private theorem weight_nn (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  split_ifs with h
  · have : (2:ℚ)<p := by exact_mod_cast h
    exact div_nonneg (by norm_num) (by linarith)
  · rfl

private theorem sum_nn (n : ℕ) : 0 ≤ factorSum weight n := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact weight_nn p

private theorem gain_ge (n : ℕ) : 1 ≤ factorGain n := by
  apply List.one_le_prod
  simp only [List.mem_map]
  rintro _ ⟨p,_,rfl⟩
  split_ifs <;> first | exact le_rfl | exact le_add_of_nonneg_right (by positivity)

private theorem prime_gain {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (ho : 2 < p) (hd : p ∣ n) :
    1 + 1 / (p : ℚ) ≤ factorGain n := by
  obtain ⟨v,rfl⟩ := hd
  rw [gain_mul hp.ne_zero (right_ne_zero_of_mul hn)]
  simpa [factorGain, Nat.primeFactorsList_prime hp, ho] using
    (le_mul_of_one_le_right (show 0 ≤ factorGain p by linarith [gain_ge p]) (gain_ge v))

private theorem weight_le_sum {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    weight p ≤ factorSum weight n := by
  obtain ⟨v,rfl⟩ := hd
  rw [sum_mul hp.ne_zero (right_ne_zero_of_mul hn)]
  rw [show factorSum weight p = weight p by simp [factorSum,Nat.primeFactorsList_prime hp]]
  exact le_add_of_nonneg_right (sum_nn v)

private theorem forest_induction {P : ℕ → Prop}
    (one : P 1) (two : P 2)
    (prime : ∀ q, q.Prime → 2 < q → P ((1+q)/2) → P q)
    (mul : ∀ u v, u ≠ 0 → v ≠ 0 → P u → P v → P (u*v)) :
    ∀ n, n ≠ 0 → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 2
    · interval_cases n <;> simp_all
    by_cases h : n.Prime
    · exact prime n h (by omega) (ih _ (by omega) (by omega))
    obtain ⟨u,hu,hu2,hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) h
    have he := Nat.mul_div_cancel' hu
    have hdiv := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (show 1<u by omega)
    have hz : n/u ≠ 0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hu) (by omega) |>.ne'
    simpa [he] using mul u (n/u) (by omega) hz (ih _ hlt (by omega)) (ih _ hdiv hz)

/-- Multiplying the successor ratios throughout the forest gives the exact expansion. -/
private theorem telescopes (T f : ℕ →* ℕ) (T2 : T 2 = 2) (f2 : f 2 = 2)
    (nz : ∀ n, n ≠ 0 → T n ≠ 0)
    (recT : ∀ p, p.Prime → 3 ≤ p → T p = p * T (1+p))
    (recf : ∀ p, p.Prime → 3 ≤ p → f p = f (1+p)) :
    ∀ n, n ≠ 0 → (f n : ℚ) = n * factorGain (T n) := by
  apply forest_induction
  · simp [factorGain]
  · simp [T2, f2, factorGain, Nat.primeFactorsList_prime Nat.prime_two]
  · intro p hp h ih
    have hh : 0 < (1+p)/2 := by omega
    have nzv := nz _ hh.ne'
    rw [recf p hp h, recT p hp h, half_eq hp h, map_mul, map_mul, f2, T2,
      gain_mul hp.ne_zero (mul_ne_zero (by decide) nzv), gain_mul (by decide) nzv]
    have gp : factorGain p = 1+1/(p:ℚ) := by simp [factorGain,Nat.primeFactorsList_prime hp,h]
    have g2 : factorGain 2 = 1 := by simp [factorGain,Nat.primeFactorsList_prime Nat.prime_two]
    push_cast
    rw [ih,gp,g2,one_mul]
    have half : (1:ℚ)+p = 2*(((1+p)/2:ℕ):ℚ) := by exact_mod_cast half_eq hp h
    have pos : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    calc _ = ((1:ℚ)+p)*factorGain (T ((1+p)/2)) := by rw [half]; ring
         _ = _ := by field_simp; ring
  · intro u v hu hv iu iv
    rw [map_mul,map_mul,gain_mul (nz _ hu) (nz _ hv)]
    push_cast
    rw [iu,iv]
    ring

private theorem relative_loss (n : ℕ) :
    factorGain n * (1 - factorSum weight n) ≤ 1 := by
  let g (p : ℕ) : ℚ := if 2<p then 1+1/(p:ℚ) else 1
  change (n.primeFactorsList.map g).prod * (1-(n.primeFactorsList.map weight).sum) ≤ 1
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    let P := (L.map g).prod
    let S := (L.map weight).sum
    have gpos : 0 ≤ g p := by unfold g; split_ifs <;> positivity
    have Ppos : 0 ≤ P := by
      apply List.prod_nonneg
      simp only [List.mem_map]
      rintro _ ⟨q,_,rfl⟩
      unfold g
      split_ifs <;> positivity
    have Spos : 0 ≤ S := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
      exact weight_nn q
    have g1 : 1 ≤ g p := by unfold g; split_ifs <;> first | exact le_rfl | exact le_add_of_nonneg_right (by positivity)
    have bound : g p * (1-weight p) ≤ 1 := by
      by_cases h : 2<p
      · simp only [g,weight, if_pos h]
        have p2 : (2:ℚ)<p := by exact_mod_cast h
        have den : 0 < (p:ℚ)-1 := by linarith
        have zp : (p:ℚ) ≠ 0 := by linarith
        have ident : (1+1/(p:ℚ))*(1-1/((p:ℚ)-1)) = 1-2/((p:ℚ)*((p:ℚ)-1)) := by
          field_simp [den.ne',zp]
          ring
        rw [ident]
        exact sub_le_self _ (by positivity)
      · simp [g,weight,h]
    change g p * P * (1-(weight p + S)) ≤ 1
    change P*(1-S) ≤ 1 at ih
    calc _ ≤ P*(1-S) := by
           have := mul_nonneg (sub_nonneg.mpr g1) Spos
           have h : g p*(1-(weight p+S)) ≤ 1-S := by nlinarith
           nlinarith [mul_le_mul_of_nonneg_left h Ppos]
         _ ≤ 1 := ih

/-- Charge each nonterminal visit to an odd child. The surviving charges lie at the leaves. -/
private theorem leaf_bound (T : ℕ →* ℕ) (T2 : T 2 = 2) (nz : ∀ n, n ≠ 0 → T n ≠ 0)
    (recT : ∀ p, p.Prime → 3 ≤ p → T p = p * T (1+p)) :
    ∀ n, n ≠ 0 → factorSum weight (T n) + factorSum weight n ≤ factorSum terminal (T n) := by
  classical
  have sw2 : factorSum weight 2 = 0 := by simp [factorSum,weight,Nat.primeFactorsList_prime Nat.prime_two]
  have sl2 : factorSum terminal 2 = 0 := by
    simp [factorSum,terminal,weight,Nat.primeFactorsList_prime Nat.prime_two]
  apply forest_induction
  · simp [factorSum]
  · simp [T2,sw2,sl2]
  · intro p hp h ih
    let v := (1+p)/2
    have hv : v ≠ 0 := by dsimp [v]; omega
    have he : 1+p=2*v := half_eq hp h
    have nzv := nz v hv
    have full : T p = p*(2*T v) := by rw [recT p hp h,he,map_mul,T2]
    rw [full,sum_mul hp.ne_zero (mul_ne_zero (by decide) nzv),
      sum_mul hp.ne_zero (mul_ne_zero (by decide) nzv),sum_mul (by decide) nzv,
      sum_mul (by decide) nzv,sw2,sl2]
    have w : factorSum weight p = weight p := by simp [factorSum,Nat.primeFactorsList_prime hp]
    have l : factorSum terminal p = terminal p := by simp [factorSum,Nat.primeFactorsList_prime hp]
    rw [w,l]
    change factorSum weight (T v) + factorSum weight v ≤ factorSum terminal (T v) at ih
    by_cases leaf : ∃ k : ℕ, p+1 = 2^k
    · simp [terminal,leaf]
      linarith [sum_nn v]
    · have hvpow : ¬ ∃ k : ℕ, v=2^k := by
        rintro ⟨k,hk⟩
        exact leaf ⟨k+1,by rw [pow_succ',←hk,←he,add_comm]⟩
      obtain ⟨q,hq,qd,qo⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ v ∧ q ≠ 2 := by
        by_contra! bad
        apply hvpow
        exact ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hv (fun hp hd => bad _ hp hd)⟩
      have hq2 := hq.two_le
      have qv := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) qd
      have hp' : (2:ℚ)<p := by exact_mod_cast h
      have hq' : (2:ℚ)<q := by exact_mod_cast (show 2<q by omega)
      have pq : 2*(q:ℚ)≤p+1 := by exact_mod_cast (show 2*q ≤ p+1 by omega)
      have ww : 2*weight p ≤ weight q := by
        simp only [weight,if_pos h,if_pos (show 2<q by omega)]
        rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have cost := weight_le_sum hv hq qd
      simp only [terminal,if_neg leaf,zero_add]
      linarith
  · intro u v hu hv iu iv
    rw [map_mul,sum_mul (nz _ hu) (nz _ hv),sum_mul (nz _ hu) (nz _ hv),sum_mul hu hv]
    linarith

private theorem leaf_tail {n C X : ℕ} (hX : 1 ≤ X) (Ct : C ≤ X)
    (floor : ∀ q ∈ n.primeFactors, 2 < q → X < q)
    (cap : ∀ q, q.Prime → q ≠ 2 → n.factorization q ≤ 1 + C.factorization q)
    (gap : ∀ q ∈ n.primeFactors, (∃ k : ℕ, q+1=2^k) → 32*X ≤ q+1) :
    factorSum terminal n ≤ 4 / (32*(X:ℚ)-2) := by
  classical
  let L := n.primeFactors.filter (fun q => ∃ k : ℕ, q+1=2^k)
  have tail := mersenne_tail L (x:=32*X) (by omega) (fun q h => gap q
    (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2) (fun q h => (Finset.mem_filter.mp h).2)
  push_cast at tail
  apply le_trans _ tail
  unfold factorSum
  rw [Finset.sum_list_map_count]
  change (∑ p ∈ n.primeFactors, n.primeFactorsList.count p • terminal p) ≤ _
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  by_cases ht : ∃ k : ℕ, q+1=2^k
  · have q2 : 2 < q := by
      have p2 := hp.two_le
      by_contra! h
      have eq : q=2 := by omega
      obtain ⟨k,hk⟩ := ht
      have small : k ≤ 1 := by
        by_contra! high
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
        norm_num at this
        omega
      interval_cases k <;> omega
    have ce : C < q := lt_of_le_of_lt Ct (floor q hq q2)
    have hc := cap q hp (by omega)
    rw [Nat.factorization_eq_zero_of_lt ce, add_zero] at hc
    have count : n.primeFactorsList.count q = 1 := by
      rw [Nat.primeFactorsList_count_eq]
      have pos : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hq)
      omega
    simp [count,terminal,ht,weight,q2,div_eq_mul_inv]
  · simp [terminal,ht]

/-- A layer cannot have the smallest possible dyadic expansion when the next five
exponents are composite. At equality, the layer equation requires a gain larger
than the total possible contribution from the Mersenne leaves. -/
private theorem expensive_layer {m t b C : ℕ} (ht : 4 ≤ t) (hm : 3 ≤ m)
    (seed : (2^t+1)*b=2^(m*t)+1)
    (gap : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ (t+i).Prime)
    (small : C ≤ 2^t)
    (T f : ℕ →* ℕ) (T2 : T 2 = 2) (f2 : f 2 = 2)
    (nz : ∀ n, n ≠ 0 → T n ≠ 0)
    (recT : ∀ p, p.Prime → 3 ≤ p → T p = p * T (1+p))
    (recf : ∀ p, p.Prime → 3 ≤ p → f p = f (1+p))
    (cap : ∀ q, q.Prime → q ≠ 2 → (T b).factorization q ≤ 1 + C.factorization q) :
    f b ≠ 2^((m-1)*t) := by
  intro cheap
  let X := (2:ℕ)^t
  let Y := (2:ℕ)^((m-1)*t)
  have ex : m*t=t+(m-1)*t := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.succ_mul,Nat.add_comm]
  have hXY : (X+1)*b=X*Y+1 := by simpa only [ex,pow_add,X,Y] using seed
  have X16 : 16 ≤ X := Nat.pow_le_pow_right (by decide : 0<2) ht
  have XY : X*X ≤ Y := by
    change 2^t*2^t ≤ 2^((m-1)*t)
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_right t (show 2 ≤ m-1 by omega)
    omega
  have b2 : 2 < b := by
    by_contra! low
    nlinarith [Nat.mul_le_mul_left (X+1) low, Nat.mul_le_mul_left X XY,
      Nat.mul_self_le_mul_self (show 3 ≤ X by omega)]
  let G := factorGain (T b)
  have Gpos : 1 ≤ G := gain_ge _
  have tg := telescopes T f T2 f2 nz recT recf b (by omega)
  rw [cheap] at tg
  change (Y:ℚ) = (b:ℚ)*G at tg
  have rel : ((X:ℚ)+1)*b = X*Y+1 := by exact_mod_cast hXY
  rw [tg] at rel
  have qb : (2:ℚ) < b := by exact_mod_cast b2
  have x16 : (16:ℚ) ≤ X := by exact_mod_cast X16
  have diff : (X:ℚ)*(G-1)*b=b-1 := by linarith only [show (X:ℚ)*(G-1)*b = b-1 by linear_combination -rel]
  have hi : (X:ℚ)*(G-1) < 1 := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (b:ℚ) by linarith)).mp
    nlinarith [diff]
  have lo : (1/2:ℚ) < X*(G-1) := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (b:ℚ) by linarith)).mp
    nlinarith [diff]
  have floor : ∀ q ∈ (T b).primeFactors, 2 < q → X < q := by
    intro q hq q2
    have h := prime_gain (nz b (by omega)) (Nat.prime_of_mem_primeFactors hq) q2 (Nat.dvd_of_mem_primeFactors hq)
    change 1+1/(q:ℚ) ≤ G at h
    have qp : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have h' := (le_sub_iff_add_le'.mpr h : 1/(q:ℚ) ≤ G-1)
    have ineq : (X:ℚ)*(1/q) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h' (by positivity)) hi
    rw [mul_one_div, div_lt_one qp] at ineq
    exact_mod_cast ineq
  have spac : ∀ q ∈ (T b).primeFactors, (∃ j : ℕ,q+1=2^j) → 32*X ≤ q+1 := by
    intro q hq ⟨j,hj⟩
    have pp := Nat.prime_of_mem_primeFactors hq
    have pr : j.Prime := Nat.Prime.of_mersenne (by unfold mersenne; rwa [←hj,Nat.add_sub_cancel])
    have q2 : 2 < q := by
      have h := pp.two_le
      by_contra! no
      have jj := Nat.pow_le_pow_right (by decide : 0 < 2) pr.two_le
      norm_num at jj
      omega
    have fl := floor q hq q2
    have tj : t < j := by
      by_contra! h
      have : 2^j ≤ X := Nat.pow_le_pow_right (by decide) h
      omega
    have j5 : t+5 ≤ j := by
      by_contra! h
      exact gap (j-t) (by omega) (by omega) (by rwa [Nat.add_sub_of_le tj.le])
    calc 32*X = 2^(t+5) := by simp only [pow_add,X]; ring
         _ ≤ 2^j := Nat.pow_le_pow_right (by decide) j5
         _ = q+1 := hj.symm
  have tail := leaf_tail (by omega : 1 ≤ X) small floor cap spac
  have forest := leaf_bound T T2 nz recT b (by omega)
  let M := factorSum weight (T b)
  have Mnn : 0 ≤ M := sum_nn _
  have Mle : M ≤ 4/(32*(X:ℚ)-2) := (le_add_of_nonneg_right (sum_nn b)).trans (forest.trans tail)
  have MX : 4*(X:ℚ)*M ≤ 1 := by
    have hb := (le_div_iff₀ (by linarith : 0 < 32*(X:ℚ)-2)).mp Mle
    nlinarith [mul_nonneg Mnn (show 0 ≤ (16:ℚ)*X-2 by linarith)]
  have G2 : G ≤ 2 := by
    by_contra! gr
    nlinarith [mul_nonneg (show 0 ≤ (X:ℚ)-1 by linarith) (show 0 ≤ G-1 by linarith)]
  have loss : G*(1-M) ≤ 1 := relative_loss _
  have one := mul_le_mul_of_nonneg_left loss (show 0 ≤ (X:ℚ) by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr G2) (mul_nonneg (show 0 ≤ (X:ℚ) by positivity) Mnn)]

/-- Infinitely many terms of a geometric progression start a gap of five
consecutive composite numbers. The progressions for the five proper divisors
share a factorial period. -/
private theorem exponent_gaps {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (J : ℕ) :
    ∃ j, J ≤ j ∧ 4 ≤ L*p^j ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ (L*p^j+i).Prime := by
  classical
  let u := J+5
  let z := L*p^u
  let H := (z+5).factorial
  have h5 : 5 < p^u := by
    have big := Nat.pow_le_pow_left hp.two_le 5
    have exp := Nat.pow_le_pow_right hp.pos (show 5 ≤ u by dsimp [u]; omega)
    norm_num at big
    omega
  have ul : p^u ≤ z := Nat.le_mul_of_pos_left _ hL
  have e : 0 < H := Nat.factorial_pos _
  have nxt : 5 < H := by
    have := Nat.self_le_factorial (z+5)
    omega
  refine ⟨u+H,by dsimp [u]; omega,?_,?_⟩
  · have pow := Nat.pow_le_pow_right hp.pos (show u ≤ u+H by omega)
    have := Nat.le_mul_of_pos_left (p^(u+H)) hL
    omega
  intro i i1 i5
  have zi : ∃ q : ℕ, q.Prime ∧ q ∣ z+i ∧ q ≠ p := by
    by_contra! bad
    have eq := Nat.eq_prime_pow_of_unique_prime_dvd (p:=p) (by omega : z+i ≠ 0) (fun h d => bad _ h d)
    let v := (z+i).primeFactorsList.length
    change z+i=p^v at eq
    have uv : u ≤ v := by
      apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
      omega
    have du : p^u ∣ z+i := eq ▸ pow_dvd_pow p uv
    have dz : p^u ∣ z := dvd_mul_left _ _
    have di : p^u ∣ i := by simpa using Nat.dvd_sub du dz
    have := Nat.le_of_dvd i1 di
    omega
  obtain ⟨q,hq,qd,qp⟩ := zi
  have sz := Nat.le_of_dvd (by omega : 0<z+i) qd
  have q2 := hq.two_le
  have per : q-1 ∣ H := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨w,hw⟩ := per
  have primeper := Nat.ModEq.pow_card_sub_one_eq_one hq (hp.coprime_iff_not_dvd.mpr
    (fun div => qp ((Nat.prime_dvd_prime_iff_eq hp hq).mp div).symm))
  have ph : p^H ≡ 1 [MOD q] := by
    rw [hw,pow_mul]
    simpa using primeper.pow w
  have cong : L*p^(u+H)+i ≡ z+i [MOD q] := by
    rw [pow_add,←mul_assoc]
    simpa [z] using (ph.mul_left (L*p^u)).add_right i
  have div := (cong.dvd_iff (dvd_refl q)).mpr qd
  have grow : z < L*p^(u+H) := by
    exact Nat.mul_lt_mul_of_pos_left ((Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)) hL
  intro prem
  have eq := (Nat.prime_dvd_prime_iff_eq hq prem).mp div
  omega

/-- If all layers passed, the accumulated excess over their minimal dyadic costs
would be bounded and nondecreasing. A composite gap after stabilization contradicts
the resulting exact cost of its layer. -/
private theorem tower_impossible (p L C A : ℕ) (hp : p.Prime) (ho : Odd p) (hL : L ≠ 0)
    (T f : ℕ →* ℕ) (T2 : T 2 = 2) (f2 : f 2 = 2) (nz : ∀ n, n ≠ 0 → T n ≠ 0)
    (recT : ∀ p, p.Prime → 3 ≤ p → T p = p * T (1+p))
    (recf : ∀ p, p.Prime → 3 ≤ p → f p = f (1+p))
    (dyad : ∀ n, n ≠ 0 → f n = 2^(T n).factorization 2)
    (budget : ∀ j : ℕ, let x := (2^(L*p^j)+1)/(2^L+1)
      f x ≤ A*x ∧ ∀ q, q.Prime → q ≠ 2 → (T x).factorization q ≤ 1+C.factorization q) : False := by
  classical
  let t (j : ℕ) := L*p^j
  let X (j : ℕ) := (2^(t j)+1)/(2^L+1)
  let W (j : ℕ) := (2^(t (j+1))+1)/(2^(t j)+1)
  let E (j : ℕ) := (T (X j)).factorization 2
  let V (j : ℕ) := (T (W j)).factorization 2
  let D (j : ℕ) := (p-1)*t j
  have p3 : 3 ≤ p := by have := hp.two_le; obtain ⟨a,ha⟩ := ho; omega
  have tstep (j : ℕ) : t (j+1) = p*t j := by dsimp [t]; rw [pow_succ]; ring
  have tadd (j : ℕ) : t (j+1) = t j + D j := by
    rw [tstep]
    dsimp [D]
    nth_rw 1 [show p = p-1+1 by omega]
    ring
  have divide {a b : ℕ} (h : Odd b) : 2^a+1 ∣ (2:ℕ)^(a*b)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using h.nat_add_dvd_pow_add_pow (2^a) 1
  have xeq (j : ℕ) : (2^L+1)*X j=2^(t j)+1 :=
    Nat.mul_div_cancel' (divide (ho.pow : Odd (p^j)))
  have weq (j : ℕ) : (2^(t j)+1)*W j=2^(t (j+1))+1 := by
    apply Nat.mul_div_cancel'
    rw [tstep,mul_comm p]
    exact divide ho
  have xn (j : ℕ) : X j ≠ 0 := by
    intro hz
    have h := xeq j
    simp only [hz,mul_zero,Nat.zero_ne_add_one] at h
  have wn (j : ℕ) : W j ≠ 0 := by
    intro hz
    have h := weq j
    simp only [hz,mul_zero,Nat.zero_ne_add_one] at h
  have xstep (j : ℕ) : X (j+1) = X j*W j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^L+1 by positivity)
    rw [xeq,←mul_assoc,xeq,weq]
  have estep (j : ℕ) : E (j+1)=E j+V j := by
    dsimp only [E,V]
    rw [xstep,map_mul,Nat.factorization_mul (nz _ (xn j)) (nz _ (wn j)),Finsupp.add_apply]
  have caps (j q : ℕ) (pq : q.Prime) (q2 : q ≠ 2) :
      (T (W j)).factorization q ≤ 1+C.factorization q := by
    have h := (budget (j+1)).2 q pq q2
    change (T (X (j+1))).factorization q ≤ _ at h
    rw [xstep,map_mul,Nat.factorization_mul (nz _ (xn j)) (nz _ (wn j)),Finsupp.add_apply] at h
    omega
  have cost (j : ℕ) : D j ≤ V j := by
    have e := weq j
    rw [tadd,pow_add] at e
    have y : (2:ℕ)^(D j) < 2*W j := by
      by_contra! low
      have lo := Nat.mul_le_mul_left ((2:ℕ)^(t j)) low
      have pos : 1 ≤ (2:ℕ)^(t j) := Nat.one_le_two_pow
      nlinarith [Nat.mul_le_mul_right (W j) (show 2^(t j)+1 ≤ 2*2^(t j) by omega)]
    have dom := dominates f f2 recf (W j)
    rw [dyad _ (wn j)] at dom
    change W j ≤ 2^(V j) at dom
    by_contra! low
    have bad := Nat.pow_le_pow_right (by decide : 0<2) (show V j+1≤D j by omega)
    rw [pow_succ] at bad
    omega
  let excess (j : ℕ) := E j + L - t j
  have positive (j : ℕ) : t j ≤ E j+L := by
    induction j with
    | zero => simp [t]
    | succ j ih => rw [tadd,estep]; have := cost j; omega
  have mono : Monotone excess := by
    apply monotone_nat_of_le_succ
    intro j
    dsimp only [excess]
    rw [estep,tadd]
    have := cost j
    omega
  have bounded (j : ℕ) : excess j ≤ 2*A+L := by
    have hx := (budget j).1
    change f (X j) ≤ A * X j at hx
    rw [dyad _ (xn j)] at hx
    have xmax : X j ≤ 2 * 2^(t j) := by
      have dv := Nat.div_le_self (2^(t j)+1) (2^L+1)
      change X j ≤ _ at dv
      have pos : 1 ≤ (2:ℕ)^(t j) := Nat.one_le_two_pow
      omega
    have aa := (2*A).lt_two_pow_self.le
    have ey : 2^(E j) ≤ (2:ℕ)^(t j+2*A) := calc
      _ ≤ A*X j := hx
      _ ≤ A*(2*2^(t j)) := Nat.mul_le_mul_left _ xmax
      _ = 2^(t j)*(2*A) := by ring
      _ ≤ 2^(t j)*2^(2*A) := Nat.mul_le_mul_left _ aa
      _ = _ := (pow_add ..).symm
    have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ey
    dsimp only [excess]
    omega
  let M := Nat.findGreatest (fun z => ∃ j, excess j=z) (2*A+L)
  obtain ⟨a,ha⟩ : ∃ j, excess j=M := Nat.findGreatest_spec (P:=fun z => ∃ j, excess j=z) (bounded 0) ⟨0,rfl⟩
  have ceiling (j : ℕ) : excess j ≤ M := Nat.le_findGreatest (bounded j) ⟨j,rfl⟩
  obtain ⟨j,jmax,t4,gap⟩ := exponent_gaps hp (Nat.pos_of_ne_zero hL) (max a C)
  change 4 ≤ t j at t4
  have stable : excess j = excess (j+1) := by
    have lower := mono ((le_max_left a C).trans jmax)
    have upper := ceiling (j+1)
    exact le_antisymm (mono (Nat.le_succ j)) (upper.trans (ha ▸ lower))
  have exactcost : V j=D j := by
    dsimp only [excess] at stable
    rw [estep,tadd] at stable
    have := positive j
    have := cost j
    omega
  have csmall : C ≤ 2^(t j) := by
    have jc : C≤j := (le_max_right a C).trans jmax
    have jp : j < p^j := Nat.lt_pow_self hp.one_lt
    have pt : p^j ≤ t j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hL)
    exact (jc.trans (jp.le.trans pt)).trans (t j).lt_two_pow_self.le
  have seed : (2^(t j)+1)*W j=2^(p*t j)+1 := (weq j).trans (by rw [tstep])
  apply expensive_layer t4 p3 seed gap csmall T f T2 f2 nz recT recf (caps j)
  rw [dyad _ (wn j)]
  change 2^(V j)=2^(D j)
  rw [exactcost]

/-- The two tests on a normalized quotient, with core parameter `c`. -/
def Passes (c x : ℕ) : Prop :=
  (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
    (∀ q, q.Prime → 3 ≤ q → f q ≤ f (1+q)) → f x ≤ 2 * f c * x) ∧
  (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
    (∀ q, q.Prime → 3 ≤ q → g q ≤ (if q = r then 2 else 1) * g (1+q)) →
    g x ≤ 2 * g c)

/-- At every positive scale and core parameter, at least one power of each odd prime fails. -/
theorem prime_power_exclusion (c L p : ℕ) (hc : 0 < c) (hL : 0 < L) (hp : p.Prime)
    (ho : Odd p) : ∃ e : ℕ, ¬ Passes c ((2^(L*p^e)+1)/(2^L+1)) := by
  classical
  by_contra never
  obtain ⟨T,T2,nz,recT⟩ := forest_exists
  obtain ⟨f,dyad⟩ := valuation_test T nz 2
  have f2 : f 2 = 2 := by simp [dyad,T2,Nat.prime_two.factorization_self]
  have fac (q r : ℕ) (hq : q.Prime) (h : 3 ≤ q) :
      (T q).factorization r = q.factorization r + (T (1+q)).factorization r := by
    rw [recT q hq h,Nat.factorization_mul hq.ne_zero (nz _ (by omega)),Finsupp.add_apply]
  have recf (q : ℕ) (hq : q.Prime) (h : 3 ≤ q) : f q=f (1+q) := by
    rw [dyad _ hq.ne_zero,dyad _ (by omega),fac q 2 hq h]
    simp [hq.factorization,show q ≠ 2 by omega]
  apply tower_impossible p L (T c) (2*f c) hp ho hL.ne' T f T2 f2 nz recT recf dyad
  intro j
  let x : ℕ := (2^(L*p^j)+1)/(2^L+1)
  have x0 : x ≠ 0 := by
    apply Nat.ne_of_gt
    apply Nat.div_pos _ (by positivity)
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_mul_of_pos_right _ (pow_pos hp.pos j))) 1
  obtain ⟨upper,marked⟩ := not_not.mp (not_exists.mp never j)
  refine ⟨upper f f2 (dominates f f2 recf) (fun q hq h => (recf q hq h).le),?_⟩
  intro r hr h2r
  obtain ⟨g,hg⟩ := valuation_test T nz r
  have g2 : g 2=1 := by simp [hg,T2,Nat.prime_two.factorization,Ne.symm h2r]
  have step (q : ℕ) (hq : q.Prime) (h : 3 ≤ q) :
      g q ≤ (if q=r then 2 else 1)*g (1+q) := by
    rw [hg _ hq.ne_zero,hg _ (by omega),fac q r hq h,pow_add]
    by_cases eq : q=r
    · subst r; simp [hq.factorization_self]
    · simp [hq.factorization,eq]
  have bound := marked r g g2 (fun n h => by rw [hg _ h.ne']; positivity) step
  change g x ≤ 2*g c at bound
  rw [hg x x0,hg c hc.ne',←pow_succ'] at bound
  change (T x).factorization r ≤ 1 + (T c).factorization r
  rw [Nat.add_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

/-- Every passing odd multiplier has bounded multiplicity at a prescribed odd prime. -/
theorem bounded_multiplicity (c L p : ℕ) (hc : 0 < c) (hL : 0 < L) (hp : p.Prime)
    (ho : Odd p) : ∃ e : ℕ, ∀ d : ℕ, Odd d → Passes c ((2^(L*d)+1)/(2^L+1)) →
      ¬ p^e ∣ d := by
  obtain ⟨e, fails⟩ := prime_power_exclusion c L p hc hL hp ho
  refine ⟨e, ?_⟩
  intro d hd pass hdvd
  apply fails
  apply OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.tests_descend
    (y := (2^(L*d)+1)/(2^L+1)) _ _ pass
  · apply Nat.div_pos _ (by positivity)
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_mul_of_pos_right _ hd.pos)) 1
  · simpa only [pow_mul] using
      OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.odd_cofactor_dvd (B := 2^L) hd hdvd

end PrimePowerTowers1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H2 := by
  intro c hc _ k p hp ho
  exact PrimePowerTowers1052.prime_power_exclusion c (2^k) p hc.pos (by positivity) hp ho
