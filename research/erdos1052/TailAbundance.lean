import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators


/-! An upper bound for the contribution of arbitrary large simple primes. The geometric Mersenne product estimate is reproduced from @adammcarter. -/
namespace OMA.Erdos1052Abundance

open scoped BigOperators

abbrev jump (q : ℕ) : ℕ := ordCompl[2] (1+q)
abbrev ratio (q : ℕ) : ℚ := ((q:ℚ)+1)/(q:ℚ)
abbrev rootWeight (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
private def token (N q : ℕ) : ℚ := min (rootWeight N) (if 1 < q then (q:ℚ)/((q:ℚ)-1) else 1)
private def value (N d : ℕ) : ℚ := (d.primeFactorsList.map (token N)).prod

private lemma root_ge_one {N : ℕ} (hN : 1<N) : 1 ≤ rootWeight N := by
  have h : (1:ℚ)<N := by exact_mod_cast hN
  apply (le_div_iff₀ (by linarith : 0 < (N:ℚ)-1)).mpr
  linarith

private lemma token_ge {N : ℕ} (hN : 1<N) (q : ℕ) : 1 ≤ token N q := by
  unfold token
  apply le_min (root_ge_one hN)
  split_ifs with h
  · have hh : (1:ℚ)<q := by exact_mod_cast h
    apply (le_div_iff₀ (by linarith : 0 < (q:ℚ)-1)).mpr
    linarith
  · rfl

private lemma value_ge {N : ℕ} (hN : 1<N) (d : ℕ) : 1 ≤ value N d := by
  unfold value
  induction d.primeFactorsList with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (token_ge hN q) ih

private lemma value_mul {N a b : ℕ} (ha : a≠0) (hb : b≠0) :
    value N (a*b) = value N a * value N b := by
  have h := ((Nat.perm_primeFactorsList_mul ha hb).map (token N)).prod_eq
  simpa [value,List.map_append,List.prod_append] using h

private lemma value_prime {N q : ℕ} (hq : q.Prime) : value N q = token N q := by
  simp [value,Nat.primeFactorsList_prime hq]

private lemma value_dvd {N x y : ℕ} (hN : 1<N) (hy : y≠0) (hd : x∣y) : value N x ≤ value N y := by
  obtain ⟨k,rfl⟩ := hd
  rw [value_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (by linarith [value_ge hN x]) (value_ge hN k)

private lemma value_bound {N : ℕ} (hN : 1<N) (d : ℕ) :
    value N d ≤ (rootWeight N)^d.primeFactorsList.length := by
  unfold value
  induction d.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    rw [mul_comm ((rootWeight N)^l.length)]
    exact mul_le_mul (min_le_left _ _) ih (List.prod_nonneg (fun x hx => by
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
      linarith [token_ge hN q])) (by linarith [root_ge_one hN])

private lemma value_prod {N : ℕ} (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ q∈S,0<f q) :
    value N (∏ q ∈ S, f q) = ∏ q ∈ S, value N (f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value]
  | @insert q T hn ih =>
    have hq := pos q (Finset.mem_insert_self _ _)
    have ht : ∀ p∈T, 0<f p := fun p hp => pos p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hn,Finset.prod_insert hn,value_mul hq.ne' (Finset.prod_pos ht).ne',ih ht]

private lemma large_token {N p : ℕ} (hN : 1<N) (hp : N≤p) :
    ratio p * token N p = rootWeight p := by
  have h : (1:ℚ)<N := by exact_mod_cast hN
  have h' : (N:ℚ)≤p := by exact_mod_cast hp
  have cap : (p:ℚ)/((p:ℚ)-1) ≤ rootWeight N := by
    apply (div_le_div_iff₀ (by linarith) (by linarith : 0<(N:ℚ)-1)).mpr
    nlinarith
  rw [token,if_pos (by omega),min_eq_right cap]
  unfold ratio rootWeight
  have pn : (p:ℚ) ≠ 0 := by linarith
  have p1 : (p:ℚ)-1 ≠ 0 := by linarith
  field_simp [pn,p1]

private lemma nontrivial_jump {N p : ℕ} (hN : 3<N) (hp : N≤p) (prime : p.Prime)
    (nontriv : jump p ≠ 1) : rootWeight p ≤ value N (jump p) := by
  let q := (jump p).minFac
  have qp : q.Prime := Nat.minFac_prime nontriv
  have qd : q ∣ jump p := Nat.minFac_dvd _
  have jpos : 0<jump p := Nat.ordCompl_pos _ (by omega : 1+p ≠ 0)
  have oddp := prime.odd_of_ne_two (by omega)
  have evenp : 2 ∣ 1+p := by obtain ⟨k,hk⟩ := oddp; omega
  have val := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p≠0) evenp
  have twog := Nat.mul_le_mul_right (jump p) (Nat.pow_le_pow_right (by decide : 0<2) val)
  change 2*jump p ≤ 2^(1+p).factorization 2 * jump p at twog
  have eq : 2^(1+p).factorization 2 * jump p = 1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
  have qle := Nat.le_of_dvd jpos qd
  have hh : (1:ℚ)<N := by exact_mod_cast (by omega : 1<N)
  have hp' : (N:ℚ)≤p := by exact_mod_cast hp
  have hq : (1:ℚ)<q := by exact_mod_cast qp.one_lt
  have h2 : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast (by omega : 2*q≤p+1)
  apply le_trans _ (value_dvd (by omega : 1<N) jpos.ne' qd)
  rw [value_prime qp,token,if_pos qp.one_lt]
  apply le_min
  · apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(N:ℚ)-1)).mpr
    nlinarith
  · apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(q:ℚ)-1)).mpr
    nlinarith

private lemma spacing {x y : ℕ} (hx : jump x = 1) (hy : jump y = 1) (lt : x<y) : 2*x+1≤y := by
  have h (q : ℕ) (hq : jump q = 1) : 2^(1+q).factorization 2 = 1+q := by
    have hh : 2^(1+q).factorization 2 * jump q = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    simpa only [hq,mul_one] using hh
  have X := h x hx
  have Y := h y hy
  have e : (1+x).factorization 2 < (1+y).factorization 2 := by
    by_contra! hz
    have := Nat.pow_le_pow_right (by decide : 0<2) hz
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show (1+x).factorization 2+1≤_ from e)
  rw [pow_succ] at z
  omega


theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
/-- For any positive resource d, bound the entire remaining abundancy of an
arbitrary finite support of primes at least N. The primes have no upper cutoff. -/
theorem tail_with_mersennes {N d : ℕ} (hN : 4≤N) (hd : 0<d) (S : Finset ℕ)
    (prime : ∀ p∈S, p.Prime) (large : ∀ p∈S, N≤p)
    (budget : (∏ p∈S, jump p) ∣ d*∏ p∈S, p) :
    (∏ p∈S, ratio p) ≤ rootWeight N ^ d.primeFactorsList.length * (∏ p ∈ S.filter (fun q => jump q = 1), rootWeight p) := by
  classical
  let M := S.filter (fun p => jump p = 1)
  let mark := fun p => if jump p = 1 then rootWeight p else 1
  have hj : ∀ p ∈ S, 0 < jump p := fun p _ => Nat.ordCompl_pos _ (by omega : 1+p≠0)
  have sp : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (prime p hp).pos
  have budgetW := value_dvd (N:=N) (by omega) (Nat.mul_pos hd sp).ne' budget
  rw [value_prod S jump hj, value_mul hd.ne' sp.ne', value_prod S (fun p => p) (fun p hp => (prime p hp).pos)] at budgetW
  have prodTok : (∏ p ∈ S, value N p) = ∏ p ∈ S, token N p :=
    Finset.prod_congr rfl fun p hp => value_prime (prime p hp)
  rw [prodTok] at budgetW
  have mprod : (∏ p ∈ S, mark p) = ∏ p ∈ M, rootWeight p := by
    simp only [M,mark,Finset.prod_filter]
  have atp (p : ℕ) (hp : p∈S) : rootWeight p ≤ value N (jump p) * mark p := by
    by_cases hm : jump p=1
    · simp [mark,hm,value]
    · simpa [mark,hm] using nontrivial_jump (by omega : 3<N) (large p hp) (prime p hp) hm
  have roots : (∏ p ∈ S, rootWeight p) ≤ (∏ p ∈ S, value N (jump p)) * (∏ p ∈ S, mark p) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod _ atp
    intro p hp
    have le := large p hp
    linarith [root_ge_one (by omega : 1<p)]
  have mpos : 0 ≤ ∏ p ∈ M, rootWeight p := by
    apply Finset.prod_nonneg
    intro p hp
    have := large p (Finset.mem_filter.mp hp).1
    linarith [root_ge_one (by omega : 1<p)]
  have tokpos : 0 < ∏ p ∈ S, token N p := by
    apply Finset.prod_pos
    intro p hp
    linarith [token_ge (by omega : 1<N) p]
  have prodEq : (∏ p∈S, ratio p) * (∏ p∈S, token N p) = ∏ p∈S, rootWeight p := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => large_token (by omega : 1<N) (large p hp)
  rw [mprod] at roots
  have all := roots.trans (mul_le_mul_of_nonneg_right budgetW mpos)
  rw [← prodEq,mul_right_comm (value N d) (∏ p ∈ S, token N p) (∏ p ∈ M, rootWeight p)] at all
  have cut := (le_of_mul_le_mul_right all tokpos)
  exact cut.trans (mul_le_mul_of_nonneg_right (value_bound (by omega) d) mpos)

/-- Every possible Mersenne prime contributes to a uniformly bounded product. -/
theorem tail_abundance {N d : ℕ} (hN : 4≤N) (hd : 0<d) (S : Finset ℕ)
    (prime : ∀ p∈S, p.Prime) (large : ∀ p∈S, N≤p)
    (budget : (∏ p∈S, jump p) ∣ d*∏ p∈S, p) :
    (∏ p∈S, ratio p) ≤ rootWeight N ^ d.primeFactorsList.length * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  let M := S.filter (fun p => jump p = 1)
  have spacingM : (∏ p ∈ M, rootWeight p) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound M.card M N rfl hN
    · intro q hq; exact large q (Finset.mem_filter.mp hq).1
    · intro x hx y hy hxy
      exact spacing (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  exact (tail_with_mersennes hN hd S prime large budget).trans
    (mul_le_mul_of_nonneg_left spacingM (pow_nonneg (by linarith [root_ge_one (by omega : 1<N)]) _))


/-- For a small prime with a nontrivial odd successor, its successor pays
the entire truncated weight of the prime itself. -/
private theorem small_jump {N p : ℕ} (hN : 4 ≤ N) (hp : p < N) (prime : p.Prime)
    (hodd : p ≠ 2) (nontriv : jump p ≠ 1) : token N p ≤ value N (jump p) := by
  let q := (jump p).minFac
  have qp : q.Prime := Nat.minFac_prime nontriv
  have qd : q ∣ jump p := Nat.minFac_dvd _
  have jpos : 0 < jump p := Nat.ordCompl_pos _ (by omega : 1+p ≠ 0)
  have oddp := prime.odd_of_ne_two hodd
  have evenp : 2 ∣ 1+p := by obtain ⟨k,hk⟩ := oddp; omega
  have v := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p≠0) evenp
  have two := Nat.mul_le_mul_right (jump p) (Nat.pow_le_pow_right (by decide : 0<2) v)
  change 2*jump p ≤ 2^(1+p).factorization 2 * jump p at two
  have eq : 2^(1+p).factorization 2 * jump p = 1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
  have qle := Nat.le_of_dvd jpos qd
  have hn : (1:ℚ) < N := by exact_mod_cast (by omega : 1<N)
  have hq : (1:ℚ) < q := by exact_mod_cast qp.one_lt
  have h2 : 2*(q:ℚ) ≤ N+1 := by exact_mod_cast (by omega : 2*q≤N+1)
  apply (min_le_left _ _).trans
  apply le_trans _ (value_dvd (by omega : 1<N) jpos.ne' qd)
  rw [value_prime qp,token,if_pos qp.one_lt]
  apply le_min le_rfl
  apply (div_le_div_iff₀ (by linarith : 0<(N:ℚ)-1) (by linarith : 0<(q:ℚ)-1)).mpr
  nlinarith

/-- The bound at cutoff N depends only on the original core d and the
number of small Mersenne primes. All other small primes cancel. -/
theorem cutoff_abundance {N d : ℕ} (hN : 4 ≤ N) (hd : 0 < d) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    (∏ p ∈ S.filter (fun p => N ≤ p), ratio p) ≤
      rootWeight N ^ (d.primeFactorsList.length +
        (S.filter (fun p => p < N ∧ jump p = 1)).card) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let A := S.filter (fun p => p < N ∧ jump p = 1)
  let B := S.filter (fun p => N ≤ p ∧ jump p = 1)
  let kept := fun p => if N ≤ p then ratio p else 1
  let sm := fun p => if p < N ∧ jump p = 1 then rootWeight N else 1
  let bg := fun p => if N ≤ p ∧ jump p = 1 then rootWeight p else 1
  have n1 : 1 < N := by omega
  have smallprod : (∏ p ∈ S, sm p) = rootWeight N ^ A.card := by
    calc _ = ∏ p ∈ A, rootWeight N := by simp only [A, sm, Finset.prod_filter]
         _ = _ := by simp only [Finset.prod_const]
  have bigprod : (∏ p ∈ S, bg p) = ∏ p ∈ B, rootWeight p := by
    simp only [B, bg, Finset.prod_filter]
  have keptprod : (∏ p ∈ S, kept p) = ∏ p ∈ S.filter (fun p => N ≤ p), ratio p := by
    simp only [kept, Finset.prod_filter]
  have hj : ∀ p ∈ S, 0 < jump p := fun p _ => Nat.ordCompl_pos _ (by omega : 1+p≠0)
  have sp : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (prime p hp).1.pos
  have bud := value_dvd n1 (Nat.mul_pos hd sp).ne' budget
  rw [value_prod S jump hj, value_mul hd.ne' sp.ne',
    value_prod S (fun p => p) (fun p hp => (prime p hp).1.pos)] at bud
  have replace : (∏ p ∈ S, value N p) = ∏ p ∈ S, token N p :=
    Finset.prod_congr rfl fun p hp => value_prime (prime p hp).1
  rw [replace] at bud
  have local' (p : ℕ) (hp : p ∈ S) : kept p * token N p ≤ value N (jump p) * (sm p * bg p) := by
    by_cases hl : N ≤ p
    · have hs : ¬p<N := by omega
      by_cases hm : jump p = 1
      · simp [kept, sm, bg, hl, hs, hm, value, large_token n1 hl]
      · simpa [kept, sm, bg, hl, hs, hm, large_token n1 hl] using
          nontrivial_jump (by omega : 3<N) hl (prime p hp).1 hm
    · have hs : p<N := by omega
      by_cases hm : jump p = 1
      · have hpwt : token N p ≤ rootWeight N := min_le_left _ _
        simpa [kept, sm, bg, hl, hs, hm, value] using hpwt
      · simpa [kept, sm, bg, hl, hs, hm] using small_jump hN hs (prime p hp).1 (prime p hp).2 hm
  have positive (p : ℕ) (hp : p ∈ S) : 0 ≤ kept p * token N p := by
    apply mul_nonneg _ (by linarith [token_ge n1 p])
    unfold kept
    split_ifs
    · unfold ratio; positivity
    · norm_num
  have parts := Finset.prod_le_prod positive local'
  simp only [Finset.prod_mul_distrib,smallprod,bigprod,keptprod] at parts
  have raw : 0 ≤ rootWeight N := by linarith [root_ge_one n1]
  have bpos : 0 ≤ ∏ p ∈ B, rootWeight p := by
    apply Finset.prod_nonneg
    intro p hp
    have := (Finset.mem_filter.mp hp).2.1
    linarith [root_ge_one (by omega : 1<p)]
  have tokpos : 0 < ∏ p ∈ S, token N p := Finset.prod_pos fun p _ => by linarith [token_ge n1 p]
  have whole := parts.trans (mul_le_mul_of_nonneg_right bud (mul_nonneg (pow_nonneg raw _) bpos))
  rw [mul_right_comm (value N d) (∏ p ∈ S, token N p)] at whole
  have cut := le_of_mul_le_mul_right whole tokpos
  have sparse : (∏ p ∈ B, rootWeight p) ≤ (((N:ℚ)+1)/((N:ℚ)-3)) := by
    apply tail_bound B.card B N rfl hN
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1
    · intro x hx y hy xy
      exact spacing (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2 xy
  rw [pow_add,mul_assoc]
  exact cut.trans (mul_le_mul (value_bound n1 d)
    (mul_le_mul_of_nonneg_left sparse (pow_nonneg raw _)) (mul_nonneg (pow_nonneg raw _) bpos)
    (pow_nonneg raw _))


/-- Exponents producing a prime Mersenne number no larger than 2^h - 1. -/
def mersenneRanks (h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 h).filter (fun k => (2^k - 1).Prime)

private lemma small_mersenne_count (h : ℕ) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (S.filter (fun p => p < 2^h ∧ jump p = 1)).card ≤ (mersenneRanks h).card := by
  let A := S.filter (fun p => p < 2^h ∧ jump p = 1)
  let f := fun p : ℕ => (1+p).factorization 2
  have spec (p : ℕ) (hp : p ∈ A) : 2^(f p) = 1+p := by
    have hm := (Finset.mem_filter.mp hp).2.2
    have eq : 2^(f p) * jump p = 1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
    simpa only [hm,mul_one] using eq
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have eq := spec p hp
    have pp := (prime p (Finset.mem_filter.mp hp).1).1
    have pp2 := pp.two_le
    have small := (Finset.mem_filter.mp hp).2.1
    have pos : 1 ≤ f p := by
      by_contra! z
      have : f p = 0 := by omega
      rw [this,pow_zero] at eq
      omega
    have le : f p ≤ h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨pos,le⟩, ?_⟩
    have e : 2^(f p)-1 = p := by omega
    simpa only [e] using pp
  · intro x hx y hy e
    have a := spec x hx
    have b := spec y hy
    rw [e] at a
    omega

/-- A single computable envelope for every support with a fixed initial
resource. It involves only the small Mersenne primes, regardless of which
small primes occur in the support. -/
theorem dyadic_abundance {h d : ℕ} (hh : 2 ≤ h) (hd : 0 < d) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    (∏ p ∈ S.filter (fun p => 2^h ≤ p), ratio p) ≤
      rootWeight (2^h) ^ (d.primeFactorsList.length + (mersenneRanks h).card) *
        (((2^h:ℕ):ℚ)+1)/(((2^h:ℕ):ℚ)-3) := by
  have hn : 4 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0<2) hh
  have hn' : (4:ℚ) ≤ (2^h:ℕ) := by exact_mod_cast hn
  have weight := root_ge_one (by omega : 1<2^h)
  have e := small_mersenne_count h S prime
  have pos : 0 ≤ (((2^h:ℕ):ℚ)+1)/(((2^h:ℕ):ℚ)-3) := div_nonneg (by linarith) (by linarith)
  rw [mul_div_assoc]
  exact (cutoff_abundance hn hd S prime budget).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ weight (Nat.add_le_add_left e _)) pos)

private lemma ranks_twenty_one : (mersenneRanks 21).card ≤ 7 := by
  let L : Finset ℕ := {2, 3, 5, 7, 13, 17, 19}
  have composite (q m : ℕ) (hq : 2 ≤ q) (hlt : q < m) (div : q ∣ m) : ¬ m.Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp div with h | h <;> omega
  have sub : mersenneRanks 21 ⊆ L := by
    intro k hk
    obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hk
    interval_cases k
    · exact (Nat.not_prime_one hp).elim
    · decide
    · decide
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 7 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 23 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 7 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (composite 3 _ (by decide) (by norm_num) (by norm_num) hp).elim
    · exact (composite 7 _ (by decide) (by norm_num) (by norm_num) hp).elim
  exact (Finset.card_le_card sub).trans (by decide)

/-- With at most ten prime factors in the initial resource, all simple
primes of size at least 1048576 contribute less than 37 parts per million. -/
theorem million_prime_tail {d : ℕ} (hd : 0 < d) (factors : d.primeFactorsList.length ≤ 10)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    (∏ p ∈ S.filter (fun p => 1048576 ≤ p), ratio p) < (1000037:ℚ)/1000000 := by
  have incl : mersenneRanks 20 ⊆ mersenneRanks 21 := by
    intro k hk
    obtain ⟨hk,pp⟩ := Finset.mem_filter.mp hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,by omega⟩,pp⟩
  have ranks := (Finset.card_le_card incl).trans ranks_twenty_one
  have start := dyadic_abundance (h:=20) (by decide) hd S prime budget
  change (∏ p ∈ S.filter (fun p => 1048576 ≤ p), ratio p) ≤
    rootWeight 1048576 ^ (d.primeFactorsList.length + (mersenneRanks 20).card) *
    ((1048576:ℚ)+1)/((1048576:ℚ)-3) at start
  rw [mul_div_assoc] at start
  have lim := pow_le_pow_right₀ (root_ge_one (by decide : 1<1048576))
    (show d.primeFactorsList.length + (mersenneRanks 20).card ≤ 17 by omega)
  have fin := start.trans (mul_le_mul_of_nonneg_right lim (by norm_num))
  refine fin.trans_lt ?_
  norm_num [rootWeight]


/-- Prime factors of x no larger than N, counted with multiplicity. -/
def smallFactorCount (N x : ℕ) : ℕ := (x.primeFactorsList.filter (fun q => q ≤ N)).length

private lemma rank_mul {N x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    smallFactorCount N (x*y) = smallFactorCount N x + smallFactorCount N y := by
  have e := ((Nat.perm_primeFactorsList_mul hx hy).filter (fun q => decide (q ≤ N))).length_eq
  simpa [smallFactorCount, List.filter_append] using e

private lemma rank_dvd {N x y : ℕ} (hy : y ≠ 0) (div : x ∣ y) : smallFactorCount N x ≤ smallFactorCount N y := by
  obtain ⟨k,rfl⟩ := div
  rw [rank_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private lemma rank_prod {N : ℕ} (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ q∈S, 0 < f q) :
    smallFactorCount N (∏ q ∈ S, f q) = ∑ q ∈ S, smallFactorCount N (f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [smallFactorCount]
  | @insert q T hn ih =>
    have hp := pos q (Finset.mem_insert_self _ _)
    have ht : ∀ p∈T, 0 < f p := fun p h => pos p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hn, Finset.sum_insert hn, rank_mul hp.ne' (Finset.prod_pos ht).ne', ih ht]

private lemma rank_prime {p N : ℕ} (hp : p.Prime) :
    smallFactorCount N p = if p ≤ N then 1 else 0 := by
  by_cases h : p ≤ N <;> simp [smallFactorCount, Nat.primeFactorsList_prime hp, h]

private lemma rank_jump {p N : ℕ} (hp : p.Prime) (odd : p ≠ 2) (small : p ≤ 2*N)
    (nontriv : jump p ≠ 1) : 1 ≤ smallFactorCount N (jump p) := by
  let q := (jump p).minFac
  have qp : q.Prime := Nat.minFac_prime nontriv
  have qd : q ∣ jump p := Nat.minFac_dvd _
  have jp : 0 < jump p := Nat.ordCompl_pos _ (by omega : 1+p≠0)
  have evenp : 2 ∣ 1+p := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two odd; omega
  have v := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p≠0) evenp
  have two := Nat.mul_le_mul_right (jump p) (Nat.pow_le_pow_right (by decide : 0<2) v)
  change 2*jump p ≤ 2^(1+p).factorization 2 * jump p at two
  have eq : 2^(1+p).factorization 2 * jump p = 1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
  have qle := Nat.le_of_dvd jp qd
  have k := rank_dvd (N:=N) jp.ne' qd
  rw [rank_prime qp,if_pos (by omega)] at k
  exact k

/-- Each prime in an octave must spend one old prime occurrence, unless its
successor is a pure power of two. This counts every simple prime in the
octave using only the initial resource and the Mersenne primes below it. -/
theorem seed_octave_card {d F : ℕ} (N : ℕ) (hd : 0 < d) (hF : 0 < F) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : F * (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    smallFactorCount N F + (S.filter (fun p => N < p ∧ p ≤ 2*N)).card ≤ smallFactorCount N d +
      (S.filter (fun p => p ≤ 2*N ∧ jump p = 1)).card := by
  classical
  let indicator := fun (P : ℕ → Prop) [DecidablePred P] (p : ℕ) => if P p then 1 else (0:ℕ)
  let low := fun p : ℕ => p ≤ N
  let mid := fun p : ℕ => N < p ∧ p ≤ 2*N
  let mers := fun p : ℕ => p ≤ 2*N ∧ jump p = 1
  have card_sum (P : ℕ → Prop) [DecidablePred P] :
      (∑ p∈S, indicator P p) = (S.filter P).card := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have each (p : ℕ) (hp : p∈S) : indicator low p + indicator mid p ≤
      smallFactorCount N (jump p) + indicator mers p := by
    by_cases small : p ≤ 2*N
    · by_cases triv : jump p = 1
      · by_cases bot : p ≤ N <;> simp [indicator,low,mid,mers,small,triv,bot] <;> split_ifs <;> omega
      · have one := rank_jump (prime p hp).1 (prime p hp).2 small triv
        by_cases bot : p ≤ N <;> simp [indicator,low,mid,mers,small,triv,bot] <;> split_ifs <;> omega
    · have bot : ¬p≤N := by omega
      simp [indicator,low,mid,mers,small,bot]
  have ssum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib, card_sum] at ssum
  have jp : ∀ p∈S, 0 < jump p := fun p _ => Nat.ordCompl_pos _ (by omega : 1+p≠0)
  have pos : 0 < ∏ p∈S, p := Finset.prod_pos fun p hp => (prime p hp).1.pos
  have bud := rank_dvd (N:=N) (Nat.mul_pos hd pos).ne' budget
  rw [rank_mul hF.ne' (Finset.prod_pos jp).ne',rank_prod S jump jp,rank_mul hd.ne' pos.ne',rank_prod S (fun p => p) (fun p hp => (prime p hp).1.pos)] at bud
  have lows : (∑ p∈S, smallFactorCount N p) = (S.filter low).card := by
    calc _ = ∑ p∈S, indicator low p :=
          Finset.sum_congr rfl fun p hp => rank_prime (prime p hp).1
         _ = _ := card_sum _
  rw [lows] at bud
  change smallFactorCount N F + (S.filter mid).card ≤ smallFactorCount N d + (S.filter mers).card
  omega

theorem octave_card {d : ℕ} (N : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    (S.filter (fun p => N < p ∧ p ≤ 2*N)).card ≤ d.primeFactorsList.length +
      (S.filter (fun p => p ≤ 2*N ∧ jump p = 1)).card := by
  have h := seed_octave_card (F:=1) N hd (by decide) S prime (by simpa using budget)
  have cap : smallFactorCount N d ≤ d.primeFactorsList.length := List.length_filter_le _ _
  simp only [smallFactorCount, Nat.primeFactorsList_one, List.filter_nil, List.length_nil, zero_add] at h
  exact h.trans (Nat.add_le_add_right cap _)

/-- A support-independent bound for the number of primes in every dyadic interval. -/
theorem dyadic_card {d : ℕ} (h : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    (S.filter (fun p => 2^h < p ∧ p ≤ 2*2^h)).card ≤
      d.primeFactorsList.length + (mersenneRanks (h+1)).card := by
  have start := octave_card (2^h) hd S prime budget
  apply start.trans
  apply Nat.add_le_add_left
  apply le_trans _ (small_mersenne_count (h+1) S prime)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hs, hsize, hm⟩ := Finset.mem_filter.mp hp
  have oddp := (prime p hs).1.odd_of_ne_two (prime p hs).2
  obtain ⟨k,hk⟩ := oddp
  apply Finset.mem_filter.mpr
  refine ⟨hs,?_,hm⟩
  rw [pow_succ]; omega

theorem at_most_seventeen {d : ℕ} (hd : 0 < d) (factors : d.primeFactorsList.length ≤ 10)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    (S.filter (fun p => 1048576 < p ∧ p ≤ 2097152)).card ≤ 17 := by
  have start := dyadic_card 20 hd S prime budget
  change (S.filter (fun p => 1048576 < p ∧ p ≤ 2097152)).card ≤
    d.primeFactorsList.length + (mersenneRanks 21).card at start
  have ranks := ranks_twenty_one
  omega

/-- Every seed prime factor requires a core occurrence or a Mersenne prime
in the support. No bound on the exponent or on simple primes is imposed. -/
theorem seed_factor_budget {d F : ℕ} (hd : 0 < d) (hF : 0 < F) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (budget : F * (∏ p ∈ S, jump p) ∣ d * ∏ p ∈ S, p) :
    F.primeFactorsList.length ≤ d.primeFactorsList.length +
      (S.filter (fun p => jump p = 1)).card := by
  classical
  have h := seed_octave_card F hd hF S prime budget
  have ff : smallFactorCount F F = F.primeFactorsList.length := by
    unfold smallFactorCount
    have eq : F.primeFactorsList.filter (fun p => decide (p ≤ F)) = F.primeFactorsList := by
      apply List.filter_eq_self.mpr
      intro p hp
      exact decide_eq_true (Nat.le_of_dvd hF (Nat.dvd_of_mem_primeFactorsList hp))
    rw [eq]
  have dd : smallFactorCount F d ≤ d.primeFactorsList.length := List.length_filter_le _ _
  have cc : (S.filter (fun p => p ≤ 2*F ∧ jump p = 1)).card ≤
      (S.filter (fun p => jump p = 1)).card := Finset.card_le_card (by
    intro p hp
    obtain ⟨hs,_,hm⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hs,hm⟩)
  rw [ff] at h
  omega


end OMA.Erdos1052Abundance
