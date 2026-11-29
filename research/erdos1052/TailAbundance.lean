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


end OMA.Erdos1052Abundance
