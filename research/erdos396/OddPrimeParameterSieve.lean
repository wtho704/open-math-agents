import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime obstructions to divisibility by a falling factorial

An endpoint fails at p when the p-adic valuation of its falling factorial exceeds
that of its central binomial coefficient. Theorem `sharp_bounds` gives matching
growth bounds for the count of endpoints failing at a fixed odd prime.
Its recurrence reads the base-p digits from least to most significant, with one
unit charged for each digit and one more for each outgoing carry.

For the polynomial endpoints n = A t^D - 1, `bad_parameters_card` bounds the
number of parameters failing at one or more primes up to a power of the parameter
range. The estimate is uniform in A. It applies to sparse families in which a
bound on the number of failures among all endpoints may give no information.
The final theorem `endpoint_power` includes the primes at most the width and
expresses the cutoff as a positive power of the endpoint itself.
-/
namespace Erdos396Prime
open Finset

/-- Number of carries in doubling m in base p, with incoming carry e ∈ {0,1}. -/
def carry (p e m : ℕ) : ℕ :=
  m.centralBinom.factorization p + if e = 1 then (2*m+1).factorization p else 0

@[simp] theorem carry_initial (p n : ℕ) : carry p 0 n = n.centralBinom.factorization p := by
  simp [carry]

@[simp] theorem carry_empty (p e : ℕ) : carry p e 0 = 0 := by simp [carry]

theorem carry_mono (p e n : ℕ) : carry p 0 n ≤ carry p e n := by simp [carry]

theorem carry_factorial (p e m : ℕ) (he : e ≤ 1) :
    carry p e m + 2 * m.factorial.factorization p = (2*m+e).factorial.factorization p := by
  have identity : m.centralBinom * m.factorial * m.factorial = (2*m).factorial := by
    simpa [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m
  have h := congrArg (fun j : ℕ => j.factorization p) identity
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero m) m.factorial_ne_zero)
    m.factorial_ne_zero, Nat.factorization_mul (Nat.centralBinom_ne_zero m) m.factorial_ne_zero,
    Finsupp.coe_add, Pi.add_apply] at h
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · simp only [carry_initial, add_zero]
    omega
  · simp only [carry, ↓reduceIte, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (2*m).factorial_ne_zero, Finsupp.coe_add, Pi.add_apply,
      Nat.succ_eq_add_one]
    omega

theorem factorial_block {p : ℕ} (hp : p.Prime) (m d : ℕ) (hd : d < p) :
    (p*m+d).factorial.factorization p = m.factorial.factorization p + m := by
  induction d with
  | zero => simpa using Nat.factorization_factorial_mul (n := m) hp
  | succ d ih =>
    have hn : ¬p ∣ p*m+(d+1) := by
      intro h
      have hh := Nat.mod_eq_zero_of_dvd h
      simp [Nat.add_mod, Nat.mod_eq_of_lt hd] at hh
    rw [show p*m+(d+1) = (p*m+d)+1 by omega] at hn ⊢
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
    exact ih (by omega)

theorem carry_digit {p : ℕ} (hp : p.Prime) (e m d : ℕ) (he : e ≤ 1) (hd : d < p) :
    carry p e (p*m+d) =
      if p ≤ 2*d+e then 1+carry p 1 m else carry p 0 m := by
  have H := carry_factorial p e (p*m+d) he
  rw [factorial_block hp m d hd] at H
  split_ifs with hc
  · have rem : 2*d+e-p < p := by omega
    have id : 2*(p*m+d)+e = p*(2*m+1)+(2*d+e-p) := by
      rw [Nat.mul_add p (2*m) 1, Nat.mul_one]
      have : 2*(p*m+d) = p*(2*m)+2*d := by ring
      omega
    rw [id, factorial_block hp (2*m+1) _ rem] at H
    have := carry_factorial p 1 m (by decide)
    omega
  · have id : 2*(p*m+d)+e = p*(2*m)+(2*d+e) := by ring
    rw [id, factorial_block hp (2*m) _ (by omega)] at H
    have h0 := carry_factorial p 0 m (by decide)
    simp only [add_zero] at h0
    omega

theorem carry_shift {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    carry p 0 (p^a*m) = carry p 0 m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    have h := carry_digit hp 0 (p^a*m) 0 (by decide) hp.pos
    simpa [hp.ne_zero, ih] using h

theorem carry_prefix {p : ℕ} (hp : p.Prime) (a m r : ℕ) (hr : r < p^a) :
    carry p 0 m ≤ carry p 0 (p^a*m+r) := by
  induction a generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ a ih =>
    have hv : r/p < p^a := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hr)
    have e : p^(a+1)*m+r = p*(p^a*m+r/p)+(r%p) := by
      rw [pow_succ', mul_assoc, Nat.mul_add]
      have h := Nat.mod_add_div r p
      omega
    rw [e, carry_digit hp 0 _ _ (by decide) (Nat.mod_lt _ hp.pos)]
    have lower := ih (r/p) hv
    have grow := carry_mono p 1 (p^a*m+r/p)
    split_ifs <;> omega

theorem block_sum (f : ℕ → ℕ) (s n : ℕ) :
    ∑ i ∈ range (s*n), f i = ∑ m ∈ range n, ∑ d ∈ range s, f (s*m+d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The number of L-digit words, including initial or final zeroes, with total cost B. -/
def slice (p e B L : ℕ) : ℕ :=
  ∑ n ∈ range (p^L), if L + carry p e n = B then 1 else 0

def words (p e B : ℕ) : ℕ := ∑ L ∈ range (B+1), slice p e B L

theorem slice_long (p e B L : ℕ) (h : B<L) : slice p e B L = 0 := by
  apply sum_eq_zero
  intro n _
  exact if_neg (by omega)

theorem slice_nil (p e B : ℕ) : slice p e B 0 = if B=0 then 1 else 0 := by
  simp only [slice, pow_zero, sum_range_one, carry_empty, zero_add]
  split_ifs <;> omega


theorem cut_sum (p t x y : ℕ) (ht : t ≤ p) :
    (∑ d ∈ range p, if d<t then x else y) = t*x+(p-t)*y := by
  conv_lhs => rw [show p=t+(p-t) by omega, sum_range_add]
  have a : (∑ d ∈ range t, if d<t then x else y) = ∑ _ ∈ range t, x :=
    sum_congr rfl (fun _ h => if_pos (mem_range.mp h))
  have b : (∑ d ∈ range (p-t), if t+d<t then x else y) = ∑ _ ∈ range (p-t), y :=
    sum_congr rfl (fun _ _ => if_neg (by omega))
  rw [a,b]
  simp

theorem slice_step {p : ℕ} (hp : p.Prime) (e t B L : ℕ) (he : e≤1) (ht : t≤p)
    (threshold : ∀ d, p ≤ 2*d+e ↔ t≤d) :
    slice p e (B+2) (L+1) = t*slice p 0 (B+1) L + (p-t)*slice p 1 B L := by
  unfold slice
  rw [pow_succ', block_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  have values (d : ℕ) (hd : d<p) :
      (if L+1+carry p e (p*m+d) = B+2 then 1 else 0) =
      if d<t then (if L+carry p 0 m = B+1 then 1 else 0)
             else (if L+carry p 1 m = B then 1 else 0) := by
    rw [carry_digit hp _ _ _ he hd]
    by_cases h : d<t
    · rw [if_pos h, if_neg (fun hh => (Nat.not_le.mpr h) ((threshold d).mp hh))]
      split_ifs <;> omega
    · rw [if_neg h, if_pos ((threshold d).mpr (by omega))]
      split_ifs <;> omega
  calc
    _ = _ := sum_congr rfl (fun d hd => values d (mem_range.mp hd))
    _ = _ := cut_sum _ _ _ _ ht

@[simp] theorem words_zero (p e : ℕ) : words p e 0 = 1 := by
  simp only [words, zero_add, sum_range_one, slice_nil, if_true]

theorem words_one {p : ℕ} (hp : p.Prime) (e t : ℕ) (he : e≤1) (ht : t≤p)
    (threshold : ∀ d, p ≤ 2*d+e ↔ t≤d) : words p e 1 = t := by
  rw [words, sum_range_succ, sum_range_one, slice_nil]
  simp only [Nat.one_ne_zero, if_false, zero_add, slice, pow_one]
  have v (d : ℕ) (hd : d<p) :
      (if 1+carry p e d = 1 then 1 else 0) = (if d<t then 1 else 0) := by
    have v := carry_digit hp e 0 d he hd
    simp only [mul_zero, zero_add, carry_empty, add_zero] at v
    rw [v]
    by_cases h : d<t
    · rw [if_pos h, if_neg (fun hh => (Nat.not_le.mpr h) ((threshold d).mp hh))]
      decide
    · rw [if_neg h, if_pos ((threshold d).mpr (by omega))]
      decide
  simpa using (sum_congr (s₁ := range p) rfl (fun d hd => v d (mem_range.mp hd))).trans
    (cut_sum p t 1 0 ht)

theorem words_step {p : ℕ} (hp : p.Prime) (e t B : ℕ) (he : e≤1) (ht : t≤p)
    (threshold : ∀ d, p ≤ 2*d+e ↔ t≤d) :
    words p e (B+2) = t*words p 0 (B+1) + (p-t)*words p 1 B := by
  unfold words
  rw [sum_range_succ' _ (B+2), slice_nil, if_neg (by omega), add_zero]
  simp_rw [slice_step hp e t B _ he ht threshold]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  congr 1
  rw [sum_range_succ _ (B+1), slice_long _ _ _ _ (by omega), add_zero]

theorem state_difference {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) (b : ℕ) :
    words p 0 (b+1) = words p 1 (b+1) + words p 1 b := by
  have t0 d : p ≤ 2*d+0 ↔ u+1≤d := by omega
  have t1 d : p ≤ 2*d+1 ↔ u≤d := by omega
  induction b with
  | zero =>
    rw [words_one hp 0 (u+1) (by decide) (by omega) t0,
        words_one hp 1 u (by decide) (by omega) t1, words_zero]
  | succ b ih =>
    rw [words_step hp 0 (u+1) b (by decide) (by omega) t0,
        words_step hp 1 u b (by decide) (by omega) t1,
        show p-(u+1)=u by omega, show p-u=u+1 by omega]
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- The order-two recurrence for the cost count, for every odd prime. -/
theorem words_recurrence {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) (b : ℕ) :
    words p 0 (b+2) = u*words p 0 (b+1) + p*words p 0 b := by
  have t0 d : p ≤ 2*d+0 ↔ u+1≤d := by omega
  have t1 d : p ≤ 2*d+1 ↔ u≤d := by omega
  have invariant : words p 0 (b+1)+u*words p 1 b = p*words p 0 b := by
    cases b with
    | zero =>
      rw [words_one hp 0 (u+1) (by decide) (by omega) t0, words_zero, words_zero]
      omega
    | succ j =>
      rw [words_step hp 0 (u+1) j (by decide) (by omega) t0, show p-(u+1)=u by omega]
      have d := state_difference hp h j
      calc
        (u+1)*words p 0 (j+1)+u*words p 1 j+u*words p 1 (j+1) =
            (u+1)*words p 0 (j+1)+u*(words p 1 (j+1)+words p 1 j) := by ring
        _ = p*words p 0 (j+1) := by rw [←d, h]; ring
  rw [words_step hp 0 (u+1) b (by decide) (by omega) t0, show p-(u+1)=u by omega, Nat.succ_mul]
  omega


theorem carry_bound {p : ℕ} (hp : p.Prime) (b e n : ℕ) (he : e≤1) (hn : n<p^b) :
    carry p e n ≤ b := by
  induction b generalizing n e with
  | zero =>
    have : n=0 := by simpa using hn
    simp [this]
  | succ b ih =>
    have hd : n/p<p^b := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hn)
    have v := carry_digit hp e (n/p) (n%p) he (Nat.mod_lt _ hp.pos)
    rw [Nat.add_comm (p*(n/p)) (n%p), Nat.mod_add_div] at v
    have h1 := ih 1 (n/p) (by decide) hd
    have h0 := ih 0 (n/p) (by decide) hd
    split_ifs at v <;> omega

/-- The count includes zero, and uses divisibility to avoid a convention for its valuation. -/
def normal (p b : ℕ) : ℕ := ∑ n ∈ range (p^b), if p^(carry p 0 n) ∣ n then 1 else 0

theorem one_length {p : ℕ} (hp : p.Prime) (b L : ℕ) (hL : L≤b) :
    slice p 0 b L = ∑ m ∈ range (p^b),
      if L+carry p 0 m=b ∧ p^(b-L)∣m then 1 else 0 := by
  have powEq : p^b = p^(b-L)*p^L := by rw [←pow_add, Nat.sub_add_cancel hL]
  have pos : 0<p^(b-L) := pow_pos hp.pos _
  have entry (m d : ℕ) (hd : d<p^(b-L)) :
      (if L+carry p 0 (p^(b-L)*m+d)=b ∧ p^(b-L)∣(p^(b-L)*m+d) then 1 else 0) =
      if d=0 then (if L+carry p 0 m=b then 1 else 0) else 0 := by
    by_cases hz : d=0
    · subst d
      simp only [add_zero, dvd_mul_right, and_true, if_true, carry_shift hp]
    · have nd : ¬p^(b-L)∣(p^(b-L)*m+d) := by
        intro h
        have z := Nat.mod_eq_zero_of_dvd h
        simp [Nat.add_mod, Nat.mod_eq_of_lt hd, hz] at z
      simp [hz,nd]
  rw [powEq, block_sum]
  unfold slice
  apply sum_congr rfl
  intro m _
  symm
  calc
    _ = _ := sum_congr rfl (fun d hd => entry m d (mem_range.mp hd))
    _ = _ := by simp [pos]

theorem words_eq_normal {p : ℕ} (hp : p.Prime) (b : ℕ) : words p 0 b = normal p b := by
  unfold words
  calc
    _ = ∑ L ∈ range (b+1), ∑ m ∈ range (p^b),
        if L+carry p 0 m=b ∧ p^(b-L)∣m then 1 else 0 :=
      sum_congr rfl (fun L hL => one_length hp b L (Nat.le_of_lt_succ (mem_range.mp hL)))
    _ = _ := by
      rw [sum_comm]
      unfold normal
      apply sum_congr rfl
      intro m hm
      have hb := carry_bound hp b 0 m (by decide) (mem_range.mp hm)
      have entry (L : ℕ) :
          (if L+carry p 0 m=b ∧ p^(b-L)∣m then 1 else 0) =
          if L=b-carry p 0 m then (if p^(carry p 0 m)∣m then 1 else 0) else 0 := by
        by_cases h : L=b-carry p 0 m
        · rw [if_pos h, show L+carry p 0 m=b by omega, show b-L=carry p 0 m by omega]
          simp
        · have ne : L+carry p 0 m ≠ b := by omega
          simp only [ne, false_and, if_false, h]
      calc
        _ = _ := sum_congr rfl (fun L _ => entry L)
        _ = _ := by simp

/-- Counting the normalized integers gives the same exact quadratic recurrence. -/
theorem normal_recurrence {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) (b : ℕ) :
    normal p (b+2) = u*normal p (b+1)+p*normal p b := by
  simpa only [← words_eq_normal hp] using words_recurrence hp h b


def reject (p w n : ℕ) : ℕ :=
  if w≤n ∧ carry p 0 n < (n.descFactorial w).factorization p then 1 else 0

def badCount (p w X : ℕ) : ℕ := ∑ n ∈ range X, reject p w n

theorem window_upper {p : ℕ} (hp : p.Prime) (a m r w : ℕ)
    (hm : 0<m) (hr : r<p^a) (hw : w≤p^a) :
    ((p^a*m+r).descFactorial w).factorization p ≤
      w*a + (if r<w then m.factorization p else 0) := by
  have base : p^a ≤ p^a*m := by
    simpa using Nat.mul_le_mul_left (p^a) hm
  induction w with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    have pos : 0<p^a*m+r-k := by omega
    have posD := (Nat.descFactorial_pos.mpr (show k≤p^a*m+r by omega)).ne'
    rw [Nat.descFactorial_succ, Nat.factorization_mul pos.ne' posD, Finsupp.coe_add, Pi.add_apply,
      Nat.succ_mul]
    by_cases eq : k=r
    · subst k
      rw [Nat.add_sub_cancel, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self hp]
      simp only [lt_self_iff_false, if_false, add_zero] at prev
      simp only [Nat.lt_succ_self, if_true]
      omega
    · have nd : ¬p^a ∣ p^a*m+r-k := by
        intro hh
        have e : (p^a*m+r)%(p^a) = k%(p^a) := by
          calc
            _ = ((p^a*m+r-k)+k)%(p^a) := by rw [Nat.sub_add_cancel (by omega)]
            _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hh, zero_add, Nat.mod_mod]
        simp [Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show k<p^a by omega)] at e
        omega
      have va : (p^a*m+r-k).factorization p < a :=
        Nat.lt_of_not_ge (fun h => nd ((hp.pow_dvd_iff_le_factorization pos.ne').2 h))
      by_cases h : r<k
      · rw [if_pos h] at prev
        rw [if_pos (by omega)]
        omega
      · rw [if_neg h] at prev
        rw [if_neg (by omega)]
        omega

theorem first_factor (n w : ℕ) (h : 0<w) : n ∣ n.descFactorial w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ]; exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem multiples_le_sum (f : ℕ → ℕ) (s M : ℕ) (hs : 0<s) :
    (∑ m ∈ range M, f (s*m)) ≤ ∑ n ∈ range (s*M), f n := by
  rw [block_sum]
  apply sum_le_sum
  intro m _
  simpa using (single_le_sum (f := fun d => f (s*m+d))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hs))

theorem window_lower {p : ℕ} (hp : p.Prime) (a w b : ℕ) (ha : 0<a)
    (hw : 0<w) (hW : w≤p^a) :
    normal p b ≤ badCount p w (p^(a+b)) + 1 := by
  have pos := pow_pos hp.pos a
  have point (m : ℕ) :
      (if p^(carry p 0 m)∣m then 1 else 0) ≤ reject p w (p^a*m) + (if m=0 then 1 else 0) := by
    by_cases hm : m=0
    · simp [hm]
    by_cases hv : p^(carry p 0 m) ∣ m
    · have mm : p^a≤p^a*m := by simpa using Nat.mul_le_mul_left (p^a) (Nat.pos_of_ne_zero hm)
      have ok := hW.trans mm
      have nz := mul_ne_zero (pow_ne_zero a hp.ne_zero) hm
      have div := Nat.factorization_le_factorization_of_dvd_right
        (a:=p) (first_factor (p^a*m) w hw) nz (Nat.descFactorial_pos.mpr ok).ne'
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow_self hp] at div
      have c := (hp.pow_dvd_iff_le_factorization hm).1 hv
      have fail : carry p 0 (p^a*m) < ((p^a*m).descFactorial w).factorization p := by
        rw [carry_shift hp]
        omega
      simp only [reject, ok, fail, and_self, if_true, hv, if_neg hm, add_zero, le_refl]
    · rw [if_neg hv]
      exact Nat.zero_le _
  have small := sum_le_sum (s := range (p^b)) (fun m _ => point m)
  rw [sum_add_distrib] at small
  have single : (∑ m ∈ range (p^b), if m=0 then 1 else 0) = 1 := by simp [hp.pos]
  rw [single] at small
  unfold badCount
  rw [pow_add]
  exact small.trans (Nat.add_le_add_right (multiples_le_sum _ _ _ pos) 1)

theorem window_bound {p : ℕ} (hp : p.Prime) (a w b : ℕ) (hw : w ≤ p^a) :
    badCount p w (p^(a+b)) ≤ p^a * normal p (w*a+b) := by
  let C := w*a
  let f : ℕ → ℕ := fun n => if p^(carry p 0 n)∣n then 1 else 0
  have point (m r : ℕ) (hr : r<p^a) : reject p w (p^a*m+r) ≤ f (p^C*m) := by
    by_cases hm : m=0
    · simp [hm, f, reject]
      split_ifs <;> omega
    unfold reject
    split_ifs with h
    · have hb := window_upper hp a m r w (Nat.pos_of_ne_zero hm) hr hw
      have smaller := carry_prefix hp a m r hr
      have cap : carry p 0 m ≤ C + m.factorization p := by
        dsimp [C]
        split_ifs at hb <;> omega
      have nz := mul_ne_zero (pow_ne_zero C hp.ne_zero) hm
      have fact : (p^C*m).factorization p = C + m.factorization p := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_pow_self hp]
      have dv : p^(carry p 0 (p^C*m)) ∣ p^C*m := by
        rw [carry_shift hp, hp.pow_dvd_iff_le_factorization nz, fact]
        exact cap
      simp only [f, if_pos dv, le_refl]
    · exact Nat.zero_le _
  unfold badCount
  rw [pow_add, block_sum]
  calc
    _ ≤ ∑ m ∈ range (p^b), ∑ _r ∈ range (p^a), f (p^C*m) :=
      sum_le_sum (fun m _ => sum_le_sum (fun r hr => point m r (mem_range.mp hr)))
    _ = p^a * ∑ m ∈ range (p^b), f (p^C*m) := by simp [mul_sum]
    _ ≤ p^a * normal p (w*a+b) := by
      apply Nat.mul_le_mul_left
      have h := multiples_le_sum f (p^C) (p^b) (pow_pos hp.pos C)
      simpa only [←pow_add, C, normal, f] using h


/-- The dominant root of the carry-word recurrence. -/
noncomputable def rate (u p : ℕ) : ℝ :=
  ((u:ℝ) + Real.sqrt ((u:ℝ)^2 + 4*p)) / 2

theorem rate_sq (u p : ℕ) : rate u p ^ 2 = u * rate u p + p := by
  have hs := Real.sq_sqrt (show 0 ≤ (u:ℝ)^2 + 4*p by positivity)
  unfold rate
  nlinarith

theorem rate_interval {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) :
    1 < rate u p ∧ rate u p < p := by
  have hu : 0 < u := by have := hp.two_le; omega
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hpu : (p:ℝ)=2*u+1 := by exact_mod_cast h
  have hpR : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hn : 0 ≤ rate u p := by unfold rate; positivity
  have sq := rate_sq u p
  constructor
  · by_contra! bad
    nlinarith [mul_nonneg hn (sub_nonneg.mpr bad), mul_nonneg huR.le hn]
  · by_contra! bad
    have e : 0 ≤ rate u p - p := by linarith
    have e' : 0 ≤ rate u p + p - u := by linarith
    nlinarith [mul_nonneg e e', mul_pos (by linarith : 0<(p:ℝ)) huR]

theorem normal_zero (p : ℕ) : normal p 0 = 1 := by
  simp only [normal, pow_zero, sum_range_one, carry_empty, one_dvd, if_true]

theorem normal_one {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) : normal p 1 = u+1 := by
  rw [← words_eq_normal hp]
  exact words_one hp 0 (u+1) (by decide) (by omega) (fun d => by omega)

theorem normal_growth {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) (b : ℕ) :
    rate u p^b ≤ p*(normal p b:ℝ) ∧ (normal p b:ℝ) ≤ p*rate u p^b := by
  have bounds := rate_interval hp h
  have hp0 : 0 ≤ (p:ℝ) := by positivity
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hu0 : 0 ≤ (u:ℝ) := by positivity
  have hu : (u:ℝ)+1 ≤ p := by exact_mod_cast (show u+1≤p by omega)
  induction b using Nat.twoStepInduction with
  | zero => simpa [normal_zero] using And.intro hp1 hp1
  | one =>
    simp only [normal_one hp h, Nat.cast_add_one, pow_one]
    constructor
    · calc
        _ ≤ (p:ℝ)*1 := by simpa using bounds.2.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp0
    · calc
        _ ≤ (p:ℝ)*1 := by simpa using hu
        _ ≤ _ := mul_le_mul_of_nonneg_left bounds.1.le hp0
  | more b h0 h1 =>
    have w : (normal p (b+2) : ℝ) = u*(normal p (b+1) : ℝ)+p*(normal p b : ℝ) := by
      exact_mod_cast normal_recurrence hp h b
    have r : rate u p^(b+2) = u*rate u p^(b+1)+p*rate u p^b := by
      rw [pow_add, rate_sq, pow_succ]
      ring
    rw [w,r]
    constructor
    · calc
        _ ≤ (u:ℝ)*(p*(normal p (b+1):ℝ)) + p*(p*(normal p b:ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1.1 hu0) (mul_le_mul_of_nonneg_left h0.1 hp0)
        _ = _ := by ring
    · calc
        _ ≤ (u:ℝ)*(p*rate u p^(b+1)) + p*(p*rate u p^b) :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2 hu0) (mul_le_mul_of_nonneg_left h0.2 hp0)
        _ = _ := by ring

/-- Matching exponential upper and lower bounds for every fixed positive window width. -/
theorem sharp_bounds {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) (a w b : ℕ)
    (ha : 0<a) (hw : 0<w) (hW : w≤p^a) :
    rate u p^b ≤ p*((badCount p w (p^(a+b)):ℝ)+1) ∧
      (badCount p w (p^(a+b)):ℝ) ≤ (p:ℝ)^(a+1)*rate u p^(w*a+b) := by
  have l : (normal p b:ℝ) ≤ (badCount p w (p^(a+b)):ℝ)+1 := by
    exact_mod_cast window_lower hp a w b ha hw hW
  have g : (badCount p w (p^(a+b)):ℝ) ≤ (p:ℝ)^a*(normal p (w*a+b):ℝ) := by
    exact_mod_cast window_bound hp a w b hW
  constructor
  · exact (normal_growth hp h b).1.trans (mul_le_mul_of_nonneg_left l (by positivity))
  · calc
      _ ≤ _ := g
      _ ≤ (p:ℝ)^a*(p*rate u p^(w*a+b)) :=
        mul_le_mul_of_nonneg_left (normal_growth hp h (w*a+b)).2 (by positivity)
      _ = _ := by rw [pow_succ]; ring


/-- The carries already produced by the low digits persist in any extension. -/
theorem carry_suffix {p : ℕ} (hp : p.Prime) (a e m r : ℕ) (he : e≤1) (hr : r<p^a) :
    carry p e r ≤ carry p e (p^a*m+r) := by
  induction a generalizing r e with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ a ih =>
    have hd : r/p < p^a := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hr)
    have lo := carry_digit hp e (r/p) (r%p) he (Nat.mod_lt _ hp.pos)
    rw [Nat.add_comm (p*(r/p)) (r%p), Nat.mod_add_div] at lo
    have e1 : p^(a+1)*m+r = p*(p^a*m+r/p)+(r%p) := by
      rw [pow_succ', mul_assoc, Nat.mul_add]
      have := Nat.mod_add_div r p
      omega
    rw [lo,e1,carry_digit hp e _ _ he (Nat.mod_lt _ hp.pos)]
    have z := ih 0 (r/p) (by decide) hd
    have o := ih 1 (r/p) (by decide) hd
    split_ifs <;> omega

theorem factorization_low {p : ℕ} (hp : p.Prime) (a m d : ℕ) (hpos : 0<d) (hd : d<p^a) :
    (p^a*m+d).factorization p = d.factorization p := by
  have nz : p^a*m+d ≠ 0 := by omega
  have equivalence (j : ℕ) (hj : j≤a) : p^j ∣ (p^a*m+d) ↔ p^j ∣ d := by
    have dv : p^j ∣ p^a*m := dvd_mul_of_dvd_left (pow_dvd_pow p hj) _
    exact Nat.dvd_add_right dv
  have nd : ¬p^a∣d := Nat.not_dvd_of_pos_of_lt hpos hd
  have nc : ¬p^a∣p^a*m+d := fun h => nd ((equivalence a le_rfl).1 h)
  have smallA : (p^a*m+d).factorization p < a := Nat.lt_of_not_ge
    (fun hh => nc ((hp.pow_dvd_iff_le_factorization nz).2 hh))
  have smallB : d.factorization p < a := Nat.lt_of_not_ge
    (fun hh => nd ((hp.pow_dvd_iff_le_factorization hpos.ne').2 hh))
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hpos.ne').1 ((equivalence _ smallA.le).1
      ((hp.pow_dvd_iff_le_factorization nz).2 le_rfl))
  · exact (hp.pow_dvd_iff_le_factorization nz).1 ((equivalence _ smallB.le).2
      ((hp.pow_dvd_iff_le_factorization hpos.ne').2 le_rfl))

theorem window_low_eq {p : ℕ} (hp : p.Prime) (a m r w : ℕ) (hr : r<p^a) (hw : w≤r) :
    ((p^a*m+r).descFactorial w).factorization p = (r.descFactorial w).factorization p := by
  induction w with
  | zero => simp
  | succ k ih =>
    have low : 0<r-k := by omega
    have high : 0<p^a*m+r-k := by omega
    have nz := (Nat.descFactorial_pos.mpr (show k≤p^a*m+r by omega)).ne'
    have nz' := (Nat.descFactorial_pos.mpr (show k≤r by omega)).ne'
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.factorization_mul high.ne' nz,
      Nat.factorization_mul low.ne' nz', Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      show p^a*m+r-k=p^a*m+(r-k) by omega, factorization_low hp _ _ _ low (by omega), ih (by omega)]

abbrev Fails (p w n : ℕ) : Prop :=
  w≤n ∧ carry p 0 n < (n.descFactorial w).factorization p

theorem necessary_residue {p : ℕ} (hp : p.Prime) (w a n : ℕ) (hfail : Fails p w n) :
    n%p^a < w ∨ Fails p w (n%p^a) := by
  by_cases h : n%p^a<w
  · exact Or.inl h
  right
  have hW : w≤n%p^a := by omega
  refine ⟨hW,?_⟩
  have hR := Nat.mod_lt n (pow_pos hp.pos a)
  have e := Nat.div_add_mod n (p^a)
  have cv := carry_suffix hp a 0 (n/p^a) (n%p^a) (by decide) hR
  have dv := window_low_eq hp a (n/p^a) (n%p^a) w hR hW
  rw [e] at cv dv
  exact dv ▸ cv.trans_lt hfail.2

theorem badCount_card (p w X : ℕ) :
    badCount p w X = ((range X).filter (Fails p w)).card := by
  classical
  simp [badCount,reject,Fails]

theorem factor_free {p w n : ℕ} (_hp : p.Prime) (hw : w<p) (hn : p∣n+1) :
    (n.descFactorial w).factorization p = 0 ∨ n<w := by
  by_cases h : n<w
  · exact Or.inr h
  left
  have L : w≤n := by omega
  induction w with
  | zero => simp
  | succ k ih =>
    have zero := ih (by omega) (by omega) (by omega)
    have v : ¬p∣n-k := by
      intro z
      have : p ∣ k+1 := (Nat.dvd_add_right z).1 (show p∣(n-k)+(k+1) by
        simpa only [show n-k+(k+1)=n+1 by omega] using hn)
      exact Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_succ _) hw this
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega : n-k≠0)
      (Nat.descFactorial_pos.mpr (show k≤n by omega)).ne', Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd v, zero, zero_add]

theorem not_fails_of_dvd_succ {p w n : ℕ} (hp : p.Prime) (hw : w<p) (hn : p∣n+1) :
    ¬Fails p w n := by
  intro hf
  rcases factor_free hp hw hn with he | hl
  · have := hf.2
    omega
  · exact hl.not_ge hf.1


def poly (A D t : ℕ) : ℕ := A*t^D-1

theorem unit_product {p w A D t : ℕ} (hp : p.Prime) (hw : 0<w) (hw' : w<p)
    (hfail : Fails p w (poly A D t)) : ¬p∣A*t^D := by
  have hh := hfail.1
  have pos : 0<A*t^D := by unfold poly at hh; omega
  intro hd
  have eq : poly A D t + 1 = A*t^D := Nat.sub_add_cancel pos
  exact not_fails_of_dvd_succ hp hw' (eq ▸ hd) hfail

/-- Each fixed residue has at most D unit parameters in a complete prime-power block. -/
theorem polynomial_fiber {p A D : ℕ} (hp : p.Prime) (hp2 : p≠2) (hA : ¬p∣A) (hD : 0<D)
    (b r : ℕ) (s : Finset ℕ)
    (hs : ∀ t ∈ s, t<p^b ∧ ¬p∣t ∧ (poly A D t)%(p^b)=r) : s.card ≤ D := by
  classical
  let : NeZero (p^b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod (p^b))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 b
  rcases s.eq_empty_or_nonempty with empty | ⟨t0,h0⟩
  · simp [empty]
  let unit (t : ℕ) (ht : t∈s) : (ZMod (p^b))ˣ :=
    ZMod.unitOfCoprime t (hp.coprime_pow_of_not_dvd (hs t ht).2.1)
  let scale : (ZMod (p^b))ˣ := ZMod.unitOfCoprime A (hp.coprime_pow_of_not_dvd hA)
  have aPos : 0<A := by apply Nat.pos_of_ne_zero; intro hz; exact hA (hz ▸ dvd_zero p)
  have common (t : ℕ) (ht : t∈s) :
      (A:ZMod (p^b)) * (t:ZMod (p^b))^D = (r:ZMod (p^b))+1 := by
    have tPos : 0<t := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact (hs t ht).2.1 (hz ▸ dvd_zero p)
    have e : poly A D t + 1 = A*t^D := Nat.sub_add_cancel (Nat.mul_pos aPos (pow_pos tPos _))
    have v : ((poly A D t:ℕ):ZMod (p^b)) = (r:ZMod (p^b)) :=
      (ZMod.natCast_mod _ _).symm.trans (congrArg (fun x : ℕ => (x:ZMod (p^b))) (hs t ht).2.2)
    calc
      _ = ((A*t^D:ℕ):ZMod (p^b)) := by simp
      _ = ((poly A D t:ℕ):ZMod (p^b))+1 := by rw [←Nat.cast_add_one, e]
      _ = _ := by rw [v]
  have same (t : ℕ) (ht : t∈s) : (unit t ht)^D=(unit t0 h0)^D := by
    apply mul_left_cancel (a:=scale)
    apply Units.ext
    simpa [unit,scale] using (common t ht).trans (common t0 h0).symm
  let roots := (univ : Finset (ZMod (p^b))ˣ).filter (fun z => z^D=1)
  have bound : roots.card ≤ D := IsCyclic.card_pow_eq_one_le hD
  let f : s → roots := fun t => ⟨unit t.val t.property / unit t0 h0,
    mem_filter.mpr ⟨mem_univ _, by rw [div_pow, same t.val t.property]; simp⟩⟩
  apply (card_le_card_of_injective (f:=f) ?_).trans bound
  intro x y hh
  have q : unit x.val x.property / unit t0 h0 = unit y.val y.property / unit t0 h0 :=
    congrArg Subtype.val hh
  have eq : unit x.val x.property = unit y.val y.property := by
    simpa using congrArg (fun v => v * unit t0 h0) q
  have z : (x.val:ZMod (p^b)) = (y.val:ZMod (p^b)) := by
    simpa [unit] using congrArg (fun v : (ZMod (p^b))ˣ => (v : ZMod (p^b))) eq
  apply Subtype.ext
  simpa only [ZMod.val_natCast_of_lt (hs x.val x.property).1,
    ZMod.val_natCast_of_lt (hs y.val y.property).1] using congrArg ZMod.val z

/-- An ambient digit obstruction transported to the sparse polynomial parameter itself. -/
theorem parameter_bound {p w A D : ℕ} (hp : p.Prime) (hp2 : p≠2) (hw : 0<w) (hw' : w<p)
    (hD : 0<D) (b : ℕ) :
    ((range (p^b)).filter (fun t => Fails p w (poly A D t))).card ≤ D*(w + badCount p w (p^b)) := by
  classical
  let s := (range (p^b)).filter (fun t => Fails p w (poly A D t))
  let cover := range w ∪ ((range (p^b)).filter (Fails p w))
  have map (t : ℕ) (ht : t∈s) : (poly A D t)%p^b ∈ cover := by
    have v := necessary_residue hp w b (poly A D t) (mem_filter.mp ht).2
    rcases v with low | bad
    · exact mem_union_left _ (mem_range.mpr low)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),bad⟩)
  have fibers (r : ℕ) (_ : r∈cover) :
      (s.filter (fun t => (poly A D t)%p^b=r)).card ≤ D := by
    let fiber := s.filter (fun t => (poly A D t)%p^b=r)
    rcases fiber.eq_empty_or_nonempty with h | ⟨t0,ht0⟩
    · change fiber.card ≤ D
      simp [h]
    have prod0 := unit_product hp hw hw' (mem_filter.mp (mem_filter.mp ht0).1).2
    apply polynomial_fiber hp hp2 (fun ha => prod0 (dvd_mul_of_dvd_left ha _)) hD b r
    intro t ht
    have mem := mem_filter.mp ht
    have htS := mem_filter.mp mem.1
    have prod := unit_product hp hw hw' htS.2
    exact ⟨mem_range.mp htS.1, fun htP => prod (dvd_mul_of_dvd_right
      (htP.trans (dvd_pow_self t hD.ne')) _), mem.2⟩
  have split := card_le_mul_card_image_of_maps_to map D fibers
  have cover_bound : cover.card ≤ w + badCount p w (p^b) := by
    simpa [cover, badCount_card] using (card_union_le (range w) ((range (p^b)).filter (Fails p w)))
  exact split.trans (Nat.mul_le_mul_left D cover_bound)


theorem one_digit_demand {p : ℕ} (hp : p.Prime) (m r w : ℕ) (hr : r<p) (hW : w≤p)
    (hn : w≤p*m+r) : ((p*m+r).descFactorial w).factorization p =
      if r<w then 1+m.factorization p else 0 := by
  induction w with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega) (by omega)
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega : p*m+r-k≠0)
      (Nat.descFactorial_pos.mpr (show k≤p*m+r by omega)).ne', Finsupp.coe_add, Pi.add_apply, prev]
    by_cases eq : k=r
    · subst k
      have hm : m≠0 := by intro hz; simp [hz] at hn
      simp [Nat.factorization_mul hp.ne_zero hm, hp.factorization_self]
    · have nd : ¬p ∣ p*m+r-k := by
        intro hv
        have e : (p*m+r)%p=k%p := by
          calc
            _ = ((p*m+r-k)+k)%p := by rw [Nat.sub_add_cancel (by omega)]
            _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hv, zero_add, Nat.mod_mod]
        simp [Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show k<p by omega)] at e
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd nd, zero_add]
      simp only [show (r<k+1) ↔ r<k by omega]

def cover (p w b : ℕ) : Finset ℕ :=
  (range (p^(b+1))).filter (fun n => n%p<w ∧ p^(carry p 0 (n/p))∣n/p)

theorem necessary_cover {p w n : ℕ} (hp : p.Prime) (hw : w≤p) (b : ℕ) (hf : Fails p w n) :
    n%(p^(b+1)) ∈ cover p w b := by
  let x := n%(p^(b+1))
  have hx : x<p^(b+1) := Nat.mod_lt _ (pow_pos hp.pos _)
  apply mem_filter.mpr
  refine ⟨mem_range.mpr hx,?_⟩
  change x%p<w ∧ p^(carry p 0 (x/p))∣x/p
  rcases necessary_residue hp w (b+1) n hf with low | fail
  · change x<w at low
    have lo : x<p := by omega
    simp [Nat.mod_eq_of_lt lo, Nat.div_eq_of_lt lo, low]
  · change Fails p w x at fail
    have hn := fail.1
    have val := fail.2
    have e := Nat.div_add_mod x p
    have de := one_digit_demand hp (x/p) (x%p) w (Nat.mod_lt _ hp.pos) hw (hn.trans_eq e.symm)
    rw [e] at de
    by_cases lo : x%p<w
    · refine ⟨lo,?_⟩
      by_cases hm : x/p=0
      · simp [hm]
      have cv := carry_prefix hp 1 (x/p) (x%p) (by simpa using Nat.mod_lt x hp.pos)
      rw [pow_one, e] at cv
      rw [de, if_pos lo] at val
      exact (hp.pow_dvd_iff_le_factorization hm).2 (by omega)
    · rw [de, if_neg lo] at val
      omega

theorem card_indicator (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (s.filter f).card = ∑ x ∈ s, if f x then (1:ℕ) else 0 := by simp

theorem cover_card {p w : ℕ} (hp : p.Prime) (hw : w≤p) (b : ℕ) :
    (cover p w b).card = w*normal p b := by
  classical
  unfold cover normal
  rw [card_indicator, pow_succ', block_sum, mul_sum]
  apply sum_congr rfl
  intro m _
  have point (d : ℕ) (hd : d<p) :
      (if (p*m+d)%p<w ∧ p^(carry p 0 ((p*m+d)/p))∣(p*m+d)/p then 1 else 0) =
      (if d<w then (if p^(carry p 0 m)∣m then 1 else 0) else 0) := by
    have modEq : (p*m+d)%p=d := by simp [Nat.add_mod, Nat.mod_eq_of_lt hd]
    have divEq : (p*m+d)/p=m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hd, zero_add]
    rw [modEq, divEq]
    split_ifs <;> simp_all
  calc
    _ = _ := sum_congr rfl (fun d hd => point d (mem_range.mp hd))
    _ = _ := by rw [cut_sum p w _ 0 hw]; simp

theorem poly_shift {P A D t q : ℕ} (hA : 0<A) (ht : 0<t) :
    (poly A D (P*q+t))%P = (poly A D t)%P := by
  have ht' : 0<P*q+t := by omega
  have hi : 1 ≤ A*(P*q+t)^D := Nat.mul_pos hA (pow_pos ht' _)
  have lo : 1 ≤ A*t^D := Nat.mul_pos hA (pow_pos ht _)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  unfold poly
  simp [Nat.cast_sub hi, Nat.cast_sub lo]

theorem shift_block_bound {p w A D : ℕ} (hp : p.Prime) (hp2 : p≠2) (hw : 0<w) (hw' : w<p)
    (hD : 0<D) (b q : ℕ) :
    ((range (p^(b+1))).filter (fun t => Fails p w (poly A D (p^(b+1)*q+t)))).card ≤
      D*(w*normal p b) := by
  classical
  let P := p^(b+1)
  let s := (range P).filter (fun t => Fails p w (poly A D (P*q+t)))
  have pd : p∣P := dvd_pow_self p (Nat.succ_ne_zero b)
  have units (t : ℕ) (ht : t∈s) : ¬p∣A ∧ ¬p∣t := by
    have pr := unit_product hp hw hw' (mem_filter.mp ht).2
    refine ⟨fun h => pr (dvd_mul_of_dvd_left h _), fun h => ?_⟩
    have dvt := Nat.dvd_add (dvd_mul_of_dvd_left pd q) h
    exact pr (dvd_mul_of_dvd_right (dvt.trans (dvd_pow_self (P*q+t) hD.ne')) _)
  have map (t : ℕ) (ht : t∈s) : (poly A D t)%P ∈ cover p w b := by
    obtain ⟨a,un⟩ := units t ht
    have hA : 0<A := by apply Nat.pos_of_ne_zero; intro hz; exact a (hz ▸ dvd_zero p)
    have hT : 0<t := by apply Nat.pos_of_ne_zero; intro hz; exact un (hz ▸ dvd_zero p)
    rw [← poly_shift (P:=P) (D:=D) (q:=q) hA hT]
    exact necessary_cover hp hw'.le b (mem_filter.mp ht).2
  have fibers (r : ℕ) (_ : r∈cover p w b) : (s.filter (fun t => (poly A D t)%P=r)).card ≤ D := by
    let f := s.filter (fun t => (poly A D t)%P=r)
    rcases f.eq_empty_or_nonempty with h | ⟨t0,ht0⟩
    · change f.card≤D
      simp [h]
    apply polynomial_fiber hp hp2 (units t0 (mem_filter.mp ht0).1).1 hD (b+1) r
    intro t ht
    have v := mem_filter.mp ht
    exact ⟨mem_range.mp (mem_filter.mp v.1).1,(units t v.1).2,v.2⟩
  simpa only [cover_card hp hw'.le] using card_le_mul_card_image_of_maps_to map D fibers

def paramCount (p w A D T : ℕ) : ℕ :=
  ∑ t ∈ range T, if Fails p w (poly A D t) then 1 else 0

theorem parameter_interval {p w A D : ℕ} (hp : p.Prime) (hp2 : p≠2) (hw : 0<w) (hw' : w<p)
    (hD : 0<D) (b T : ℕ) :
    paramCount p w A D T ≤ (T/p^(b+1)+1)*(D*(w*normal p b)) := by
  let P := p^(b+1)
  have hpos : 0<P := pow_pos hp.pos _
  have rangeBound : T ≤ P*(T/P+1) := by
    have he := Nat.div_add_mod T P
    have hmod := Nat.mod_lt T hpos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  unfold paramCount
  calc
    _ ≤ ∑ t ∈ range (P*(T/P+1)), (if Fails p w (poly A D t) then 1 else 0) :=
      sum_le_sum_of_subset_of_nonneg (range_mono rangeBound) (fun _ _ _ => Nat.zero_le _)
    _ = _ := block_sum _ P (T/P+1)
    _ ≤ ∑ _q ∈ range (T/P+1), D*(w*normal p b) := by
      apply sum_le_sum
      intro q _
      rw [← card_indicator]
      exact shift_block_bound (A:=A) hp hp2 hw hw' hD b q
    _ = _ := by simp [P]


/-- An integral geometric estimate with a base uniform for primes from 13 onward. -/
theorem uniform_words {u p : ℕ} (hp : p.Prime) (h : p=2*u+1) (large : 13≤p) (b : ℕ) :
    5^b*normal p b ≤ (3*p)^b := by
  induction b using Nat.twoStepInduction with
  | zero => simp [normal_zero]
  | one =>
    rw [normal_one hp h, pow_one, pow_one]
    omega
  | more b a c =>
    have coeff : 5*u*(3*p)+25*p ≤ (3*p)^2 := by
      have diff : 15*u+25≤9*p := by omega
      have mult := Nat.mul_le_mul_right p diff
      nlinarith
    calc
      5^(b+2)*normal p (b+2) =
          (5*u)*(5^(b+1)*normal p (b+1))+(25*p)*(5^b*normal p b) := by
            rw [normal_recurrence hp h, pow_add, pow_succ]
            ring
      _ ≤ (5*u)*(3*p)^(b+1)+(25*p)*(3*p)^b :=
        Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _ a)
      _ = (5*u*(3*p)+25*p)*(3*p)^b := by rw [pow_succ]; ring
      _ ≤ (3*p)^2*(3*p)^b := Nat.mul_le_mul_right _ coeff
      _ = _ := by rw [pow_add, Nat.mul_comm]

theorem per_prime {p w A D : ℕ} (hp : p.Prime) (large : 13≤p) (hw : 0<w) (hw' : w<p)
    (hD : 0<D) (b T : ℕ) (fit : p^(b+1)≤T) :
    5^b*paramCount p w A D T ≤ (2*D*w*3^b)*(T/p) := by
  have hp2 : p≠2 := by omega
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two hp2
  have bound := parameter_interval (A:=A) hp hp2 hw hw' hD b T
  have mult := uniform_words hp hu large b
  let k := T/p^(b+1)
  have pos : 0<k := Nat.div_pos fit (pow_pos hp.pos _)
  have ceil : k+1≤2*k := by omega
  have floor : k*p^b≤T/p := (Nat.le_div_iff_mul_le hp.pos).2 (by
    simpa only [k, pow_succ, mul_assoc] using Nat.div_mul_le_self T (p^(b+1)))
  calc
    _ ≤ 5^b*((k+1)*(D*(w*normal p b))) := Nat.mul_le_mul_left _ bound
    _ ≤ 5^b*((2*k)*(D*(w*normal p b))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ceil)
    _ = (2*D*w*k)*(5^b*normal p b) := by ring
    _ ≤ (2*D*w*k)*(3*p)^b := Nat.mul_le_mul_left _ mult
    _ = (2*D*w*3^b)*(k*p^b) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ floor

theorem count_multiples (p T : ℕ) :
    (∑ m ∈ range T, if p∣m+1 then 1 else 0) = T/p := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, ih, Nat.succ_div]

theorem primes_per_integer (S : Finset ℕ) (j T m : ℕ) (hm : 0<m) (hT : m≤T)
    (hs : ∀ p∈S, Nat.Prime p ∧ T<p^(j+2)) :
    (S.filter (fun p => p∣m)).card ≤ j+1 := by
  let f := S.filter (fun p => p∣m)
  change f.card ≤ j+1
  rcases f.eq_empty_or_nonempty with emp | ne
  · simp [emp]
  let q := f.min' ne
  have qf : q∈f := min'_mem _ ne
  have qh := hs q (mem_filter.mp qf).1
  have sub : f ⊆ m.primeFactors := by
    intro p hp
    have h := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p h.1).1,h.2,hm.ne'⟩
  have div : (∏ p ∈ f, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset f m.primeFactors (fun p => p) sub).trans (Nat.prod_primeFactors_dvd m)
  have prod : q^f.card ≤ ∏ p ∈ f, p := by
    calc
      _ = ∏ _p ∈ f, q := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => min'_le f p hp)
  by_contra! tooMany
  have step := Nat.pow_le_pow_right qh.1.pos (show j+2≤f.card by omega)
  exact qh.2.not_ge ((step.trans prod).trans ((Nat.le_of_dvd hm div).trans hT))

theorem floor_band (S : Finset ℕ) (j T : ℕ) (hs : ∀ p∈S, Nat.Prime p ∧ T<p^(j+2)) :
    (∑ p ∈ S, T/p) ≤ (j+1)*T := by
  simp_rw [← count_multiples]
  rw [sum_comm]
  calc
    _ ≤ ∑ _m ∈ range T, (j+1) := by
      apply sum_le_sum
      intro m hm
      rw [←card_indicator]
      exact primes_per_integer S j T (m+1) (by omega) (Nat.succ_le_of_lt (mem_range.mp hm)) hs
    _ = _ := by simp [Nat.mul_comm]

theorem one_band (S : Finset ℕ) {w A D : ℕ} (hw : 0<w) (hD : 0<D) (j T : ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(j+1)≤T ∧ T<p^(j+2)) :
    5^j*(∑ p ∈ S, paramCount p w A D T) ≤ (2*D*w*T)*((j+1)*3^j) := by
  calc
    _ = ∑ p ∈ S, 5^j*paramCount p w A D T := mul_sum _ _ _
    _ ≤ ∑ p ∈ S, (2*D*w*3^j)*(T/p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨prime,large,wide,lo,_⟩ := hs p hp
      exact per_prime prime large hw wide hD j T lo
    _ = (2*D*w*3^j)*∑ p ∈ S, T/p := (mul_sum _ _ _).symm
    _ ≤ (2*D*w*3^j)*((j+1)*T) := Nat.mul_le_mul_left _
      (floor_band S j T (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2.2.2⟩))
    _ = _ := by ring


noncomputable def tailWeight (j : ℕ) : ℝ := (3*(j:ℝ)+7)*(3/5:ℝ)^j

theorem tail_step (j : ℕ) :
    ((j:ℝ)+1)*(3/5:ℝ)^j ≤ tailWeight j-tailWeight (j+1) := by
  have coef : (j:ℝ)+1 ≤ (3*(j:ℝ)+7)-(3*((j:ℝ)+1)+7)*(3/5) := by
    have h : 0≤(j:ℝ) := by positivity
    linarith
  calc
    _ ≤ ((3*(j:ℝ)+7)-(3*((j:ℝ)+1)+7)*(3/5))*(3/5:ℝ)^j :=
      mul_le_mul_of_nonneg_right coef (by positivity)
    _ = _ := by simp [tailWeight,pow_succ]; ring

theorem finite_tail (d M : ℕ) :
    (∑ j ∈ Ico d M, ((j:ℝ)+1)*(3/5:ℝ)^j) ≤ tailWeight d := by
  calc
    _ ≤ ∑ j ∈ Ico d M, (tailWeight j-tailWeight (j+1)) :=
      sum_le_sum (fun j _ => tail_step j)
    _ = tailWeight d-tailWeight (d+(M-d)) := by
      rw [sum_Ico_eq_sum_range]
      simpa only [Nat.add_assoc, Nat.add_zero] using
        sum_range_sub' (fun i => tailWeight (d+i)) (M-d)
    _ ≤ _ := sub_le_self _ (by unfold tailWeight; positivity)

theorem band_real (S : Finset ℕ) {w A D : ℕ} (hw : 0<w) (hD : 0<D) (j T : ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(j+1)≤T ∧ T<p^(j+2)) :
    (∑ p ∈ S, (paramCount p w A D T:ℝ)) ≤ (2*(D:ℝ)*w*T)*(((j:ℝ)+1)*(3/5:ℝ)^j) := by
  have h : (5:ℝ)^j*(∑ p ∈ S, (paramCount p w A D T:ℝ)) ≤
      (2*(D:ℝ)*w*T)*(((j:ℝ)+1)*3^j) := by exact_mod_cast one_band (A:=A) S hw hD j T hs
  calc
    _ ≤ ((2*(D:ℝ)*w*T)*(((j:ℝ)+1)*3^j))/(5:ℝ)^j :=
      (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
    _ = _ := by rw [div_pow]; ring

/-- Uniform estimate on polynomial parameters for all eligible primes simultaneously.
The summand counts failures with multiplicity across primes. -/
theorem relative_sieve (S : Finset ℕ) {w A D : ℕ} (hw : 0<w) (hD : 0<D)
    (d T : ℕ) (hT : 0<T)
    (hs : ∀ p∈S, Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(d+1)≤T) :
    (∑ p ∈ S, (paramCount p w A D T:ℝ)) ≤
      (2*(D:ℝ)*w*T)*((3*(d:ℝ)+7)*(3/5:ℝ)^d) := by
  let idx := fun p => Nat.log p T - 1
  have info (p : ℕ) (hpS : p∈S) :
      d ≤ idx p ∧ idx p < T ∧ p^(idx p+1)≤T ∧ T<p^(idx p+2) := by
    obtain ⟨prime,_,_,fit⟩ := hs p hpS
    have logLo := Nat.le_log_of_pow_le prime.one_lt fit
    have logHi := Nat.log_lt_self p hT.ne'
    have lo := Nat.pow_log_le_self p hT.ne'
    have hi := Nat.lt_pow_succ_log_self prime.one_lt T
    dsimp [idx]
    refine ⟨by omega,by omega,?_,?_⟩
    · simpa only [show Nat.log p T-1+1=Nat.log p T by omega] using lo
    · simpa only [show Nat.log p T-1+2=(Nat.log p T).succ by omega] using hi
  have maps (p : ℕ) (hpS : p∈S) : idx p ∈ Ico d T :=
    mem_Ico.mpr ⟨(info p hpS).1,(info p hpS).2.1⟩
  calc
    _ = ∑ j ∈ Ico d T, ∑ p ∈ S.filter (fun p => idx p=j), (paramCount p w A D T:ℝ) :=
      (sum_fiberwise_of_maps_to maps (fun p => (paramCount p w A D T:ℝ))).symm
    _ ≤ ∑ j ∈ Ico d T, (2*(D:ℝ)*w*T)*(((j:ℝ)+1)*(3/5:ℝ)^j) := by
      apply sum_le_sum
      intro j _
      apply band_real _ hw hD
      intro p hpF
      obtain ⟨hpS,eq⟩ := mem_filter.mp hpF
      obtain ⟨prime,large,wide,_⟩ := hs p hpS
      rw [←eq]
      exact ⟨prime,large,wide,(info p hpS).2.2⟩
    _ = (2*(D:ℝ)*w*T)*∑ j ∈ Ico d T, (((j:ℝ)+1)*(3/5:ℝ)^j) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_tail d T) (by positivity)

def badParameters (S : Finset ℕ) (w A D T : ℕ) : Finset ℕ :=
  S.biUnion (fun p => (range T).filter (fun t => Fails p w (poly A D t)))

theorem bad_parameters_card (S : Finset ℕ) {w A D : ℕ} (hw : 0<w) (hD : 0<D)
    (d T : ℕ) (hT : 0<T) (hs : ∀ p∈S, Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(d+1)≤T) :
    ((badParameters S w A D T).card:ℝ) ≤
      (2*(D:ℝ)*w*T)*((3*(d:ℝ)+7)*(3/5:ℝ)^d) := by
  have count : (badParameters S w A D T).card ≤ ∑ p ∈ S, paramCount p w A D T := by
    unfold badParameters paramCount
    simp only [←card_indicator]
    exact card_biUnion_le
  have cast : ((badParameters S w A D T).card:ℝ) ≤ ∑ p ∈ S, (paramCount p w A D T:ℝ) := by
    exact_mod_cast count
  exact cast.trans (relative_sieve S hw hD d T hT hs)

theorem tail_geometric (d : ℕ) : tailWeight d ≤ 9*(4/5:ℝ)^d := by
  have linear (j : ℕ) : 3*(j:ℝ)+7 ≤ 9*(4/3:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have one : (1:ℝ) ≤ (4/3:ℝ)^j := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith
  calc
    tailWeight d ≤ (9*(4/3:ℝ)^d)*(3/5:ℝ)^d :=
      mul_le_mul_of_nonneg_right (linear d) (by positivity)
    _ = _ := by rw [mul_assoc, ←mul_pow]; norm_num

/-- A single exponent controls the exceptional fraction for every coefficient
and parameter range, including the union over all eligible primes. -/
theorem exceptional_fraction {w D : ℕ} (hw : 0<w) (hD : 0<D) {ε : ℝ} (hε : 0<ε) :
    ∃ d : ℕ, ∀ (A T : ℕ) (S : Finset ℕ), 0<T →
      (∀ p∈S, Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(d+1)≤T) →
      ((badParameters S w A D T).card:ℝ) < ε*T := by
  have pos : 0 < 18*(D:ℝ)*w := by positivity
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos hε pos) (by norm_num : (4/5:ℝ)<1)
  have small := (lt_div_iff₀ pos).mp hd
  refine ⟨d, fun A T S hT hs => ?_⟩
  calc
    ((badParameters S w A D T).card:ℝ) ≤ (2*(D:ℝ)*w*T)*tailWeight d :=
      bad_parameters_card S hw hD d T hT hs
    _ ≤ (2*(D:ℝ)*w*T)*(9*(4/5:ℝ)^d) :=
      mul_le_mul_of_nonneg_left (tail_geometric d) (by positivity)
    _ = ((4/5:ℝ)^d*(18*(D:ℝ)*w))*T := by ring
    _ < _ := mul_lt_mul_of_pos_right small (by positivity)

/-- A terminal subinterval loses at most the exceptional count from the whole range. -/
theorem interval_survivors {w D : ℕ} (hw : 0<w) (hD : 0<D) {ε : ℝ} (hε : 0<ε) :
    ∃ d : ℕ, ∀ (A T M : ℕ) (S : Finset ℕ), 0<T → M≤T →
      (∀ p∈S, Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(d+1)≤T) →
      (T:ℝ)-M-ε*T < (((Ico M T) \ badParameters S w A D T).card:ℝ) := by
  obtain ⟨d, hd⟩ := exceptional_fraction hw hD hε
  refine ⟨d, fun A T M S hT hM hs => ?_⟩
  have few := hd A T S hT hs
  have cover : (Ico M T).card ≤ ((Ico M T) \ badParameters S w A D T).card +
      (badParameters S w A D T).card := by
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  rw [Nat.card_Ico] at cover
  have cast : ((T-M:ℕ):ℝ) ≤ (((Ico M T) \ badParameters S w A D T).card:ℝ) +
      ((badParameters S w A D T).card:ℝ) := by exact_mod_cast cover
  rw [Nat.cast_sub hM] at cast
  linarith

/-- An explicit bound for degree six at width eighteen. -/
theorem degree_six (S : Finset ℕ) (A T : ℕ) (hT : 0<T)
    (hs : ∀ p∈S, p.Prime ∧ 18<p ∧ p^33≤T) :
    ((badParameters S 18 A 6 T).card:ℝ) ≤ (9/5000:ℝ)*T := by
  have h := bad_parameters_card (A:=A) (D:=6) (w:=18) S (by decide) (by decide) 32 T hT
    (fun p hp => ⟨(hs p hp).1, by have := (hs p hp).2.1; omega, (hs p hp).2⟩)
  calc
    _ ≤ _ := h
    _ = (2*6*18*((3*32+7)*(3/5:ℝ)^32))*(T:ℝ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The factorial stripping lemma from Erdős 396 desk note #202982, reused
to include the primes at most the width in the endpoint estimate. -/
theorem factorial_strip {n M : ℕ} (k : ℕ) (hk : k≤n) (h : k.factorial*M ∣ n+1) :
    ∃ R : ℕ, n.descFactorial k = k.factorial*R ∧ R.Coprime M := by
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨R, hR, hcop⟩ := ih (by omega)
      ((Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial (by omega : k≤k+1)) M).trans h)
    obtain ⟨s,hs⟩ := (Nat.mul_dvd_mul_right (Nat.dvd_factorial (by omega : 0<k+1) (le_refl _)) M).trans h
    rw [Nat.mul_assoc] at hs
    have hpos : 0<M*s := by
      by_contra! hb
      have : M*s=0 := by omega
      simp [this] at hs
    have hrel : n-k=(k+1)*(M*s-1) := by
      rw [Nat.mul_sub, Nat.mul_one, ←hs]
      omega
    have hcop' : (M*s-1).Coprime (M*s) := by
      have hh := Nat.coprime_self_add_right.mpr (by simp : (M*s-1).Coprime 1)
      simpa [Nat.sub_add_cancel hpos] using hh
    refine ⟨(M*s-1)*R, ?_, (hcop'.of_dvd_right (dvd_mul_right _ _)).mul_left hcop⟩
    rw [Nat.descFactorial_succ, hR, hrel, Nat.factorial_succ]
    ring

theorem factorial_primes_pass {p w A D t : ℕ} (hp : p.Prime) (hsmall : p≤w)
    (hw : 0<w) (hA : w.factorial^2 ∣ A) : ¬Fails p w (poly A D t) := by
  intro hf
  let n := poly A D t
  have hn : w≤n := hf.1
  have hlen : 0<A*t^D := by unfold n poly at hn; omega
  have hdiv : w.factorial*w.factorial ∣ n+1 := by
    change w.factorial*w.factorial ∣ A*t^D-1+1
    rw [Nat.sub_add_cancel hlen, ←pow_two]
    exact hA.trans (dvd_mul_right _ _)
  obtain ⟨R, hR, hcop⟩ := factorial_strip w hn hdiv
  have cop := (hcop.of_dvd_right (Nat.dvd_factorial hp.pos hsmall)).symm
  let e := (n.descFactorial w).factorization p
  have hd : p^e ∣ n.descFactorial w := Nat.ordProj_dvd _ _
  rw [hR] at hd
  have hfac : p^e ∣ w.factorial := (cop.pow_left e).dvd_mul_right.mp hd
  have hbin := hfac.trans ((dvd_mul_right w.factorial w.factorial).trans
    (hdiv.trans (Nat.succ_dvd_centralBinom n)))
  have good := (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mp hbin
  exact (Nat.not_lt_of_ge good) hf.2

noncomputable def passingParameters (w A D e M T : ℕ) : Finset ℕ := by
  classical
  exact (Ico M T).filter fun t => ∀ p : ℕ, p.Prime → p^e ≤ poly A D t → ¬Fails p w (poly A D t)

/-- If (w!)² divides A, a single positive power of the endpoint controls
all primes, including those at most w. The bound holds on every subinterval
[M,T) with T^D at least A. Writing the cutoff as p^e ≤ n avoids rounding. -/
theorem endpoint_power {w D : ℕ} (hw : 12≤w) (hD : 0<D) {ε : ℝ} (hε : 0<ε) :
    ∃ e : ℕ, 0<e ∧ ∀ A T M : ℕ, w.factorial^2 ∣ A → A≤T^D → 0<T → M≤T →
      (T:ℝ)-M-ε*T < ((passingParameters w A D e M T).card:ℝ) := by
  classical
  obtain ⟨d,hd⟩ := interval_survivors (show 0<w by omega) hD hε
  refine ⟨(d+1)*(2*D), by positivity, fun A T M hfac hA hT hM => ?_⟩
  let S := (range (T+1)).filter (fun p => Nat.Prime p ∧ 13≤p ∧ w<p ∧ p^(d+1)≤T)
  have covered := hd A T M S hT hM (fun _ hp => (mem_filter.mp hp).2)
  apply covered.trans_le
  exact_mod_cast card_le_card (show Ico M T \ badParameters S w A D T ⊆
      passingParameters w A D ((d+1)*(2*D)) M T by
    intro t ht
    obtain ⟨htI, clean⟩ := mem_sdiff.mp ht
    apply mem_filter.mpr
    refine ⟨htI, fun p hp lim => ?_⟩
    by_cases small : p≤w
    · exact factorial_primes_pass hp small (by omega) hfac
    have htT := (mem_Ico.mp htI).2
    have powle : (p^(d+1))^(2*D) ≤ T^(2*D) := calc
      _ = p^((d+1)*(2*D)) := (pow_mul ..).symm
      _ ≤ poly A D t := lim
      _ ≤ A*t^D := Nat.sub_le _ _
      _ ≤ T^D*T^D := Nat.mul_le_mul hA (Nat.pow_le_pow_left htT.le _)
      _ = T^(2*D) := by rw [two_mul, pow_add]
    have fit := (Nat.pow_le_pow_iff_left (by omega : 2*D≠0)).mp powle
    have pT := (le_self_pow (by omega : 1≤p) (by omega : d+1≠0)).trans fit
    have hpS : p∈S := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega, by omega, fit⟩
    intro hf
    exact clean (mem_biUnion.mpr ⟨p,hpS,mem_filter.mpr ⟨mem_range.mpr htT,hf⟩⟩))

end Erdos396Prime
