import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1
import Mathlib

/-!
# A first-row sieve for Pascal cuts

Credit: @wtho704. Mathematics Stack Exchange 4815847 and MathOverflow 514243.

Let q be the first row where the strict side contains an interior entry. A balanced
line with 8/3 < a/b < R/7 must have 9R < 11q. The proof uses H1, a binomial tail
inequality. One can prove H1 by shifting k to k+4, since each of the four successive
binomial ratios is at least 7/4 for R above 300.

For p prime, 22q ≤ 27p and p ≤ q, put d = q−p. In row q+i reflect the column
index and restore the omitted edge. The length of the included prefix is i+g i,
where g i is the ceiling of (z+a i)/b. This length is at most p. Consequently the
mass modulo p is the mass of row d+i minus an explicit missing tail, by
(1+X)^(q+i) = (1+X^p)(1+X)^(d+i) in characteristic p. Summation cancels the
bottom row parameter R entirely. The remaining condition is H2.

H2 is a new arithmetic problem, sufficient for both parities. Only the first
few cutoffs can contribute when p is close to q. An external exact search
through q = 10^9 found no survivor using just the three largest primes ≤ q.
This computation supplies evidence only. Neither hypothesis depends on that
computation. Details are in the mo-514243 board notes 2409485, 2409497 and 2410072.
-/

namespace OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1_H1_R1

open Finset Polynomial OMA.S_mse_4815847

/-- The lower third of a long binomial row has at most one eighth of its mass. -/
def H1 : Prop :=
  ∀ R : ℕ, 300<R → ∀ s : Finset ℕ, (∀ k ∈ s, 3*k<R) →
    8*(∑ k ∈ s, R.choose k) ≤ 2^R

/-- For every possible first row and local line, some nearby prime
violates the necessary congruence. -/
def H2 : Prop :=
  ∀ q : ℕ, 247≤q → ∀ a b z : ℤ, 0<b → 8*b<3*a → b<z → z≤a+2*b →
    ∀ g : ℕ → ℕ, (∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) →
    ∃ p : ℕ, p.Prime ∧ 22*q≤27*p ∧ p≤q ∧
      ¬ p ∣ 2^(q-p)-(q-p)+∑ i ∈ range (q-p), ∑ k ∈ range (q-p+1-g i), (q-p+i).choose k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4815847.R2.H1.R2.lean#L17-L25 (via LTS Wiki)
lemma translated_row {p : ℕ} [Fact p.Prime] (e j k : ℕ) :
    (((p^e+j).choose k : ℕ) : ZMod p) = (j.choose k : ZMod p) +
      (if p^e≤k then (j.choose (k-p^e) : ZMod p) else 0) := by
  let X' := (X : (ZMod p)[X])
  have he : (X'+1)^(p^e+j) = (X'+1)^j + (X'+1)^j * X'^(p^e) := by
    rw [pow_add, add_pow_char_pow X' 1 p e, one_pow, add_mul, one_mul]
    ring
  have hh := congrArg (fun f : (ZMod p)[X] => f.coeff k) he
  simpa only [X', coeff_X_add_one_pow, coeff_add, coeff_mul_X_pow'] using hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-514243.R1.lean#L222-L237 (via LTS Wiki)
theorem sum_symm (n j : ℕ) :
    (∑ s ∈ Finset.range (n + 1), (n + j + 1).choose s)
      + ∑ s ∈ Finset.range (j + 1), (n + j + 1).choose s = 2 ^ (n + j + 1) := by
  have h := Nat.sum_range_choose (n + j + 1)
  rw [show n + j + 1 + 1 = (j + 1) + (n + 1) by ring, Finset.sum_range_add] at h
  have h2 : ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose (j + 1 + k)
      = ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose k := by
    calc ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose (j + 1 + k)
        = ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose (n + 1 - 1 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_range] at hk
          exact Nat.choose_symm_of_eq_add (by omega)
      _ = ∑ k ∈ Finset.range (n + 1), (n + j + 1).choose k :=
          Finset.sum_range_reflect (fun k => (n + j + 1).choose k) (n + 1)
  omega

lemma whole (n l : ℕ) (h : n+1 ≤ l) :
    ∑ k ∈ range l, n.choose k = 2^n := by
  rw [← Nat.sum_range_choose]
  symm
  apply Finset.sum_subset (range_mono h)
  intro i hi hi'
  exact Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi';omega)

lemma split_row (r l : ℕ) (hl : 0<l) :
    (∑ k ∈ range l, r.choose k) + (∑ k ∈ range (r+1-l),r.choose k) = 2^r := by
  rcases le_or_gt (r+1) l with h|h
  · rw [whole r l h,Nat.sub_eq_zero_of_le h,sum_range_zero,add_zero]
  obtain ⟨i,hi⟩ : ∃i, l=i+1 := ⟨l-1,by omega⟩
  obtain ⟨j,hj⟩ : ∃j, r=i+j+1 := ⟨r-l,by omega⟩
  rw [hi,hj,show i+j+1+1-(i+1)=j+1 by omega]
  exact sum_symm i j

lemma total_doubling (d m : ℕ) :
    (∑ i ∈ range m, 2^(d+i)) + 2^d = (2:ℕ)^(d+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← Nat.add_assoc d m 1,pow_succ]
    omega

lemma first_copy {p : ℕ} [Fact p.Prime] (e d i g : ℕ)
    (h1 : 0<g) (h2 : i+g≤p^e) :
    (∑ k ∈ range (i+g), (((p^e+d+i).choose k):ZMod p))+
      (∑ k ∈ range (d+1-g), ((d+i).choose k:ZMod p))=2^(d+i) := by
  have hc : (∑ k ∈ range (i+g), (((p^e+d+i).choose k):ZMod p)) =
      ∑ k ∈ range (i+g), ((d+i).choose k:ZMod p) := by
    apply sum_congr rfl
    intro k hk
    rw [add_assoc,translated_row,if_neg (by have := mem_range.mp hk;omega),add_zero]
  rw [hc]
  have h := split_row (d+i) (i+g) (by omega)
  rw [show d+i+1-(i+g)=d+1-g by omega] at h
  exact_mod_cast congrArg (fun x : ℕ => (x:ZMod p)) h

/-- If a cut first includes an interior entry at row q = p^e+d, write
i+g i for the number of terms in row q+i including its edge. The
obstruction is local near the first crossing. -/
theorem divisibility {p : ℕ} [Fact p.Prime] {e : ℕ} (he : 0<e) (d n : ℕ)
    (g : ℕ → ℕ) (hg : ∀ i≤n, 0<g i ∧ i+g i≤p^e)
    (hb : (∑ i ∈ range (n+1), ∑ k ∈ range (i+g i), (p^e+d+i).choose k) +
        (p^e+d) = 2^(p^e+d+n)) :
    p ∣ 2^d-d+∑ i ∈ range (n+1), ∑ k ∈ range (d+1-g i), (d+i).choose k := by
  have h0 : ((p:ℕ):ZMod p)^e = 0 := by rw [ZMod.natCast_self,zero_pow he.ne']
  have h1 : (2:ZMod p)^(p^e+d+n)=2^(d+(n+1)) := by
    rw [add_assoc,pow_add,ZMod.pow_card_pow,← add_assoc d n 1,pow_succ,mul_comm]
  have hc := congrArg (fun z : ℕ => (z:ZMod p)) hb
  push_cast at hc
  rw [h0,zero_add,h1] at hc
  have hs := Finset.sum_congr (s₁:=range (n+1)) rfl
    fun i hi => first_copy (p:=p) e d i (g i) (hg i (by have := mem_range.mp hi;omega)).1
      (hg i (by have := mem_range.mp hi;omega)).2
  rw [Finset.sum_add_distrib] at hs
  have ht := congrArg (fun z : ℕ => (z:ZMod p)) (total_doubling d (n+1))
  push_cast at ht
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_add,Nat.cast_sub (Nat.lt_two_pow_self (n:=d)).le]
  push_cast
  linear_combination hs+ht-hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4815847.R2.lean#L82-L90 (via LTS Wiki)
lemma sum_entries_rows {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ entries N, g p = ∑ r ∈ range (N + 1), ∑ k ∈ Ioo 0 r, g (r, k) := by
  rw [entries, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ioo] at hr ⊢
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4815847.R2.lean#L114-L122 (via LTS Wiki)
lemma row_sum (r : ℕ) : ∑ k ∈ Ioo 0 r, r.choose k = 2 ^ r - 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hset : range (r + 1) = insert 0 (insert r (Ioo 0 r)) := by
    ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have h := Nat.sum_range_choose r
  rw [hset, sum_insert (by simp; omega), sum_insert (by simp)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self] at h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4815847.R2.lean#L124-L134 (via LTS Wiki)
lemma rows_total_add (R : ℕ) :
    (∑ r ∈ range (R + 1), (2 ^ r - 2)) + 2 * R + 2 = 2 ^ (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have : 2 ≤ 2 ^ (R + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ 2 (R + 1)]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4815847.R2.lean#L136-L138 (via LTS Wiki)
lemma total_add (N : ℕ) :
    (∑ p ∈ entries N, p.1.choose p.2) + 2 * N + 2 = 2 ^ (N + 1) := by
  rw [sum_entries_rows, sum_congr rfl fun r _ => row_sum r]; exact rows_total_add N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mse-4815847.R2.H1.R2.lean#L41-L48 (via LTS Wiki)
lemma required_half (N : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (balanced : (∑ v ∈ (entries N).filter P, v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2) :
    (∑ v ∈ (entries N).filter P, v.1.choose v.2) + N + 1 = 2^N := by
  have h := total_add N
  have partition := sum_filter_add_sum_filter_not (entries N) P (fun v => v.1.choose v.2)
  rw [← partition, ← balanced, pow_succ] at h
  linarith only [h]

lemma reflect (r l : ℕ) (hl : 0<l) (hlr : l≤r) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ k ∈ Ioo 0 r, P k ↔ r-k < l) :
    (∑ k ∈ Ioo 0 r, if P k then r.choose k else 0) + 1 =
      ∑ j ∈ range l, r.choose j := by
  have e : ∑ k ∈ (Ioo 0 r).filter P, r.choose k = ∑ j ∈ Ioo 0 l, r.choose j := by
    apply sum_nbij' (fun k => r-k) (fun k => r-k)
    · intro k hk
      obtain ⟨hr,h⟩ := mem_filter.mp hk
      rw [hp k hr] at h
      exact mem_Ioo.mpr ⟨Nat.sub_pos_of_lt (mem_Ioo.mp hr).2,h⟩
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_Ioo.mp hj
      have hm : r-j ∈ Ioo 0 r := mem_Ioo.mpr ⟨by omega,by omega⟩
      exact mem_filter.mpr ⟨hm,(hp _ hm).mpr (by omega)⟩
    · intro j hj
      have := (mem_Ioo.mp (mem_filter.mp hj).1).2
      omega
    · intro j hj
      have := (mem_Ioo.mp hj).2
      omega
    · intro j hj
      have := (mem_Ioo.mp (mem_filter.mp hj).1).2
      exact (Nat.choose_symm this.le).symm
  rw [← sum_filter,e,show range l=insert 0 (Ioo 0 l) by
    ext i; simp only [mem_insert,mem_Ioo,mem_range]; omega,sum_insert (by simp),
    Nat.choose_zero_right,add_comm]

lemma count_reflected (q n : ℕ) (g : ℕ → ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (early : ∀ r<q, ∀ k∈Ioo 0 r, ¬P (r,k))
    (later : ∀ i≤n, ∀ k∈Ioo 0 (q+i), P (q+i,k) ↔ q+i-k < i+g i)
    (hg : ∀ i≤n, 0<g i ∧ i+g i≤q+i)
    (bal : (∑ v ∈ (entries (q+n)).filter P, v.1.choose v.2) =
      ∑ v ∈ (entries (q+n)).filter (fun v => ¬P v), v.1.choose v.2) :
    (∑ i ∈ range (n+1), ∑ k ∈ range (i+g i), (q+i).choose k) + q = 2^(q+n) := by
  let F := fun r : ℕ => ∑ k ∈ Ioo 0 r, if P (r,k) then r.choose k else 0
  have h := required_half (q+n) P bal
  rw [sum_filter,sum_entries_rows] at h
  change (∑ r ∈ range (q+n+1), F r) + (q+n) + 1 = 2^(q+n) at h
  have e : ∑ r ∈ range q, F r = 0 := by
    apply sum_eq_zero
    intro r hr
    exact sum_eq_zero fun k hk => if_neg (early r (mem_range.mp hr) k hk)
  rw [add_assoc q n 1, sum_range_add,e, zero_add] at h
  have hsum : (∑ i ∈ range (n+1), ∑ k ∈ range (i+g i), (q+i).choose k) =
      ∑ i ∈ range (n+1), (F (q+i) + 1) := by
    refine sum_congr rfl fun i hi => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    have hgi := hg i hle
    exact (reflect (q+i) (i+g i) (by omega) hgi.2 (fun k => P (q+i,k)) (later i hle)).symm
  rw [hsum,sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  omega

lemma ceiling_int (v b : ℤ) (hb : 0<b) (hv : 0<v) :
    ∃ k : ℕ, b*((k:ℤ)-1)<v ∧ v≤b*k := by
  let n := (v-1)/b
  have hn : 0≤n := Int.ediv_nonneg (by omega) hb.le
  have he := Int.emod_add_mul_ediv (v-1) b
  have h0 := Int.emod_nonneg (v-1) hb.ne'
  have h1 := Int.emod_lt_of_pos (v-1) hb
  refine ⟨n.toNat+1,?_⟩
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg hn,add_sub_cancel_right,mul_add,mul_one]
  unfold n
  omega

lemma crossing {R : ℕ} {a b c : ℤ} (hR : 300<R) (hb : 0<b)
    (ht : 8*b < 3*a) (hh : R*b ≤ 3*(c-a*R)) (hh' : 2*(c-a*R)<R*b) :
    ∃ q : ℕ, 9*R < 11*q ∧ q≤R ∧ b<(a+b)*q-c ∧ (a+b)*q-c≤a+2*b := by
  have ha : 0<a := by omega
  have hR' : (300:ℤ)<R := by exact_mod_cast hR
  have hc : 0<c+b+1 := by
    nlinarith [mul_nonneg ha.le (Int.natCast_nonneg R),
      mul_nonneg (Int.natCast_nonneg R) hb.le]
  obtain ⟨q,h1,h2⟩ := ceiling_int _ (a+b) (by omega) hc
  refine ⟨q,?_,?_,by omega,by linarith⟩
  · have h : (9:ℤ)*R < 11*q := by
      apply lt_of_mul_lt_mul_left _ (show 0≤a+b by omega)
      nlinarith [mul_pos (sub_pos.mpr ht) (show (0:ℤ)<R by omega)]
    exact_mod_cast h
  · by_contra! h
    have h' : (R:ℤ) ≤ (q:ℤ)-1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0≤a+b by omega),
      mul_pos (show (0:ℤ)<R-2 by omega) hb]

lemma line_prefix {a b c : ℤ} {q n : ℕ} (hb : 0<b) (ha : 0<a)
    (hq : b<(a+b)*q-c) (hq' : (a+b)*q-c≤a+2*b)
    (g : ℕ → ℕ)
    (hg : ∀ i : ℕ, b*((g i:ℤ)-1)<(a+b)*q-c+a*i ∧ (a+b)*q-c+a*i≤b*g i)
    (bound : ∀ i≤n, i+g i≤q)
    (bal : (∑ v ∈ (entries (q+n)).filter (fun v => c<a*(v.1:ℤ)+b*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries (q+n)).filter (fun v => a*(v.1:ℤ)+b*v.2≤c), v.1.choose v.2) :
    (∑ i ∈ range (n+1), ∑ k ∈ range (i+g i), (q+i).choose k) + q = 2^(q+n) := by
  apply count_reflected q n g (fun v => c<a*(v.1:ℤ)+b*v.2)
  · intro r hr k hk
    have h1 : (r:ℤ)+1≤q := by omega
    have h2 : (k:ℤ)+1≤r := by have := (mem_Ioo.mp hk).2;omega
    dsimp
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤a+b by omega),
      mul_le_mul_of_nonneg_left h2 hb.le]
  · intro i hi k hk
    obtain ⟨h1,h2⟩ := hg i
    have hk' := (mem_Ioo.mp hk).2
    have iff : q+i-k < i+g i ↔ (q:ℤ)<k+g i := by omega
    rw [iff]
    dsimp
    constructor
    · intro he
      by_contra! hl
      nlinarith [mul_le_mul_of_nonneg_left hl hb.le]
    · intro he
      have he' : (q:ℤ) ≤ k+(g i:ℤ)-1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left he' hb.le]
  · intro i hi
    have h1 := bound i hi
    have h2 : 0<(g i:ℤ) := by
      apply pos_of_mul_pos_right _ hb.le
      nlinarith [(hg i).2,mul_nonneg ha.le (Int.natCast_nonneg i)]
    omega
  · simpa only [not_lt] using bal

lemma prime_window {a b c : ℤ} {p q n : ℕ} (hb : 0<b) (ha : 0<a)
    (hq : b<(a+b)*q-c) (hp : p≤q) (hp' : 2*(q+n) < 3*p)
    (hh : ((q+n:ℕ):ℤ)*b ≤ 3*(c-a*(q+n))) (hh' : 2*(c-a*(q+n))<((q+n:ℕ):ℤ)*b)
    (g : ℕ → ℕ)
    (hg : ∀ i : ℕ, b*((g i:ℤ)-1)<(a+b)*q-c+a*i ∧ (a+b)*q-c+a*i≤b*g i) :
    (∀ i≤n, 0<g i ∧ i+g i≤p) ∧ (∀ i, n ≤ i → q-p<g i) := by
  push_cast at hh hh'
  have hl : 2*((q:ℤ)+n)<3*p := by exact_mod_cast hp'
  have hp1 := mul_lt_mul_of_pos_left hl hb
  constructor
  · intro i hi
    obtain ⟨u,v⟩ := hg i
    have hi' : (i:ℤ)≤n := by exact_mod_cast hi
    have hu : 0<(g i:ℤ) := by
      apply pos_of_mul_pos_right _ hb.le
      nlinarith [mul_nonneg ha.le (Int.natCast_nonneg i)]
    have hv : (i:ℤ)+g i≤p := by
      by_contra! h'
      have h : (p:ℤ)≤(i:ℤ)+g i-1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h hb.le,
        mul_le_mul_of_nonneg_left hi' (show 0≤a+b by omega)]
    omega
  · intro i hi
    by_contra! hz
    have hi' : (n:ℤ) ≤ i := by exact_mod_cast hi
    have hz' : (p:ℤ)+g i≤q := by omega
    nlinarith [(hg i).2,mul_le_mul_of_nonneg_left hi' ha.le,
      mul_le_mul_of_nonneg_left hz' hb.le,mul_nonneg (Int.natCast_nonneg p) hb.le]

lemma truncate (d m n : ℕ) (g : ℕ → ℕ) (h : ∀ i, min m n ≤ i → d<g i) :
    (∑ i ∈ range m, ∑ k ∈ range (d+1-g i), (d+i).choose k) =
      ∑ i ∈ range n, ∑ k ∈ range (d+1-g i), (d+i).choose k := by
  rcases le_total m n with h'|h'
  · apply sum_subset (range_mono h')
    intro i hi hneg
    have hgi := h i (by simp only [mem_range] at hneg;omega)
    simp [Nat.sub_eq_zero_of_le hgi]
  · symm
    apply sum_subset (range_mono h')
    intro i hi hneg
    have hgi := h i (by simp only [mem_range] at hneg;omega)
    simp [Nat.sub_eq_zero_of_le hgi]

theorem local_obstruction {R : ℕ} {a b c : ℤ} (hR : 300<R) (hb : 0<b) (ht : 8*b < 3*a)
    (hh : R*b ≤ 3*(c-a*R)) (hh' : 2*(c-a*R)<R*b)
    (bal : (∑ v ∈ (entries R).filter (fun v => c<a*(v.1:ℤ)+b*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries R).filter (fun v => a*(v.1:ℤ)+b*v.2≤c), v.1.choose v.2) :
    ∃ q : ℕ, 247≤q ∧ 9*R<11*q ∧ q≤R ∧
    ∃ z : ℤ, b<z ∧ z≤a+2*b ∧
    ∃ g : ℕ → ℕ, (∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) ∧
    ∀ p : ℕ, p.Prime → 22*q≤27*p → p≤q →
    p ∣ 2^(q-p)-(q-p)+∑ i ∈ range (q-p), ∑ k ∈ range (q-p+1-g i), (q-p+i).choose k := by
  have ha : 0<a := by omega
  obtain ⟨q,h9,hqr,hz,hz'⟩ := crossing hR hb ht hh hh'
  let z := (a+b)*q-c
  have hc (i : ℕ) := ceiling_int (z+a*i) b hb (by
    have := mul_nonneg ha.le (Int.natCast_nonneg i)
    dsimp only [z];omega)
  choose g hg using hc
  refine ⟨q,by omega,h9,hqr,z,hz,hz',g,hg,?_⟩
  intro p hp h22 hpq
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hqr
  obtain ⟨hwin,hend⟩ := prime_window (n:=n) hb ha hz hpq (by omega) hh hh' g hg
  have hb' := line_prefix hb ha hz hz' g (fun i => hg i) (fun i hi => (hwin i hi).2.trans hpq) bal
  have ht' : ∀ i, min (q-p) (n+1) ≤ i → q-p<g i := by
    intro i hi
    by_cases h : n ≤ i
    · exact hend i h
    have hg' := (hg i).2
    have hg0 : (i:ℤ) < g i := by
      by_contra! hle
      have hz0 : 0<z := lt_trans hb hz
      nlinarith [mul_le_mul_of_nonneg_left hle hb.le,
        mul_nonneg (show 0≤a-b by omega) (Int.natCast_nonneg i)]
    omega
  rw [truncate _ (q-p) (n+1) g ht']
  refine divisibility (p:=p) (e:=1) (by decide) (q-p) n g ?_ ?_
  · simpa only [pow_one] using hwin
  · rwa [pow_one,Nat.add_sub_of_le hpq]

lemma half_tail {r : ℕ} {s : Finset ℕ} (hs : ∀ k ∈ s, 2*k<r) :
    2*(∑ k ∈ s, r.choose k) ≤ 2^r := by
  let t := s.image (fun j => r-j)
  have ht : ∀ k ∈ t, r<2*k ∧ k≤r := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have := hs k hk
    omega
  have hdis : Disjoint s t := by
    apply disjoint_left.mpr
    intro i hi hj
    have := hs i hi
    have := ht i hj
    omega
  have hsub : s ∪ t ⊆ range (r+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with h|h
    · have := hs i h;omega
    · have := ht i h;omega
  have he : ∑ k ∈ t, r.choose k = ∑ k ∈ s, r.choose k := by
    dsimp [t]
    rw [sum_image (by intro i hi j hj h;have := hs i hi;have := hs j hj;dsimp at h;omega)]
    exact sum_congr rfl fun i h => Nat.choose_symm (by have := hs i h;omega)
  have hh := sum_le_sum_of_subset (f:=fun j => r.choose j) hsub
  rwa [sum_union hdis,he,← two_mul,Nat.sum_range_choose] at hh

lemma pow_large {R : ℕ} (hr : 8≤R) : 8*R < 2^R := by
  induction R, hr using Nat.le_induction with
  | base => decide
  | succ R _ ih => rw [pow_succ];omega

lemma lower_line (small_tail : H1) {R : ℕ} {a b c : ℤ} (hR : 300<R) (hb : 0<b) (ht : 7*a<R*b)
    (bal : (∑ v ∈ (entries R).filter (fun v => c<a*(v.1:ℤ)+b*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries R).filter (fun v => a*(v.1:ℤ)+b*v.2≤c), v.1.choose v.2) :
    R*b ≤ 3*(c-a*R) := by
  by_contra! hc
  let F := fun r : ℕ => (Ioo 0 r).filter fun k : ℕ => a*(r:ℤ)+b*k≤c
  let B := fun r : ℕ => ∑ k ∈ F r, r.choose k
  have hh := required_half R (fun v => a*(v.1:ℤ)+b*v.2≤c) (by simpa only [not_le] using bal.symm)
  rw [sum_filter,sum_entries_rows] at hh
  simp only [← Finset.sum_filter] at hh
  change (∑ r ∈ range (R+1), B r) + R + 1 = 2^R at hh
  have h1 : 8*B R ≤ 2^R := by
    apply small_tail _ hR
    intro k hk
    have h := (mem_filter.mp hk).2
    have h' : 3*(k:ℤ)<R := by
      apply lt_of_mul_lt_mul_left _ hb.le
      nlinarith
    exact_mod_cast h'
  have h2 : 2*B (R-1) ≤ 2^(R-1) := by
    apply half_tail
    intro k hk
    have h := (mem_filter.mp hk).2
    rw [Nat.cast_sub (by omega : 1≤R),Nat.cast_one] at h
    have h' : 2*(k:ℤ)<(R:ℤ)-1 := by
      apply lt_of_mul_lt_mul_left _ hb.le
      nlinarith [mul_pos (show (0:ℤ)<R-21 by omega) hb]
    omega
  have h3 : (∑ r ∈ range (R-1), B r)+1 ≤ 2^(R-1) := by
    have h : (∑ r ∈ range (R-1), B r) ≤ ∑ r ∈ range (R-1), 2^(0+r) := by
      apply sum_le_sum
      intro r _
      rw [zero_add,← Nat.sum_range_choose]
      apply sum_le_sum_of_subset
      intro k hk
      exact mem_range.mpr ((mem_Ioo.mp (mem_filter.mp hk).1).2.trans (by omega))
    have h0 := total_doubling 0 (R-1)
    simp only [pow_zero,zero_add] at h0 h
    omega
  have ep : 2^R = 2^(R-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤R)]
  have he : (∑ r ∈ range R, B r) = (∑ r ∈ range (R-1), B r) + B (R-1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1≤R)] using sum_range_succ B (R-1)
  rw [sum_range_succ,he] at hh
  have h4 := pow_large (R:=R) (by omega)
  omega

lemma upper_line {R : ℕ} {a b c : ℤ} (hR : 300<R) (hb : 0<b) (ha : 0<a)
    (bal : (∑ v ∈ (entries R).filter (fun v => c<a*(v.1:ℤ)+b*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries R).filter (fun v => a*(v.1:ℤ)+b*v.2≤c), v.1.choose v.2) :
    2*(c-a*R)<R*b := by
  by_contra! hc
  let f := fun v : ℕ × ℕ => if c<a*(v.1:ℤ)+b*v.2 then v.1.choose v.2 else 0
  let h := fun v : ℕ × ℕ => if a*(v.1:ℤ)+b*v.2≤c then v.1.choose v.2 else 0
  let m := fun v : ℕ × ℕ => (v.1,v.1-v.2)
  have hmm (v) (hv : v ∈ entries R) : m v ∈ entries R ∧ m (m v)=v := by
    rcases v with ⟨r,k⟩
    simp only [entries,mem_filter,mem_product,mem_range] at hv
    constructor
    · change (r,r-k) ∈ entries R
      simp only [entries,mem_filter,mem_product,mem_range]
      omega
    · change (r,r-(r-k))=(r,k)
      rw [Nat.sub_sub_self (by omega : k≤r)]
  have e : ∑ v ∈ entries R, f (m v) = ∑ v ∈ entries R, f v := by
    exact sum_nbij' m m (fun v hv => (hmm v hv).1) (fun v hv => (hmm v hv).1)
      (fun v hv => (hmm v hv).2) (fun v hv => (hmm v hv).2) (by intros;rfl)
  have he : ∑ v ∈ entries R, f (m v) < ∑ v ∈ entries R, h v := by
    apply sum_lt_sum
    · rintro ⟨r,k⟩ hv
      simp only [entries,mem_filter,mem_product,mem_range] at hv
      have hk : k≤r := by omega
      have hr : (r:ℤ)≤R := by omega
      dsimp only [m,f,h]
      rw [Nat.cast_sub hk,Nat.choose_symm hk]
      split
      · next ht =>
        rw [if_pos (by nlinarith [mul_le_mul_of_nonneg_left hr ha.le,
          mul_le_mul_of_nonneg_left hr hb.le])]
      · exact Nat.zero_le _
    · refine ⟨(2,1),by simp [entries];omega,?_⟩
      have hr : (2:ℤ)≤R := by omega
      have ht : a*2+b≤c := by nlinarith [mul_le_mul_of_nonneg_left hr ha.le,
        mul_le_mul_of_nonneg_left hr hb.le]
      simp [m,f,h,ht,not_lt.mpr ht]
  rw [e] at he
  rw [sum_filter,sum_filter] at bal
  exact he.ne bal

theorem main : H1 → H2 → OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1.H1 := by
  intro small sieve R hR _ a b c ha hb _ _ _ _ _ _ _ ht hs bal
  have lower := lower_line small hR hb hs bal
  have upper := upper_line hR hb ha bal
  obtain ⟨q,hq,_,_,z,hz,hz',g,hg,tests⟩ := local_obstruction hR hb ht lower upper bal
  obtain ⟨p,hp,hl,hr,hn⟩ := sieve q hq a b z hb ht hz hz' g hg
  exact hn (tests p hp hl hr)

end OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1_H1_R1
