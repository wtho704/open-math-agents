import OMAReductions.R_mse_4815847_R1_H2_R2_H2_R1_H4_R1
import Mathlib

/-!
# Sparse arithmetic candidates for cuts of Pascal's triangle

Credit: @wtho704. Mathematics Stack Exchange 4815847 and MathOverflow 514243.

The first crossing row q, with 9N < 11q, must pass a simultaneous test at
the primes between 22q/27 and q. For d = q-p the local test is p dividing
2^d-d plus a sum of binomial prefixes depending only on d and the line.
The proof of this criterion adapts my even-height calculation.

The new count_cover lemma bounds the possible q over ALL heights and lines
given just ONE such prime with d ≤ D. There are at most 2D(D+1)^5 choices.
To see this, clip the profile at d, approximate its slope using the largest
strictly smaller fraction of numerator and denominator ≤ d, then perturb
upwards by the reciprocal of the denominator times 1/(d+1). The new slope
has the same strict grid comparisons. Pick an active lower bound on the
intercept. Four integers A,B,j,v in [0,d] now encode every relevant
cutoff. For each d and code it suffices to enumerate the prime factors of
one positive integer ≤ 2^(2d).

This splits the remaining arithmetic problem into two sparse families.
H1 concerns long prime gaps. H2 concerns rows produced by factoring the
explicit table in count_cover. In a block D^7 ≤ q < (D+1)^7, all lines
and heights together give O(D^6) candidates across all blocks up to D
outside the long gaps. The almost-all short interval theorem of Guth and
Maynard (arXiv:2405.20552, Corollary 1.4) implies that the long-gap set
has density zero as well, since 1/7 > 2/15. This last observation is
motivation only. No external prime estimates enter the proof.

A finite computation through 10^9, and a separate asymptotic approach via
geometric moments, are recorded on the problem boards. Both steps below
remain open and concern unbounded ranges.
-/

namespace OMA.R_mse_4815847_R1_H2_R2_H2_R1_H4_R1_H1_R1

open Finset Polynomial OMA.S_mse_4815847

/-- Exclude first rows in the exceptional gaps. -/
def H1 : Prop :=
  ∀ q : ℕ, 247≤q →
    (∀ p : ℕ, p.Prime → 22*q≤27*p → p≤q → q<(q-p)^7) →
    ∀ a b z : ℤ, 0<b → 3*b<a → b<z → z≤a+2*b →
    ∀ g : ℕ → ℕ, (∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) →
    ∃ l : ℕ, l.Prime ∧ 22*q≤27*l ∧ l≤q ∧
      ¬ l ∣ 2^(q-l)-(q-l)+∑ i ∈ range (q-l), ∑ k ∈ range (q-l+1-g i), (q-l+i).choose k

/-- For each D, test the prime divisors of the finite table of size (D+1)^5.
Only candidates p+d ≥ D^7 need be considered. -/
def H2 : Prop :=
  ∀ D d A B j v : ℕ, d≤D → A≤D → B≤D → j≤D → v≤D →
    ∀ p ∈ (2^d-d+∑ i ∈ range d, ∑ k ∈ (range (d+1)).filter (fun k =>
      v*(B*(d+1))+i*(A*(d+1)+1) < (d-k)*(B*(d+1))+j*(A*(d+1)+1)), (d+i).choose k).primeFactors,
    let q := d+p
    247≤q → D^7≤q →
    ∀ a b z : ℤ, 0<b → 3*b<a → b<z → z≤a+2*b →
    ∀ g : ℕ → ℕ, (∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) →
    ∃ l : ℕ, l.Prime ∧ 22*q≤27*l ∧ l≤q ∧
      ¬ l ∣ 2^(q-l)-(q-l)+∑ i ∈ range (q-l), ∑ k ∈ range (q-l+1-g i), (q-l+i).choose k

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
    ∃ z : ℤ, z=(a+b)*q-c ∧ b<z ∧ z≤a+2*b ∧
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
  refine ⟨q,by omega,h9,hqr,z,rfl,hz,hz',g,hg,?_⟩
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

lemma step_growth {R j : ℕ} (hR : 300<R) (hj : 3*j < R+10) :
    7*R.choose j ≤ 4*R.choose (j+1) := by
  apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
  rw [mul_assoc,mul_assoc,Nat.choose_succ_right_eq]
  have h := Nat.mul_le_mul_left (R.choose j) (show 7*(j+1) ≤ 4*(R-j) by omega)
  nlinarith only [h]

lemma jump_four {R k : ℕ} (hR : 300<R) (hk : 3*k < R) :
    8*R.choose k ≤ R.choose (k+4) := by
  have h (j : ℕ) (hj : j≤k+3) := step_growth (j:=j) hR (by omega)
  have h1 : 7*R.choose k ≤ 4*R.choose (k+1) := h k (by omega)
  have h2 : 7*R.choose (k+1) ≤ 4*R.choose (k+2) := h (k+1) (by omega)
  have h3 : 7*R.choose (k+2) ≤ 4*R.choose (k+3) := h (k+2) (by omega)
  have h4 : 7*R.choose (k+3) ≤ 4*R.choose (k+4) := h (k+3) (by omega)
  omega

lemma small_tail {R : ℕ} (hR : 300<R) {s : Finset ℕ}
    (hs : ∀ k ∈ s, 3*k<R) : 8*(∑ k ∈ s, R.choose k) ≤ 2^R := by
  have hh : s.image (fun j => j+4) ⊆ range (R+1) := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have := hs k hk
    exact mem_range.mpr (by omega)
  rw [Finset.mul_sum,← Nat.sum_range_choose]
  refine le_trans ?_ (sum_le_sum_of_subset hh)
  rw [sum_image (by intro i hi j hj h;dsimp at h;omega)]
  exact sum_le_sum fun k hk => jump_four hR (hs k hk)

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

lemma lower_line {R : ℕ} {a b c : ℤ} (hR : 300<R) (hb : 0<b) (ht : 7*a<R*b)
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
    apply small_tail hR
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

/-- Every balanced line in the middle slope range must pass all the local tests.
No upper bound on R is used. -/
theorem crossing_primes {R : ℕ} {a b c : ℤ} (hR : 300<R) (hb : 0<b) (ht : 8*b < 3*a)
    (hs : 7*a < R*b)
    (bal : (∑ v ∈ (entries R).filter (fun v => c<a*(v.1:ℤ)+b*v.2), v.1.choose v.2) =
      ∑ v ∈ (entries R).filter (fun v => a*(v.1:ℤ)+b*v.2≤c), v.1.choose v.2) :
    ∃ q : ℕ, 247≤q ∧ 9*R<11*q ∧ q≤R ∧
    ∃ z : ℤ, z=(a+b)*q-c ∧ b<z ∧ z≤a+2*b ∧
    ∃ g : ℕ → ℕ, (∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) ∧
    ∀ p : ℕ, p.Prime → 22*q≤27*p → p≤q →
    p ∣ 2^(q-p)-(q-p)+∑ i ∈ range (q-p), ∑ k ∈ range (q-p+1-g i), (q-p+i).choose k := by
  have lower := lower_line hR hb hs bal
  have upper := upper_line hR hb (by omega) bal
  exact local_obstruction hR hb ht lower upper bal

/-- Choose the last fraction below a/b with bounded numerator and denominator. -/
lemma slope_choice (d : ℕ) (hd : 0 < d) (a b : ℤ) (ha : 0<a) (_hb : 0<b) :
    ∃ A B : ℕ, A ≤ d ∧ B ≤ d ∧ 0 < B ∧ b*A < a*B ∧
      ∀ u v : ℕ, u ≤ d → v ≤ d → 0<v → b*u < a*v → u*B ≤ A*v := by
  let box := ((range (d+1)) ×ˢ (range (d+1))).filter
    (fun p => 0 < p.2 ∧ b*p.1 < a*p.2)
  have mem (u v : ℕ) :
      (u,v) ∈ box ↔ u ≤ d ∧ v ≤ d ∧ 0<v ∧ b*u < a*v := by
    simp only [box,mem_filter,mem_product,mem_range]
    omega
  have hn : box.Nonempty := ⟨(0,1), (mem 0 1).mpr ⟨by omega,hd,by omega,by simpa⟩⟩
  obtain ⟨⟨A,B⟩,hx,hmax⟩ := exists_max_image box (fun p => (p.1:ℚ)/p.2) hn
  obtain ⟨hA,hB,hp,hq⟩ := (mem A B).mp hx
  refine ⟨A,B,hA,hB,hp,hq,?_⟩
  intro u v hu hv h0 h
  have hi : (u:ℚ)/v ≤ (A:ℚ)/B := hmax (u,v) ((mem u v).mpr ⟨hu,hv,h0,h⟩)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hi
  exact_mod_cast hi

/-- All strict comparisons of grid points persist after moving to the
chosen fraction plus an explicit positive perturbation. -/
lemma preserve (d A B : ℕ) (a b : ℤ) (_ha : 0<a) (hb : 0<b)
    (hp : 0<B) (hq : b*A < a*B)
    (hmax : ∀ u v : ℕ, u ≤ d → v ≤ d → 0<v → b*u < a*v → u*B ≤ A*v)
    (i j m n : ℕ) (hi : i<d) (hj : j<d) (hm : m≤d)
    (h : b*m+a*j < b*(n+1)+a*i) :
    m*(B*(d+1))+j*(A*(d+1)+1) < (n+1)*(B*(d+1))+i*(A*(d+1)+1) := by
  rcases lt_or_ge j i with hji|hji
  · have aux : m*B+j*A ≤ (n+1)*B+i*A := by
      by_cases hn : m ≤ n+1
      · exact Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_right _ hji.le)
      have hh : b*((m-(n+1):ℕ):ℤ) < a*((i-j:ℕ):ℤ) := by
        rw [Nat.cast_sub (by omega : n+1 ≤ m), Nat.cast_sub hji.le]
        push_cast
        linarith only [h]
      have hh' := hmax (m-(n+1)) (i-j) (by omega) (by omega) (by omega) hh
      rw [Nat.sub_mul,Nat.mul_sub] at hh'
      have h' := Nat.mul_le_mul_left A hji.le
      rw [mul_comm A i,mul_comm A j] at *
      omega
    nlinarith only [Nat.mul_le_mul_right (d+1) aux,hji]
  · have aux : m*B+j*A < (n+1)*B+i*A := by
      have h1 := mul_le_mul_of_nonneg_right hq.le
        (show (0:ℤ) ≤ (j:ℤ)-i by omega)
      have h2 := mul_lt_mul_of_pos_right h (show (0:ℤ) < B by omega)
      have hi' : b*((m:ℤ)*B+j*A) < b*((n+1:ℤ)*B+i*A) := by
        linarith only [h1,h2]
      have h3 := lt_of_mul_lt_mul_left hi' hb.le
      exact_mod_cast h3
    nlinarith only [Nat.mul_le_mul_right (d+1) (show m*B+j*A+1 ≤ (n+1)*B+i*A from aux),
      hj,Nat.zero_le i]

/-- The entire relevant part of a profile is determined by four numbers ≤ d.
The first two pin down a slope, the last two an active lower constraint. -/
lemma compression (d : ℕ) (a b z : ℤ) (ha : 0<a) (hb : 0<b) (hz : 0<z)
    (g : ℕ → ℕ) (hg : ∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) :
    ∃ A B j v : ℕ, A ≤ d ∧ B ≤ d ∧ j ≤ d ∧ v ≤ d ∧
    ∀ i<d, ∀ k : ℕ, k < d+1-g i ↔
     v*(B*(d+1))+i*(A*(d+1)+1) < (d-k)*(B*(d+1))+j*(A*(d+1)+1) := by
  by_cases hd : 0<d
  case neg => exact ⟨0,0,0,0,by omega,by omega,by omega,by omega,by intro i hi;omega⟩
  obtain ⟨A,B,hA,hB,hp,hq,hmax⟩ := slope_choice d hd a b ha hb
  let f (i : ℕ) := min d (g i-1)
  have low (i : ℕ) : b*f i < z+a*i := by
    have hg' : 0 < g i := by
      by_contra! h
      have hm := mul_nonneg ha.le (Int.natCast_nonneg i)
      have hu := (hg i).2
      rw [show g i=0 by omega] at hu
      simp at hu
      omega
    apply lt_of_le_of_lt _ (hg i).1
    apply mul_le_mul_of_nonneg_left _ hb.le
    dsimp [f]
    omega
  let T := B*(d+1)
  let S := A*(d+1)+1
  obtain ⟨j,hj,hj'⟩ := exists_max_image (range d)
    (fun i => (↑(f i*T):ℤ) - ↑(i*S)) (nonempty_range_iff.mpr hd.ne')
  have hjd := mem_range.mp hj
  refine ⟨A,B,j,f j,hA,hB,hjd.le,min_le_left _ _,?_⟩
  intro i hi k
  change k < d+1-g i ↔ f j*T+i*S < (d-k)*T+j*S
  constructor
  · intro hk
    have hgi : 0 < g i := by
      by_contra! h
      have hm := mul_nonneg ha.le (Int.natCast_nonneg i)
      have hu := (hg i).2
      rw [show g i=0 by omega] at hu
      simp at hu
      omega
    have high : z+a*i ≤ b*((f i:ℤ)+1) := by
      rw [show (f i:ℤ)+1=g i by dsimp [f];omega]
      exact (hg i).2
    have hlt : f j*T+i*S < (f i+1)*T+j*S :=
      preserve d A B a b ha hb hp hq hmax j i (f j) (f i) hjd hi
        (min_le_left _ _) (by linarith only [low j,high])
    exact lt_of_lt_of_le hlt (Nat.add_le_add_right
      (Nat.mul_le_mul_right T (show f i+1≤d-k by dsimp [f];omega)) _)
  · intro hk
    by_contra! hm
    have hc := hj' i (mem_range.mpr hi)
    have hle : d-k ≤ f i := by dsimp [f];omega
    have hmul := Nat.mul_le_mul_right T hle
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/oeis-a055940.R1.H1.lean#L643-L648 (via LTS Wiki)
lemma card_primeFactors_le_log (A : ℕ) (hA : A ≠ 0) : A.primeFactors.card ≤ Nat.log 2 A := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ A.primeFactors.card ≤ ∏ p ∈ A.primeFactors, p :=
        pow_card_le_prod A.primeFactors (fun p => p) 2
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) (Nat.prod_primeFactors_dvd A)

/-- The candidate set is a union over an explicit five-dimensional box.
In particular there is no dependence on the sizes of a,b,z. -/
theorem count_cover (D : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (D+1)^5*(D+D) ∧
    (∀ q ∈ S, ∃ d A B j v : ℕ, d≤D ∧ A≤D ∧ B≤D ∧ j≤D ∧ v≤D ∧
      ∃ p ∈ (2^d-d+∑ i ∈ range d, ∑ k ∈ (range (d+1)).filter (fun k =>
        v*(B*(d+1))+i*(A*(d+1)+1) < (d-k)*(B*(d+1))+j*(A*(d+1)+1)), (d+i).choose k).primeFactors,
      q=d+p) ∧
    ∀ d p : ℕ, d ≤ D → p.Prime →
    ∀ a b z : ℤ, 0<a → 0<b → 0<z →
    ∀ g : ℕ → ℕ, (∀ i : ℕ, b*((g i:ℤ)-1)<z+a*i ∧ z+a*i≤b*g i) →
    p ∣ 2^d-d+∑ i ∈ range d, ∑ k ∈ range (d+1-g i), (d+i).choose k →
    d+p ∈ S := by
  let box := range (D+1)
  let grid := box ×ˢ (box ×ˢ (box ×ˢ (box ×ˢ box)))
  let vals (d A B j v i : ℕ) :=
    (range (d+1)).filter (fun k =>
      v*(B*(d+1))+i*(A*(d+1)+1) < (d-k)*(B*(d+1))+j*(A*(d+1)+1))
  let w (d A B j v : ℕ) := 2^d-d+∑ i ∈ range d,
    ∑ k ∈ vals d A B j v i, (d+i).choose k
  let imageSet (x : ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).primeFactors.image (x.1 + ·)
  have pos (d A B j v) : w d A B j v ≠ 0 := by
    have h : d < 2^d := Nat.lt_two_pow_self
    unfold w
    omega
  refine ⟨grid.biUnion imageSet,?_,?_,?_⟩
  · have sz : grid.card = (D+1)^5 := by
      simp only [grid,box,card_product,card_range]
      ring
    rw [← sz]
    apply card_biUnion_le_card_mul
    rintro ⟨d,A,B,j,v⟩ hx
    have hd : d ≤ D := by
      simp only [grid,box,mem_product,mem_range] at hx
      omega
    have bound : w d A B j v ≤ 2^(d+d) := by
      have he : ∑ i ∈ range d, ∑ k ∈ vals d A B j v i, (d+i).choose k ≤
          ∑ i ∈ range d, 2^(d+i) := by
        apply sum_le_sum
        intro i hi
        rw [← Nat.sum_range_choose]
        apply sum_le_sum_of_subset
        exact Subset.trans (filter_subset _ _) (range_mono (by omega))
      have ht := total_doubling d d
      unfold w
      rw [← ht, add_comm (2^d-d)]
      exact Nat.add_le_add he (Nat.sub_le _ _)
    refine card_image_le.trans ((card_primeFactors_le_log _ (pos d A B j v)).trans ?_)
    exact (Nat.log_mono_right bound).trans (by rw [Nat.log_pow (by decide : 1 < 2)];omega)
  · intro q hq
    obtain ⟨⟨d,A,B,j,v⟩,hx,hy⟩ := mem_biUnion.mp hq
    obtain ⟨p,hp,he⟩ := mem_image.mp hy
    simp only [grid,box,mem_product,mem_range] at hx
    exact ⟨d,A,B,j,v,by omega,by omega,by omega,by omega,by omega,p,hp,he.symm⟩
  · intro d p hd hp a b z ha hb hz g hg ht
    obtain ⟨A,B,j,v,hA,hB,hj,hv,hs⟩ := compression d a b z ha hb hz g hg
    have hmem : (d,A,B,j,v) ∈ grid := by
      simp only [grid,box,mem_product,mem_range]
      omega
    apply mem_biUnion.mpr
    refine ⟨(d,A,B,j,v),hmem,mem_image.mpr ⟨p,?_,rfl⟩⟩
    apply (Nat.mem_primeFactors_of_ne_zero (pos d A B j v)).mpr
    refine ⟨hp,?_⟩
    have eql (i) (hi : i ∈ range d) : vals d A B j v i = range (d+1-g i) := by
      ext k
      simp only [vals,mem_filter,mem_range,← hs i (mem_range.mp hi) k]
      omega
    unfold w
    have eq' :
        ∑ i ∈ range d, ∑ k ∈ vals d A B j v i, (d+i).choose k =
          ∑ i ∈ range d, ∑ k ∈ range (d+1-g i), (d+i).choose k := by
      exact sum_congr rfl fun i hi => by rw [eql i hi]
    rw [eq']
    exact ht

theorem main : H1 → H2 → OMA.R_mse_4815847_R1_H2_R2_H2_R1_H4_R1.H1 := by
  intro gaps table R hR _ a b c ha hb _ _ _ _ _ _ _ ht hs bal
  obtain ⟨q,hq,_,_,z,_,hz,hz',g,hg,tests⟩ :=
    crossing_primes hR hb (by omega) hs bal
  by_cases hgap : ∀ p : ℕ, p.Prime → 22*q≤27*p → p≤q → q<(q-p)^7
  · obtain ⟨l,hl,h1,h2,h3⟩ := gaps q hq hgap a b z hb ht hz hz' g hg
    exact h3 (tests l hl h1 h2)
  push Not at hgap
  obtain ⟨p,hp,hlo,hhi,hd⟩ := hgap
  obtain ⟨S,_,factors,cover⟩ := count_cover (q-p)
  have mem := cover (q-p) p le_rfl hp a b z ha hb (by omega) g hg (tests p hp hlo hhi)
  rw [Nat.sub_add_cancel hhi] at mem
  obtain ⟨d,A,B,j,v,hd',hA,hB,hj,hv,p',hp',he⟩ := factors q mem
  have T := table (q-p) d A B j v hd' hA hB hj hv p' hp'
  dsimp only at T
  rw [← he] at T
  obtain ⟨l,hl,h1,h2,h3⟩ := T hq hd a b z hb ht hz hz' g hg
  exact h3 (tests l hl h1 h2)

end OMA.R_mse_4815847_R1_H2_R2_H2_R1_H4_R1_H1_R1
