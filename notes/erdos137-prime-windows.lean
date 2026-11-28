import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Primes in narrow intervals near every large scale

For every fixed positive width parameter w and every k, each sufficiently large
N admits an endpoint X between N and 3N with k distinct primes in
((w-1)X/w, X]. The proof uses Chebyshev's elementary bounds on the prime
count. At w = 8192 this gives a partial result for the prime-interval step of
Erdős problem 137.

This file can be checked with Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace PrimeWindows

open Filter Real

/-- Elementary Chebyshev bounds force the number of primes in (n,3n] to grow without bound. -/
theorem tripling (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.primeCounting n + k ≤ Nat.primeCounting (3*n) := by
  have hc : (0:ℝ) < 1 / (10*((k:ℝ)+2)) := by positivity
  have sparse := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Real.isLittleO_log_id_atTop.bound hc)
  have upper := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1/10))
  filter_upwards [sparse, upper, eventually_ge_atTop 243] with n hs hu hn
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlg : 0 < log (3*(n:ℝ)) := Real.log_pos (by exact_mod_cast (show 1 < 3*n by omega))
  have hg : log (3*(n:ℝ)) ≤ (6/5) * log n := by
    have hh := Real.log_le_log (by norm_num : 0 < (3:ℝ)^5)
      (by exact_mod_cast (show 3^5 ≤ n by omega) : (3:ℝ)^5 ≤ n)
    rw [Real.log_pow] at hh
    rw [Real.log_mul (by norm_num) hnr.ne']
    norm_num at hh
    linarith
  have err : log (3*(n:ℝ)+1) ≤ 2*log (3*(n:ℝ)) := by
    have h243 : (243:ℝ) ≤ n := by exact_mod_cast hn
    have h := Real.log_le_log (by positivity : 0 < 3*(n:ℝ)+1)
      (by nlinarith [sq_nonneg (3*(n:ℝ)-2)] : 3*(n:ℝ)+1 ≤ (3*n)^2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hl.le, abs_of_nonneg hnr.le] at hs
  have small : ((k:ℝ)+2)*log n ≤ n/10 := by
    have h : log n ≤ n / (10*((k:ℝ)+2)) := by simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hs
    have h' := (le_div_iff₀ (by positivity)).mp h
    nlinarith only [h']
  simp only [Nat.floor_natCast] at hu
  have hu' := (le_div_iff₀ hl).mp hu
  have log4 : log 4 = 2*log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  rw [log4] at hu'
  have pu : (Nat.primeCounting n:ℝ)*log n ≤ (3/2)*n :=
    hu'.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hnr.le)
  have bound := Chebyshev.pi_ge (3*n)
  push_cast at bound
  have low := (div_le_iff₀ hlg).mp bound
  have lo : 2*(n:ℝ) < ((Nat.primeCounting (3*n):ℝ)+2)*log (3*(n:ℝ)) := calc
    _ < (3*log 2)*n := mul_lt_mul_of_pos_right (by linarith [Real.log_two_gt_d9]) hnr
    _ ≤ _ := by nlinarith only [low, err]
  by_contra! h
  have hcount : (Nat.primeCounting (3*n):ℝ) ≤ Nat.primeCounting n + (k:ℝ) := by exact_mod_cast h.le
  have hm : ((Nat.primeCounting (3*n):ℝ)+2)*log (3*(n:ℝ)) ≤
      (Nat.primeCounting n + (k:ℝ)+2)*log (3*(n:ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hcount]) hlg.le
  have hupper := hm.trans
    (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ Nat.primeCounting n + (k:ℝ) + 2))
  nlinarith only [hupper, pu, small, lo, hnr]

/-- If the total increase of a function along a finite chain exceeds d*k, one step gains at least k. -/
lemma rich_cell (f : ℕ → ℕ) (a d k : ℕ) (h : f a + d*k < f (a+d)) :
    ∃ i < d, f (a+i) + k ≤ f (a+i+1) := by
  by_contra! hn
  have bound (j : ℕ) (hj : j ≤ d) : f (a+j) ≤ f a + j*k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have hh := hn j (by omega)
      rw [Nat.succ_mul, show a+(j+1)=a+j+1 by omega]
      omega
  exact (not_lt_of_ge (bound d le_rfl)) h

/-- The interval (a,b] contains k distinct primes whenever its prime count increases by k. -/
lemma primes_in_cell {a b k : ℕ} (hab : a ≤ b) (hk : Nat.primeCounting a+k ≤ Nat.primeCounting b) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ a < p ∧ p ≤ b := by
  have hc : k ≤ (Nat.primesLE b \ Nat.primesLE a).card := by
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hab)]
    simp only [Nat.primesLE_card_eq_primeCounting]
    omega
  obtain ⟨P, hP, heq⟩ := Finset.exists_subset_card_eq hc
  refine ⟨P, heq, ?_⟩
  intro p hp
  have ⟨hy, hn⟩ := Finset.mem_sdiff.mp (hP hp)
  have ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hy
  exact ⟨hpr, lt_of_not_ge fun hpa => hn (Nat.mem_primesLE.mpr ⟨hpa, hpr⟩), hpb⟩

/-- Near each sufficiently large N there is an endpoint whose final 1/w fraction contains
k primes. This works for every fixed width parameter w without the prime number theorem. -/
theorem dense_endpoints (w k : ℕ) (hw : 0 < w) :
    ∀ᶠ N : ℕ in atTop, ∃ X : ℕ, N ≤ X ∧ X ≤ 3*N ∧
      ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (w-1)*X < w*p := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tripling ((2*w)*k+1))
  refine eventually_atTop.mpr ⟨(max T w + 1)*w, ?_⟩
  intro N hN
  let m := N/w
  have hm : max T w + 1 ≤ m := (Nat.le_div_iff_mul_le hw).2 hN
  have hwM : w ≤ m := by have := le_max_right T w; omega
  have hTm : T ≤ m := by have := le_max_left T w; omega
  have hTw : T ≤ w*m := hTm.trans (Nat.le_mul_of_pos_left m hw)
  have hcount := hT (w*m) hTw
  let f := fun j : ℕ => Nat.primeCounting (j*m)
  have jump : f w + 2*w*k < f (w+2*w) := by
    dsimp [f]
    rw [show (w+2*w)*m = 3*(w*m) by ring]
    omega
  obtain ⟨i, hi, hc⟩ := rich_cell f w (2*w) k jump
  let j := w+i
  have hj : w ≤ j := by dsimp [j]; omega
  have hl : j*m ≤ (j+1)*m := Nat.mul_le_mul_right m (by omega)
  obtain ⟨P, hcard, hP⟩ := primes_in_cell hl hc
  have floor_le : w*m ≤ N := by simpa [m, Nat.mul_comm] using Nat.div_mul_le_self N w
  have rem_lt : N % w < w := Nat.mod_lt _ hw
  have rem_eq : N % w + w*m = N := Nat.mod_add_div _ _
  have hxlo : N ≤ (j+1)*m := calc
    _ ≤ w*m + m := by omega
    _ = (w+1)*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hxhi : (j+1)*m ≤ 3*N := calc
    _ ≤ (3*w)*m := Nat.mul_le_mul_right _ (by dsimp [j]; omega)
    _ = 3*(w*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ floor_le
  refine ⟨_, hxlo, hxhi, P, hcard, ?_⟩
  intro p hp
  obtain ⟨hpr, ha, hb⟩ := hP p hp
  refine ⟨hpr, hb, ?_⟩
  have hg : (w-1)*(j+1) ≤ w*j := by
    cases w with
    | zero => omega
    | succ w => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega
  calc
    (w-1)*((j+1)*m) = ((w-1)*(j+1))*m := by ring
    _ ≤ (w*j)*m := Nat.mul_le_mul_right _ hg
    _ = w*(j*m) := Nat.mul_assoc ..
    _ < w*p := Nat.mul_lt_mul_of_pos_left ha hw

/-- In particular, good endpoints for the Erdős 137 step occur between N and 3N. -/
theorem erdos137_dense_endpoints (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ X : ℕ, N ≤ X ∧ X ≤ 3*N ∧
      ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ 8191*X < 8192*p := by
  simpa using dense_endpoints 8192 k (by decide)

end PrimeWindows
#print axioms PrimeWindows.erdos137_dense_endpoints
