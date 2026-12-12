import OMAStatements.S_erdos_404
import Mathlib

/-!
# A Fourier reduction of Erdős 404 at p = 73

Credit: @wtho704

Group the factorials from A = p^(R+1) into blocks of length p. Normalize
by p^v(A!) and use fair subset choices. Split each block into sets of
30, 30 and 13 terms. Charge the first two parts by their cumulative squared Fourier norms.
The character groups through level H(q) contain frequencies of order
at most p^H(q). At precision K all terms after K blocks vanish.

H1 is the elementary collision estimate. Here is a route for that step.
Put b = p^R and M = p^3. Block i, starting at i = 1, has jump J = 1+v(b+i).
Modulo p^c, c = min(3,J), its unit parts are a common unit times the
successive products w(r) = product of (a-p) for 1 <= a <= r, starting
at r = 0 with 1. See Nathan Durfee with Claude, October 2026,
erdos-404-research, Theorem 3.9, for the block congruence and section
11.7 for the Fourier and random model problems.

For each 30-term piece, initialize N as unit mass at zero. For each
position r in the piece replace N(t) simultaneously by N(t)+N(t-w(r))
on Z/p^c. Exact integer checks of p^c sum N(t)^2 - 4^30 give
  c         0 through 29         30 through 59
  1             10361264               4211452
  2        1341870471230          400139428564
  3      244882668880140       352552043789950
After division by 4^30 these are below 10^(-11), 2*10^(-6), 1/2500.
In two copies agreeing at the previous boundary, Cauchy-Schwarz bounds
the conditional probability of any required c-digit difference by the
probability of zero difference. Ignore the remaining digits. Parseval
therefore bounds the full squared mass by the product of one plus these
excess bounds times p^D, where D is the sum of max(J-3,0).

Up to block (q+1)M - 1 the counts of c = 1,2,3 are at most q+1 times
M,p^2,p respectively, so the product is at most (17/16)^(q+1).
D has no contribution after qM. Counting multiples of p^s for s >= 3,
the first distance from b is at least (1-1/p)*p^s and their spacing is
p^s. Thus D <= q*(p/(p-1))^2 <= 15q/14. Removing the trivial character
gives H1, using (17/16)^4 < 2. The numerical table is guidance for H1
and is not assumed as a proved fact in the Lean reduction.

H2 is the open estimate for the other 13 terms. The inequality
abs(cos(pi*t)) <= 2^(-2*dist(t,Z)^2) shows it suffices in group q
minus group q-1, q >= 1, to prove that the sum of squared distances to
integers among the last 13 positions of the first qM blocks is >= 6q.
In particular the required mean square is below 0.00000119.
The proof below combines the hypotheses, inverts the Fourier transform,
attaches the two preceding terms and applies compactness.
-/

namespace OMA.R_erdos_404_R2

open Finset
open scoped Classical

/-- Two collision bounds. The two disjoint sets of 30 entries use fair subset choices. -/
def H1 : Prop :=
  ∀ R : ℕ, 3 ≤ R → ∀ K : ℕ,
  let A := 73 * 73^R
  let B := padicValNat 73 A.factorial
  let H := fun j : ℕ => padicValNat 73 (A+73*((j+1)*73^3-1)).factorial - B
  let T := Ico A (A+73*K)
  let g := fun i : ℕ => ((i.factorial / 73^B : ℕ) : ZMod (73^K))
  let D := fun j : ℕ => ((univ : Finset (AddChar (ZMod (73^K)) ℂ)).erase 1).filter
    (fun ψ : AddChar (ZMod (73^K)) ℂ => ψ ((73^(H j):ℕ) : ZMod (73^K)) = 1)
  ∀ q : ℕ,
    (∑ ψ ∈ D q, (∏ i ∈ T.filter (fun i => i%73 < 30), ‖(1+ψ (g i))/2‖)^2) ≤
      (if q=0 then 1/16 else 256^q) ∧
    (∑ ψ ∈ D q, (∏ i ∈ T.filter (fun i => 30 ≤ i%73 ∧ i%73 < 60), ‖(1+ψ (g i))/2‖)^2) ≤
      (if q=0 then 1/16 else 256^q)

/-- Open phase estimate. Only 13 entries per block are involved. -/
def H2 : Prop :=
  ∃ R : ℕ, 3 ≤ R ∧ ∀ K : ℕ,
  let A := 73 * 73^R
  let B := padicValNat 73 A.factorial
  let H := fun j : ℕ => padicValNat 73 (A+73*((j+1)*73^3-1)).factorial - B
  let T := Ico A (A+73*K)
  let g := fun i : ℕ => ((i.factorial / 73^B : ℕ) : ZMod (73^K))
  let D := fun j : ℕ => ((univ : Finset (AddChar (ZMod (73^K)) ℂ)).erase 1).filter
    (fun ψ : AddChar (ZMod (73^K)) ℂ => ψ ((73^(H j):ℕ) : ZMod (73^K)) = 1)
  ∀ q : ℕ, ∀ ψ ∈ D (q+1), ψ ∉ D q →
    (∏ i ∈ T.filter (fun i => 60 ≤ i%73), ‖(1+ψ (g i))/2‖) ≤ (1/4096:ℝ)^(q+1)

section
variable {α : Type} (D : ℕ → Finset α) (u v w : α → ℝ)

lemma energy (S : Finset α) (c : ℝ) (hu : ∑ x ∈ S, (u x)^2 ≤ c)
    (hv : ∑ x ∈ S, (v x)^2 ≤ c) : ∑ x ∈ S, u x * v x ≤ c := by
  have ht : ∑ x ∈ S, 2 * (u x * v x) ≤ ∑ x ∈ S, ((u x)^2+(v x)^2) := by
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (u x-v x)]
  rw [← mul_sum,sum_add_distrib] at ht
  linarith

lemma mass
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ 1)
    (hu' : ∀ q, ∑ x ∈ D q, (u x)^2 ≤ if q=0 then 1/16 else 256^q)
    (hv' : ∀ q, ∑ x ∈ D q, (v x)^2 ≤ if q=0 then 1/16 else 256^q)
    (ht : ∀ q, ∀ x ∈ D (q+1), x ∉ D q → w x ≤ (1/4096:ℝ)^(q+1))
    (Q : ℕ) : ∑ x ∈ D Q, (u x*v x)*w x < 1 := by
  have he (q : ℕ) := energy u v (D q) _ (hu' q) (hv' q)
  have hpos : ∀ x, 0 ≤ (u x*v x)*w x := fun x =>
    mul_nonneg (mul_nonneg (hu x) (hv x)) (hw x)
  suffices ha : ∑ x ∈ D Q, (u x*v x)*w x ≤ (2-(1/16:ℝ)^Q)/8 by
    exact ha.trans_lt (by linarith [show 0 < (1/16:ℝ)^Q by positivity])
  induction Q with
  | zero =>
    have hh := he 0
    simp only [if_true] at hh
    refine le_trans (b := ∑ x ∈ D 0, u x*v x) ?_ (by norm_num; linarith)
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (hu x) (hv x)) (hw' x)
  | succ q ih =>
    let T := D (q+1) \ D q
    have ha : ∑ x ∈ T, (u x*v x)*w x ≤ (1/16:ℝ)^(q+1) := by
      calc
        _ ≤ ∑ x ∈ T, (u x*v x)*(1/4096:ℝ)^(q+1) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
            (ht q x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2) (mul_nonneg (hu x) (hv x))
        _ = (∑ x ∈ T, u x*v x)*(1/4096:ℝ)^(q+1) := by rw [sum_mul]
        _ ≤ 256^(q+1)*(1/4096:ℝ)^(q+1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hh := he (q+1)
          rw [if_neg (Nat.succ_ne_zero q)] at hh
          exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun x _ _ => mul_nonneg (hu x) (hv x))).trans hh
        _ = _ := by rw [← mul_pow]; norm_num
    have hs : D (q+1) ⊆ D q ∪ T := by
      intro x hx
      by_cases h : x ∈ D q
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    have hd : Disjoint (D q) T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hpos x)).trans ?_
    rw [sum_union hd]
    rw [pow_succ] at ha ⊢
    linarith [show 0 < (1/16:ℝ)^q by positivity]

end

section

variable {G : Type} [AddCommGroup G]

lemma char_sum (ψ : AddChar G ℂ) (g : ℕ → G) (I : Finset ℕ) :
    ∏ i ∈ I, ψ (g i) = ψ (∑ i ∈ I, g i) := by
  induction I using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddChar.map_add_eq_mul]

lemma characteristic_le (S : Finset ℕ) (g : ℕ → G) (ψ : AddChar G ℂ) [Finite G] :
    ∏ i ∈ S, ‖(1 + ψ (g i))/2‖ ≤ (1:ℝ) := by
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num, div_le_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
  exact (norm_add_le _ _).trans (by rw [norm_one,AddChar.norm_apply]; norm_num)

lemma subset_coverage [Fintype G] (T : Finset ℕ) (g : ℕ → G)
    (hm : (∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 1,
      ∏ i ∈ T, ‖(1 + ψ (g i))/2‖) < 1) (a : G) :
    ∃ I ⊆ T, a + ∑ i ∈ I, g i = 0 := by
  by_contra! hmiss
  let f (ψ : AddChar G ℂ) := ψ a * ∏ i ∈ T, ((1 + ψ (g i))/2)
  have hz : ∑ ψ : AddChar G ℂ, f ψ = 0 := by
    have h0 : (∑ ψ : AddChar G ℂ, ψ a * ∏ i ∈ T, (1+ψ (g i))) = 0 := by
      simp_rw [prod_one_add,mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun I hI => ?_
      simp_rw [char_sum, ← AddChar.map_add_eq_mul]
      rw [AddChar.sum_apply_eq_ite, if_neg (hmiss I (mem_powerset.mp hI))]
    simp only [f,prod_div_distrib,prod_const,mul_div_assoc',← sum_div,h0,zero_div]
  have h1 : f 1 = 1 := by simp [f, show (1:ℂ)+1=2 by norm_num]
  rw [← add_sum_erase _ _ (mem_univ (1:AddChar G ℂ)),h1] at hz
  have hn : ‖∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 1, f ψ‖ < 1 := by
    refine (norm_sum_le _ _).trans_lt ?_
    simpa only [f,norm_mul,AddChar.norm_apply,one_mul,norm_prod] using hm
  rw [show ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 1, f ψ = -1 by
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm]), norm_neg,norm_one] at hn
  exact lt_irrefl _ hn

end

lemma partition_prod (T : Finset ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ T, f i =
    (∏ i ∈ T.filter (fun i => i%73 < 30), f i) *
    (∏ i ∈ T.filter (fun i => 30 ≤ i%73 ∧ i%73 < 60), f i) *
    (∏ i ∈ T.filter (fun i => 60 ≤ i%73), f i) := by
  have he : T.filter (fun i => i%73 < 30) =
      (T.filter fun i => i%73 < 60).filter (fun i => i%73 < 30) := by
    ext i
    simp only [mem_filter]
    grind
  have he' : T.filter (fun i => 30 ≤ i%73 ∧ i%73 < 60) =
      (T.filter fun i => i%73 < 60).filter (fun i => ¬ i%73 < 30) := by
    ext i
    simp only [mem_filter]
    grind
  rw [he,he',prod_filter_mul_prod_filter_not,← prod_filter_mul_prod_filter_not T
    (fun i => i%73 < 60) f]
  simp only [not_lt]

section
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma cover_from_tests (T : Finset ℕ) (g : ℕ → G)
    (D : ℕ → Finset (AddChar G ℂ)) (K : ℕ) (hK : D K = univ.erase 1)
    (h1 : ∀ q,
      (∑ ψ ∈ D q, (∏ i ∈ T.filter (fun i => i%73 < 30), ‖(1+ψ (g i))/2‖)^2) ≤
        (if q=0 then 1/16 else 256^q) ∧
      (∑ ψ ∈ D q, (∏ i ∈ T.filter (fun i => 30 ≤ i%73 ∧ i%73 < 60), ‖(1+ψ (g i))/2‖)^2) ≤
        (if q=0 then 1/16 else 256^q))
    (h2 : ∀ q, ∀ ψ ∈ D (q+1), ψ ∉ D q →
      (∏ i ∈ T.filter (fun i => 60 ≤ i%73), ‖(1+ψ (g i))/2‖) ≤ (1/4096:ℝ)^(q+1))
    (a : G) : ∃ I ⊆ T, a + ∑ i ∈ I, g i = 0 := by
  apply subset_coverage
  let w (S : Finset ℕ) (ψ : AddChar G ℂ) := ∏ i ∈ S, ‖(1+ψ (g i))/2‖
  have hn (S : Finset ℕ) (ψ : AddChar G ℂ) : 0 ≤ w S ψ :=
    prod_nonneg (fun _ _ => norm_nonneg _)
  rw [← hK]
  simp_rw [partition_prod T]
  exact mass D (w (T.filter (fun i => i%73 < 30)))
    (w (T.filter (fun i => 30 ≤ i%73 ∧ i%73 < 60)))
    (w (T.filter (fun i => 60 ≤ i%73))) (hn _) (hn _) (hn _)
    (fun ψ => characteristic_le _ g ψ) (fun q => (h1 q).1) (fun q => (h1 q).2) h2 K

end

lemma initial_pair {p m : ℕ} (hp : p.Prime) (h : p ∣ m+2) :
    p ^ padicValNat p (m+2).factorial ∣ m.factorial + (m+1).factorial := by
  have ha : ¬p ∣ m+1 := by
    intro h'
    have ht : p ∣ 1 := (Nat.dvd_add_right h').mp h
    exact hp.not_dvd_one ht
  have hc := (hp.coprime_iff_not_dvd.mpr ha).pow_left (padicValNat p (m+2).factorial)
  have hh : (m+1)*(m.factorial+(m+1).factorial) = (m+2).factorial := by
    rw [Nat.factorial_succ (m+1),Nat.factorial_succ m]
    ring
  exact hc.dvd_of_dvd_mul_left (by rw [hh]; exact pow_padicValNat_dvd)

lemma attach {p A : ℕ} (hp : p.Prime) (hA : p ∣ A) (ha : 2 ≤ A) (K : ℕ)
    (h : ∀ a : ZMod (p^K), ∃ I ⊆ Ico A (A+p*K),
      a + ∑ i ∈ I, ((i.factorial / p^padicValNat p A.factorial : ℕ) : ZMod (p^K)) = 0) :
    ∃ S : Finset ℕ, (∀ i ∈ S, A-2 ≤ i) ∧ A-2 ∈ S ∧ p^K ∣ ∑ i ∈ S, i.factorial := by
  let m := A-2
  let d := p^padicValNat p A.factorial
  let t := m.factorial+(m+1).factorial
  have he : m+2 = A := by unfold m; omega
  have hdt : d ∣ t := by
    have ht := initial_pair hp (by rw [he]; exact hA : p ∣ m+2)
    rw [he] at ht
    exact ht
  obtain ⟨I,hI,hres⟩ := h ((t/d:ℕ):ZMod (p^K))
  have ht : p^K ∣ t/d + ∑ i ∈ I, i.factorial / d := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_sum]
    exact hres
  have hi : ∀ i ∈ I, A ≤ i := fun _ h' => (mem_Ico.mp (hI h')).1
  have h0 : m ∉ I := fun hm => by have := hi _ hm; omega
  have h1 : m+1 ∉ I := fun hm => by have := hi _ hm; omega
  refine ⟨insert m (insert (m+1) I), ?_,mem_insert_self _ _,?_⟩
  · intro i hii
    simp only [mem_insert] at hii
    rcases hii with rfl|rfl|hh
    · exact le_rfl
    · exact Nat.le_succ _
    · exact (Nat.sub_le A 2).trans (hi i hh)
  rw [sum_insert (by simp [h0]),sum_insert h1,← add_assoc]
  have hd : ∀ i ∈ I, d ∣ i.factorial := fun i hii =>
    pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial (hi i hii))
  have hmul := dvd_mul_of_dvd_right ht d
  rw [mul_add,Nat.mul_div_cancel' hdt,mul_sum] at hmul
  exact (sum_congr (s₁ := I) (s₂ := I) rfl fun i hii => Nat.mul_div_cancel' (hd i hii)) ▸ hmul

lemma top_level {p b K n : ℕ} (hp : p.Prime) (hn : K ≤ n) :
    K ≤ padicValNat p (p*b+p*n).factorial - padicValNat p (p*b).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← mul_add,padicValNat_factorial_mul,padicValNat_factorial_mul]
  have hd : p^padicValNat p b.factorial ∣ (b+n).factorial :=
    pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial (Nat.le_add_right _ _))
  have := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd
  omega

open Filter Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/erdos-404.R1.H2.lean#L12-L23 (via LTS Wiki)
theorem val_fact_grow (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun N : ℕ => padicValNat p (N + 1).factorial) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (p * b)] with N hN
  have h1 : padicValNat p (p * b).factorial = padicValNat p b.factorial + b :=
    padicValNat_factorial_mul b
  have h2 : (p * b).factorial ∣ (N + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h3 : p ^ padicValNat p (p * b).factorial ∣ (N + 1).factorial :=
    (pow_padicValNat_dvd).trans h2
  have h4 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h3
  omega

-- Adapted with the upper endpoint on indices omitted.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/erdos-404.R1.H2.lean#L25-L142 (via LTS Wiki)
theorem compact_bridge (p m : ℕ) (hp : p.Prime)
    (hfin : ∀ k : ℕ, ∃ S : Finset ℕ, (∀ i ∈ S, m ≤ i) ∧ m ∈ S ∧
      p^k ∣ ∑ i ∈ S, i.factorial) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = m ∧
      Tendsto (fun j : ℕ => padicValNat p (∑ i ∈ Finset.range (j + 1), (a i).factorial))
        atTop atTop := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  choose A hA using hfin
  let χ : ℕ → (ℕ → Bool) := fun k i => decide (i ∈ A k)
  obtain ⟨c, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq χ
  have hpt : ∀ i, ∀ᶠ j in atTop, (i ∈ A (φ j) ↔ c i = true) := by
    intro i
    have h := (tendsto_pi_nhds.mp hlim) i
    rw [nhds_discrete, tendsto_pure] at h
    filter_upwards [h] with j hj
    simp only [Function.comp_apply, χ] at hj
    rw [← hj]
    simp
  have hfinN : ∀ N, ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N + 1), (i ∈ A (φ j) ↔ c i = true) := by
    intro N
    rw [eventually_all_finset]
    intro i _
    exact hpt i
  have hmS : c m = true := by
    obtain ⟨j, hj⟩ := (hpt m).exists
    exact hj.mp (hA (φ j)).2.1
  have hSge : ∀ i, c i = true → m ≤ i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hpt i).exists
    exact (hA (φ j)).1 i (hj.mpr hi)
  let T : ℕ → ℕ := fun N => ∑ i ∈ (Finset.range (N + 1)).filter (fun i => c i = true), i.factorial
  have hT : ∀ N, p ^ padicValNat p (N + 1).factorial ∣ T N := by
    intro N
    obtain ⟨j, hj1, hj2⟩ :=
      ((hfinN N).and (hφ.tendsto_atTop.eventually_ge_atTop (padicValNat p (N + 1).factorial))).exists
    have hsplit : ∑ i ∈ A (φ j), i.factorial =
        T N + ∑ i ∈ (A (φ j)).filter (fun i => ¬ i ≤ N), i.factorial := by
      rw [← Finset.sum_filter_add_sum_filter_not (A (φ j)) (fun i => i ≤ N)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, (hj1 i (Finset.mem_range.mpr (by omega))).mp h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hj1 i (Finset.mem_range.mpr h1)).mpr h2, by omega⟩
    have h1 : p ^ padicValNat p (N + 1).factorial ∣ ∑ i ∈ A (φ j), i.factorial :=
      (pow_dvd_pow p hj2).trans (hA (φ j)).2.2
    have h2 : p ^ padicValNat p (N + 1).factorial ∣
        ∑ i ∈ (A (φ j)).filter (fun i => ¬ i ≤ N), i.factorial := by
      apply Finset.dvd_sum
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact (pow_padicValNat_dvd).trans (Nat.factorial_dvd_factorial (by omega))
    rw [hsplit] at h1
    exact (Nat.dvd_add_left h2).mp h1
  have hTpos : ∀ N, m ≤ N → 0 < T N := by
    intro N hN
    have hmem : m ∈ (Finset.range (N + 1)).filter (fun i => c i = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmS⟩
    exact lt_of_lt_of_le (Nat.factorial_pos m)
      (Finset.single_le_sum (f := fun i => i.factorial) (fun _ _ => Nat.zero_le _) hmem)
  have hval : ∀ N, m ≤ N → padicValNat p (N + 1).factorial ≤ padicValNat p (T N) := by
    intro N hN
    exact (padicValNat_dvd_iff_le (hTpos N hN).ne').mp (hT N)
  have hgrow := val_fact_grow p
  have hSinf : {i | c i = true}.Infinite := by
    intro hfinS
    obtain ⟨M, hM⟩ := hfinS.bddAbove
    set M' := max M m
    have hconst : ∀ N, M' ≤ N → T N = T M' := by
      intro N hN
      simp only [T]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2⟩
        have := hM h2
        exact ⟨by omega, h2⟩
      · rintro ⟨_, h2⟩
        have := hM h2
        exact ⟨by omega, h2⟩
    obtain ⟨N, hN1, hN2⟩ := ((eventually_ge_atTop M').and
      (hgrow.eventually_gt_atTop (padicValNat p (T M')))).exists
    have := hval N (le_trans (le_max_right _ _) hN1)
    rw [hconst N hN1] at this
    omega
  have hmono : StrictMono (Nat.nth (fun i => c i = true)) := Nat.nth_strictMono hSinf
  set a := Nat.nth (fun i => c i = true) with ha
  have ha0 : a 0 = m := by
    rw [ha, Nat.nth_zero]
    apply le_antisymm (Nat.sInf_le hmS)
    exact le_csInf ⟨m, hmS⟩ (fun i hi => hSge i hi)
  have hamem : ∀ i, c (a i) = true := fun i => Nat.nth_mem_of_infinite hSinf i
  have hsum : ∀ j, ∑ i ∈ Finset.range (j + 1), (a i).factorial = T (a j) := by
    intro j
    simp only [T]
    rw [← Finset.sum_image (f := Nat.factorial) (g := a) (fun x _ y _ h => hmono.injective h)]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.lt_succ_of_le (hmono.monotone (by omega)), hamem i⟩
    · rintro ⟨hx, hcx⟩
      refine ⟨Nat.count (fun i => c i = true) x, ?_, Nat.nth_count hcx⟩
      have hle : a (Nat.count (fun i => c i = true) x) ≤ a j := by
        have hcnt : a (Nat.count (fun i => c i = true) x) = x := Nat.nth_count hcx
        rw [hcnt]
        omega
      have := hmono.le_iff_le.mp hle
      omega
  refine ⟨a, hmono, ha0, ?_⟩
  have hge : ∀ j, m ≤ a j := fun j => ha0 ▸ hmono.monotone (Nat.zero_le j)
  refine tendsto_atTop_mono (fun j => ?_) (hgrow.comp hmono.tendsto_atTop)
  simp only [Function.comp_apply]
  rw [hsum j]
  exact hval (a j) (hge j)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_404.main := by
  rintro h1 ⟨R,hR,h2⟩
  let A := 73 * 73^R
  have hp : Nat.Prime 73 := by norm_num
  have ha : 73 ≤ A := Nat.le_mul_of_pos_right _ (by positivity)
  have hf (K : ℕ) : ∃ S : Finset ℕ, (∀ i ∈ S, A-2 ≤ i) ∧ A-2 ∈ S ∧
      73^K ∣ ∑ i ∈ S, i.factorial := by
    apply attach hp (dvd_mul_right _ _) (by omega)
    let B := padicValNat 73 A.factorial
    let H := fun j : ℕ => padicValNat 73 (A+73*((j+1)*73^3-1)).factorial - B
    let T := Ico A (A+73*K)
    let g := fun i : ℕ => ((i.factorial / 73^B : ℕ) : ZMod (73^K))
    let D := fun j : ℕ => ((univ : Finset (AddChar (ZMod (73^K)) ℂ)).erase 1).filter
      (fun ψ : AddChar (ZMod (73^K)) ℂ => ψ ((73^(H j):ℕ) : ZMod (73^K)) = 1)
    have ht : K ≤ H K := top_level (b := 73^R) hp
      (show K ≤ (K+1)*73^3-1 by norm_num; omega)
    have hd : D K = univ.erase 1 := by
      have he : ((73^(H K):ℕ) : ZMod (73^K)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ ht)
      unfold D
      exact filter_true_of_mem (fun ψ _ => by rw [he,AddChar.map_zero_eq_one])
    exact cover_from_tests T g D K hd (h1 R hR K) (h2 K)
  obtain ⟨a,hmono,hfirst,hl⟩ := compact_bridge _ _ hp hf
  exact ⟨73,hp,a,hmono,by omega,hl⟩

end OMA.R_erdos_404_R2
