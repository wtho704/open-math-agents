import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R2
import Mathlib

/-!
# Sparse simple support and three-free unitary perfect numbers

A simple prime has exponent one in the factorization of the integer.
With exactly four simple odd primes the only possible set is 3, 5, 7, 13.
The binary-exponent-six case gives 87360. Every other four-simple case has
binary exponent at least ten, 11 exactly squared, and 61 at least squared.
Some odd prime of odd exponent at least three must supply 11.

Independently, a unitary perfect number coprime to three needs at least
2102 distinct simple odd primes and exceeds ten to the power 9286. To
prove this, group candidate simple primes q by a divisor of q+1, debit
earlier donors, and add the logarithmic charges. Trial divisors and integer
inequalities certify all finite tables. A telescoping reciprocal-square
estimate bounds arbitrary repeated prime factors beyond the finite window.

The remaining radical estimates cover the exceptional four-simple family,
the multiples of three with at least five simple primes, and the very large
three-free family. The equalities for the divisor sum and the small binary
exponent classification are due to the contributors to the parent reductions.

Credit to @ubuwaits and @adammcarter for the unitary divisor identities and
small-exponent classification, and @DPS0340 for the parent reduction.
-/

namespace UnitaryComponentCount
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect prod_primeFactors_pow_self small_two_exponent)

theorem product_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p^n.factorization p)) = 2*n := by
  rw [← sum_udiv_eq_prod h.2.ne']
  exact (sum_udiv_of_isUnitaryPerfect h).2

theorem supply_total {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (r : ℕ) :
    (∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization r) =
      (2:ℕ).factorization r + n.factorization r := by
  have eq := congrArg (fun z : ℕ => z.factorization r) (product_identity h)
  simpa only [Nat.factorization_prod (fun _ _ => by positivity : ∀ p ∈ n.primeFactors, 1+p^n.factorization p ≠ 0),
    Finsupp.finsetSum_apply,Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) h.2.ne',
    Finsupp.coe_add,Pi.add_apply] using eq

theorem donor_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {D : Finset ℕ} (r : ℕ)
    (pr : r.Prime) (r2 : r ≠ 2) (hd : ∀ q ∈ D, q ∈ n.primeFactors ∧ n.factorization q=1 ∧ r ∣ q+1) :
    D.card ≤ n.factorization r := by
  have zero : (2:ℕ).factorization r=0 := Nat.factorization_eq_zero_of_not_dvd fun z =>
    r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp z)
  calc
    D.card = ∑ q ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D,(1+q^n.factorization q).factorization r := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,qe,dv⟩ := hd q hq
      rw [qe,pow_one,add_comm 1 q]
      exact pr.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
    _ ≤ ∑ q ∈ n.primeFactors, _ :=
      sum_le_sum_of_subset_of_nonneg (fun q hq => (hd q hq).1) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [supply_total h,zero,zero_add]

theorem odd_card_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  calc
    _ = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ne,mem⟩ := mem_erase.mp hp
      have odd := Nat.odd_iff.mp (show Odd (p^n.factorization p) from ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two ne).pow)
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
    _ ≤ ∑ p ∈ n.primeFactors, _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by rw [supply_total h,Nat.prime_two.factorization_self,add_comm]

theorem three_free_parity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hn : ¬3 ∣ n)
    {p : ℕ} (mem : p ∈ n.primeFactors) (p3 : p%3=2) : n.factorization p%2=0 := by
  by_contra bad
  have eo : Odd (n.factorization p) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k,ek⟩ := eo
  have sq : p^2 ≡ 1 [MOD 3] := by change p^2%3=1%3; rw [Nat.pow_mod,p3]
  have pw := sq.pow k
  rw [← pow_mul,one_pow] at pw
  change p^(2*k)%3=1%3 at pw
  have dv : 3 ∣ 1+p^n.factorization p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [ek,pow_succ,Nat.add_mod,Nat.mul_mod,pw,p3]
  have whole := dv.trans (Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) mem)
  rw [product_identity h] at whole
  exact hn ((Nat.prime_three.dvd_mul.mp whole).resolve_left (by decide))

theorem three_free_simple {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hn : ¬3 ∣ n)
    {p : ℕ} (mem : p ∈ n.primeFactors.erase 2) (one : n.factorization p=1) : p%6=1 := by
  obtain ⟨ne,m⟩ := mem_erase.mp mem
  have od := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors m).odd_of_ne_two ne)
  have n0 : p%3 ≠ 0 := fun z => hn ((Nat.dvd_of_mod_eq_zero z).trans (Nat.dvd_of_mem_primeFactors m))
  have n2 : p%3 ≠ 2 := fun z => by have := three_free_parity h hn m z; omega
  omega

theorem log_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2) :
    Real.log 2 = Real.log (1+1/(2:ℝ)^n.factorization 2) +
      ∑ p ∈ n.primeFactors.erase 2, Real.log (1+1/(p:ℝ)^n.factorization p) := by
  have num : (∏ p ∈ n.primeFactors, (1+(p:ℝ)^n.factorization p))=2*n := by exact_mod_cast product_identity h
  have den : (∏ p ∈ n.primeFactors,(p:ℝ)^n.factorization p)=n := by exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  have ratio : (∏ p ∈ n.primeFactors, (1+1/(p:ℝ)^n.factorization p))=2 := by
    have each (p : ℕ) (hp : p ∈ n.primeFactors) : (1+1/(p:ℝ)^n.factorization p)=(1+(p:ℝ)^n.factorization p)/(p:ℝ)^n.factorization p := by
      have pp : (0:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp; ring
    rw [prod_congr rfl each,prod_div_distrib,num,den,mul_div_cancel_right₀ _ (by exact_mod_cast h.2.ne')]
  have two : 2 ∈ n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff];omega
  have eq := congrArg Real.log ratio
  rw [Real.log_prod (fun _ _ => by positivity),← add_sum_erase _ _ two] at eq
  norm_num only [Nat.cast_ofNat] at eq
  exact eq.symm

/-- The integer charge w/M bounds the logarithm if the quadratic Taylor
polynomial at that charge is already at least 1+1/m. -/
theorem log_charge {m w M : ℕ} (mp : 0 < m) (scale : 0 < M)
    (test : 2*M^2 ≤ m*(2*M*w+w^2)) : Real.log (1+1/(m:ℝ)) ≤ (w:ℝ)/M := by
  have mm : (0:ℝ) < m := by exact_mod_cast mp
  have ms : (0:ℝ) < M := by exact_mod_cast scale
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have t : (2:ℝ)*M^2 ≤ (m:ℝ)*(2*M*w+w^2) := by exact_mod_cast test
  apply le_trans _ (Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (w:ℝ)/M))
  field_simp
  nlinarith only [t]

theorem reciprocal_charge {m M : ℕ} (mp : 0 < m) (scale : 0 < M) :
    1/(m:ℝ) ≤ ((M/m+1:ℕ):ℝ)/M := by
  have mm : (0:ℝ) < m := by exact_mod_cast mp
  have ms : (0:ℝ) < M := by exact_mod_cast scale
  rw [div_le_div_iff₀ mm ms,one_mul]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self (M/m))).le

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

/-- For a finite set beyond L the series of inverse squares is bounded by
the telescoping majorant 1/(p-1)-1/p. -/
theorem square_sum_tail (P : Finset ℕ) (L : ℕ) (L2 : 2 ≤ L)
    (large : ∀ p ∈ P, L ≤ p) : (∑ p ∈ P,1/(p:ℝ)^2) ≤ 1/((L:ℝ)-1) := by
  classical
  induction P using Finset.strongInduction generalizing L with
  | H P ih =>
    by_cases hP : P.Nonempty
    · let p := P.min' hP
      have pm : p ∈ P := min'_mem _ _
      have lp := large p pm
      have rest := ih (P.erase p) (erase_ssubset pm) (p+1) (by omega) (by
        intro q hq
        have ⟨ne,m⟩ := mem_erase.mp hq
        have le : p ≤ q := min'_le _ _ m
        omega)
      push_cast at rest
      simp only [add_sub_cancel_right] at rest
      rw [← add_sum_erase _ _ pm]
      have pp : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have ll : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
      calc
        _ ≤ 1/(p:ℝ)^2 + 1/p := add_le_add le_rfl rest
        _ ≤ 1/((p:ℝ)-1) := by
          have pos : (0:ℝ) < (p:ℝ)-1 := by linarith
          field_simp [pos, pp.le, (by linarith : (0:ℝ)<p)]
          <;> nlinarith
        _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (sub_le_sub_right (show (L:ℝ) ≤ p by exact_mod_cast lp) 1))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP,sum_empty]
      apply div_nonneg zero_le_one
      exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ L by omega))

theorem prime_passes (trial : List ℕ) {p : ℕ} (pr : p.Prime) :
    trial.all (fun d => d ≤ 1 || p==d || p % d != 0) = true := by
  apply List.all_eq_true.mpr
  intro d _
  by_cases h : d ≤ 1
  · simp [h]
  by_cases eq : p=d
  · simp [eq]
  have nz : p%d ≠ 0 := fun hz => eq ((pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by omega)).symm
  simp [nz]

theorem square_window {R : Finset ℕ} {T M B : ℕ} (scale : 0 < M)
    (hR : ∀ q ∈ R, q.Prime ∧ T < q) (trial : List ℕ)
    (bd : ((List.range' (T+1) (1000-(T+1))).map (fun p =>
        if trial.all (fun d => d ≤ 1 || p==d || p % d != 0) then M/(p*p)+1 else 0)).sum + (M/999+1) ≤ B) :
    (∑ q ∈ R,1/(q:ℝ)^2) ≤ (B:ℝ)/M := by
  classical
  let C := R.filter (fun q => q < 1000)
  let D := R.filter (fun q => ¬q < 1000)
  let J := Finset.Ico (T+1) 1000
  let cost (p : ℕ) := if trial.all (fun d => d ≤ 1 || p==d || p % d != 0) then M/(p*p)+1 else 0
  have sub : C ⊆ J := by
    intro p hp
    have ⟨m,lt⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨(hR p m).2,lt⟩
  have js : (∑ p ∈ J,cost p) = ((List.range' (T+1) (1000-(T+1))).map cost).sum := by
    rw [← List.sum_toFinset cost (List.nodup_range' 1 (by decide))]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp [J,List.mem_range'_1]
    omega
  have cs : (∑ p ∈ C,1/(p:ℝ)^2) ≤ (∑ p ∈ J,cost p : ℕ)/ (M:ℝ) := by
    calc
      _ ≤ ∑ p ∈ C, (cost p:ℝ)/M := by
        apply sum_le_sum
        intro p hp
        have pr := (hR p (mem_filter.mp hp).1).1
        have good := prime_passes trial pr
        dsimp only [cost];rw [if_pos good]
        simpa only [Nat.cast_mul,pow_two] using (reciprocal_charge (Nat.mul_pos pr.pos pr.pos) scale)
      _ = (∑ p ∈ C,cost p : ℕ)/(M:ℝ) := by rw [← sum_div];norm_cast
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (sum_le_sum_of_subset_of_nonneg (f:=cost) sub (fun _ _ _ => Nat.zero_le _))
  have ds := square_sum_tail D 1000 (by decide) (fun q hq => by have hh := (mem_filter.mp hq).2;omega)
  have dc : (∑ p ∈ D,1/(p:ℝ)^2) ≤ ((M/999+1:ℕ):ℝ)/M :=
    ds.trans (by simpa only [Nat.cast_ofNat,show (1000:ℝ)-1=999 by norm_num] using (reciprocal_charge (by decide : 0 < 999) scale))
  rw [← sum_filter_add_sum_filter_not R (fun q => q < 1000)]
  change _ + _ ≤ _
  rw [js] at cs
  have bs : ((((List.range' (T+1) (1000-(T+1))).map cost).sum + (M/999+1):ℕ):ℝ) ≤ B := by exact_mod_cast bd
  exact (add_le_add cs dc).trans (by rw [← add_div];apply div_le_div_of_nonneg_right _ (by positivity);simpa only [Nat.cast_add] using bs)

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

/-- Partition the surcharges of simple primes among possible divisors of q+1.
A prime r can pay for at most v_r(n) donors, including those already counted
in the set A. The group indexed by zero collects unconstrained candidates. -/
theorem grouped_charge {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {A S F : Finset ℕ} (dis : Disjoint A S)
    (sa : ∀ q ∈ A, q ∈ n.primeFactors ∧ n.factorization q=1)
    (ss : ∀ q ∈ S, q ∈ n.primeFactors ∧ n.factorization q=1)
    (fs : ∀ r ∈ F, r.Prime ∧ r ≠ 2)
    (M X : ℕ) (xpos : 0 < X) (G : ℕ → Finset ℕ) (U V : ℕ → ℕ)
    (cover : ∀ q ∈ S, q < X → ∃ r ∈ insert 0 F, q ∈ G r)
    (shift : ∀ r ∈ F, ∀ q ∈ G r, r ∣ q+1)
    (total : ∀ r ∈ insert 0 F, (∑ q ∈ G r, (M/q - M/X)) ≤ U r)
    (big : ∀ r ∈ F, ∀ q ∈ G r, M/q - M/X ≤ V r) :
    (∑ q ∈ S, (M/q+1)) ≤ S.card*(M/X+1) + U 0 +
      ∑ r ∈ F, min (U r) ((n.factorization r - (A.filter (fun q => r ∣ q+1)).card)*V r) := by
  classical
  let w (q : ℕ) := M/q - M/X
  let Y (r : ℕ) := S ∩ G r
  have s0 : 0 ∉ F := fun hz => (fs 0 hz).1.ne_zero rfl
  have sur : (∑ q ∈ S,w q) ≤ ∑ r ∈ insert 0 F, ∑ q ∈ Y r,w q := by
    calc
      _ ≤ ∑ q ∈ S, ∑ r ∈ insert 0 F, (if q ∈ G r then w q else 0) := by
        apply sum_le_sum
        intro q hq
        by_cases lt : q < X
        · obtain ⟨r,hr,qr⟩ := cover q hq lt
          have e := single_le_sum (s:=insert 0 F) (f:=fun j => if q ∈ G j then w q else 0)
            (fun _ _ => Nat.zero_le _) hr
          simpa only [if_pos qr] using e
        · have le := Nat.div_le_div_left (a:=M) (by omega : X ≤ q) xpos
          have z : w q=0 := Nat.sub_eq_zero_of_le le
          rw [z]; exact Nat.zero_le _
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        have eq : Y r = S.filter (fun q => q ∈ G r) := by ext q; simp [Y]
        rw [eq,sum_filter]
  have basic (r : ℕ) (hr : r ∈ insert 0 F) : (∑ q ∈ Y r,w q) ≤ U r :=
    (sum_le_sum_of_subset_of_nonneg (show Y r ⊆ G r from inter_subset_right) (fun _ _ _ => Nat.zero_le _)).trans (total r hr)
  have cost (r : ℕ) (hr : r ∈ F) :
      (∑ q ∈ Y r,w q) ≤ min (U r) ((n.factorization r - (A.filter (fun q => r ∣ q+1)).card)*V r) := by
    let D := A.filter (fun q => r ∣ q+1)
    have dy : Disjoint D (Y r) := dis.mono (filter_subset _ _) inter_subset_left
    have budget := donor_budget h r (fs r hr).1 (fs r hr).2 (D:=D ∪ Y r) (by
      intro q hq
      rcases mem_union.mp hq with d|y
      · have ⟨qa,div⟩ := mem_filter.mp d
        exact ⟨(sa q qa).1,(sa q qa).2,div⟩
      · have ⟨qs,qg⟩ := mem_inter.mp y
        exact ⟨(ss q qs).1,(ss q qs).2,shift r hr q qg⟩)
    rw [card_union_of_disjoint dy] at budget
    apply le_min (basic r (mem_insert_of_mem hr))
    calc
      _ ≤ ∑ q ∈ Y r,V r := sum_le_sum fun q hq => big r hr q (mem_inter.mp hq).2
      _ = (Y r).card*V r := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by change (Y r).card ≤ n.factorization r-D.card; omega)
  have charges := (sum_le_sum cost)
  rw [sum_insert s0] at sur
  have eq : (∑ q ∈ S,(M/X+1+w q)) = S.card*(M/X+1)+(∑ q ∈ S,w q) := by rw [sum_add_distrib];simp
  have sum1 : (∑ q ∈ S,(M/q+1)) ≤ S.card*(M/X+1)+(∑ q ∈ S,w q) := by
    rw [← eq]
    apply sum_le_sum
    intro q _; dsimp only [w]; omega
  have z := basic 0 (mem_insert_self _ _)
  omega

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

/-- Split the logarithm of the abundancy product into the binary component,
a finite set of small components, and the simple and repeated large primes. -/
theorem component_budget {n M B : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (ms : 0 < M) (F : Finset ℕ) (C : ℕ → ℕ → ℕ)
    (test : ∀ p ∈ F, ∀ j, 0 < j → j ≤ 8 → 2*M^2 ≤ p^j*(2*M*C p j+(C p j)^2)) :
    let O := n.primeFactors.erase 2
    let L := O \ F
    let S := L.filter (fun p => n.factorization p=1)
    let R := L.filter (fun p => ¬n.factorization p=1)
    (∑ p ∈ R,1/(p:ℝ)^2) ≤ (B:ℝ)/M →
    Real.log 2 ≤ (((M/2^n.factorization 2+1) + (∑ p ∈ F,C p (min (n.factorization p) 8)) +
      (∑ q ∈ S,(M/q+1)) + B : ℕ):ℝ)/M := by
  classical
  intro O L S R tail
  let f (p : ℕ) := Real.log (1+1/(p:ℝ)^n.factorization p)
  let P := O ∩ F
  have bits := log_balance h ha
  have cut : Disjoint L P := disjoint_left.mpr (by
    intro p hp hq; exact (mem_sdiff.mp hp).2 (mem_inter.mp hq).2)
  have un : L ∪ P = O := by ext p; simp [L,P]; tauto
  have split : (∑ p ∈ O,f p) = (∑ p ∈ S,f p)+(∑ p ∈ R,f p)+(∑ p ∈ P,f p) := by
    rw [← un,sum_union cut]; congr 1
    exact (sum_filter_add_sum_filter_not L (fun p => n.factorization p=1) f).symm
  have sm : (∑ p ∈ P,f p) ≤ ((∑ p ∈ F,C p (min (n.factorization p) 8) : ℕ):ℝ)/M := by
    calc
      _ ≤ ∑ p ∈ P,(C p (min (n.factorization p) 8):ℝ)/M := by
        apply sum_le_sum
        intro p hp
        obtain ⟨po,pf⟩ := mem_inter.mp hp
        have pn := (mem_erase.mp po).2
        have pr := Nat.prime_of_mem_primeFactors pn
        have vp : 0 < n.factorization p := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pn)
        let j := min (n.factorization p) 8
        have pj : 0 < j := lt_min vp (by decide)
        have le : (p:ℝ)^j ≤ (p:ℝ)^n.factorization p := pow_le_pow_right₀ (by exact_mod_cast pr.one_lt.le) (min_le_left _ _)
        have pos : (0:ℝ) < p := by exact_mod_cast pr.pos
        apply le_trans (Real.log_le_log (by positivity) (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)))
        simpa only [Nat.cast_pow] using (log_charge (pow_pos pr.pos j) ms (test p pf j pj (min_le_right _ _)))
      _ = ((∑ p ∈ P,C p (min (n.factorization p) 8) : ℕ):ℝ)/M := by rw [← sum_div];norm_cast
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (sum_le_sum_of_subset_of_nonneg (f:=fun p=> C p (min (n.factorization p) 8)) (show P ⊆ F from inter_subset_right) fun _ _ _=>Nat.zero_le _)
  have si : (∑ p ∈ S,f p) ≤ ((∑ p ∈ S,(M/p+1) : ℕ):ℝ)/M := by
    push_cast;rw [sum_div]
    apply sum_le_sum
    intro p hp
    obtain ⟨pl,pe⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_sdiff.mp pl).1).2
    dsimp only [f];rw [pe,pow_one]
    have bd := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(p:ℝ))
    have rc := reciprocal_charge pr.pos ms
    push_cast at rc
    linarith
  have re : (∑ p ∈ R,f p) ≤ (B:ℝ)/M := le_trans (sum_le_sum (fun p hp => by
    obtain ⟨pl,pe⟩ := mem_filter.mp hp
    have pn := (mem_erase.mp (mem_sdiff.mp pl).1).2
    have pr := Nat.prime_of_mem_primeFactors pn
    have ep := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pn)
    have le : (p:ℝ)^2 ≤ (p:ℝ)^n.factorization p := pow_le_pow_right₀ (by exact_mod_cast pr.one_lt.le) (by omega)
    have pos : (0:ℝ) < p := by exact_mod_cast pr.pos
    have bd := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(p:ℝ)^n.factorization p)
    have rc := one_div_le_one_div_of_le (by positivity) le
    dsimp only [f];linarith)) tail
  have bi : Real.log (1+1/(2:ℝ)^n.factorization 2) ≤ ((M/2^n.factorization 2+1:ℕ):ℝ)/M := by
    have bd := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/(2:ℝ)^n.factorization 2)
    have rc := reciprocal_charge (pow_pos (by decide : 0 < 2) (n.factorization 2)) ms
    simp only [Nat.cast_pow,Nat.cast_ofNat] at rc
    linarith
  change Real.log 2 = _ + ∑ p ∈ O,f p at bits
  rw [split] at bits
  simp only [Nat.cast_add,add_div] at *
  linarith

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

theorem mask_membership (D : List ℕ) (i : ℕ) :
    ((D.map (fun m => 2^m)).foldr (· ||| ·) 0).testBit i = true ↔ i ∈ D := by
  induction D with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih];tauto

theorem list_charge_bound (D : List ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ D.toFinset,f p) ≤ (D.map f).sum := by
  induction D with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases present : a ∈ l.toFinset
    · rw [insert_eq_of_mem present];omega
    · rw [sum_insert present];omega

/-- A bitmap certifies the union of the groups. An integer divisor witness
for each missing position excludes every prime in that position. -/
theorem checked_window (keys : List ℕ) (D : ℕ → List ℕ) (mask : ℕ) (witness : ℕ → ℕ)
    (U V : ℕ → ℕ)
    (bitmap : (((0::keys).flatMap D).map (fun i => 2^i)).foldr (· ||| ·) 0 = mask)
    (sieve : (List.range 8334).all (fun i => let q := 6*i+1
      (q ≤ 73) || mask.testBit i ||
        (1 < witness i && witness i < q && q % (witness i) == 0)) = true)
    (bounds : (0::keys).all (fun r => let w i := 1000000000/(6*i+1)-20000
      ((D r).map w).sum ≤ U r && (D r).all (fun i =>
        (r==0 || (6*i+2)%r==0) && w i ≤ V r)) = true) :
    ∃ G : ℕ → Finset ℕ,
      (∀ q : ℕ, q.Prime → q%6=1 → 73<q → q<50000 → ∃ r ∈ insert 0 keys.toFinset,q∈G r) ∧
      (∀ r ∈ keys.toFinset, r ≠ 0 → ∀ q ∈ G r,r ∣ q+1) ∧
      (∀ r ∈ insert 0 keys.toFinset, (∑ q ∈ G r,(1000000000/q-20000)) ≤ U r) ∧
      (∀ r ∈ keys.toFinset, ∀ q ∈ G r,1000000000/q-20000 ≤ V r) := by
  classical
  let G r := ((D r).map (fun i => 6*i+1)).toFinset
  have bd (r : ℕ) (hr : r ∈ insert 0 keys.toFinset) :
      ((D r).map (fun i => 1000000000/(6*i+1)-20000)).sum ≤ U r ∧
      (D r).all (fun i => (r==0 || (6*i+2)%r==0) && 1000000000/(6*i+1)-20000 ≤ V r) = true := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (List.all_eq_true.mp bounds r (by simpa using hr))
  refine ⟨G,?_,?_,?_,?_⟩
  · intro q pr mod lo hi
    let i := q/6
    have eq : 6*i+1=q := by dsimp [i];omega
    have im : i ∈ List.range 8334 := List.mem_range.mpr (by dsimp [i];omega)
    have checked := List.all_eq_true.mp sieve i im
    simp only [eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
    have bit : mask.testBit i = true := by
      rcases checked with (a|b)|⟨⟨a,b⟩,c⟩
      · omega
      · exact b
      · have d := pr.eq_one_or_self_of_dvd (witness i) (Nat.dvd_of_mod_eq_zero c);omega
    rw [← bitmap] at bit
    obtain ⟨r,hr,ir⟩ := List.mem_flatMap.mp ((mask_membership _ _).mp bit)
    exact ⟨r,by simpa using hr,List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,ir,eq⟩)⟩
  · intro r hr rn q hq
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    have h := List.all_eq_true.mp (bd r (mem_insert_of_mem hr)).2 i im
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact Nat.dvd_of_mod_eq_zero (h.1.resolve_left rn)
  · intro r hr
    have b := (bd r hr).1
    exact (list_charge_bound _ _).trans (by simpa only [List.map_map,Function.comp_def] using b)
  · intro r hr q hq
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    have h := List.all_eq_true.mp (bd r (mem_insert_of_mem hr)).2 i im
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

theorem mem_fold_max {x : ℕ} {D : List ℕ} (hx : x∈D) : x ≤ D.foldr max 0 := by
  induction D with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with eq|mem
    · exact eq ▸ le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

/-- Each small component has one joint bound for its own logarithm and the
large donors it can support. Exponents at least eight form one tail case. -/
theorem local_cap (A : List ℕ) (r e k : ℕ) (U V : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (membership : r∈A ↔ e=1) (parity : r%3=2 → e%2=0) (supply : k≤e) :
    let w := fun j => C r j + min (U r) ((j-k)*V r)
    C r (min e 8) + min (U r) ((e-k)*V r) ≤
      if r ∈ A then w 1 else max (C r 8+U r) (((List.range 8).map
        (fun j => if j != 1 && k ≤ j && (r%3 != 2 || j%2==0) then w j else 0)).foldr max 0) := by
  intro w
  by_cases mem : r∈A
  · have one := membership.mp mem
    rw [if_pos mem,one];rfl
  rw [if_neg mem]
  by_cases ge : 8 ≤ e
  · rw [min_eq_right ge]
    exact (Nat.add_le_add_left (min_le_left _ _) _).trans (le_max_left _ _)
  · rw [min_eq_left (by omega : e≤8)]
    apply le_trans _ (le_max_right _ _)
    apply mem_fold_max
    apply List.mem_map.mpr
    refine ⟨e,List.mem_range.mpr (by omega),?_⟩
    have e1 : e ≠ 1 := fun he => mem (membership.mpr he)
    by_cases hp : r%3=2
    · simp [e1,supply,hp,parity hp,w]
    · simp [e1,supply,hp,w]

theorem hit_to_card (A : List ℕ) (nod : A.Nodup) (r : ℕ) :
    (A.filter (fun q => (q+1)%r==0)).length = (A.toFinset.filter (fun q => r∣q+1)).card := by
  rw [List.filter_toFinset,List.toFinset_card_of_nodup (nod.filter _)]
  congr 1
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset
/- The entries in D are the indices i of primes 6i+1. Each omitted index
above the cutoff has an eight-bit divisor witness in the packed integer. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
theorem window_data :
    let F := ([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] : List ℕ)
    let U := (fun r : ℕ => if r=0 then 129359861 else if r=5 then 69036901 else if r=7 then 73271335 else if r=11 then 14789957 else if r=13 then 28569643 else if r=17 then 10624869 else if r=19 then 18760825 else if r=23 then 6551630 else if r=29 then 3836951 else if r=31 then 6194351 else if r=37 then 3947995 else if r=41 then 7264686 else if r=43 then 2981085 else if r=47 then 1661157 else if r=61 then 3850624 else if r=67 then 1152185 else if r=73 then 1453907 else 0)
    let V := (fun r : ℕ => if r=0 then 7854015 else if r=5 then 12638227 else if r=7 then 10289278 else if r=11 then 4129377 else if r=13 then 9688737 else if r=17 then 3670036 else if r=19 then 6602516 else if r=23 then 2704795 else if r=29 then 2139827 else if r=31 then 1595508 else if r=37 then 1333179 else if r=41 then 6114969 else if r=43 then 1144144 else if r=47 then 1311557 else if r=61 then 2033388 else if r=67 then 446635 else if r=73 then 665400 else 0)
    ∃ G : ℕ → Finset ℕ,
      (∀ q : ℕ, q.Prime → q%6=1 → 73<q → q<50000 → ∃ r ∈ insert 0 F.toFinset,q∈G r) ∧
      (∀ r ∈ F.toFinset, r ≠ 0 → ∀ q ∈ G r,r ∣ q+1) ∧
      (∀ r ∈ insert 0 F.toFinset, (∑ q ∈ G r,(1000000000/q-20000)) ≤ U r) ∧
      (∀ r ∈ F.toFinset, ∀ q ∈ G r,1000000000/q-20000 ≤ V r) := by
  intro F U V
  let D : ℕ → List ℕ := (fun r : ℕ =>
    if r=0 then [21,26,32,35,46,47,52,55,66,70,76,87,90,91,102,105,110,112,115,122,126,131,137,146,151,166,175,182,187,192,195,200,202,206,217,220,221,230,237,241,242,255,257,270,276,287,292,297,305,311,312,322,332,335,336,347,356,375,390,391,395,397,411,412,417,426,432,441,445,451,455,461,465,466,467,476,486,495,510,531,536,542,545,551,552,565,577,585,586,591,605,607,621,622,637,651,655,670,675,676,685,696,707,710,712,721,726,727,740,741,760,761,767,770,775,787,805,817,822,825,837,846,850,851,852,871,872,902,906,907,921,930,941,950,957,965,987,1001,1006,1007,1012,1015,1020,1022,1025,1035,1036,1056,1060,1061,1062,1071,1075,1091,1106,1110,1117,1130,1137,1145,1147,1160,1166,1176,1202,1207,1225,1232,1236,1246,1251,1256,1267,1287,1292,1321,1322,1335,1342,1350,1361,1365,1370,1377,1385,1386,1392,1396,1407,1410,1420,1427,1446,1452,1477,1482,1495,1501,1502,1511,1515,1517,1522,1530,1531,1540,1546,1565,1567,1572,1600,1607,1610,1620,1631,1636,1645,1650,1651,1662,1685,1722,1726,1742,1750,1755,1761,1771,1775,1781,1795,1805,1806,1810,1826,1841,1845,1852,1860,1886,1897,1907,1916,1917,1931,1946,1950,1957,1971,1977,1981,2007,2012,2026,2027,2040,2050,2057,2065,2070,2072,2076,2090,2091,2092,2100,2106,2117,2120,2126,2127,2140,2142,2161,2167,2182,2197,2215,2230,2236,2261,2265,2271,2280,2285,2301,2320,2322,2327,2345,2351,2387,2390,2401,2406,2432,2447,2456,2470,2481,2497,2502,2505,2512,2520,2531,2532,2540,2546,2555,2560,2562,2575,2597,2601,2607,2611,2621,2622,2631,2650,2665,2672,2677,2681,2705,2712,2722,2727,2730,2736,2741,2762,2772,2776,2791,2805,2807,2817,2820,2827,2835,2840,2841,2842,2846,2876,2882,2896,2905,2915,2925,2930,2937,2947,2960,2965,2971,2975,2980,2985,2987,2995,2996,3002,3016,3022,3030,3036,3042,3050,3052,3066,3080,3092,3106,3115,3126,3132,3162,3181,3205,3206,3211,3237,3240,3245,3246,3247,3251,3286,3300,3302,3310,3311,3315,3335,3337,3352,3357,3381,3387,3391,3392,3401,3405,3422,3427,3435,3440,3457,3476,3491,3500,3510,3520,3526,3531,3532,3535,3541,3546,3552,3587,3596,3602,3610,3612,3625,3636,3645,3660,3665,3667,3671,3682,3685,3687,3715,3742,3750,3757,3762,3770,3790,3797,3801,3827,3832,3842,3855,3861,3862,3867,3871,3875,3895,3926,3937,3946,3960,3961,3962,3976,3981,3986,4001,4007,4010,4016,4025,4030,4037,4065,4070,4080,4095,4105,4115,4116,4122,4130,4140,4141,4157,4161,4172,4191,4192,4197,4206,4207,4217,4235,4241,4245,4256,4260,4276,4317,4322,4325,4336,4347,4360,4367,4371,4375,4382,4386,4401,4406,4416,4441,4470,4472,4480,4491,4492,4507,4512,4521,4535,4540,4542,4556,4560,4571,4576,4581,4597,4612,4625,4641,4647,4666,4675,4676,4681,4687,4700,4716,4725,4732,4735,4752,4765,4766,4767,4777,4795,4802,4806,4807,4820,4821,4837,4850,4855,4861,4875,4885,4897,4912,4921,4940,4945,4967,4977,4991,4997,5015,5016,5017,5030,5031,5037,5040,5051,5071,5082,5086,5092,5096,5106,5110,5116,5127,5130,5142,5172,5180,5197,5206,5211,5220,5222,5226,5246,5255,5257,5261,5262,5271,5277,5290,5312,5330,5362,5365,5367,5372,5376,5387,5390,5395,5396,5407,5411,5415,5416,5422,5431,5467,5472,5481,5486,5495,5506,5515,5537,5541,5550,5557,5565,5576,5582,5591,5596,5600,5625,5626,5635,5656,5660,5666,5676,5691,5695,5697,5702,5712,5730,5752,5775,5781,5816,5827,5830,5871,5885,5886,5887,5901,5920,5921,5922,5946,5955,5967,5975,5977,5996,6011,6016,6025,6031,6040,6072,6076,6082,6107,6115,6116,6130,6132,6146,6150,6152,6157,6170,6187,6195,6207,6212,6220,6226,6227,6237,6240,6247,6251,6256,6261,6262,6286,6291,6297,6305,6325,6326,6327,6331,6342,6347,6366,6380,6381,6395,6405,6410,6445,6446,6451,6461,6467,6472,6492,6495,6496,6516,6527,6536,6557,6562,6566,6601,6605,6622,6646,6650,6677,6681,6682,6696,6702,6745,6755,6766,6782,6795,6802,6817,6821,6822,6832,6835,6836,6837,6867,6870,6872,6877,6880,6902,6935,6936,6975,6977,6982,6991,7010,7012,7026,7031,7056,7062,7067,7075,7077,7111,7125,7132,7160,7186,7196,7200,7210,7215,7220,7235,7257,7262,7265,7266,7272,7285,7286,7292,7315,7342,7350,7370,7376,7382,7395,7431,7437,7441,7447,7475,7482,7495,7497,7502,7510,7521,7556,7567,7572,7580,7592,7602,7615,7626,7637,7640,7642,7657,7670,7690,7691,7710,7721,7725,7741,7761,7781,7787,7801,7805,7810,7811,7826,7832,7836,7857,7860,7875,7886,7892,7901,7920,7922,7937,7942,7952,7956,7957,7966,7976,7980,7985,7991,8020,8027,8032,8056,8095,8112,8126,8130,8131,8151,8165,8167,8172,8187,8201,8210,8216,8232,8236,8266,8267,8277,8280,8291,8305,8315,8320,8321,8326] else
    if r=5 then [13,18,33,38,68,73,83,118,138,153,168,178,188,208,213,248,263,278,283,293,298,313,333,363,378,398,423,448,453,458,503,518,528,543,553,578,588,593,623,648,683,703,753,773,798,818,833,843,853,868,903,908,913,928,943,948,958,963,978,1063,1078,1088,1103,1113,1138,1158,1173,1193,1243,1258,1273,1293,1313,1348,1363,1368,1378,1398,1403,1438,1448,1453,1463,1508,1518,1533,1553,1558,1573,1608,1613,1623,1628,1638,1643,1658,1673,1683,1693,1743,1818,1823,1853,1858,1873,1883,1888,1953,2008,2048,2063,2098,2103,2133,2138,2148,2163,2168,2183,2203,2208,2218,2223,2278,2288,2313,2358,2398,2408,2413,2463,2478,2488,2523,2548,2553,2558,2573,2593,2603,2608,2623,2653,2678,2698,2728,2783,2793,2813,2868,2873,2883,2908,2918,2923,2933,2943,2958,2973,2988,2993,3028,3038,3063,3073,3113,3143,3168,3178,3218,3248,3283,3303,3338,3378,3393,3398,3413,3433,3458,3468,3493,3503,3563,3588,3598,3608,3623,3633,3643,3688,3693,3713,3728,3758,3773,3778,3783,3843,3868,3918,3923,3933,3938,3948,3953,3983,3988,4003,4018,4028,4038,4063,4078,4143,4163,4198,4218,4263,4273,4303,4308,4323,4353,4368,4408,4413,4423,4493,4518,4543,4568,4588,4633,4653,4683,4703,4738,4758,4763,4793,4798,4843,4863,4868,4878,4898,4928,4938,4998,5018,5023,5043,5053,5078,5093,5108,5138,5143,5158,5173,5198,5208,5283,5338,5348,5393,5428,5453,5458,5463,5473,5508,5533,5548,5558,5578,5598,5603,5613,5628,5638,5648,5688,5738,5753,5758,5788,5793,5803,5808,5823,5843,5848,5908,5928,5968,5978,5983,6018,6038,6053,6093,6118,6123,6173,6193,6198,6223,6248,6258,6263,6313,6353,6373,6383,6388,6408,6438,6473,6493,6503,6513,6538,6573,6583,6628,6633,6663,6668,6683,6688,6698,6753,6773,6793,6823,6858,6863,6878,6898,6943,6993,7003,7028,7068,7083,7098,7108,7118,7138,7143,7263,7278,7293,7298,7328,7343,7348,7353,7363,7398,7468,7493,7553,7573,7598,7658,7683,7703,7718,7733,7748,7773,7803,7858,7878,7903,7938,7943,7963,7978,8013,8018,8068,8113,8148,8223,8228,8238,8243,8258,8278,8323,8333] else
    if r=7 then [16,23,30,37,51,58,72,100,107,121,128,135,142,156,170,177,205,233,247,261,268,282,296,310,331,338,352,373,380,436,443,492,506,513,520,527,555,562,576,583,590,597,618,632,646,653,667,688,716,723,737,751,758,765,793,800,828,835,863,891,905,926,940,947,975,1038,1045,1066,1080,1101,1115,1122,1171,1178,1206,1220,1248,1262,1283,1290,1311,1325,1332,1360,1381,1388,1423,1430,1437,1451,1500,1507,1521,1556,1570,1577,1591,1605,1647,1661,1668,1682,1696,1717,1738,1752,1766,1773,1787,1815,1843,1885,1892,1906,1948,1955,1990,2018,2046,2081,2102,2116,2123,2130,2137,2151,2172,2193,2221,2235,2256,2298,2305,2312,2333,2347,2375,2382,2403,2410,2417,2438,2452,2466,2487,2515,2536,2543,2571,2585,2613,2648,2662,2676,2690,2697,2711,2746,2753,2760,2767,2788,2830,2851,2865,2886,2893,2900,2907,2928,2956,2977,2998,3033,3061,3075,3082,3110,3131,3152,3180,3201,3208,3222,3236,3250,3257,3292,3327,3341,3348,3362,3390,3418,3425,3432,3453,3481,3488,3502,3523,3565,3572,3586,3593,3600,3621,3656,3677,3691,3698,3712,3740,3747,3761,3775,3796,3810,3838,3845,3866,3957,3971,3978,3985,4020,4041,4062,4083,4118,4132,4146,4153,4181,4195,4223,4237,4272,4286,4293,4300,4328,4342,4377,4391,4405,4426,4440,4447,4482,4510,4517,4545,4566,4580,4615,4622,4636,4650,4657,4671,4678,4685,4713,4741,4762,4776,4811,4818,4846,4881,4930,4972,4986,4993,5028,5035,5042,5105,5126,5140,5175,5196,5203,5231,5252,5287,5308,5315,5343,5357,5392,5413,5427,5441,5490,5497,5525,5567,5581,5588,5602,5623,5672,5693,5721,5728,5756,5791,5847,5875,5903,5910,5945,5966,5973,5987,6001,6036,6057,6078,6106,6120,6141,6155,6162,6176,6218,6260,6302,6316,6358,6386,6428,6435,6442,6456,6470,6526,6533,6540,6561,6568,6575,6603,6617,6638,6673,6687,6743,6757,6771,6813,6841,6855,6876,6883,6890,6911,6932,6953,6960,6981,7002,7023,7030,7037,7051,7058,7065,7072,7107,7121,7142,7156,7163,7177,7198,7233,7240,7268,7275,7296,7331,7338,7345,7380,7408,7415,7422,7436,7450,7492,7520,7541,7548,7590,7611,7625,7695,7730,7751,7758,7765,7772,7856,7870,7898,7905,7933,7968,7996,8031,8045,8052,8066,8080,8087,8108,8122,8136,8143,8178,8213,8227,8255,8290,8297,8332] else
    if r=11 then [40,62,161,172,216,370,425,601,612,700,777,832,887,920,942,1041,1140,1151,1327,1470,1481,1547,1635,1690,1712,1855,1866,1921,1987,2042,2075,2086,2196,2317,2405,2427,2471,2636,2735,2790,2867,2911,3010,3021,3076,3087,3175,3197,3230,3307,3351,3505,3582,3835,3857,3912,3945,4000,4022,4220,4330,4352,4561,4605,4616,4627,4770,4781,4792,4836,4891,4935,5067,5177,5221,5232,5276,5375,5452,5485,5606,5617,5661,5705,5716,5837,5870,5892,5936,6002,6046,6090,6145,6167,6277,6310,6332,6475,6552,6585,6640,6860,6871,6915,6992,7201,7300,7311,7322,7355,7377,7740,7795,7916,7927,8015,8026,8125,8147,8180,8235,8301] else
    if r=13 then [17,56,95,147,173,186,238,277,290,342,355,381,420,446,472,511,550,602,615,628,641,693,797,810,901,927,992,1057,1070,1096,1161,1265,1278,1343,1382,1421,1460,1473,1525,1603,1616,1655,1707,1720,1733,1746,1785,1798,1811,1876,1915,1993,2006,2097,2162,2240,2266,2357,2370,2422,2461,2552,2565,2643,2656,2708,2838,2890,2903,2916,3007,3020,3072,3163,3202,3241,3267,3280,3293,3332,3345,3358,3462,3527,3553,3566,3631,3657,3878,3930,3982,3995,4008,4073,4086,4151,4203,4242,4268,4333,4450,4515,4632,4697,4788,4801,4931,5022,5061,5178,5191,5295,5347,5451,5555,5568,5620,5711,5750,5880,5906,5932,5997,6010,6062,6075,6088,6101,6153,6166,6283,6335,6361,6426,6452,6465,6517,6530,6621,6647,6725,6738,6751,6803,6816,6907,6920,6985,7063,7076,7167,7193,7206,7271,7297,7336,7427,7440,7466,7557,7713,7791,7843,7882,7921,7986,8012,8077,8090,8103,8168,8246,8272,8285,8298] else
    if r=17 then [45,96,181,266,300,385,572,606,657,776,980,1201,1235,1286,1456,1490,1711,1847,1881,2085,2272,2391,2425,2442,2510,2646,2782,2952,3071,3190,3360,3547,3581,3666,3717,3836,3972,4210,4295,4312,4771,4856,4907,4975,5145,5281,5400,5417,5502,5655,5757,5842,6012,6097,6131,6250,6522,6590,6641,6692,6726,6811,7117,7627,7712,7746,7780,8137,8222,8307] else
    if r=19 then [25,63,101,215,291,348,367,481,500,538,557,595,671,747,766,861,880,937,956,1013,1127,1165,1203,1222,1260,1298,1336,1488,1526,1602,1678,1792,1925,1963,2001,2096,2153,2191,2362,2400,2533,2590,2685,2723,2742,2761,2856,2951,3008,3255,3350,3407,3483,3673,3692,3730,3882,3996,4015,4091,4148,4186,4338,4395,4452,4547,4623,4661,4680,4718,4756,4813,4870,5117,5136,5155,5193,5288,5326,5383,5402,5478,5535,5687,5725,5782,5801,5858,5915,6181,6200,6276,6352,6523,6618,6656,6808,6846,6941,7055,7131,7150,7340,7378,7397,7416,7473,7530,7587,7663,7682,7777,7853,8043,8081,8176,8195,8271] else
    if r=23 then [61,245,360,406,452,682,705,866,1050,1280,1372,1441,1487,1832,1970,2016,2062,2177,2246,2545,2775,2821,3051,3097,3212,3281,3511,3580,3695,4017,4270,4546,4960,5052,5121,5512,5765,6087,6432,6685,6731,6800,7007,7697,7881] else
    if r=29 then [77,396,802,976,1092,1440,1585,1817,1875,2252,2281,2426,2455,2600,2832,3035,3905,4282,4311,4340,4456,4746,4862,5065,5442,6051,6341,6747,7095,7182,7327,7501,7675,7965,8110] else
    if r=31 then [103,165,258,382,475,661,692,971,1033,1095,1188,1281,1312,1405,1467,1622,1777,1932,2211,2335,2366,2831,3048,3203,3296,3420,3451,3885,3916,4133,4226,4505,4660,5156,5187,5435,5466,5745,5807,5900,6241,6272,6396,6458,6613,6706,6737,6768,6923,7047,7140,7481,7543,7605,7636,7822,7915,8008,8256] else
    if r=37 then [123,271,530,752,826,1011,1196,1270,1455,1566,1788,1862,1936,1973,2195,2380,2491,2861,2898,3231,3268,3675,3786,4267,4637,4785,4822,4933,5192,5673,5710,5747,6006,6228,6265,6487,6783,6857,6968,7116,7486,7523,7560,7671,7745,7930,8041,8300] else
    if r=41 then [27,560,642,970,1216,2282,2610,2651,2897,3266,3840,4127,4291,4455,4865,4906,4947,5767,6095,6956,6997,7161,7571,7612,7735,8145,8186] else
    if r=43 then [143,616,788,831,917,1046,1132,1218,1433,1992,2035,2293,2551,2637,3153,3497,3583,3626,3755,3927,4056,4185,4787,5002,5045,5088,5346,5690,6163,6507,6550,6765,7066,7367,7840,8098,8141] else
    if r=47 then [125,1112,2475,3086,3321,3932,4590,4731,5107,5530,6282,6611,6705,6940,7081,7175,7551,7692,8162] else
    if r=61 then [81,325,447,508,1118,1728,1911,1972,2216,2338,2582,3741,4290,4351,4473,4778,4900,5205,5327,5571,5876,6486,6852,6913,7096,7157,7462,7706,7950,8133] else
    if r=67 then [357,1027,1228,1630,1831,2233,3037,3238,3372,3640,4176,4511,4980,5248,5717,5851,5918,5985,6052,6186,6990,7325,7928,8196] else
    if r=73 then [243,973,1411,1557,1776,1995,2068,2287,2652,3090,3455,3528,3820,4477,5353,5645,7032,7616,7762,8200,8273] else
    [])
  let mask : ℕ := 0x304b080a360c21638c0580485918c12403180c1511a4009aa32c640350848483201401102a018c14b10010861501683140c625871802a4104648401720091104400c2a0888323026409630a4224344829c0c08c0860005300e01982441481038813290a0040b004062b0460a14400483308841810068005704880a52d509a408801730604996c200010a00108443520442808b3040d41822709805800a391ec5888021d480148c23c26281011200b190090a8844040971c89690423900e3290d0a00c029602a8a86086000064511ae22108104c3421066282a004280a14621401524cc320881b0c00b4a25186449140005201814b0204243086098e0124242084c3102f50d83201c9410814a0c2124cc2b46201c09580c22a58459004238415082051c46300a86a1c008060111074854b010e118c004098c204881018a02906080a0734a04052231c242ad801304318120481692204d50906509a0685022a4200914428462430c843806089843a8851b488190a4221c8404c0091000858a30806291400184700968738816b0005802d504c2305e013144408a20382d28d0c780046284129081000a14ad02010c1608224852e1844830007428c64b1a270cec510424982052009200ab5884322482330ac190202050310943100ed0800269ca003805234001948300048121620884428981038855252c219090ac44135891002628049604c8698621100a2294b0348458020088494242c10002605257858b1816e5180722160634c85102008024489c62802d5908100402304484a40668487005002b0004b9a42a8e1300291286a01505521cf01068030c2099c900c2d2290a101046a8010b0a5420a243c824100561d226908208c8d1304b001c028de370c044196e204034810c03008018400a440214c51b84a01d047a507105845a1a12a8215188822528589a97244c121a21084749c83220a002d0c19087020461858c01920604227102413d483080e02d8b224240a8254b96913809094242098248c4a19084410e42256b40c8508444608a04a08523022421a741862110411a40a589083a80c2118e02905624c93004d71c621952c20545080c0511c20b48223c082a54011822388c02116a1a0454b0aa0184868c60491a23a8420944c42145218801242c4210648ca858d0d125ad00820234e0720c102c666898708586224891b9436248b00ca8511666152b0050c190a603800434cb424a55094819125500ce1210052863408a1614846b44a1990148c4f304625a0a50b8c2010815ac287058f205c3221ee008810194a03c482b96460425621803a4e343883200ca114a91312c18c822a9462110e590e62ad68710252bc2c50d8142d4909042190e24b9ea110692184078c274a489391845b82403c2173c8c70d4a681ae624033a165091c66b562128cc6896e494af18c8a3354e598e16b4ea72000
  let divs : ℕ := 0x797056b11000b05000d0000051d072900051f352f07054f00130005076d0000050000074705110b000005df135300050d070b000500001107050000000b0507000065052b59071d05000d00000517431f3b050b07003d050011c50705000b00000507000d1305000007110500006b1f050d2f000b0500071300051117350705531d00000507890000050b0d079d054900004305250bbf0005000700b50513000b070500000d00050700170b051f1107a7050d29004f0500002500050007000d050b00000705003b000005070b000005110007530543710b170500002900050007110b0500ad0d070500131f000507172b00050d00078b050b4700000513002f0d053b074f29050061000705650d0b8905071d001105d300070b052b35170005004900130511070d25059d000007050b0000b305077f110005000b0700050000470d05006b0b2b051f073d1705250d000705c74f00bf050711000005132f0700050017006d050b1f0d11050007000005000b2507050d00003b0507000b00056729070d0500001d0b050000112f0500071700050000130705890000000507430000054f1d071f05170b0d00050011006b0500070b7f050d007107051325000b050700000d0500970700056195530005110d6d29050b076500050000000705000b11130507c5b3670500d3070005833b0035052b00130b050d07001d054900a707053d11170d0507130000050b8b070005000d001105470b1d00051307002b0553000b0705113500000507000d0b0500000717057f1d1100050d000065050007ad13050bc10007050017000005070b0000051d0d07000500110b000559479700059507000b05001343070500000d000507830053050025072f050b003d00051f00000005a3076b0d05000011070517490b0005070d0000058bb3070b05001f2b130500004717052f071dc5056d110d07050b001300050700003d050d0b071105250000000535130b0d052b070000051100000705bf0d2f000507003b1f05004f07c7051d002500050b00174705ad070d0005290b830705000000350507000b130517110700056500000b0500710059050007131105000d0007051f29671d05072b490005111307a305000b0000054f170d43053d070b0005131f1d07050d00000b0507002900050000070d05b3a70061053b000025050b071f0005006b170705000b002f0507005911054965072905c53d0d000517002b0b0511070000050d000007056713006d050700110d050b0007d3052fbf000005130b35ad050007259d052b170b07050000c7000507113d0b05617f0749051f0043000500000011050d072f00050b00c1070500a31d0d05070b130005001f070005000d0b000500001100050007000b05171d000705000071000507000da705132b0700050b490017050d113b35051d07470005000000070500000b11050717000005590d070b05002f950005110000b505000700000500001307050b000d650507358b29059d0b071d050d1317000589ad0b000500072b0d051f67bf07051311250005070d1d0005716d0700053d530011050b4f0000050007001705000b0d0705111d00130507000b43050d00070005c117110b052900130d0500070000051d00000705a70d6b00050713352b050000070005000b2f1f057f0000b30513070b00054f970007050000000b05078b0025050000075905112b890d0500610000050b079d1305470d110705000b00170507000000051f00073b05000000000500000d0b05000700000565110007050d00432905071d5335050b00070d051300000005000b003d05000767490511470b07051d0017000507007f0b050000076105c7000d130500000000051707a700050b000007059500130005070b970d05001107170529250b0005530d001d050007b30b052f494707050017000005076b0000051100072b050b591d250500298300050d071100050043000705b5000b0d0507002f1305001d070b053b0dad0005251f4f6d05000713000500000007050b0000000507000d1105000b07000500001f00050d000b17051107004305133d00070559000000050700116b05350d071f0500000097050b000067050007001d05000b61070500000d000507110b000500530783050dc1130b05000017110543076d0d0500b30007050013000005070d712f051700070005000b006505130011000500070b250500000d0705471f000b0507b50000050d35073d05ad293b2b052f11430d050b0700000525001f0705000b0011050700138905000007000500000095051100290b0500070d1f05006d1707050047115905073b0049050ba70700057100000d05170b00000500071d2905000d0b07050011537f050700000b05000007130500610011051f1d0d0005000700c7050b171307050d25470005070b2b00050049070d051d130b0005002f594f050007000b05350000070513008b2505070017000565a307ad050b110d0005003d00710500079500050d0000070500000b13050700000d050029070b051100671705000d132b057f0700000500001107050b0000a7050713253b052f0b0700050000290005c5000b00050d0700530500110007051f00000d0507650000054300071105000d1700050b002f29050007001305110b3b0705618b893d05074f0b00050025070005676bc10b050d8300000559071f1705001300070500950000050753431d05000d072505130b00b505493b001f0500070b1105000035070529000d0b050700006d05112f0700050d000013052b000000050b07110d05a71d000705000b130005070d9d00053b000767051700256b053d13000b051d07002b0500000d07058b000017050700bf11050b1f0700050000000005000b000d05110700000500000b07052f0d0000050700110b05953d071d0500000029050025a3000500070d59050b00530705c100171f05070b1d0005001307000500350b0d056b000011051707000b05130d000705001d3d0005070000470500000717050b002b000500000d000525070000051d890007050d170b830507000000055361070b05006d13000500110000052b07253d0543000007050b1300110507004f0005000b07000500000d1d0511000bbf0500070000050d00490705173b1197050700290d05a300072f050000001f050b0d0013056507430005000b0007053511006105071d0b00054717072905004f000b056d000000050d07008905b5000007051100000d05079d677f051300070005000b113505000017000500070b7105000000070525532f0b05071f0d0005174707130559110000050d652b1d050b070095056100130705000b1f49050700000005000d07000511131d00050017000b0500070000052b2911070513000d3b0507000000050b1d0700050db3000005830b00000589073d0d057f110b07050071291305070d000b05000007110500006543051700139d051f073b00050b000d070500b5352f05070b0017050d2b07470500000b3d05001f000d051307530b050017000705000d9567050700004f0525110700050b3b1f590535001d000597070d1105000000070500000b000507001700051183070b05001d7f0d0529a38900050007110005170d0007050b0000350507000000051d0b07000513004f1705b3000b0005000700000500006d07050d6759ad0507170011050000070d0547250013050b3500000511070000056b0b290705001f13000507610b2b050095070005492f0d0b05001300000500071d00050d001f070500978329050711000d050000070005000b003b05250d00110500070b17058b00000705006d000b05074300130500000700051d173d490500001100050b0713000500536b07054f0b000d0507003b00050013070005290d4700051f119d0b05710717000513002b070500ad00110507000d3d050b00070005171f2f00050d0b000005a707008305003b0b070500001117050700000b05000d07b5050089134705000000350561072925050b0000070543110d0005070b001f050000072b050d000b110513000000050007000b052500a307051100170005070d00000500000700050b00114f05002b531305170700000567000d07051f000b00050700131d050d00070b050011612f050000000d05000749b305001f6507050b0d1d00050700005905130b078905113da7000547000b970500070d8b052f1d11070553252b0005077135000500000713050029000d050b00001f051d07006705490b130705170000250507000b00052b000711050013000b05a3470d1705350759650511000007050d4f006b0507000000058317070d051f0b002b05009d00000500070b290500000007050000000b0507001d3505891107000500000d000500001343050b078b11050d2fad0705000b00000507131f0d05115907000500006d0005000d000b0513071100051d000007053b49001f050700002f050b250700050000000005430b7f47050d0700130500000b07050083000d0507002b0b0500290725053d0d001d052f0071000511070061050b131707050000009d05070b0d0005000007000513000b00050d6d0000050007350b0500002f0705000000000507116b1705970d073b050b0025130500001f11050007004f05ad170007051da70b000507004900053500070b050d00531f0561131100054707830d05712b3d07050b003b0005070d170005000b070005006500000500110b1d056d0700350517a30d070529004f110507000013050d4307000500001d17050b95000d058b07130005530b000705000d11000507170b000500130700050000000b05679700000525070d0005137f00070500111f710507000043052f4f0749053b0b170d052b0000000500070ba705000d0007051100000b050700005305006b070005000011290500000d00050b0700170500000007050d0b00000507000000050000070d05001100670513001d0b051f070047059525000705002b9d000507000065050b71070005111d0d7f05000b0013050007173b050d3d0b070500594300050700130b051d2f076b0517001f0005000d00000500070000050b110007052529001705070b000005130007110500670b0005a7003d2f050d07000b0511000007050000250d05070029000500000713050b0d0000055900498b052b071d000547351307052f000b4f05073b0d00050011070b056b130000050d1d006105170700110500430007050b1f0000050725009705110b0717051d0000000500000b000549071100053b471f070565170d1305072b00250500000700050d000000050b001300052907710d05890b3507050000001d05070d0b1105250007000561006b0b0500008b000511077f49053d290d0705172f00000507001100050d00079505350b0000051f4f2b0d0543070b1305a365000705000d290b050711003b050017072f05001f0000051d3d0011050b070d00052b13000705710b00530507006129056d000700051325000d050000110b052f078900054f0d3b07050000002b050700591d050b000700050035001305000b0d0005000765000500000b07050d001311050700000b05002b070d050053830005111395000500070000050b1d0007051f00113d05070b007105000007000500000b9d05006b2500051d07000b050d1f17070547114900050700000d053b000700050b43351105170d00650500071300050000290705117f0b000507000017050013070b0500001100058b00001f050d0700000513170007050b47000d0507001d8305590b074305000d006d053d000b6b0500070025050095000705001d00000507670d2b05000007000511001335050b004f3b050007000005170b1107059d1347000507970b4905430d070005292b000b051389007f0500072f0005001125070500350d000507171f000500000711050d0b001d0553296d13056b070b0d05114f00070500003d0b05070d1300050049070005650017000500000000050b0729000500000d0705000b000005071d0000050d11075905002f0000050000000b0500070011051f000007051d0d35250507000000050b000713050017978905000b0000053b070d2f0500000b070500006700050700000b050065072b050013000d0535001f1d0583071700050b0d5907051343610005070b251105295307000517000b1f05002b0d00051107000b0500000007050d0000130507001100053d1d070d050b292f0005000013000500070000056d007f070567000b3b0507116500051f25070b0589590d0005493529110513070097050d000007050b3d170005071f000d05000b07250500838b0005000d0b000517073b1305430000070500001f0005072f4700052b0007170525000000050b111d49050d073d0005000b4f07055917530d0507000b00050000077105130d250b05116135950500074300050000000705000011000507000d47051d00070005000b0013050d000000051f070b00052f000007051711130b05074f830005000d070005538b00110500130017050b070000050067000705110b0d6d0507002f000500170761050d001100050071000b0500071d0d0500000007050000000005070d2b13050b00071f054f11000005000b172905250713530500000b07053d000059050735000b050d130700051100003b050000000d0500072500050b2f1107056b0d000005070b6d000500000700058b000b43050017002b0500070d0b050011000705291f001d0507533b2f0500470711050b00130d0500005900050007007f05110d17070549130b000507293500050000070b0543003d000513000d00050007671f05003b6107050b006b00050789001705000b070d0500000000051d000b1305350700110500172f070525007149050759133d05110007000500000d29050b0000000500071100050d0b000705000025000507000b0d0513000747057f1f000b052b0d6500056707000005170053070500001d0005074900110500000713056d0b001705002f0000050d070b2b05291d1307050000000b050717111f057100070005830d00000500000000050b070000050000000705130b00000507110d25055300078b0500611765050d00000b05000700000500000007051f007f1305076b2900050b0d071d05473d000005000b1100054f07351705001f0b070500000d430507131d0b0500000729050d172b710500112f530513071f0d050b00000705891d001105070b3d6105353b07000500470b00051167001f052b07170b051d000d070543001100050700006b050d000700050b250000050000000d05290700350500130007053b0d0b17050700000005002f070b051300471105000000000500070d000500294307050b00000005072b004f05650b0700050000110d0525000b2f050007000005000d8307050000130005071d1f00056b0007000500110047050b130d000517076d0005000b0007050d00001f0507000b2905007f070d0511004f0b0500492b000500076100050059110705001700000507650013050000070005000b0d00050000001d0500070b00050d1100070500003b0b05073d000d05001307110500001d0005290d0083050b07002505116d000705170b002b050700000005001d070005590000000547001f0b050d0700000525003d0705002f650d0507007100050b11073505670d131f05000b000005000749110500000b07054f1300000507000d0b051100072f053b000000050d47173d050007111d050b350007056d00002905070b000005170d07000500000b530500001d13052f072b0b05490000070500250d0005071f13110500000767050b1d4300057f174700051107000d0500000007052b000b2505070d1100051300070b05296b00590500000000050007003b0500530d07050b000061050711002b050d0b0713050000004f0517290b0d0500070000050000130705000d0000050700251705006707000535133b00050b001171051f070d0005000b000705134959000507000b000500430700050000000b05001100000500074f0005610d0007050000001105073b176d0500250700051d0b1f000511000d000565070b000517002b07050d00110b0507130043050000070d052f3500170500595300050b070000053b71000705000b001d0507170000052900073d0525000d11056b00610b0500072f13050d001d070511000000050700490d050b00072b050029110005000b000005000700000500130b0705531f0000050700670b054f0007000513113500051d2b2900050d070017050b001f07050000430d05070b003b054900070005110d0b130500256b00050007470b053d00110705350013000507000d1d0500000753050b6d6500050d130025050007172f0500113b070500000b00050700000005000d070b0517000035051f3d0000052507004705111d0007050b000d170507610013052b0b0700050d1f000005003b0b00051d07130d0500430007050035000005070d005905001107650500492f2b050b000000050007001105130b0d0705000017670507000b1f050d00071d050000290b050000000d0517071143050025000705000d4f3d0507001d00050000071705000b130005710000290500070b000547000007051f13350b05072f00110500000700050000000d0513000000050b070000051d0d000705250b0000050700110005004f0700050000532f0535000d0b0561071f000500470007050d0025000507111300050b59070d052b00001d053d0b4311050007006b052f000b070500000035050729000b05131707000500000d00054f00112b054907006d050b004707050000000005070b2f0d05003d0713051f000b0005000d1700050007000b05592b1307051d3b0011050700002505171f0700050b1300290511000000050d070049056b0000070513650b0d0507001f53052500070b05000d0000050017001d053b07000005002f6707050b1100130507000d0005000b07000500001d11050d000b00050007003d0529491707051100004f050713002f05000d07430500001100050b5300000513070000051f0b65070500290d000507000b170500000700050d11000b052f000000050007000d0567170007054761003b05070d2900054300070005110b00250500001f350500070b1d0500130d0705002b000b0507001700050d000729051300001f0525001d0d050b073b65051711000705000b49000507354300050000071105001d591305004f250b0500070d61051100000705003d13000507170000050b00070005003b2b0d05000b0000052907000005000d0b07050000470005071f000b050011070005000017000500000d00052b073d11050b290007050d591f0005070b3513051100070d0500000b000561000000055307110b050000000705004329470507000049052f130700050b170d3d05001d00000535070000050d0000070500000b0005072b000d050000070b051d00000005590d2f0005110717000500002507050b000053050700113505000b0700051700133b05001f0b00050d0700000500000007050013000d0507110000050000074f05000d1f00050b002b11050007000005430b1d07053d2500000507000b0005002f071f050053000b050d0011130500070000052b0000070500001725050700130005000d070005000b0000051d114f2f0517070b0005003b29070500000d0b05074700000513000717050d0049000511000059050b07350d0500000007052f0b112905070d251d05002b07130500003d00053b00000b050007000005004f0d070500111d000507004700050b000700050013001105490b000d050007001f05001d0b0705110d0000050700530b050025070005290011000500430017051d070d35050b000007050000001305070b004705001707250500110b0d051f291349050007000b05000d0007052b2f00000507130000050035071d050b1f00430553000d0005130729000500001107050d000b000507001d2b051700070b05000025000500003b00053d0700130500110007050b1d0000050700001f05000b071105432b0d000500170b00052f070000050d1300070500000000050700000d05473b070005133d0000050b0d004f050007000005000b1707051f002f000507000b000529110700050000000b0517000025050d07001105351f2b07053b00130d0507003d17051147070005000b000005001300000525070b000500174907050000000b05071d0d0005000007350500000000050d00291f050b0725000500000007051d0b0000050700171105000d072b0500000000050000000b051107132905173500070549000d2f0507431100050b13073b050d00001705000b001d050007000d0513250b07050000000005070d000b05001f0747052f001d0005000000110500070000050b000d070500003b4305070b1f00050d1d0700053d000b00050000110d0500072f0b050000350705250d2b1f05070000000500290700050b00000005131100000500070d1705000000070543000b1105073d0000052b00070b053517290d0511000013050007001d051f0d0007050b001100050700130005000b0700053b2f002b0500000b2905000717000500003d07050d1100000507250000051300070d05171d0011050b001f00050007002f05000b000705110000170507000b25051d0007130500350d0b050000003d0500070000050d0013070529000000050700000d052500070005000b000005000d00000500070b3b0500000007051300170b0507292b00051f0007000511002f000500000000050b071d00050000110705000b000d05071f00000500000717052b0d350005001d130b050007000005001100070500171f000507130d00050b000711051d250029050d0b002b05130700000511000b07053500000005072f000b05000d0700050000002505000000000500070013050b2b00070517000d1d05070b00000500110700050d000b2f0525000017051f07000b0529131d07050000000005070d00000511170700050b00000005001f25000500071100052f000d070500290b000507000000050d00070b0500001f13051d00170d05000700000500000007050b0d1300050700291105170b071f0500000000052b130b000511070d0005000000070500000000050700111d0500000729050000000d050b170000050007002505000b00070500001d000507110b130500000700050000000b0500000d11050007130005251d1707050d1f00000507000000050013070d05000b00000517001100051d070b000513001f07050000000b050700001705000007000500000d000500110000050b07001f050d17000705000b0011050700000d050000071d050000130005110d000b0500070000050000000705001311000507001700050b000700050000000005130b0000050d0700000517000b07050011000d050700000b050000070005000d001105000000130500070000050b000007051100000005070b0d0005000007000500000b00050d000000050007000b0500000007050000000000000000000000000000
  let witness (i : ℕ) := (divs >>> (8*i)) % 256
  exact checked_window F D mask witness U V (by decide +kernel) (by decide +kernel) (by decide +kernel)
end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset
/- Finite arithmetic for the nineteen small odd primes. A subset of the
nine possible simple primes fixes the compulsory earlier donors. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
theorem numerical_data :
    let F := ([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] : List ℕ)
    let E := ([7,13,19,31,37,43,61,67,73] : List ℕ)
    let U := (fun r : ℕ => if r=0 then 129359861 else if r=5 then 69036901 else if r=7 then 73271335 else if r=11 then 14789957 else if r=13 then 28569643 else if r=17 then 10624869 else if r=19 then 18760825 else if r=23 then 6551630 else if r=29 then 3836951 else if r=31 then 6194351 else if r=37 then 3947995 else if r=41 then 7264686 else if r=43 then 2981085 else if r=47 then 1661157 else if r=61 then 3850624 else if r=67 then 1152185 else if r=73 then 1453907 else 0)
    let V := (fun r : ℕ => if r=0 then 7854015 else if r=5 then 12638227 else if r=7 then 10289278 else if r=11 then 4129377 else if r=13 then 9688737 else if r=17 then 3670036 else if r=19 then 6602516 else if r=23 then 2704795 else if r=29 then 2139827 else if r=31 then 1595508 else if r=37 then 1333179 else if r=41 then 6114969 else if r=43 then 1144144 else if r=47 then 1311557 else if r=61 then 2033388 else if r=67 then 446635 else if r=73 then 665400 else 0)
    let C := (fun r j : ℕ => if j=0 then 0 else let m := r^j; 1000000000*(2*(m+1)^2-m)/(2*m*(m+1)^2)+1)
    let hits := (fun (A : List ℕ) (r : ℕ) => (A.filter (fun q => (q+1)%r==0)).length)
    let cap := (fun (A : List ℕ) (r : ℕ) =>
      let k := hits A r
      let w := fun j => C r j + min (U r) ((j-k)*V r)
      if r ∈ A then w 1 else max (C r 8+U r) (((List.range 8).map
        (fun j => if j != 1 && k ≤ j && (r%3 != 2 || j%2==0) then w j else 0)).foldr max 0))
    let trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
    (F.Nodup ∧ E.Nodup) ∧
    (∀ r ∈ F.toFinset,r.Prime ∧ 5≤r ∧ r≤73) ∧
    (∀ r ∈ E,r ∈ F.toFinset) ∧
    (∀ r : Fin 74, r.val.Prime → r.val≠2 → r.val≠3 → r.val∈F.toFinset) ∧
    (∀ r ∈ F.toFinset,r%6=1 → r∈E) ∧
    (∀ r ∈ F.toFinset, ∀ j, 0<j → j≤8 → 2*1000000000^2≤r^j*(2*1000000000*C r j+(C r j)^2)) ∧
    ((List.range' 74 (1000-74)).map (fun p =>
        if trial.all (fun d => d ≤ 1 || p==d || p % d != 0) then 1000000000/(p*p)+1 else 0)).sum + (1000000000/999+1) ≤ 3230641 ∧
    ∀ A ∈ E.sublists, (∀ r ∈ A,hits A r ≤ 1) →
      40005815+3230641+U 0+(F.map (cap A)).sum ≤ 691113904 := by
  intro F E U V C hits cap trial
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, ?_, ?_, by decide +kernel, ?_⟩
  · have all : F.all (fun r => r.Prime && 5≤r && r≤73) = true := by decide +kernel
    intro r hr
    have ok := List.all_eq_true.mp all r (List.mem_toFinset.mp hr)
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  · have all : E.all (fun r => decide (r∈F.toFinset)) = true := by decide +kernel
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)
  · have all : F.all (fun r => r%6 != 1 || decide (r∈E)) = true := by decide +kernel
    intro r hr one
    simpa [one] using (List.all_eq_true.mp all r (List.mem_toFinset.mp hr))
  · have all : F.all (fun r => (List.range' 1 8).all (fun j =>
        decide (2*1000000000^2≤r^j*(2*1000000000*C r j+(C r j)^2)))) = true := by decide +kernel
    intro r hr j low high
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all r (List.mem_toFinset.mp hr)) j
      (by simp [List.mem_range'_1];omega))
  · have all : E.sublists.all (fun A => !(A.all (fun r => hits A r ≤ 1)) ||
        (40005815+3230641+U 0+(F.map (cap A)).sum ≤ 691113904)) = true := by decide +kernel
    intro A ha valid
    have v : A.all (fun r => hits A r ≤ 1) = true := List.all_eq_true.mpr (fun r hr => decide_eq_true (valid r hr))
    simpa [v] using (List.all_eq_true.mp all A ha)
end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (small_two_exponent)

/- A unitary perfect number coprime to three has at least 2102 distinct
odd primes occurring exactly once in its factorization. -/
set_option maxHeartbeats 4000000 in
theorem many_three_free_simple {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hn : ¬3 ∣ n) :
    2102 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p=1)).card := by
  classical
  by_contra small
  let F := ([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] : List ℕ)
  let E := ([7,13,19,31,37,43,61,67,73] : List ℕ)
  let U := (fun r : ℕ => if r=0 then 129359861 else if r=5 then 69036901 else if r=7 then 73271335 else if r=11 then 14789957 else if r=13 then 28569643 else if r=17 then 10624869 else if r=19 then 18760825 else if r=23 then 6551630 else if r=29 then 3836951 else if r=31 then 6194351 else if r=37 then 3947995 else if r=41 then 7264686 else if r=43 then 2981085 else if r=47 then 1661157 else if r=61 then 3850624 else if r=67 then 1152185 else if r=73 then 1453907 else 0)
  let V := (fun r : ℕ => if r=0 then 7854015 else if r=5 then 12638227 else if r=7 then 10289278 else if r=11 then 4129377 else if r=13 then 9688737 else if r=17 then 3670036 else if r=19 then 6602516 else if r=23 then 2704795 else if r=29 then 2139827 else if r=31 then 1595508 else if r=37 then 1333179 else if r=41 then 6114969 else if r=43 then 1144144 else if r=47 then 1311557 else if r=61 then 2033388 else if r=67 then 446635 else if r=73 then 665400 else 0)
  let C := (fun r j : ℕ => if j=0 then 0 else let m := r^j; 1000000000*(2*(m+1)^2-m)/(2*m*(m+1)^2)+1)
  let hits := (fun (A : List ℕ) (r : ℕ) => (A.filter (fun q => (q+1)%r==0)).length)
  let cap := (fun (A : List ℕ) (r : ℕ) =>
      let k := hits A r
      let w := fun j => C r j + min (U r) ((j-k)*V r)
      if r ∈ A then w 1 else max (C r 8+U r) (((List.range 8).map
        (fun j => if j != 1 && k ≤ j && (r%3 != 2 || j%2==0) then w j else 0)).foldr max 0))
  let trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
  obtain ⟨⟨fnod,enod⟩,pr,ef,allf,alle,test,squares,states⟩ := numerical_data
  obtain ⟨G,cover,shift,total,big⟩ := window_data
  let O := n.primeFactors.erase 2
  let L := O \ F.toFinset
  let S := L.filter (fun p => n.factorization p=1)
  let R := L.filter (fun p => ¬n.factorization p=1)
  let A := E.filter (fun p => decide (n.factorization p=1))
  have am (p : ℕ) : p∈A ↔ p∈E ∧ n.factorization p=1 := by simp [A]
  have pm (p : ℕ) (one : n.factorization p=1) : p∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,one];decide
  have sA (p : ℕ) (hp : p∈A.toFinset) : p∈n.primeFactors ∧ n.factorization p=1 := by
    have one := (am p).mp (List.mem_toFinset.mp hp)
    exact ⟨pm p one.2,one.2⟩
  have sS (p : ℕ) (hp : p∈S) : p∈n.primeFactors ∧ n.factorization p=1 := by
    obtain ⟨pl,e⟩ := mem_filter.mp hp
    exact ⟨(mem_erase.mp (mem_sdiff.mp pl).1).2,e⟩
  have high (p : ℕ) (hp : p∈L) : 73<p := by
    obtain ⟨po,pf⟩ := mem_sdiff.mp hp
    obtain ⟨ne,pn⟩ := mem_erase.mp po
    have n3 : p≠3 := by intro eq;exact hn (eq ▸ Nat.dvd_of_mem_primeFactors pn)
    by_contra sm
    exact pf (allf ⟨p,by omega⟩ (Nat.prime_of_mem_primeFactors pn) ne n3)
  have discr : Disjoint A.toFinset S := disjoint_left.mpr (by
    intro q qa qs
    exact (mem_sdiff.mp (mem_filter.mp qs).1).2 (ef q ((am q).mp (List.mem_toFinset.mp qa)).1))
  have an : A.Nodup := enod.filter _
  have hit_card (r : ℕ) : hits A r=(A.toFinset.filter (fun q => r ∣ q+1)).card := hit_to_card _ an _
  have hit_le (r : ℕ) (hr : r∈F.toFinset) : hits A r≤n.factorization r := by
    rw [hit_card]
    apply donor_budget h r (pr r hr).1 (by have d := (pr r hr).2.1;omega)
    intro q hq
    obtain ⟨qa,div⟩ := mem_filter.mp hq
    exact ⟨(sA q qa).1,(sA q qa).2,div⟩
  have g := grouped_charge h discr sA sS (F:=F.toFinset)
    (fun r hr => ⟨(pr r hr).1,(by have d := (pr r hr).2.1;omega)⟩)
    1000000000 50000 (by decide) G U V (by
      intro p hp lb
      have po := (mem_sdiff.mp (mem_filter.mp hp).1).1
      exact cover p (Nat.prime_of_mem_primeFactors (sS p hp).1) (three_free_simple h hn po (sS p hp).2)
        (high p (mem_filter.mp hp).1) lb)
    (fun r hr => shift r hr (pr r hr).1.ne_zero) total big
  have gs : (∑ q∈S,(1000000000/q+1)) ≤ S.card*20001 + U 0 +
      ∑ r ∈ F.toFinset, min (U r) ((n.factorization r-hits A r)*V r) := by
    simpa only [hit_card] using g
  have loc (r : ℕ) (hr : r∈F.toFinset) :
      C r (min (n.factorization r) 8) + min (U r) ((n.factorization r - hits A r)*V r) ≤ cap A r := by
    apply local_cap
    · constructor
      · exact fun ra => ((am r).mp ra).2
      · intro one
        have oddmem : r ∈ O := mem_erase.mpr ⟨by have d := (pr r hr).2.1;omega,pm r one⟩
        exact (am r).mpr ⟨alle r hr (three_free_simple h hn oddmem one),one⟩
    · intro mod
      by_cases rn : r∈n.primeFactors
      · exact three_free_parity h hn rn mod
      · have z : n.factorization r=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [z]
    · exact hit_le r hr
  have joint := sum_le_sum loc
  rw [sum_add_distrib] at joint
  have states' : 40005815+3230641+U 0+(∑ r∈F.toFinset,cap A r) ≤ 691113904 := by
    rw [List.sum_toFinset _ fnod]
    apply states A (List.mem_sublists.mpr (List.filter_sublist))
    intro r hr
    have ra := (am r).mp hr
    have g' := hit_le r (ef r ra.1)
    rwa [ra.2] at g'
  have a5 : 5≤n.factorization 2 := by
    by_contra low
    rcases small_two_exponent h (by omega) with eq|eq|eq <;> subst n <;> exact hn (by decide)
  have tail := square_window (R:=R) (T:=73) (M:=1000000000) (B:=3230641) (by decide)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2,
      high p (mem_filter.mp hp).1⟩) trial squares
  have balance := component_budget (B:=3230641) h (by omega) (by decide : 0<1000000000) F.toFinset C test tail
  have sized : (1000000000/2^n.factorization 2 +1)+S.card*20001 ≤ 42025916 := by
    by_cases a18 : 18 ≤ n.factorization 2
    · have d := Nat.div_le_div_left (a:=1000000000)
          (Nat.pow_le_pow_right (by decide : 0 < 2) a18) (by decide : 0<2^18)
      have sub : S ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p=1) := by
        intro p hp
        exact mem_filter.mpr ⟨(sS p hp).1,(mem_erase.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1,(sS p hp).2⟩
      have sz := card_le_card sub
      omega
    · have d := Nat.div_le_div_left (a:=1000000000) (Nat.pow_le_pow_right (by decide : 0<2) a5) (by decide : 0<2^5)
      have sz := card_le_card (show S ⊆ O from (filter_subset _ _).trans sdiff_subset)
      have count := odd_card_le h
      change O.card ≤ n.factorization 2+1 at count
      omega
  have budget : (1000000000/2^n.factorization 2+1) + (∑ p ∈ F.toFinset,C p (min (n.factorization p) 8)) +
      (∑ q ∈ S,(1000000000/q+1)) + 3230641 ≤ 693134005 := by omega
  have ans : Real.log 2 ≤ (693134005:ℝ)/1000000000 :=
    balance.trans (div_le_div_of_nonneg_right (by exact_mod_cast budget) (by norm_num))
  linarith [Real.log_two_gt_d9]

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

theorem ordered_indices : ∀ D : List ℕ, (D.zipWith (fun a b => decide (a < b)) D.tail).all id = true →
    D.IsChain (·<·)
  | [] => by simp
  | [a] => by simp
  | a::b::t => by
    intro h
    have hh : a < b ∧ ((b::t).zipWith (fun a b => decide (a < b)) t).all id = true := by
      simpa only [List.tail_cons,List.zipWith_cons_cons,List.all_cons,id_eq,Bool.and_eq_true,decide_eq_true_eq] using h
    exact List.isChain_cons_cons.mpr ⟨hh.1,ordered_indices (b::t) hh.2⟩

theorem prefix_certificate (D trial : List ℕ) (mask : ℕ)
    (sorted : (D.zipWith (fun a b => decide (a<b)) D.tail).all id = true)
    (size : D.length = 2102)
    (bitmap : (D.map (fun i=>2^i)).foldr (· ||| ·) 0 = mask)
    (upper : D.all (fun i => 6*i+1 ≤ 40213) = true)
    (lower : 10^9286 < 2^2101*((D.map (fun i => 6*i+1)).prod))
    (sieve : (List.range 6703).all (fun i => let q:=6*i+1
      (q≤1) || mask.testBit i || !(trial.all (fun d => d ≤ 1 || q==d || q % d != 0)))=true) :
    ∃ Q : Finset ℕ, Q.card=2102 ∧ (∀ q∈Q,q≤40213) ∧
      (∀ p:ℕ,p.Prime → p%6=1 → p≤40213 → p∈Q) ∧ 10^9286 < 2^2101*∏ q∈Q,q := by
  let l := D.map (fun i=>6*i+1)
  have nd : D.Nodup := (List.isChain_iff_pairwise.mp (ordered_indices D sorted)).imp (fun h => ne_of_lt h)
  have inj : Function.Injective (fun i : ℕ => 6*i+1) := by intro x y eq; change 6*x+1=6*y+1 at eq;omega
  have nl : l.Nodup := nd.map inj
  refine ⟨l.toFinset,(List.toFinset_card_of_nodup nl).trans (by simpa [l] using size),?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact of_decide_eq_true (List.all_eq_true.mp upper i hi)
  · intro p pr mod hi
    let i := p/6
    have eq : 6*i+1=p := by dsimp [i];omega
    have check := List.all_eq_true.mp sieve i (List.mem_range.mpr (by dsimp [i];omega))
    have prime := prime_passes trial pr
    have bit : mask.testBit i = true := by
      simpa only [eq,show ¬p≤1 from not_le.mpr pr.one_lt,decide_false,Bool.false_or,prime,Bool.not_true,Bool.or_false] using check
    rw [← bitmap] at bit
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,(mask_membership D i).mp bit,eq⟩)
  · rw [List.prod_toFinset _ nl]; change 10^9286 < 2^2101*(l.map id).prod;rw [List.map_id];exact lower

/-- Replacing missing prefix terms by primes above the cutoff can only
increase the product. The sets may have different cardinalities. -/
theorem prefix_product {S Q : Finset ℕ} {k : ℕ} (kp : 0 < k) (size : Q.card ≤ S.card)
    (qsmall : ∀ q∈Q,q≤k) (slarge : ∀ s∈S,s≤k → s∈Q) :
    (∏ q∈Q,q) ≤ ∏ s∈S,s := by
  classical
  let I := Q ∩ S
  have iq : I ⊆ Q := inter_subset_left
  have is : I ⊆ S := inter_subset_right
  have count := Nat.sub_le_sub_right size I.card
  rw [← card_sdiff_of_subset iq,← card_sdiff_of_subset is] at count
  have bound : (∏ q ∈ Q \ I,q) ≤ ∏ s ∈ S \ I,s := by
    calc
      _ ≤ ∏ _ ∈ Q \ I,k := prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => qsmall q (mem_sdiff.mp hq).1)
      _ = k^(Q \ I).card := by simp
      _ ≤ k^(S \ I).card := Nat.pow_le_pow_right kp count
      _ = ∏ _ ∈ S \ I,k := by simp
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have ⟨ps,ni⟩ := mem_sdiff.mp hp
        by_contra bad
        exact ni (mem_inter.mpr ⟨slarge p ps (by omega),ps⟩)
  rw [← Finset.prod_sdiff (f:=fun p : ℕ=>p) iq,← Finset.prod_sdiff (f:=fun p : ℕ=>p) is]
  exact Nat.mul_le_mul_right _ bound

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset
/- The threshold 40213 is the 2102nd prime congruent to one modulo six.
Every smaller omitted index fails trial division. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 60000000 in
theorem size_prefix : ∃ Q : Finset ℕ, Q.card=2102 ∧ (∀ q∈Q,q≤40213) ∧
      (∀ p:ℕ,p.Prime → p%6=1 → p≤40213 → p∈Q) ∧ 10^9286 < 2^2101*∏ q∈Q,q := by
  let D : List ℕ := [1,2,3,5,6,7,10,11,12,13,16,17,18,21,23,25,26,27,30,32,33,35,37,38,40,45,46,47,51,52,55,56,58,61,62,63,66,68,70,72,73,76,77,81,83,87,90,91,95,96,100,101,102,103,105,107,110,112,115,118,121,122,123,125,126,128,131,135,137,138,142,143,146,147,151,153,156,161,165,166,168,170,172,173,175,177,178,181,182,186,187,188,192,195,200,202,205,206,208,213,215,216,217,220,221,230,233,237,238,241,242,243,245,247,248,255,257,258,261,263,266,268,270,271,276,277,278,282,283,287,290,291,292,293,296,297,298,300,305,310,311,312,313,322,325,331,332,333,335,336,338,342,347,348,352,355,356,357,360,363,367,370,373,375,378,380,381,382,385,390,391,395,396,397,398,406,411,412,417,420,423,425,426,432,436,441,443,445,446,447,448,451,452,453,455,458,461,465,466,467,472,475,476,481,486,492,495,500,503,506,508,510,511,513,518,520,527,528,530,531,536,538,542,543,545,550,551,552,553,555,557,560,562,565,572,576,577,578,583,585,586,588,590,591,593,595,597,601,602,605,606,607,612,615,616,618,621,622,623,628,632,637,641,642,646,648,651,653,655,657,661,667,670,671,675,676,682,683,685,688,692,693,696,700,703,705,707,710,712,716,721,723,726,727,737,740,741,747,751,752,753,758,760,761,765,766,767,770,773,775,776,777,787,788,793,797,798,800,802,805,810,817,818,822,825,826,828,831,832,833,835,837,843,846,850,851,852,853,861,863,866,868,871,872,880,887,891,901,902,903,905,906,907,908,913,917,920,921,926,927,928,930,937,940,941,942,943,947,948,950,956,957,958,963,965,970,971,973,975,976,978,980,987,992,1001,1006,1007,1011,1012,1013,1015,1020,1022,1025,1027,1033,1035,1036,1038,1041,1045,1046,1050,1056,1057,1060,1061,1062,1063,1066,1070,1071,1075,1078,1080,1088,1091,1092,1095,1096,1101,1103,1106,1110,1112,1113,1115,1117,1118,1122,1127,1130,1132,1137,1138,1140,1145,1147,1151,1158,1160,1161,1165,1166,1171,1173,1176,1178,1188,1193,1196,1201,1202,1203,1206,1207,1216,1218,1220,1222,1225,1228,1232,1235,1236,1243,1246,1248,1251,1256,1258,1260,1262,1265,1267,1270,1273,1278,1280,1281,1283,1286,1287,1290,1292,1293,1298,1311,1312,1313,1321,1322,1325,1327,1332,1335,1336,1342,1343,1348,1350,1360,1361,1363,1365,1368,1370,1372,1377,1378,1381,1382,1385,1386,1388,1392,1396,1398,1403,1405,1407,1410,1411,1420,1421,1423,1427,1430,1433,1437,1438,1440,1441,1446,1448,1451,1452,1453,1455,1456,1460,1463,1467,1470,1473,1477,1481,1482,1487,1488,1490,1495,1500,1501,1502,1507,1508,1511,1515,1517,1518,1521,1522,1525,1526,1530,1531,1533,1540,1546,1547,1553,1556,1557,1558,1565,1566,1567,1570,1572,1573,1577,1585,1591,1600,1602,1603,1605,1607,1608,1610,1613,1616,1620,1622,1623,1628,1630,1631,1635,1636,1638,1643,1645,1647,1650,1651,1655,1658,1661,1662,1668,1673,1678,1682,1683,1685,1690,1693,1696,1707,1711,1712,1717,1720,1722,1726,1728,1733,1738,1742,1743,1746,1750,1752,1755,1761,1766,1771,1773,1775,1776,1777,1781,1785,1787,1788,1792,1795,1798,1805,1806,1810,1811,1815,1817,1818,1823,1826,1831,1832,1841,1843,1845,1847,1852,1853,1855,1858,1860,1862,1866,1873,1875,1876,1881,1883,1885,1886,1888,1892,1897,1906,1907,1911,1915,1916,1917,1921,1925,1931,1932,1936,1946,1948,1950,1953,1955,1957,1963,1970,1971,1972,1973,1977,1981,1987,1990,1992,1993,1995,2001,2006,2007,2008,2012,2016,2018,2026,2027,2035,2040,2042,2046,2048,2050,2057,2062,2063,2065,2068,2070,2072,2075,2076,2081,2085,2086,2090,2091,2092,2096,2097,2098,2100,2102,2103,2106,2116,2117,2120,2123,2126,2127,2130,2133,2137,2138,2140,2142,2148,2151,2153,2161,2162,2163,2167,2168,2172,2177,2182,2183,2191,2193,2195,2196,2197,2203,2208,2211,2215,2216,2218,2221,2223,2230,2233,2235,2236,2240,2246,2252,2256,2261,2265,2266,2271,2272,2278,2280,2281,2282,2285,2287,2288,2293,2298,2301,2305,2312,2313,2317,2320,2322,2327,2333,2335,2338,2345,2347,2351,2357,2358,2362,2366,2370,2375,2380,2382,2387,2390,2391,2398,2400,2401,2403,2405,2406,2408,2410,2413,2417,2422,2425,2426,2427,2432,2438,2442,2447,2452,2455,2456,2461,2463,2466,2470,2471,2475,2478,2481,2487,2488,2491,2497,2502,2505,2510,2512,2515,2520,2523,2531,2532,2533,2536,2540,2543,2545,2546,2548,2551,2552,2553,2555,2558,2560,2562,2565,2571,2573,2575,2582,2585,2590,2593,2597,2600,2601,2603,2607,2608,2610,2611,2613,2621,2622,2623,2631,2636,2637,2643,2646,2648,2650,2651,2652,2653,2656,2662,2665,2672,2676,2677,2678,2681,2685,2690,2697,2698,2705,2708,2711,2712,2722,2723,2727,2728,2730,2735,2736,2741,2742,2746,2753,2760,2761,2762,2767,2772,2775,2776,2782,2783,2788,2790,2791,2793,2805,2807,2813,2817,2820,2821,2827,2830,2831,2832,2835,2838,2840,2841,2842,2846,2851,2856,2861,2865,2867,2868,2873,2876,2882,2883,2886,2890,2893,2896,2897,2898,2900,2903,2905,2907,2908,2911,2915,2916,2918,2923,2925,2928,2930,2933,2937,2943,2947,2951,2952,2956,2958,2960,2965,2971,2973,2975,2977,2980,2985,2987,2988,2993,2995,2996,2998,3002,3007,3008,3010,3016,3020,3021,3022,3028,3030,3033,3035,3036,3037,3038,3042,3048,3050,3051,3052,3061,3063,3066,3071,3072,3073,3075,3076,3080,3082,3086,3087,3090,3092,3097,3106,3110,3113,3115,3126,3131,3132,3143,3152,3153,3162,3163,3168,3175,3178,3180,3181,3190,3197,3201,3202,3203,3205,3206,3208,3211,3212,3218,3222,3230,3231,3236,3237,3238,3240,3241,3245,3246,3247,3248,3250,3251,3255,3257,3266,3267,3268,3280,3281,3283,3286,3292,3293,3296,3300,3302,3303,3307,3310,3311,3315,3321,3327,3332,3335,3337,3338,3341,3345,3348,3350,3351,3352,3357,3358,3360,3362,3372,3378,3381,3387,3390,3391,3392,3393,3398,3401,3405,3407,3413,3418,3420,3422,3425,3427,3432,3433,3435,3440,3451,3453,3455,3457,3458,3462,3468,3476,3481,3483,3488,3491,3493,3497,3500,3502,3503,3505,3510,3511,3520,3523,3526,3527,3528,3531,3532,3535,3541,3546,3547,3552,3553,3563,3565,3566,3572,3580,3581,3582,3583,3586,3587,3588,3593,3596,3598,3600,3602,3608,3610,3612,3621,3623,3625,3626,3631,3633,3636,3640,3643,3645,3656,3657,3660,3665,3666,3667,3671,3673,3675,3677,3682,3685,3687,3688,3691,3692,3693,3695,3698,3712,3713,3715,3717,3728,3730,3740,3741,3742,3747,3750,3755,3757,3758,3761,3762,3770,3773,3775,3778,3783,3786,3790,3796,3797,3801,3810,3820,3827,3832,3835,3836,3838,3840,3842,3843,3845,3855,3857,3861,3862,3866,3867,3868,3871,3875,3878,3882,3885,3895,3905,3912,3916,3918,3923,3926,3927,3930,3932,3933,3937,3938,3945,3946,3948,3953,3957,3960,3961,3962,3971,3972,3976,3978,3981,3982,3983,3985,3986,3988,3995,3996,4000,4001,4003,4007,4008,4010,4015,4016,4017,4018,4020,4022,4025,4028,4030,4037,4038,4041,4056,4062,4063,4065,4070,4073,4078,4080,4083,4086,4091,4095,4105,4115,4116,4118,4122,4127,4130,4132,4133,4140,4141,4143,4146,4148,4151,4153,4157,4161,4163,4172,4176,4181,4185,4186,4191,4192,4195,4197,4198,4203,4206,4207,4210,4217,4218,4220,4223,4226,4235,4237,4241,4242,4245,4256,4260,4263,4267,4268,4270,4272,4273,4276,4282,4286,4290,4291,4293,4295,4300,4303,4308,4311,4312,4317,4322,4323,4325,4328,4330,4333,4336,4338,4340,4342,4347,4351,4352,4353,4360,4367,4368,4371,4375,4377,4382,4386,4391,4395,4401,4405,4406,4408,4413,4416,4423,4426,4440,4441,4447,4450,4452,4455,4456,4470,4472,4473,4477,4480,4482,4491,4492,4493,4505,4507,4510,4511,4512,4515,4517,4518,4521,4535,4540,4542,4543,4545,4546,4547,4556,4560,4561,4566,4568,4571,4576,4580,4581,4588,4590,4597,4605,4612,4615,4616,4622,4623,4625,4627,4632,4633,4636,4637,4641,4647,4650,4653,4657,4660,4661,4666,4671,4675,4676,4678,4680,4681,4683,4685,4687,4697,4700,4703,4713,4716,4718,4725,4731,4732,4735,4738,4741,4746,4752,4756,4758,4762,4763,4765,4766,4767,4770,4771,4776,4777,4778,4781,4785,4787,4788,4792,4793,4795,4798,4801,4802,4806,4807,4811,4813,4818,4820,4821,4822,4836,4837,4843,4846,4850,4855,4856,4861,4862,4863,4865,4868,4870,4875,4878,4881,4885,4891,4897,4898,4900,4906,4907,4912,4921,4928,4930,4931,4933,4935,4938,4940,4945,4947,4960,4967,4972,4975,4977,4980,4986,4991,4993,4997,4998,5002,5015,5016,5017,5018,5022,5023,5028,5030,5031,5035,5037,5040,5042,5043,5045,5051,5052,5053,5061,5065,5067,5071,5078,5082,5086,5088,5092,5093,5096,5105,5106,5107,5108,5110,5116,5117,5121,5126,5127,5130,5136,5138,5140,5142,5143,5145,5155,5156,5158,5172,5173,5175,5177,5178,5180,5187,5191,5192,5193,5196,5197,5198,5203,5205,5206,5208,5211,5220,5221,5222,5226,5231,5232,5246,5248,5252,5255,5257,5261,5262,5271,5276,5277,5281,5283,5287,5288,5290,5295,5308,5312,5315,5326,5327,5330,5338,5343,5346,5347,5348,5353,5357,5362,5365,5367,5372,5375,5376,5383,5387,5390,5392,5393,5395,5396,5400,5402,5407,5411,5413,5415,5416,5417,5422,5427,5428,5431,5435,5441,5442,5451,5452,5453,5458,5463,5466,5467,5472,5473,5478,5481,5485,5486,5490,5495,5497,5502,5506,5508,5512,5515,5525,5530,5533,5535,5537,5541,5548,5550,5555,5557,5558,5565,5567,5568,5571,5576,5578,5581,5582,5588,5591,5596,5598,5600,5602,5603,5606,5613,5617,5620,5623,5625,5626,5628,5635,5638,5645,5648,5655,5656,5660,5661,5666,5672,5673,5676,5687,5688,5690,5691,5693,5695,5697,5702,5705,5710,5711,5712,5716,5717,5721,5725,5728,5730,5738,5745,5747,5750,5752,5753,5756,5757,5758,5765,5767,5775,5781,5782,5788,5791,5793,5801,5803,5807,5808,5816,5823,5827,5830,5837,5842,5843,5847,5848,5851,5858,5870,5871,5875,5876,5880,5885,5886,5887,5892,5900,5901,5903,5906,5908,5910,5915,5918,5920,5921,5922,5928,5932,5936,5945,5946,5955,5966,5967,5968,5973,5975,5977,5978,5983,5985,5987,5996,5997,6001,6002,6006,6010,6011,6012,6016,6018,6025,6031,6036,6038,6040,6046,6051,6052,6053,6057,6062,6072,6075,6076,6078,6082,6087,6088,6090,6093,6095,6097,6101,6106,6107,6115,6116,6118,6120,6123,6130,6131,6132,6141,6145,6146,6150,6152,6153,6155,6157,6162,6163,6166,6167,6170,6173,6176,6181,6186,6187,6193,6195,6198,6200,6207,6212,6218,6220,6223,6226,6227,6228,6237,6240,6241,6247,6248,6250,6251,6256,6258,6260,6261,6262,6263,6265,6272,6276,6277,6282,6283,6286,6291,6297,6302,6305,6310,6313,6316,6325,6326,6327,6331,6332,6335,6341,6342,6347,6352,6353,6358,6361,6366,6373,6380,6381,6383,6386,6388,6395,6396,6405,6408,6410,6426,6428,6432,6435,6438,6442,6445,6446,6451,6452,6456,6458,6461,6465,6467,6470,6472,6473,6475,6486,6487,6492,6493,6495,6496,6503,6507,6513,6516,6517,6522,6523,6526,6527,6530,6533,6536,6538,6540,6550,6552,6557,6561,6562,6566,6568,6573,6575,6583,6585,6590,6601,6603,6605,6611,6613,6617,6618,6621,6622,6628,6633,6638,6640,6641,6646,6647,6650,6656,6663,6668,6673,6677,6681,6682,6683,6685,6687,6688,6692,6696,6698,6702]
  let trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]
  let mask : ℕ := 0x4511ae22108104c3421066282a004280a14621401524cc320881b0c00b4a25186449140005201814b0204243086098e0124242084c3102f50d83201c9410814a0c2124cc2b46201c09580c22a58459004238415082051c46300a86a1c008060111074854b010e118c004098c204881018a02906080a0734a04052231c242ad801304318120481692204d50906509a0685022a4200914428462430c843806089843a8851b488190a4221c8404c0091000858a30806291400184700968738816b0005802d504c2305e013144408a20382d28d0c780046284129081000a14ad02010c1608224852e1844830007428c64b1a270cec510424982052009200ab5884322482330ac190202050310943100ed0800269ca003805234001948300048121620884428981038855252c219090ac44135891002628049604c8698621100a2294b0348458020088494242c10002605257858b1816e5180722160634c85102008024489c62802d5908100402304484a40668487005002b0004b9a42a8e1300291286a01505521cf01068030c2099c900c2d2290a101046a8010b0a5420a243c824100561d226908208c8d1304b001c028de370c044196e204034810c03008018400a440214c51b84a01d047a507105845a1a12a8215188822528589a97244c121a21084749c83220a002d0c19087020461858c01920604227102413d483080e02d8b224240a8254b96913809094242098248c4a19084410e42256b40c8508444608a04a08523022421a741862110411a40a589083a80c2118e02905624c93004d71c621952c20545080c0511c20b48223c082a54011822388c02116a1a0454b0aa0184868c60491a23a8420944c42145218801242c4210648ca858d0d125ad00820234e0720c102c666898708586224891b9436248b00ca8511666152b0050c190a603800434cb424a55094819125500ce1210052863408a1614846b44a1990148c4f304625a0a50b8c2010815ac287058f205c3221ee008810194a03c482b96460425621803a4e343883200ca114a91312c18c822a9462110e590e62ad68710252bc2c50d8142d4909042190e24b9ea110692184078c274a489391845b82403c2173c8c70d4a681ae624033a165091c66b562128cc6896e494af18c8a3354e598e16b4ea73cee
  exact prefix_certificate D trial mask (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Combining the smallest possible distinct primes with the binary
valuation gives an explicit lower bound for every solution coprime to 3. -/
theorem three_free_size {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hn : ¬3∣n) :
    10^9286 < n := by
  classical
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let O := n.primeFactors.erase 2
  have sub : S⊆O := by
    intro p hp
    have ⟨pn,ne,_⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨ne,pn⟩
  have many : 2102≤S.card := many_three_free_simple h hn
  have sc := card_le_card sub
  have oc : O.card ≤ n.factorization 2+1 := odd_card_le h
  have le : 2101≤n.factorization 2 := by omega
  have two : 2∈n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff];omega
  obtain ⟨Q,qs,low,cover,minimum⟩ := size_prefix
  have ps := prefix_product (S:=S) (by decide : 0<40213) (qs ▸ many) low
    (fun p hp lp => cover p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (three_free_simple h hn (sub hp) (mem_filter.mp hp).2.2) lp)
  have parts : (∏ q ∈ S,q) ≤ ∏ q ∈ O,q^n.factorization q := by
    calc
      _ = ∏ q∈S,q^n.factorization q := prod_congr rfl (by intro q hq;rw [(mem_filter.mp hq).2.2,pow_one])
      _ ≤ _ := prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _) fun p hp _ =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos
  apply minimum.trans_le
  calc
    _ ≤ 2^n.factorization 2 * ∏ q ∈ O, q^n.factorization q :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) (ps.trans parts)
    _ = n := (Finset.mul_prod_erase _ (fun p=>p^n.factorization p) two).trans
      (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self h.2.ne')
end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset
/- For four simple primes the optimal integer quadratic charges, including
those of three and five, distinguish the surviving small-prime profiles. -/
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem four_numerical_data :
    let F := ([3,5,7,11,13,17,19,23,29,31] : List ℕ)
    let C := (fun r j : ℕ => if j=1 then (fun r : ℕ => if r=3 then 290994449 else if r=5 then 183215957 else if r=7 then 133893420 else if r=11 then 87114614 else if r=13 then 74172312 else if r=17 then 57188280 else if r=19 then 51314967 else if r=23 then 42572071 else if r=29 then 33907887 else if r=31 then 31753910 else 0) r else (fun r : ℕ => if r=3 then 105541597 else if r=5 then 39230485 else if r=7 then 20204062 else if r=11 then 8230592 else if r=13 then 5899757 else if r=17 then 3454242 else if r=19 then 2766258 else if r=23 then 1888576 else if r=29 then 1188355 else if r=31 then 1040042 else 0) r)
    let cost := (fun (A : List ℕ) (k : ℕ) => (1000000000/2^k+1) +
      (F.map (fun r => if r∈A then C r 1 else C r 2)).sum + (4-A.length)*(1000000000/37+1) + 7070325)
    let trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
    F.Nodup ∧ (∀ r ∈ F.toFinset,r.Prime ∧ 3≤r) ∧
    (∀ r : Fin 37, r.val.Prime → r.val≠2 → r.val∈F.toFinset) ∧
    (∀ r ∈ F.toFinset, ∀ j, 0<j → j≤8 → 2*1000000000^2≤r^j*(2*1000000000*C r j+(C r j)^2)) ∧
    ((List.range' 32 (1000-32)).map (fun p =>
       if trial.all (fun d => d ≤ 1 || p==d || p % d != 0) then 1000000000/(p*p)+1 else 0)).sum + (1000000000/999+1) ≤ 7070325 ∧
    ∀ A ∈ F.sublists, A.length≤4 →
      (693147180 < cost A 5 → 3∈A ∧ 5∈A) ∧
      (3∈A → 5∈A → (A.all (fun r => (A.filter (fun q => (q+1)%r==0)).length ≤ 1) = true) → 693147180 < cost A 6 → A=[3,5,7,13] ∨ A=[3,5,7,19]) ∧
      (3∈A → 5∈A → (A.all (fun r => (A.filter (fun q => (q+1)%r==0)).length ≤ 1) = true) → 693147180 < cost A 8 → A=[3,5,7,13]) := by
  intro F C cost trial
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel, ?_⟩
  · have all : F.all (fun r => r.Prime && 3≤r) = true := by decide +kernel
    intro r hr
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (List.all_eq_true.mp all r (List.mem_toFinset.mp hr))
  · have all : F.all (fun r => (List.range' 1 8).all (fun j =>
        decide (2*1000000000^2≤r^j*(2*1000000000*C r j+(C r j)^2)))) = true := by decide +kernel
    intro r hr j lo hi
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all r (List.mem_toFinset.mp hr)) j
      (by simp [List.mem_range'_1];omega))
  · have all : F.sublists.all (fun A => decide (A.length≤4 →
      (693147180 < cost A 5 → 3∈A ∧ 5∈A) ∧
      (3∈A → 5∈A → (A.all (fun r => (A.filter (fun q => (q+1)%r==0)).length ≤ 1) = true) → 693147180 < cost A 6 → A=[3,5,7,13] ∨ A=[3,5,7,19]) ∧
      (3∈A → 5∈A → (A.all (fun r => (A.filter (fun q => (q+1)%r==0)).length ≤ 1) = true) → 693147180 < cost A 8 → A=[3,5,7,13]))) = true := by decide +kernel
    exact fun A ha => of_decide_eq_true (List.all_eq_true.mp all A ha)
end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (small_two_exponent)

/- The square tail and at most four simple primes leave finitely many small
profiles, independently of the number and exponents of repeated primes. -/
set_option maxHeartbeats 4000000 in
theorem four_profile {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let Z := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
    Z.card=4 →
    5≤n.factorization 2 ∧ 3∈Z ∧ 5∈Z ∧
      (6≤n.factorization 2 → Z={3,5,7,13} ∨ Z={3,5,7,19}) ∧
      (8≤n.factorization 2 → Z={3,5,7,13}) := by
  classical
  intro Z sz
  let F := ([3,5,7,11,13,17,19,23,29,31] : List ℕ)
  let C := (fun r j : ℕ => if j=1 then (fun r : ℕ => if r=3 then 290994449 else if r=5 then 183215957 else if r=7 then 133893420 else if r=11 then 87114614 else if r=13 then 74172312 else if r=17 then 57188280 else if r=19 then 51314967 else if r=23 then 42572071 else if r=29 then 33907887 else if r=31 then 31753910 else 0) r else (fun r : ℕ => if r=3 then 105541597 else if r=5 then 39230485 else if r=7 then 20204062 else if r=11 then 8230592 else if r=13 then 5899757 else if r=17 then 3454242 else if r=19 then 2766258 else if r=23 then 1888576 else if r=29 then 1188355 else if r=31 then 1040042 else 0) r)
  let cost := (fun (A : List ℕ) (k : ℕ) => (1000000000/2^k+1) +
      (F.map (fun r => if r∈A then C r 1 else C r 2)).sum + (4-A.length)*(1000000000/37+1) + 7070325)
  let trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
  obtain ⟨fnod,pr,allf,test,squares,states⟩ := four_numerical_data
  let O := n.primeFactors.erase 2
  let L := O \ F.toFinset
  let S := L.filter (fun p => n.factorization p=1)
  let R := L.filter (fun p => ¬n.factorization p=1)
  let A := F.filter (fun p => decide (n.factorization p=1))
  have am (p : ℕ) : p∈A ↔ p∈F ∧ n.factorization p=1 := by simp [A]
  have pm (p : ℕ) (one : n.factorization p=1) : p∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,one];decide
  have ain (q : ℕ) (qa : q∈A) : q∈Z := by
    obtain ⟨qf,one⟩ := (am q).mp qa
    have low := (pr q (List.mem_toFinset.mpr qf)).2
    exact mem_filter.mpr ⟨pm q one,by omega,one⟩
  have high (p : ℕ) (hp : p∈L) : 37≤p := by
    obtain ⟨po,pf⟩ := mem_sdiff.mp hp
    obtain ⟨ne,pn⟩ := mem_erase.mp po
    by_contra sm
    exact pf (allf ⟨p,by omega⟩ (Nat.prime_of_mem_primeFactors pn) ne)
  have split : S ∪ A.toFinset=Z := by
    ext p
    constructor
    · intro hp
      rcases mem_union.mp hp with hs|ha
      · obtain ⟨pl,one⟩ := mem_filter.mp hs
        have ⟨ne,pn⟩ := mem_erase.mp (mem_sdiff.mp pl).1
        exact mem_filter.mpr ⟨pn,ne,one⟩
      · exact ain p (List.mem_toFinset.mp ha)
    · intro hp
      obtain ⟨pn,ne,one⟩ := mem_filter.mp hp
      by_cases pf : p∈F.toFinset
      · exact mem_union_right _ (List.mem_toFinset.mpr ((am p).mpr ⟨List.mem_toFinset.mp pf,one⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,pn⟩,pf⟩,one⟩)
  have dis : Disjoint S A.toFinset := disjoint_left.mpr (by
    intro p ps pa
    exact (mem_sdiff.mp (mem_filter.mp ps).1).2 (List.mem_toFinset.mpr ((am p).mp (List.mem_toFinset.mp pa)).1))
  have an : A.Nodup := fnod.filter _
  have counts : S.card+A.length=4 := by rw [← List.toFinset_card_of_nodup an,← card_union_of_disjoint dis,split,sz]
  have a5 : 5≤n.factorization 2 := by
    by_contra low
    rcases small_two_exponent h (by omega) with eq|eq|eq <;> subst n <;> revert sz <;> decide +kernel
  have tail := square_window (R:=R) (T:=31) (M:=1000000000) (B:=7070325) (by decide)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2,
      (by have d:=high p (mem_filter.mp hp).1;omega)⟩) trial squares
  have balance := component_budget (B:=7070325) h (by omega) (by decide : 0<1000000000) F.toFinset C test tail
  have sm : (∑ p∈F.toFinset,C p (min (n.factorization p) 8)) =
      (F.map (fun p => if p∈A then C p 1 else C p 2)).sum := by
    rw [← List.sum_toFinset _ fnod]
    apply sum_congr rfl
    intro p pf
    have pf' := List.mem_toFinset.mp pf
    by_cases one : n.factorization p=1
    · rw [if_pos ((am p).mpr ⟨pf',one⟩),one];rfl
    · rw [if_neg (fun pa => one ((am p).mp pa).2)]
      have m : min (n.factorization p) 8 ≠ 1 := by omega
      simp only [C,if_neg m,show ¬(2:ℕ)=1 by decide,if_false]
  have si : (∑ q∈S,(1000000000/q+1)) ≤ (4-A.length)*(1000000000/37+1) := by
    have hsz : 4-A.length=S.card := by omega
    rw [hsz,← sum_const_nat (m:=1000000000/37+1) (s:=S) (f:=fun _ => 1000000000/37+1) (by simp)]
    apply sum_le_sum
    intro q hq
    exact Nat.add_le_add_right (Nat.div_le_div_left (high q (mem_filter.mp hq).1) (by decide)) _
  have crit (k : ℕ) (hk : k≤n.factorization 2) : 693147180 < cost A k := by
    have bin := Nat.div_le_div_left (a:=1000000000) (Nat.pow_le_pow_right (by decide : 0<2) hk) (pow_pos (by decide : 0<2) k)
    have ub : (1000000000/2^n.factorization 2+1) + (∑ p∈F.toFinset,C p (min (n.factorization p) 8)) +
        (∑ q∈S,(1000000000/q+1)) + 7070325 ≤ cost A k := by
      rw [sm];dsimp only [cost];omega
    have realb : Real.log 2 ≤ (cost A k:ℝ)/1000000000 :=
      balance.trans (div_le_div_of_nonneg_right (by exact_mod_cast ub) (by norm_num))
    by_contra! low
    have rr : (cost A k:ℝ) ≤ 693147180 := by exact_mod_cast low
    linarith [Real.log_two_gt_d9]
  have st := states A (List.mem_sublists.mpr List.filter_sublist) (by omega)
  obtain ⟨a3,afive⟩ := st.1 (crit 5 a5)
  have valid : A.all (fun r => (A.filter (fun q => (q+1)%r==0)).length ≤ 1) = true := by
    apply List.all_eq_true.mpr
    intro r ra
    apply decide_eq_true
    obtain ⟨rf,one⟩ := (am r).mp ra
    have pp := pr r (List.mem_toFinset.mpr rf)
    rw [hit_to_card _ an]
    apply le_trans _ one.le
    apply donor_budget h r pp.1 (by have v:=pp.2;omega)
    intro q hq
    obtain ⟨qa,div⟩ := mem_filter.mp hq
    have oneq := ((am q).mp (List.mem_toFinset.mp qa)).2
    exact ⟨pm q oneq,oneq,div⟩
  have transfer (D : List ℕ) (d4 : D.length=4) (eq : A=D) : Z=D.toFinset := by
    have s0 : S.card=0 := by rw [eq,d4] at counts;omega
    rw [← split,card_eq_zero.mp s0,empty_union,eq]
  refine ⟨a5,ain 3 a3,ain 5 afive,?_,?_⟩
  · intro a6
    rcases st.2.1 a3 afive valid (crit 6 a6) with eq|eq
    · exact Or.inl (by simpa using transfer [3,5,7,13] rfl eq)
    · exact Or.inr (by simpa using transfer [3,5,7,19] rfl eq)
  · intro a8
    simpa using transfer [3,5,7,13] rfl (st.2.2 a3 afive valid (crit 8 a8))

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

theorem ledger_subset {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (r : ℕ)
    {D : Finset ℕ} (sub : D⊆n.primeFactors) :
    (∑ q∈D,(1+q^n.factorization q).factorization r) ≤ (2:ℕ).factorization r + n.factorization r :=
  (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans_eq (supply_total h r)

theorem binary_entry_pos {n q : ℕ} (mem : q∈n.primeFactors.erase 2) :
    0 < (1+q^n.factorization q).factorization 2 := by
  obtain ⟨ne,m⟩ := mem_erase.mp mem
  have odd := Nat.odd_iff.mp (show Odd (q^n.factorization q) from ((Nat.prime_of_mem_primeFactors m).odd_of_ne_two ne).pow)
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)

/-- Three and five both occur exactly once. The factor 5+1 exhausts the
3-adic supply, forcing an even binary exponent. -/
theorem even_binary_of_three_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a5 : 5≤n.factorization 2) (three : n.factorization 3=1)
    (five : n.factorization 5=1) : n.factorization 2%2=0 := by
  have twoM : 2∈n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff];omega
  have fiveM : 5∈n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff,five];decide
  have lg := ledger_subset h 3 (D:={2,5}) (insert_subset twoM (singleton_subset_iff.mpr fiveM))
  simp only [Finset.sum_insert (by decide : (2:ℕ)∉({5}:Finset ℕ)),Finset.sum_singleton,five,pow_one,three,
    show (2:ℕ).factorization 3=0 by decide +kernel,show (1+5:ℕ).factorization 3=1 by decide +kernel] at lg
  by_contra bad
  obtain ⟨k,ek⟩ := Nat.odd_iff.mpr (show n.factorization 2%2=1 by omega)
  have sq : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  have pw := sq.pow k
  rw [← pow_mul,one_pow] at pw
  change 2^(2*k)%3=1%3 at pw
  have dv : 3 ∣ 1+2^n.factorization 2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [ek,pow_succ,Nat.add_mod,Nat.mul_mod,pw]
    decide
  have pos := Nat.prime_three.factorization_pos_of_dvd (by positivity : 1+2^n.factorization 2≠0) dv
  omega

/- The complete four-simple support, and the unique lowest-valuation case. -/
set_option maxHeartbeats 2000000 in
theorem four_classification {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let Z := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
    Z.card=4 → Z={3,5,7,13} ∧ n.factorization 2%2=0 ∧
      (n=87360 ∨ 8≤n.factorization 2) := by
  classical
  intro Z count
  obtain ⟨a5,h3,h5,six,eight⟩ := four_profile h count
  have d3 := (mem_filter.mp h3).2.2
  have d5 := (mem_filter.mp h5).2.2
  have even := even_binary_of_three_five h a5 d3 d5
  by_cases hi : 8≤n.factorization 2
  · exact ⟨eight hi,even,Or.inr hi⟩
  have a6 : n.factorization 2=6 := by omega
  obtain bz|bz := six a6.ge
  · refine ⟨bz,even,Or.inl ?_⟩
    let oddset : Finset ℕ := {3,5,7,13}
    have eq : Z=oddset := bz
    have each (p : ℕ) (hp : p∈oddset) := mem_filter.mp (show p∈Z from eq ▸ hp)
    have powodd (p : ℕ) (hp : p∈oddset) : n.factorization p=1 := (each p hp).2.2
    have ledger : (∑ p∈oddset,(1+p^n.factorization p).factorization 2)=7 := by
      calc
        _ = ∑ p∈oddset,(1+p).factorization 2 := sum_congr rfl (by intro p hp;rw [powodd p hp,pow_one])
        _ = 7 := by decide +kernel
    have os : n.primeFactors.erase 2=oddset := by
      apply Subset.antisymm _ (by intro p hp;exact mem_erase.mpr ⟨(each p hp).2.1,(each p hp).1⟩)
      intro p hp
      by_contra bad
      have sub : insert p oddset ⊆ n.primeFactors := insert_subset (mem_erase.mp hp).2 (fun q hq => (each q hq).1)
      have lg := ledger_subset h 2 sub
      rw [sum_insert bad,ledger,Nat.prime_two.factorization_self,a6] at lg
      have pp := binary_entry_pos hp
      omega
    have two : 2∈n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff,a6];decide
    rw [← OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self h.2.ne',← mul_prod_erase _ _ two,os,a6]
    have prd : (∏ p∈oddset,p^n.factorization p)=∏ p∈oddset,p := prod_congr rfl (by intro p hp;rw [powodd p hp,pow_one])
    rw [prd];decide +kernel
  · exfalso
    let D : Finset ℕ := {3,5,7,19}
    have eq : Z=D := bz
    have entries (p : ℕ) (hp : p∈D) := mem_filter.mp (show p∈Z from eq ▸ hp)
    have lg := ledger_subset h 2 (D:=D) (fun p hp => (entries p hp).1)
    have ledger : (∑ p∈D,(1+p^n.factorization p).factorization 2)=8 := by
      calc
        _ = ∑ p∈D,(1+p).factorization 2 := sum_congr rfl (by intro p hp;rw [(entries p hp).2.2,pow_one])
        _ = 8 := by decide +kernel
    rw [ledger,Nat.prime_two.factorization_self,a6] at lg
    omega

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

theorem term_log_le {q e k : ℕ} (pr : q.Prime) (le : k≤e) :
    Real.log (1+1/(q:ℝ)^e) ≤ 1/(q:ℝ)^k := by
  have pos : (0:ℝ)<q := by exact_mod_cast pr.pos
  have pows : (q:ℝ)^k ≤ (q:ℝ)^e := pow_le_pow_right₀ (by exact_mod_cast pr.one_lt.le) le
  have d := one_div_le_one_div_of_le (by positivity) pows
  have l := Real.log_le_sub_one_of_pos (by positivity : 0<1+1/(q:ℝ)^e)
  linarith

/-- The four fixed simple factors contribute exactly 128/65 to the
abundancy and exactly seven factors of two to the divisor sum. -/
theorem four_repeated_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2)
    (shape : n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)=({3,5,7,13}:Finset ℕ)) :
    let Z : Finset ℕ := {3,5,7,13}
    let O := n.primeFactors.erase 2
    let R := O \ Z
    (∀ q∈R, q.Prime ∧ q∈n.primeFactors ∧ q≠13 ∧ 2≤n.factorization q ∧ (q=11 ∨ 17≤q)) ∧
    R.card+7≤n.factorization 2+1 ∧
    (1:ℝ)/65 ≤ 1/(2:ℝ)^n.factorization 2+∑ q∈R,Real.log (1+1/(q:ℝ)^n.factorization q) := by
  classical
  intro Z O R
  change n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)=Z at shape
  have entry (p : ℕ) (hp:p∈Z) := mem_filter.mp (shape.symm ▸ hp)
  have sub : Z⊆O := fun p hp => mem_erase.mpr ⟨(entry p hp).2.1,(entry p hp).1⟩
  let w (p : ℕ) := (1+p^n.factorization p).factorization 2
  let f (p : ℕ) := Real.log (1+1/(p:ℝ)^n.factorization p)
  have wz : (∑p∈Z,w p)=7 := by
    calc
      _ = ∑p∈Z,(1+p).factorization 2 := sum_congr rfl (by intro p hp;dsimp [w];rw [(entry _ hp).2.2,pow_one])
      _ = 7 := by decide +kernel
  have wr : R.card ≤ ∑p∈R,w p := by
    calc
      _ = ∑_∈R,1 := by simp
      _ ≤ _ := sum_le_sum (fun p hp => binary_entry_pos (mem_sdiff.mp hp).1)
  have total : (∑p∈O,w p)≤(2:ℕ).factorization 2+n.factorization 2 := ledger_subset h 2 (erase_subset _ _)
  rw [← sum_sdiff (f:=w) sub,wz,Nat.prime_two.factorization_self] at total
  have fz : (∑p∈Z,f p)=Real.log ((128:ℝ)/65) := by
    calc
      _ = ∑p∈Z,Real.log (1+1/(p:ℝ)) := sum_congr rfl (by intro p hp;dsimp [f];rw [(entry _ hp).2.2,pow_one])
      _ = Real.log (∏p∈Z,(1+1/(p:ℝ))) := (Real.log_prod (fun p _=>by positivity)).symm
      _ = _ := by congr 1;norm_num [Z,Finset.prod_insert]
  have balance := log_balance h ha
  change Real.log 2 = _+∑p∈O,f p at balance
  rw [← sum_sdiff (f:=f) sub,fz] at balance
  have diff : Real.log (65/64:ℝ) = Real.log 2-Real.log (128/65:ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)];norm_num
  have inv : Real.log (64/65:ℝ) = -Real.log (65/64:ℝ) := by
    rw [← Real.log_inv];norm_num
  have low := Real.log_le_sub_one_of_pos (by norm_num : 0<(64/65:ℝ))
  rw [inv] at low
  have binary := term_log_le Nat.prime_two (le_refl (n.factorization 2))
  norm_num only [Nat.cast_ofNat] at binary
  refine ⟨?_,by change (∑p∈R,w p)+7≤_ at total;omega,?_⟩
  · intro q hq
    obtain ⟨qo,qz⟩ := mem_sdiff.mp hq
    obtain ⟨q2,qn⟩ := mem_erase.mp qo
    have pr := Nat.prime_of_mem_primeFactors qn
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qn)
    have ne : n.factorization q≠1 := fun ef => qz (shape ▸ mem_filter.mpr ⟨qn,q2,ef⟩)
    have small : q=11 ∨ 17≤q := by
      by_contra! bad
      have c : ∀p:Fin 17,p.val.Prime → p.val≠2 → p.val≠11 → p.val∈Z := by decide +kernel
      exact qz (c ⟨q,by omega⟩ pr q2 bad.1)
    exact ⟨pr,qn,(fun eq=>qz (eq ▸ (by decide : 13∈Z))),by omega,small⟩
  · change (1:ℝ)/65 ≤ _+∑p∈R,f p
    change Real.log 2 = _+((∑p∈R,f p)+_) at balance
    linarith

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

/- Among the repeated primes congruent to two or three modulo five, at most
one can have exponent two, since 5 occurs exactly once in the number. -/
set_option maxHeartbeats 3500000 in
theorem four_forces_eleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (a8 : 8≤n.factorization 2)
    (even : n.factorization 2%2=0)
    (shape : n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)=({3,5,7,13}:Finset ℕ)) :
    n.factorization 11=2 := by
  classical
  by_contra bad
  let R := (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ)
  let f (p : ℕ) := Real.log (1+1/(p:ℝ)^n.factorization p)
  obtain ⟨details,count,ratio⟩ := four_repeated_data h (by omega) shape
  change R.card+7≤_ at count
  change (1:ℝ)/65≤1/(2:ℝ)^n.factorization 2+∑p∈R,f p at ratio
  have detail (p : ℕ) (hp : p∈R) := details p hp
  have half (k : ℕ) (le : k≤n.factorization 2) : 1/(2:ℝ)^n.factorization 2 ≤ 1/(2:ℝ)^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)
  by_cases small : n.factorization 2 < 10
  · have a : n.factorization 2=8 := by omega
    have term (p : ℕ) (hp : p∈R) : f p≤1/(289:ℝ) := by
      obtain ⟨pr,_,_,ex,lo⟩ := detail p hp
      rcases lo with rfl|lo
      · exact (term_log_le pr (show 3≤n.factorization 11 by omega)).trans (by norm_num)
      · apply (term_log_le pr ex).trans
        have p17 : (17:ℝ) ≤ p := by exact_mod_cast lo
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith [sq_nonneg ((p:ℝ)-17)]
    have su := sum_le_sum term
    simp only [sum_const,nsmul_eq_mul] at su
    have c : (R.card:ℝ)≤2 := by exact_mod_cast (show R.card≤2 by omega)
    have bi := half 8 a8
    rw [a] at ratio
    norm_num at ratio
    linarith
  have a10 : 10≤n.factorization 2 := by omega
  let F : Finset ℕ := {11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  let J (q : ℕ) := q%5=2 ∨ q%5=3
  let P := R ∩ F
  let D := R \ F
  let Y := P.filter (fun q=>J q ∧ n.factorization q=2)
  let A := P \ Y
  let base (q : ℕ) := 1000000000/q^(if q=11 ∨ J q then 3 else 2)+1
  have ys : Y⊆P := filter_subset _ _
  have five : n.factorization 5=1 := (mem_filter.mp (shape.symm ▸ (by decide : 5∈({3,5,7,13}:Finset ℕ)))).2.2
  have quota : Y.card≤1 := by
    have sub : Y⊆n.primeFactors := fun q hq => (detail q (mem_inter.mp (mem_filter.mp hq).1).1).2.1
    have lg := ledger_subset h 5 sub
    rw [show (2:ℕ).factorization 5=0 by decide +kernel,five,zero_add] at lg
    apply le_trans _ lg
    calc
      _ = ∑ _∈Y,1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        obtain ⟨_,mod,ex⟩ := mem_filter.mp hq
        apply (show Nat.Prime 5 by decide).factorization_pos_of_dvd (by positivity)
        apply Nat.dvd_of_mod_eq_zero
        rw [ex,Nat.add_mod,Nat.pow_mod]
        rcases mod with v|v <;> rw [v] <;> decide
  have by5 : (∑p∈Y,f p) ≤ ((1000000000/289+1:ℕ):ℝ)/1000000000 := by
    have term (p : ℕ) (hp : p∈Y) : f p ≤ 1/(289:ℝ) := by
      obtain ⟨pp,_,ex⟩ := mem_filter.mp hp
      obtain ⟨pr,_,_,_,lo⟩ := detail p (mem_inter.mp pp).1
      have v : 17≤p := lo.resolve_left (by intro eq;exact bad (eq ▸ ex))
      have vp : (17:ℝ) ≤ p := by exact_mod_cast v
      apply (term_log_le pr ex.ge).trans
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith [sq_nonneg ((p:ℝ)-17)]
    have s := sum_le_sum term
    simp only [sum_const,nsmul_eq_mul] at s
    have card : (Y.card:ℝ)≤1 := by exact_mod_cast quota
    have rc := reciprocal_charge (by decide : 0<289) (by decide : 0<1000000000)
    norm_num only [Nat.cast_ofNat] at rc
    linarith
  have asmall : (∑p∈A,f p) ≤ ((∑p∈F,base p : ℕ):ℝ)/1000000000 := by
    calc
      _ ≤ ∑p∈A,(base p:ℝ)/1000000000 := by
        apply sum_le_sum
        intro q hq
        obtain ⟨qp,qy⟩ := mem_sdiff.mp hq
        obtain ⟨pr,_,_,ex,_⟩ := detail q (mem_inter.mp qp).1
        let k := if q=11 ∨ J q then 3 else 2
        have le : k≤n.factorization q := by
          dsimp only [k];split_ifs with cond
          · rcases cond with rfl|jq
            · omega
            · have ne : n.factorization q≠2 := fun eq=>qy (mem_filter.mpr ⟨qp,jq,eq⟩)
              omega
          · exact ex
        exact (term_log_le pr le).trans (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using
          (reciprocal_charge (pow_pos pr.pos k) (by decide : 0<1000000000)))
      _ = ((∑p∈A,base p : ℕ):ℝ)/1000000000 := by rw [← sum_div];norm_cast
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast (sum_le_sum_of_subset_of_nonneg (f:=base) (show A⊆F from sdiff_subset.trans inter_subset_right) fun _ _ _=>Nat.zero_le _)
  have outside (q : ℕ) (hq : q∈D) : q.Prime ∧ 73<q := by
    obtain ⟨qr,qf⟩ := mem_sdiff.mp hq
    obtain ⟨pr,_,n13,_,lo⟩ := detail q qr
    refine ⟨pr,?_⟩
    by_contra low
    have cert : ∀ p:Fin 74,p.val.Prime → 11≤p.val → p.val≠13 → p.val∈F := by decide +kernel
    exact qf (cert ⟨q,by omega⟩ pr (by change 11≤q;omega) n13)
  have tail := square_window (R:=D) (T:=73) (M:=1000000000) (B:=3230641) (by decide) outside
    [2,3,5,7,11,13,17,19,23,29,31] (by decide +kernel)
  have out : (∑p∈D,f p) ≤ (3230641:ℝ)/1000000000 :=
    (sum_le_sum (fun p hp=>term_log_le (outside p hp).1 (detail p (mem_sdiff.mp hp).1).2.2.2.1)).trans tail
  have both : (∑p∈R,f p)=(∑p∈D,f p)+((∑p∈A,f p)+(∑p∈Y,f p)) := by
    rw [show D=R \ P by ext p;simp [D,P],sum_sdiff ys,sum_sdiff (show P⊆R from inter_subset_left)]
  rw [both] at ratio
  have num : (∑p∈F,base p)=7440618 := by decide +kernel
  rw [num] at asmall
  have bi := half 10 a10
  norm_num at bi ratio asmall by5
  linarith

end UnitaryComponentCount

namespace UnitaryComponentCount
open Finset

/- The forced 11-square contributes the factor 61. Any supplier of 11
must have odd exponent because minus one is not a square modulo 11. -/
set_option maxHeartbeats 2000000 in
theorem four_structure {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let Z := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
    Z.card=4 → n=87360 ∨
      (Z={3,5,7,13} ∧ 10≤n.factorization 2 ∧ n.factorization 2%2=0 ∧
        n.factorization 11=2 ∧ 2≤n.factorization 61 ∧
        ∃ q ∈ n.primeFactors.erase 2, 3≤n.factorization q ∧ Odd (n.factorization q) ∧
          11 ∣ 1+q^n.factorization q) := by
  classical
  intro Z card
  obtain ⟨shape,even,basic|large⟩ := four_classification h card
  · exact Or.inl basic
  right
  change Z=({3,5,7,13}:Finset ℕ) at shape
  have el := four_forces_eleven h large even shape
  have m11 : 11∈n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff,el];decide
  have p61 : Nat.Prime 61 := by decide
  have dv : 61∣1+11^n.factorization 11 := by rw [el];decide
  have all := dv.trans (Finset.dvd_prod_of_mem (fun p=>1+p^n.factorization p) m11)
  rw [product_identity h] at all
  have div61 := (p61.dvd_mul.mp all).resolve_left (by decide)
  have m61 : 61 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p61,div61,h.2.ne'⟩
  have higher : 2≤n.factorization 61 := by
    have pos := p61.factorization_pos_of_dvd h.2.ne' div61
    have ne : n.factorization 61 ≠ 1 := by
      intro one
      have mem : 61∈Z := mem_filter.mpr ⟨m61,by decide,one⟩
      rw [shape] at mem; exact (by decide : (61:ℕ)∉({3,5,7,13}:Finset ℕ)) mem
    omega
  let R := (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ)
  obtain ⟨_,count,ratio⟩ := four_repeated_data h (by omega) shape
  have ten : 10≤n.factorization 2 := by
    by_contra sm
    have a8 : n.factorization 2=8 := by omega
    change R.card+7≤n.factorization 2+1 at count
    have sub : ({11,61}:Finset ℕ) ⊆ R := insert_subset (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide,m11⟩,by decide⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide,m61⟩,by decide⟩))
    have eq : R=({11,61}:Finset ℕ) := (eq_of_subset_of_card_le sub (by
      have cc : ({11,61}:Finset ℕ).card=2 := by decide
      omega)).symm
    change (1:ℝ)/65≤_+∑p∈R,Real.log (1+1/(p:ℝ)^n.factorization p) at ratio
    rw [eq,a8,sum_insert (by decide : (11:ℕ)∉({61}:Finset ℕ)),sum_singleton] at ratio
    have b11 := term_log_le (show Nat.Prime 11 by decide) el.ge
    have b61 := term_log_le p61 higher
    norm_num only [Nat.cast_ofNat] at b11 b61
    norm_num at ratio b11 b61
    linarith
  refine ⟨shape,ten,even,el,higher,?_⟩
  have m : 11 ∣ 2*n := (Nat.dvd_of_mem_primeFactors m11).trans (by simp)
  rw [← product_identity h] at m
  obtain ⟨q,qn,dq⟩ := ((show Nat.Prime 11 by decide).prime.dvd_finsetProd_iff _).mp m
  have odd : Odd (n.factorization q) := by
    apply Nat.odd_iff.mpr
    by_contra bad
    obtain ⟨k,ek⟩ := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (by omega : n.factorization q%2=0))
    have t : ∀ r:Fin 11,(1+r.val^2)%11≠0 := by decide +kernel
    have no := t ⟨q^k%11,Nat.mod_lt _ (by decide)⟩
    have zz := Nat.mod_eq_zero_of_dvd dq
    rw [ek,← two_mul, mul_comm 2 k,pow_mul,Nat.add_mod,Nat.pow_mod] at zz
    apply no
    change (1+(q^k%11)^2)%11=0
    rw [Nat.add_mod,Nat.pow_mod];simpa only [Nat.mod_mod] using zz
  have q2 : q≠2 := by intro eq;rw [eq] at odd;have v := Nat.odd_iff.mp odd;omega
  have no1 : n.factorization q≠1 := by
    intro one
    have mem : q∈Z := mem_filter.mpr ⟨qn,q2,one⟩
    rw [shape] at mem
    simp only [mem_insert,mem_singleton] at mem
    rw [one,pow_one] at dq
    rcases mem with rfl|rfl|rfl|rfl <;> revert dq <;> decide
  have pos := (Nat.prime_of_mem_primeFactors qn).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qn)
  have rem := Nat.odd_iff.mp odd
  exact ⟨q,mem_erase.mpr ⟨q2,qn⟩,by omega,odd,dq⟩

end UnitaryComponentCount

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R2_H3_R1

/-- Bound the repeated radical for the forced four-simple support and its required repeated prime powers. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    S = {3,5,7,13} →
    10 ≤ n.factorization 2 → n.factorization 2 % 2 = 0 →
    n.factorization 11 = 2 → 2 ≤ n.factorization 61 →
    (∃ q ∈ n.primeFactors.erase 2, 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      11 ∣ 1 + q ^ n.factorization q) →
    Odd c →
    S ⊆ Finset.Icc 3 u →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S) →
    (∏ q ∈ R, q) ^ 2 ≤ c →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    (∏ p ∈ R, p) ≤ B

/-- Bound the repeated radical in multiples of three with at least five simple odd primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    3 ∣ n → 5 ≤ S.card →
    Odd c →
    S ⊆ Finset.Icc 3 u →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S) →
    (∏ q ∈ R, q) ^ 2 ≤ c →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    (∏ p ∈ R, p) ≤ B

/-- Bound the repeated radical in the three-free family beyond the cardinality and magnitude thresholds. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    (¬ 3 ∣ n) → 2102 ≤ S.card → 10 ^ 9286 < n →
    Odd c →
    S ⊆ Finset.Icc 3 u →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S) →
    (∏ q ∈ R, q) ^ 2 ≤ c →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    (∏ p ∈ R, p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨B1,b1⟩ := h1
  obtain ⟨B2,b2⟩ := h2
  obtain ⟨B3,b3⟩ := h3
  refine ⟨max 1 (max B1 (max B2 B3)),?_⟩
  intro n hn
  dsimp only
  intro four odd sub unique rad upper rat lower strict subcrit
  let S := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  by_cases div : 3∣n
  · by_cases exact4 : S.card=4
    · rcases UnitaryComponentCount.four_structure hn exact4 with eq|⟨shape,ten,even,el,higher,supplier⟩
      · subst n
        have rare : (∏p∈(87360:ℕ).primeFactors.filter (fun p=>p≠2 ∧ (87360:ℕ).factorization p≠1),p)=1 := by decide +kernel
        rw [rare];exact le_max_left _ _
      · have bd := b1 n hn shape ten even el higher supplier odd sub unique rad upper rat lower strict subcrit
        omega
    · have many : 5≤S.card := by change 4≤S.card at four;omega
      have bd := b2 n hn div many odd sub unique rad upper rat lower strict subcrit
      omega
  · have bd := b3 n hn div (UnitaryComponentCount.many_three_free_simple hn div)
      (UnitaryComponentCount.three_free_size hn div) odd sub unique rad upper rat lower strict subcrit
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R2_H3_R1
