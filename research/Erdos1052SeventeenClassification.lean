import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1

/-!
# The prime-17 separation and unique 27-prime prefix for Erdős 1052

The main results are SeventeenClass.unique_prefix, SeventeenClass.unique_minimum,
SeventeenClass.complete_gap, and OMA.solution for the reviewed declaration.
Every stage below is full Lean source. For independent parallel verification,
the accompanying Python utility reconstructs and checks the source modules.
The classification, exact witness, proof outline, reproduction instructions
and credits are in Erdos1052SeventeenClassification.md.
-/

-- @seventeen-stage {"module":"Mathematics","imports":["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1"],"header":"import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1\n","sha256":"c62defe2e7862c002854699419b7d7cbab846b01ab78f17db6eac025af316639"}

/-!
Within the unitary-perfect branch with repeated odd component 3^7, the dyadic level
4 modulo 8 is impossible once the exponent of two reaches 64, under the six-prime
core and ownership hypotheses of #69655. The argument also establishes a rational
gap for every extension of this core whose unused factors are 3, 3, 5 and 7.

The dyadic-row and chain-weight algorithm is adapted from @hkvst, PR #87843,
using @adammcarter’s path inequality and Mersenne tail. The capacity bound below
allows a reserve prime to occur several times. Our finite certificate and its
initial cancellation apply to the seventeen branch. The 5355/4096 cancellation
was previously recorded by @goncalomsdias in note #355914. @pat198707’s #84829,
based on @aroth01’s least-prime windows, handles a different residue class.
-/
namespace SeventeenCore
open Finset
open scoped BigOperators
def fixed : Finset ℕ := {3,17,23,137,547}
theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

theorem reserveProduct (O : List ℕ) (pr : ∀ q ∈ O, q.Prime) (r : ℕ) :
    O.prod.factorization r = O.count r := by
  induction O with
  | nil => simp
  | cons q O ih =>
    have hq := pr q List.mem_cons_self
    have hO : ∀ p ∈ O, p.Prime := fun p hp => pr p (List.mem_cons_of_mem _ hp)
    have nz := (List.prod_pos fun p hp => (hO p hp).pos).ne'
    rw [List.prod_cons, Nat.factorization_mul hq.ne_zero nz, Finsupp.add_apply, ih hO,
      hq.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : q=r
    · subst q; simp [add_comm]
    · simp [h,Ne.symm h]

theorem budgetList {R : Finset ℕ} {O : List ℕ} {a : ℕ}
    (pr : ∀ q ∈ R, q.Prime) (po : ∀ q ∈ O, q.Prime)
    (ledger : (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ O.count r + (if r ∈ R then 1 else 0) := by
  have nzR : (∏ q ∈ R,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).ne_zero)
  have nzO := (List.prod_pos fun q hq => (po q hq).pos).ne'
  have nzS : (∏ q ∈ R,(q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q (_ : q ∈ R) => Nat.succ_ne_zero q)
  have nz2 : 2^a ≠ 0 := pow_ne_zero _ (by decide)
  have dz : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have val := (Nat.factorization_le_iff_dvd nzS (mul_ne_zero (mul_ne_zero nz2 nzO) nzR)).mpr ledger r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (mul_ne_zero nz2 nzO) nzR, Nat.factorization_mul nz2 nzO,
    Finsupp.add_apply, dz, zero_add, reserveProduct O po r, factorProduct R pr r] using val

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^57 * A * (∏ q ∈ R,q) ≤ (2^57+1) * B * ∏ q ∈ R,(q+1)

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^57*A / (A*2^57-B*(2^57+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^57+1)*B*(U+1)^(E+1) < 2^57*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^57+1) < A*2^57) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^57
  let b := B*(2^57+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^57*A = (2*e+4)*(A*2^57) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]
/-- Small prime factors are checked in bulk. Larger factors in a row are stored
as base-64 digits, with the seventh bit indicating a following digit. -/
def readFactor : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | k+1, s =>
    let v := s%128
    if v < 64 then (v,s/128) else
      let tail := readFactor k (s/128)
      (v%64 + 64*tail.1,tail.2)

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  if p ∈ hits then (true,s) else
    let g := Nat.gcd p 2305567963945518424753102147331756070
    if properFactor p g then (true,s) else
      let factor := readFactor 12 s
      (properFactor p factor.1,factor.2)

theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  by_contra h
  simp [verifyCell,h,noFactor hp] at ok

def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
def jump (p : ℕ) : ℕ :=
  if knownComposite (2*p-1) then
    if knownComposite (4*p-1) then
      if knownComposite (6*p-1) then 4 else 3
    else 2
  else 1

def hitPrime (z : ℕ) := z/4
def hitJump (z : ℕ) := z%4+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (17*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (17*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 17*O.prod*p = d*(17*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), 
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (17*O.prod) (2^t)

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
    ¬ (2*j*p-1).Prime := by
  intro prime
  have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
    Bool.false_ne_true ((noFactor hp _).symm.trans h)
  by_cases a : knownComposite (2*p-1) = true
  · by_cases b : knownComposite (4*p-1) = true
    · by_cases c : knownComposite (6*p-1) = true
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
        · exact bad _ c prime
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
    · simp [jump,a,b] at lt
      obtain rfl : j=1 := by omega
      exact bad _ a prime
  · simp [jump,a] at lt
    omega

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  obtain ⟨a,hled⟩ := s.ledger
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := budgetList pr s.reserves hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by
      by_contra h
      have nR : r ∉ R := fun hr => h (Finset.mem_union_left _ hr)
      have nO : r ∉ O := fun hr => h (Finset.mem_union_right _ (List.mem_toFinset.mpr hr))
      rw [if_neg nR, List.count_eq_zero_of_not_mem nO] at b
      omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (internal : r ∈ R) (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    have nr : r ∉ O := fun h => s.free r h internal
    rw [if_pos internal, List.count_eq_zero_of_not_mem nr] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 h (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have into {p : ℕ} (hp : p ∈ V) : f p ∈ F := by
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)
  have cV' : V.card ≤ O.length := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F) (fun p hp => into hp),
      ← List.sum_toFinset_count_eq_length O]
    apply Finset.sum_le_sum
    intro r hr
    let T := V.filter fun p => f p = r
    have sub : T ⊆ R := fun p hp => bigR (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    by_cases ne : T.Nonempty
    · obtain ⟨p,hp⟩ := ne
      have eq := (Finset.mem_filter.mp hp).2
      have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      obtain ⟨prf,f2,_⟩ := (hf p).2.2.1 hne
      have br := budget r (eq ▸ prf) (eq ▸ f2)
      rw [if_neg (s.free r (List.mem_toFinset.mp hr)),add_zero] at br
      calc
        T.card = ∑ _p ∈ T, 1 := by simp
        _ ≤ ∑ p ∈ T, (p+1).factorization r := Finset.sum_le_sum fun q hq =>
          demand ((Finset.mem_filter.mp hq).2 ▸ (hf q).1) (eq ▸ prf)
        _ ≤ ∑ p ∈ R, (p+1).factorization r := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
        _ ≤ O.count r := br
    · change T.card ≤ O.count r
      simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  have tail := roots_bound s h5 ∅ (by simp) (fun p hp hlo _ => (not_lt_of_ge (no p hp) hlo).elim)
  simp only [Finset.prod_empty,one_mul] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^57*(A:ℚ) ≤ (2^57+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^57+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^57*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ
  deriving DecidableEq

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

theorem entries_complete {r : RowData} {w L H p i : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid = true) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (out : entries r w L H kept = some xs) :
    (⟨p,w,kept,jump p⟩ : Entry) ∈ xs := by
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨tag,cap⟩ := yes
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have small : j < r.k := by
      by_contra! h
      have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r.k+1 ≤ j+1))
      omega
    have peq : 2^j*(2*r.w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    have mem := verifyRow_sound r.k (2*r.w) r.cert j small ok.1 (peq ▸ hp)
    rw [peq] at mem
    obtain ⟨z,hz,val⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [val,lo,hi,nf]⟩,
      by simp only [ok.2 z hz,val]⟩
  · contradiction

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

theorem gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
    ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
      (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
      ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
  | [],d,_,_,kept,xs,_,h,_,yes => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨xs,by simpa [gather] using yes,fun _ h => h⟩
  | c::cs,d,_,_,kept,xs,pos,h,le,yes => by
    have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some left =>
      have lsub : ∀ e ∈ left, e ∈ xs := by
        by_cases cut : H < 2*(c*d)
        · simp [gather,el,cut] at yes
          exact fun e he => yes ▸ he
        · cases er : gather f H cs (c*d) kept with
          | none => simp [gather,el,cut,er] at yes
          | some right =>
            simp [gather,el,cut,er] at yes
            exact fun e he => yes ▸ List.mem_append_left _ he
      rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le el
        exact ⟨ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
          fun e he => lsub e (sub e he)⟩
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        have hv : 0 < v := by
          have rhs : cs.prod = v*W.prod := (split_resources hw).2
          apply Nat.pos_of_ne_zero
          intro hz
          exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
        have eq : d*(c*v)=(c*d)*v := by ring
        rw [eq] at le ⊢
        have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
        cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,er,not_lt_of_ge low] at yes
        | some right =>
          simp [gather,el,er,not_lt_of_ge low] at yes
          obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le er
          exact ⟨ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
    (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.j = jump e.p) :
    ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.j = jump e.p
  | [],d,kept,xs,yes => leaf d kept xs yes
  | c::cs,d,kept,xs,yes => by
    intro e he
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some l =>
      by_cases small : H < 2*(c*d)
      · simp [gather,el,small] at yes
        exact gather_agree H leaf cs d (c::kept) l el e (yes.symm ▸ he)
      · cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,small,er] at yes
        | some r =>
          simp [gather,el,small,er] at yes
          rw [←yes] at he
          exact (List.mem_append.mp he).elim (gather_agree H leaf cs d (c::kept) l el e)
            (gather_agree H leaf cs (c*d) kept r er e)

theorem collect_agree {pool : ℕ → RowData} (ok : ∀ w, (pool w).valid = true)
    {L H : ℕ} {O : List ℕ} {xs : List Entry} (yes : collect pool L H O = some xs) :
    ∀ e ∈ xs, e.j = jump e.p := by
  apply gather_agree H _ O 1 [] xs yes
  intro w kept ys out
  unfold entries at out
  split at out
  · cases out
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have val := ok w
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
    exact val.2 z (List.mem_filter.mp hz).1
  · contradiction

theorem collect_complete {pool : ℕ → RowData} (valid : ∀ w, (pool w).valid = true)
    {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry} (pos : ∀ c ∈ O, 0 < c)
    (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (yes : collect pool L H O = some xs) :
    (⟨p,w,F.reverse,jump p⟩ : Entry) ∈ xs := by
  have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at b
  have le : 2*(1*w) ≤ H := by simp only [one_mul]; omega
  obtain ⟨ys,ey,sub⟩ := gather_sound pos sp le yes
  simp only [one_mul,List.append_nil] at ey
  exact sub _ (entries_complete (valid w) ip eq hp lo hi nf ey)
theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^57*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^57+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^57*(A:ℚ) ≤ (2^57+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^57*(A:ℚ) ≤ (2^57+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^57*A*(H-1)^O.length*(H-3)*den ≤ (2^57+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

def sweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool
  | [],_,_ => true
  | e::es,X,Y =>
    let X' := X*(e.j*e.p-1)
    let Y' := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (Y' < X') || test e) && sweep test U es X' Y'

def lowerProd (xs : List Entry) := (xs.map (fun z => z.j*z.p-1)).prod
def upperProd (xs : List Entry) := (xs.map (fun z => z.j*(z.p+1))).prod

theorem sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.p < U) :
    ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
      X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true
  | [],_,_,h,_,_ => by simp at h
  | z::zs,X,Y,mem,bound,yes => by
    simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases List.mem_cons.mp mem with eq|inTail
    · subst z
      have ok := bound [] zs rfl
      simp only [lowerProd,upperProd,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one] at ok
      exact yes.1.resolve_left (fun bad => bad.elim (not_le_of_gt hi) (not_lt_of_ge ok))
    · apply sweep_find hi inTail _ yes.2
      intro a b eq
      have lend := bound (z::a) b (by simpa only [List.cons_append,List.cons.injEq,true_and] using eq)
      simpa only [lowerProd,upperProd,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lend

theorem sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.p)
    (cs : List Entry) (agree : ∀ z ∈ cs, z.j=jump z.p) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
      e.p ≤ q ∧ ∃ z ∈ cs, z.p=q) :
    ∀ a b, cs.insertionSort descending = a ++ e::b →
      (2^57*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
      ((2^57+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
  intro a b eq
  have sorted := List.pairwise_insertionSort descending cs
  rw [eq] at sorted
  obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sorted
  have pa : ∀ z ∈ a, e.p ≤ z.p := fun z hz => cross z hz e (by simp)
  have rightOrder := (List.pairwise_cons.mp right).1
  let qs := (e::a).map Entry.p
  have qlow : ∀ q ∈ qs, 2 ≤ q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hz with rfl|rest
    · exact low
    · exact low.trans (pa _ rest)
  have qc : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := by
    intro q hq hh hn
    obtain ⟨le,z,hz,eqz⟩ := cover q hq hh hn
    have hz' := (List.perm_insertionSort descending cs).mem_iff.mpr hz
    rw [eq] at hz'
    rcases List.mem_append.mp hz' with first|rest
    · exact List.mem_map.mpr ⟨z,List.mem_cons_of_mem _ first,eqz⟩
    rcases List.mem_cons.mp rest with he|last
    · exact List.mem_map.mpr ⟨e,by simp,he ▸ eqz⟩
    · have zle := rightOrder z last
      exact List.mem_map.mpr ⟨e,by simp,le_antisymm le (eqz ▸ zle)⟩
  have correct (z : Entry) (hz : z ∈ e::a) : z.j=jump z.p := by
    apply agree z
    apply (List.perm_insertionSort descending cs).mem_iff.mp
    rw [eq]
    rcases List.mem_cons.mp hz with hz|hz
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hz))
    · exact List.mem_append_left _ hz
  have minus : ((e::a).map (fun z => z.j*z.p-1)) = (e::a).map (fun z => jump z.p*z.p-1) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have plus : ((e::a).map (fun z => z.j*(z.p+1))) = (e::a).map (fun z => jump z.p*(z.p+1)) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have h := reach_numbers s high qs qlow qc
  simp only [lowerProd,upperProd,minus,plus]
  simpa only [qs,List.map_map,Function.comp_def] using h
def ordered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_ => false
  | k+1,N,t,O =>
    if cut N t O then true else
      let A := 17*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^57*A*(H-1)^O.length*(H-3)
      let Y := (2^57+1)*B*(H+1)^(O.length+1)
      decide (B*(2^57+1) < A*2^57) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.eraseDups.insertionSort descending) X Y)

theorem ordered_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid = true)
    (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
    ∀ k N t O, ordered pool cut k N t O = true → Dead N t O
  | 0,_,_,_,h => by simp [ordered] at h
  | k+1,N,t,O,h => by
    intro R s
    by_cases done : cut N t O = true
    · exact closed N t O done R s
    let A := 17*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [ordered,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨z,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least z hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.eraseDups.insertionSort descending) (2^57*A*(H-1)^O.length*(H-3)) ((2^57+1)*B*(H+1)^(O.length+1))) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.p=q := by
        intro q hq hh hn
        obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
        have he := collect_complete valid pos sp ip eq (s.primes q hq).1 (lb q hq) hh (free q hq) ec
        exact ⟨least q hq,_,he,rfl⟩
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      have he := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      let e : Entry := ⟨p,w,F.reverse,jump p⟩
      have reach := sorted_reach s high e (s.primes p hp).1.two_le cs.eraseDups (fun z hz => collect_agree valid ec z (List.mem_eraseDups.mp hz)) (fun q hq hH hnr => by
        obtain ⟨ql,z,hz,eq⟩ := cover q hq hH hnr
        exact ⟨ql,z,List.mem_eraseDups.mpr hz,eq⟩)
      have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending cs.eraseDups).mem_iff.mpr (List.mem_eraseDups.mpr he)) reach pass
      exact ordered_sound pool valid cut closed k _ _ _ recur _ (next_dyadic s hp least sp eq)


inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

def GoodTree.join (r : RowData) (l h : GoodTree) (hr : r.valid = true) : GoodTree :=
  ⟨.n r l.tree h.tree, by simp only [RowTree.valid,hr,l.valid,h.valid,Bool.and_true]⟩


def tip (r : RowData) : RowTree := .n r .x .x
def leaf (w k c : ℕ) : RowTree := .n ⟨w,k,[],c⟩ .x .x
def branch (w k c : ℕ) (l h : RowTree) : RowTree := .n ⟨w,k,[],c⟩ l h



end SeventeenCore

-- @seventeen-stage {"module":"Efficient","imports":["Mathematics"],"header":"import Mathematics\n","sha256":"e66f8ac7bef14e992133ca76bffc7dc40dcd660060182786f83575294dd67129"}
/-! Optional duplicate elimination. The proof uses membership coverage and tolerates any remaining duplicate. -/
namespace SeventeenCore
open Finset
def selection (O : List ℕ) (cs : List Entry) : List Entry :=
  if 1 < O.count 3 then cs.eraseDups else cs
theorem mem_selection (O : List ℕ) (cs : List Entry) (e : Entry) :
    e ∈ selection O cs ↔ e ∈ cs := by
  unfold selection
  split
  · exact List.mem_eraseDups
  · rfl
def efficient (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_ => false
  | k+1,N,t,O =>
    if cut N t O then true else
      let A := 17*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^57*A*(H-1)^O.length*(H-3)
      let Y := (2^57+1)*B*(H+1)^(O.length+1)
      decide (B*(2^57+1) < A*2^57) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => efficient pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U ((selection O cs).insertionSort descending) X Y)

theorem efficient_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid = true)
    (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
    ∀ k N t O, efficient pool cut k N t O = true → Dead N t O
  | 0,_,_,_,h => by simp [efficient] at h
  | k+1,N,t,O,h => by
    intro R s
    by_cases done : cut N t O = true
    · exact closed N t O done R s
    let A := 17*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [efficient,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨z,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least z hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => efficient pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U ((selection O cs).insertionSort descending) (2^57*A*(H-1)^O.length*(H-3)) ((2^57+1)*B*(H+1)^(O.length+1))) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.p=q := by
        intro q hq hh hn
        obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
        have he := collect_complete valid pos sp ip eq (s.primes q hq).1 (lb q hq) hh (free q hq) ec
        exact ⟨least q hq,_,he,rfl⟩
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      have he := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      let e : Entry := ⟨p,w,F.reverse,jump p⟩
      have reach := sorted_reach s high e (s.primes p hp).1.two_le (selection O cs) (fun z hz => collect_agree valid ec z ((mem_selection O cs _).mp hz)) (fun q hq hH hnr => by
        obtain ⟨ql,z,hz,eq⟩ := cover q hq hH hnr
        exact ⟨ql,z,(mem_selection O cs _).mpr hz,eq⟩)
      have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending (selection O cs)).mem_iff.mpr ((mem_selection O cs _).mpr he)) reach pass
      exact efficient_sound pool valid cut closed k _ _ _ recur _ (next_dyadic s hp least sp eq)


end SeventeenCore

-- @seventeen-stage {"module":"ArithmeticReplay","imports":["Mathematics"],"header":"import Mathematics\n","sha256":"15b65f7de6a285b0f00e81d972c3b68cb7280d3d7d454983c71e8958d463c0e7"}
/-! Primitive-recursive replay of the dyadic certificates. -/
namespace SeventeenCore

noncomputable def directSeek (w : ℕ) : RowTree → RowData :=
  RowTree.rec default fun r _ _ left right =>
    if w = r.w then r else if w < r.w then left else right

theorem directSeek_eq (w : ℕ) (tree : RowTree) : directSeek w tree = tree.seek w := by
  induction tree with
  | x => rfl
  | n r l h il ih => simp only [directSeek,RowTree.seek] at il ih ⊢; rw [il,ih]

def directGather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry) :=
  List.rec f fun c _ rest d kept => do
    let left ← rest d (c::kept)
    if H < 2*(c*d) then return left
    let right ← rest (c*d) kept
    return left ++ right

theorem directGather_eq (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) :
    directGather f H O = gather f H O := by
  induction O with
  | nil => rfl
  | cons c O ih =>
    funext d kept
    simp only [directGather] at ih ⊢
    rw [ih,gather]

def directSweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) fun e _ rest X Y =>
    let x := X*(e.j*e.p-1)
    let y := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (y < x) || test e) && rest x y

theorem directSweep_eq (test : Entry → Bool) (U : ℕ) (es : List Entry) :
    directSweep test U es = sweep test U es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext x y
    simp only [directSweep] at ih ⊢
    rw [ih,sweep]

def filterMapRaw {α β : Type} (pred : α → Bool) (pack : α → β) : List α → List β :=
  List.rec [] fun x _ out => Bool.rec out (pack x :: out) (pred x)

theorem filterMapRaw_eq {α β : Type} (pred : α → Bool) (pack : α → β) (xs : List α) :
    filterMapRaw pred pack xs = (xs.filter pred).map pack := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterMapRaw] at ih ⊢
    rw [ih,List.filter_cons]
    cases e : pred x <;> rfl

def directEntries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (filterMapRaw (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) &&
      (decide (547 < p) || decide (p ∉ fixed))) (fun z => ⟨hitPrime z,w,kept,hitJump z⟩) r.hits)
  else none

theorem directEntries_eq (r : RowData) (w L H : ℕ) (kept : List ℕ) :
    directEntries r w L H kept = entries r w L H kept := by
  simp only [directEntries,entries,filterMapRaw_eq]

def directOrdered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) fun _ rest N t O =>
    if cut N t O then true else
      let A := 17*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let x := 2^57*A*(H-1)^O.length*(H-3)
      let y := (2^57+1)*B*(H+1)^(O.length+1)
      decide (B*(2^57+1) < A*2^57) && (decide (U ≤ L) ||
        match directGather (fun w kept => directEntries (pool w) w L H kept) H O 1 [] with
        | none => false
        | some es => directSweep (fun e => rest (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (es.eraseDups.insertionSort descending) x y)

theorem directOrdered_eq (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : ℕ) :
    directOrdered pool cut k = ordered pool cut k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext N t O
    simp only [directOrdered] at ih ⊢
    rw [ih,ordered]
    simp only [collect,directGather_eq,directEntries_eq,directSweep_eq]
    rfl
end SeventeenCore

-- @seventeen-stage {"module":"FasterReplay","imports":["Efficient","ArithmeticReplay"],"header":"import Efficient\nimport ArithmeticReplay\n","sha256":"9e9c534074ab9f1f27b67ab071785f559b278e6724b64f61753eaa0399fa0c53"}
namespace SeventeenCore
def fasterOrdered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) fun _ rest N t O =>
    if cut N t O then true else
      let A := 17*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let x := 2^57*A*(H-1)^O.length*(H-3)
      let y := (2^57+1)*B*(H+1)^(O.length+1)
      decide (B*(2^57+1) < A*2^57) && (decide (U ≤ L) ||
        match directGather (fun w kept => directEntries (pool w) w L H kept) H O 1 [] with
        | none => false
        | some es => directSweep (fun e => rest (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U ((selection O es).insertionSort descending) x y)

theorem fasterOrdered_eq (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : ℕ) :
    fasterOrdered pool cut k = efficient pool cut k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext N t O
    simp only [fasterOrdered] at ih ⊢
    rw [ih,efficient]
    simp only [collect,directGather_eq,directEntries_eq,directSweep_eq]
    rfl
end SeventeenCore

-- @seventeen-stage {"module":"Gap","imports":["Mathematics"],"header":"import Mathematics\n","sha256":"d482d3fc3679bf9cb78c3b07468707de93586d51cc443ba4e1c13df54cb90e34"}
/-! Unbounded separation for the seed 17 and a uniform odd-part budget. -/
namespace SeventeenCore
open Finset

theorem ledger_iff (U : Finset ℕ) (D : ℕ) :
    (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ D ↔
    ∃ a : ℕ, (∏p∈U,(p+1)) ∣ 2^a*D := by
  let V := ∏ p ∈ U, ((p+1)/2^((p+1).factorization 2))
  let e := ∑ p ∈ U,(p+1).factorization 2
  have split : 2^e * V = ∏ p ∈ U,(p+1) := by
    dsimp only [e,V]
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have cop : V.Coprime 2 := Nat.coprime_prod_left_iff.mpr (fun p _ => (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm)
  constructor
  · intro dv
    exact ⟨e, split ▸ Nat.mul_dvd_mul_left (2^e) dv⟩
  · rintro ⟨a,h⟩
    have d : V ∣ 2^a*D := (split ▸ (dvd_mul_left V (2^e))).trans h
    exact (cop.pow_right a).dvd_of_dvd_mul_left d

theorem separation {U : Finset ℕ} (dead : Dead 5 8 [3,3,3])
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) :
    (2^57+1)*256*(∏p∈U,(p+1)) < 2^57*459*(∏p∈U,p) := by
  by_contra! near
  apply dead U
  obtain ⟨e,he⟩ := (ledger_iff _ _).mp budget
  have he' : (∏p∈U,(p+1)) ∣ 2^e*27*(∏p∈U,p) := by simpa only [Nat.mul_assoc] using he
  refine ⟨fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,?_,?_,?_,?_,⟨e,he'⟩,short,near⟩
  · intro q h
    have e : q=3 := by simpa using h
    exact e ▸ Nat.prime_three
  · intro q h hu
    have e : q=3 := by simpa using h
    have := (pr q hu).2.1
    omega
  · intro p h hu
    change p ∈ insert 3 ({17,23,137,547}:Finset ℕ) at h
    rcases Finset.mem_insert.mp h with eq|hm
    · have := (pr p hu).2.1; omega
    · exact (pr p hu).2.2 hm
  · intro q hq
    obtain ⟨hp,hgt,_⟩ := pr q hq
    have ne : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega

theorem rational_separation {U : Finset ℕ} (dead : Dead 5 8 [3,3,3])
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 27*17*(∏p∈U,p)) :
    ((256*(∏p∈U,(p+1)):ℕ):ℚ)/(27*17*(∏p∈U,p):ℕ) < (2:ℚ)^57/(2^57+1) := by
  have h := separation dead pr budget short
  have hv : 0 < ∏p∈U,p := Finset.prod_pos (fun p hp => (pr p hp).1.pos)
  let A : ℕ := 256*(∏p∈U,(p+1))
  let B : ℕ := 459*(∏p∈U,p)
  change (A:ℚ)/(B:ℚ) < (2:ℚ)^57/(2^57+1)
  have posB : 0 < B := Nat.mul_pos (by decide : 0<459) hv
  apply (div_lt_div_iff₀ (by exact_mod_cast posB) (by positivity)).mpr
  have ir : A*(2^57+1) < 2^57*B := by simpa only [A,B,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h
  exact_mod_cast ir
end SeventeenCore

-- @seventeen-stage {"module":"Primes","imports":["Mathematics"],"header":"import Mathematics\n","sha256":"8502e182d36770d9a190999d1950c521f84273808028082ab477d3cf4dfede2d"}
/-! Lucas certificates for the numerical support and finite dyadic levels. -/
namespace SeventeenCore
theorem binPow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

theorem prime_of_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ factors, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (by simpa only [binPow_eq] using hpow) ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hx
  have hqr := (Nat.prime_dvd_prime_iff_eq hq (hprimes (r, e) hr)).mp
    (hq.dvd_of_dvd_pow hqx)
  subst q
  simpa only [binPow_eq] using hproper (r, e) hr

theorem cert5 : Nat.Prime 5 := by norm_num1
theorem cert7 : Nat.Prime 7 := by norm_num1
theorem cert11 : Nat.Prime 11 := by norm_num1
theorem cert19 : Nat.Prime 19 := by norm_num1
theorem cert31 : Nat.Prime 31 := by norm_num1
theorem cert37 : Nat.Prime 37 := by norm_num1
theorem cert43 : Nat.Prime 43 := by norm_num1
theorem cert47 : Nat.Prime 47 := by norm_num1
theorem cert61 : Nat.Prime 61 := by norm_num1
theorem cert127 : Nat.Prime 127 := by norm_num1
theorem cert601 : Nat.Prime 601 := by norm_num1
theorem cert751 : Nat.Prime 751 := by norm_num1
theorem cert8191 : Nat.Prime 8191 := by norm_num1
theorem cert37591 : Nat.Prime 37591 := by norm_num1
theorem cert2 : Nat.Prime 2 := by norm_num1
theorem cert3 : Nat.Prime 3 := by norm_num1
theorem cert13 : Nat.Prime 13 := by norm_num1
theorem cert263 : Nat.Prime 263 := by norm_num1
theorem cert307711 : Nat.Prime 307711 := by
  refine prime_of_certificate 307711 3 [(2,1), (3,2), (5,1), (13,1), (263,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert13
  · exact cert263
theorem cert16657 : Nat.Prime 16657 := by norm_num1
theorem cert499711 : Nat.Prime 499711 := by
  refine prime_of_certificate 499711 3 [(2,1), (3,1), (5,1), (16657,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert16657
theorem cert73 : Nat.Prime 73 := by norm_num1
theorem cert524287 : Nat.Prime 524287 := by
  refine prime_of_certificate 524287 3 [(2,1), (3,3), (7,1), (19,1), (73,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert19
  · exact cert73
theorem cert53 : Nat.Prime 53 := by norm_num1
theorem cert157 : Nat.Prime 157 := by norm_num1
theorem cert1048447 : Nat.Prime 1048447 := by
  refine prime_of_certificate 1048447 5 [(2,1), (3,2), (7,1), (53,1), (157,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert53
  · exact cert157
theorem cert1048573 : Nat.Prime 1048573 := by
  refine prime_of_certificate 1048573 2 [(2,2), (3,3), (7,1), (19,1), (73,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert19
  · exact cert73
theorem cert2096893 : Nat.Prime 2096893 := by
  refine prime_of_certificate 2096893 2 [(2,2), (3,2), (7,1), (53,1), (157,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert53
  · exact cert157
theorem cert103 : Nat.Prime 103 := by norm_num1
theorem cert181 : Nat.Prime 181 := by norm_num1
theorem cert6152191 : Nat.Prime 6152191 := by
  refine prime_of_certificate 6152191 11 [(2,1), (3,1), (5,1), (11,1), (103,1), (181,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert11
  · exact cert103
  · exact cert181
theorem cert23 : Nat.Prime 23 := by norm_num1
theorem cert41 : Nat.Prime 41 := by norm_num1
theorem cert6959 : Nat.Prime 6959 := by norm_num1
theorem cert196870111 : Nat.Prime 196870111 := by
  refine prime_of_certificate 196870111 6 [(2,1), (3,1), (5,1), (23,1), (41,1), (6959,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert23
  · exact cert41
  · exact cert6959
theorem cert17 : Nat.Prime 17 := by norm_num1
theorem cert71 : Nat.Prime 71 := by norm_num1
theorem cert17443 : Nat.Prime 17443 := by norm_num1
theorem cert2147477503 : Nat.Prime 2147477503 := by
  refine prime_of_certificate 2147477503 5 [(2,1), (3,1), (17,2), (71,1), (17443,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert17
  · exact cert71
  · exact cert17443
theorem cert59 : Nat.Prime 59 := by norm_num1
theorem cert2520768511 : Nat.Prime 2520768511 := by
  refine prime_of_certificate 2520768511 15 [(2,1), (3,2), (5,1), (13,2), (53,2), (59,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert13
  · exact cert53
  · exact cert59
theorem cert83 : Nat.Prime 83 := by norm_num1
theorem cert1753 : Nat.Prime 1753 := by norm_num1
theorem cert37321 : Nat.Prime 37321 := by norm_num1
theorem cert10860336359 : Nat.Prime 10860336359 := by
  refine prime_of_certificate 10860336359 11 [(2,1), (83,1), (1753,1), (37321,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert83
  · exact cert1753
  · exact cert37321
theorem cert6451039797247 : Nat.Prime 6451039797247 := by
  refine prime_of_certificate 6451039797247 5 [(2,1), (3,3), (11,1), (10860336359,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert11
  · exact cert10860336359
theorem cert2593 : Nat.Prime 2593 := by norm_num1
theorem cert3187 : Nat.Prime 3187 := by norm_num1
theorem cert11243 : Nat.Prime 11243 := by norm_num1
theorem cert1858218530261 : Nat.Prime 1858218530261 := by
  refine prime_of_certificate 1858218530261 2 [(2,2), (5,1), (2593,1), (3187,1), (11243,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert2593
  · exact cert3187
  · exact cert11243
theorem cert4292484804902911 : Nat.Prime 4292484804902911 := by
  refine prime_of_certificate 4292484804902911 3 [(2,1), (3,1), (5,1), (7,1), (11,1), (1858218530261,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert7
  · exact cert11
  · exact cert1858218530261
theorem cert547 : Nat.Prime 547 := by norm_num1
theorem cert593 : Nat.Prime 593 := by norm_num1
theorem cert787 : Nat.Prime 787 := by norm_num1
theorem cert1367 : Nat.Prime 1367 := by norm_num1
theorem cert10793833 : Nat.Prime 10793833 := by
  refine prime_of_certificate 10793833 5 [(2,3), (3,1), (7,1), (47,1), (1367,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert47
  · exact cert1367
theorem cert82663483199455231 : Nat.Prime 82663483199455231 := by
  refine prime_of_certificate 82663483199455231 15 [(2,1), (3,1), (5,1), (547,1), (593,1), (787,1), (10793833,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert547
  · exact cert593
  · exact cert787
  · exact cert10793833
theorem cert1913 : Nat.Prime 1913 := by norm_num1
theorem cert8707 : Nat.Prime 8707 := by norm_num1
theorem cert2931542417 : Nat.Prime 2931542417 := by
  refine prime_of_certificate 2931542417 3 [(2,4), (11,1), (1913,1), (8707,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert11
  · exact cert1913
  · exact cert8707
theorem cert241 : Nat.Prime 241 := by norm_num1
theorem cert15790321 : Nat.Prime 15790321 := by
  refine prime_of_certificate 15790321 19 [(2,4), (3,2), (5,1), (7,1), (13,1), (241,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert7
  · exact cert13
  · exact cert241
theorem cert858001 : Nat.Prime 858001 := by
  refine prime_of_certificate 858001 17 [(2,4), (3,1), (5,3), (11,1), (13,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert11
  · exact cert13
end SeventeenCore

-- @seventeen-stage {"module":"Optimal","imports":["Primes","Gap"],"header":"import Primes\nimport Gap\n","sha256":"595b18998555ae3a4f74650c10f299829004280363c1b9d8ffed63b5c9462c23"}
/-! A concrete prime support showing optimality among reciprocal dyadic tolerances. -/
namespace SeventeenCore
open Finset
def tightExample : Finset ℕ := ([5, 7, 11, 19, 31, 37, 43, 47, 61, 127, 601, 751, 8191, 37591, 307711, 499711, 524287, 1048447, 1048573, 2096893, 6152191, 196870111, 2147477503, 2520768511, 6451039797247, 4292484804902911, 82663483199455231] : List ℕ).toFinset

theorem tight_primes : ∀ p ∈ tightExample, p.Prime := by
  intro p hp
  simp only [tightExample,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert5
  · exact cert7
  · exact cert11
  · exact cert19
  · exact cert31
  · exact cert37
  · exact cert43
  · exact cert47
  · exact cert61
  · exact cert127
  · exact cert601
  · exact cert751
  · exact cert8191
  · exact cert37591
  · exact cert307711
  · exact cert499711
  · exact cert524287
  · exact cert1048447
  · exact cert1048573
  · exact cert2096893
  · exact cert6152191
  · exact cert196870111
  · exact cert2147477503
  · exact cert2520768511
  · exact cert6451039797247
  · exact cert4292484804902911
  · exact cert82663483199455231

theorem tight_admissible :
    (∀ p ∈ tightExample, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547}:Finset ℕ)) ∧
    (∏ p ∈ tightExample, ((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏ p ∈ tightExample,p) := by
  have rest : ∀ p ∈ tightExample, 3 < p ∧ p ∉ ({17,23,137,547}:Finset ℕ) := by decide +kernel
  refine ⟨fun p hp => ⟨tight_primes p hp,rest p hp⟩,(ledger_iff _ _).mpr ⟨230,?_⟩⟩
  decide +kernel

theorem tight_window :
    tightExample.card = 27 ∧
    tightExample ⊆ range (2^128+1) ∧
    256*(∏ p ∈ tightExample,(p+1)) < 459*(∏ p ∈ tightExample,p) ∧
    2^56*459*(∏ p ∈ tightExample,p) ≤ (2^56+1)*256*(∏ p ∈ tightExample,(p+1)) := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  have bound : ∀ p ∈ tightExample, p < 2^128+1 := by decide +kernel
  exact fun p h => Finset.mem_range.mpr (bound p h)
end SeventeenCore

-- @seventeen-stage {"module":"Prefixes","imports":["Gap"],"header":"import Gap\n","sha256":"cb96460236c8e11a3db6332ad35b8db84bd0f4a472f3a53033f8ba77fb0e96b9"}
/-! Ordered prefixes of a finite prime support, with a state for a mismatch. -/
namespace PrimePrefix
open Finset
inductive Starts : List ℕ → Finset ℕ → Prop
  | nil (R : Finset ℕ) : Starts [] R
  | cons {p : ℕ} {xs : List ℕ} {R : Finset ℕ} :
      p ∈ R → (∀ q ∈ R, p ≤ q) → Starts xs (R.erase p) → Starts (p::xs) R

def Wanted : Option (List ℕ) → Finset ℕ → Prop
  | none, _ => False
  | some xs, R => Starts xs R

def advance : Option (List ℕ) → ℕ → Option (List ℕ)
  | none, _ => none
  | some [], _ => some []
  | some (q::xs), p => if p=q then some xs else none

theorem restore {z : Option (List ℕ)} {R : Finset ℕ} {p : ℕ}
    (hp : p ∈ R) (low : ∀ q ∈ R, p ≤ q)
    (tail : Wanted (advance z p) (R.erase p)) : Wanted z R := by
  cases z with
  | none => exact tail
  | some xs =>
    cases xs with
    | nil => exact Starts.nil _
    | cons q xs =>
      by_cases h : p=q
      · subst q
        exact Starts.cons hp low (by simpa [advance,Wanted] using tail)
      · simp only [advance,if_neg h,Wanted] at tail

theorem Starts.subset {xs : List ℕ} {R : Finset ℕ} (h : Starts xs R) : xs.toFinset ⊆ R := by
  induction h with
  | nil => simp
  | @cons p xs R hp _ _ ih =>
    rw [List.toFinset_cons,Finset.insert_subset_iff]
    exact ⟨hp,ih.trans (Finset.erase_subset _ _)⟩

theorem Starts.length_le {xs : List ℕ} {R : Finset ℕ} (h : Starts xs R) : xs.length ≤ R.card := by
  induction h with
  | nil => simp
  | @cons p xs R hp _ _ ih =>
    rw [Finset.card_erase_of_mem hp] at ih
    have pos := Finset.card_pos.mpr ⟨p,hp⟩
    simp only [List.length_cons]
    omega

theorem Starts.eq_of_length {xs : List ℕ} {R : Finset ℕ} (h : Starts xs R)
    (hc : xs.length=R.card) : xs.toFinset=R := by
  induction h with
  | nil S =>
    have hz : S.card = 0 := hc.symm
    simpa only [List.toFinset_nil] using (Finset.card_eq_zero.mp hz).symm
  | @cons p xs R hp _ _ ih =>
    have card : xs.length=(R.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      simp only [List.length_cons] at hc
      omega
    rw [List.toFinset_cons,ih card,Finset.insert_erase hp]
end PrimePrefix

-- @seventeen-stage {"module":"NearMath","imports":["OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1"],"header":"import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1\n","sha256":"1162a33a16358ff5c19ae8c62f6551f416ae492dced01501222d33480ff870e1"}

/-!
Within the unitary-perfect branch with repeated odd component 3^7, the dyadic level
4 modulo 8 is impossible once the exponent of two reaches 64, under the six-prime
core and ownership hypotheses of #69655. The argument also establishes a rational
gap for every extension of this core whose unused factors are 3, 3, 5 and 7.

The dyadic-row and chain-weight algorithm is adapted from @hkvst, PR #87843,
using @adammcarter’s path inequality and Mersenne tail. The capacity bound below
allows a reserve prime to occur several times. Our finite certificate and its
initial cancellation apply to the seventeen branch. The 5355/4096 cancellation
was previously recorded by @goncalomsdias in note #355914. @pat198707’s #84829,
based on @aroth01’s least-prime windows, handles a different residue class.
-/
namespace SeventeenClass
open Finset
open scoped BigOperators
def fixed : Finset ℕ := {3,17,23,137,547}
theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

theorem reserveProduct (O : List ℕ) (pr : ∀ q ∈ O, q.Prime) (r : ℕ) :
    O.prod.factorization r = O.count r := by
  induction O with
  | nil => simp
  | cons q O ih =>
    have hq := pr q List.mem_cons_self
    have hO : ∀ p ∈ O, p.Prime := fun p hp => pr p (List.mem_cons_of_mem _ hp)
    have nz := (List.prod_pos fun p hp => (hO p hp).pos).ne'
    rw [List.prod_cons, Nat.factorization_mul hq.ne_zero nz, Finsupp.add_apply, ih hO,
      hq.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : q=r
    · subst q; simp [add_comm]
    · simp [h,Ne.symm h]

theorem budgetList {R : Finset ℕ} {O : List ℕ} {a : ℕ}
    (pr : ∀ q ∈ R, q.Prime) (po : ∀ q ∈ O, q.Prime)
    (ledger : (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ O.count r + (if r ∈ R then 1 else 0) := by
  have nzR : (∏ q ∈ R,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).ne_zero)
  have nzO := (List.prod_pos fun q hq => (po q hq).pos).ne'
  have nzS : (∏ q ∈ R,(q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q (_ : q ∈ R) => Nat.succ_ne_zero q)
  have nz2 : 2^a ≠ 0 := pow_ne_zero _ (by decide)
  have dz : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have val := (Nat.factorization_le_iff_dvd nzS (mul_ne_zero (mul_ne_zero nz2 nzO) nzR)).mpr ledger r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (mul_ne_zero nz2 nzO) nzR, Nat.factorization_mul nz2 nzO,
    Finsupp.add_apply, dz, zero_add, reserveProduct O po r, factorProduct R pr r] using val

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^56 * A * (∏ q ∈ R,q) ≤ (2^56+1) * B * ∏ q ∈ R,(q+1)

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^56*A / (A*2^56-B*(2^56+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^56+1)*B*(U+1)^(E+1) < 2^56*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^56+1) < A*2^56) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^56
  let b := B*(2^56+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^56*A = (2*e+4)*(A*2^56) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]
/-- Small prime factors are checked in bulk. Larger factors in a row are stored
as base-64 digits, with the seventh bit indicating a following digit. -/
def readFactor : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | k+1, s =>
    let v := s%128
    if v < 64 then (v,s/128) else
      let tail := readFactor k (s/128)
      (v%64 + 64*tail.1,tail.2)

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  if p ∈ hits then (true,s) else
    let g := Nat.gcd p 2305567963945518424753102147331756070
    if properFactor p g then (true,s) else
      let factor := readFactor 12 s
      (properFactor p factor.1,factor.2)

theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  by_contra h
  simp [verifyCell,h,noFactor hp] at ok

def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
def jump (p : ℕ) : ℕ :=
  if knownComposite (2*p-1) then
    if knownComposite (4*p-1) then
      if knownComposite (6*p-1) then 4 else 3
    else 2
  else 1

def hitPrime (z : ℕ) := z/4
def hitJump (z : ℕ) := z%4+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (17*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (17*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 17*O.prod*p = d*(17*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), 
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (17*O.prod) (2^t)

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
    ¬ (2*j*p-1).Prime := by
  intro prime
  have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
    Bool.false_ne_true ((noFactor hp _).symm.trans h)
  by_cases a : knownComposite (2*p-1) = true
  · by_cases b : knownComposite (4*p-1) = true
    · by_cases c : knownComposite (6*p-1) = true
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
        · exact bad _ c prime
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
    · simp [jump,a,b] at lt
      obtain rfl : j=1 := by omega
      exact bad _ a prime
  · simp [jump,a] at lt
    omega

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  obtain ⟨a,hled⟩ := s.ledger
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := budgetList pr s.reserves hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by
      by_contra h
      have nR : r ∉ R := fun hr => h (Finset.mem_union_left _ hr)
      have nO : r ∉ O := fun hr => h (Finset.mem_union_right _ (List.mem_toFinset.mpr hr))
      rw [if_neg nR, List.count_eq_zero_of_not_mem nO] at b
      omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (internal : r ∈ R) (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    have nr : r ∉ O := fun h => s.free r h internal
    rw [if_pos internal, List.count_eq_zero_of_not_mem nr] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 h (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have into {p : ℕ} (hp : p ∈ V) : f p ∈ F := by
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)
  have cV' : V.card ≤ O.length := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F) (fun p hp => into hp),
      ← List.sum_toFinset_count_eq_length O]
    apply Finset.sum_le_sum
    intro r hr
    let T := V.filter fun p => f p = r
    have sub : T ⊆ R := fun p hp => bigR (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    by_cases ne : T.Nonempty
    · obtain ⟨p,hp⟩ := ne
      have eq := (Finset.mem_filter.mp hp).2
      have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      obtain ⟨prf,f2,_⟩ := (hf p).2.2.1 hne
      have br := budget r (eq ▸ prf) (eq ▸ f2)
      rw [if_neg (s.free r (List.mem_toFinset.mp hr)),add_zero] at br
      calc
        T.card = ∑ _p ∈ T, 1 := by simp
        _ ≤ ∑ p ∈ T, (p+1).factorization r := Finset.sum_le_sum fun q hq =>
          demand ((Finset.mem_filter.mp hq).2 ▸ (hf q).1) (eq ▸ prf)
        _ ≤ ∑ p ∈ R, (p+1).factorization r := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
        _ ≤ O.count r := br
    · change T.card ≤ O.count r
      simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  have tail := roots_bound s h5 ∅ (by simp) (fun p hp hlo _ => (not_lt_of_ge (no p hp) hlo).elim)
  simp only [Finset.prod_empty,one_mul] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^56*(A:ℚ) ≤ (2^56+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^56+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^56*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ
  deriving DecidableEq

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

theorem entries_complete {r : RowData} {w L H p i : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid = true) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (out : entries r w L H kept = some xs) :
    (⟨p,w,kept,jump p⟩ : Entry) ∈ xs := by
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨tag,cap⟩ := yes
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have small : j < r.k := by
      by_contra! h
      have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r.k+1 ≤ j+1))
      omega
    have peq : 2^j*(2*r.w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    have mem := verifyRow_sound r.k (2*r.w) r.cert j small ok.1 (peq ▸ hp)
    rw [peq] at mem
    obtain ⟨z,hz,val⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [val,lo,hi,nf]⟩,
      by simp only [ok.2 z hz,val]⟩
  · contradiction

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

theorem gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
    ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
      (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
      ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
  | [],d,_,_,kept,xs,_,h,_,yes => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨xs,by simpa [gather] using yes,fun _ h => h⟩
  | c::cs,d,_,_,kept,xs,pos,h,le,yes => by
    have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some left =>
      have lsub : ∀ e ∈ left, e ∈ xs := by
        by_cases cut : H < 2*(c*d)
        · simp [gather,el,cut] at yes
          exact fun e he => yes ▸ he
        · cases er : gather f H cs (c*d) kept with
          | none => simp [gather,el,cut,er] at yes
          | some right =>
            simp [gather,el,cut,er] at yes
            exact fun e he => yes ▸ List.mem_append_left _ he
      rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le el
        exact ⟨ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
          fun e he => lsub e (sub e he)⟩
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        have hv : 0 < v := by
          have rhs : cs.prod = v*W.prod := (split_resources hw).2
          apply Nat.pos_of_ne_zero
          intro hz
          exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
        have eq : d*(c*v)=(c*d)*v := by ring
        rw [eq] at le ⊢
        have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
        cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,er,not_lt_of_ge low] at yes
        | some right =>
          simp [gather,el,er,not_lt_of_ge low] at yes
          obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le er
          exact ⟨ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
    (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.j = jump e.p) :
    ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.j = jump e.p
  | [],d,kept,xs,yes => leaf d kept xs yes
  | c::cs,d,kept,xs,yes => by
    intro e he
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some l =>
      by_cases small : H < 2*(c*d)
      · simp [gather,el,small] at yes
        exact gather_agree H leaf cs d (c::kept) l el e (yes.symm ▸ he)
      · cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,small,er] at yes
        | some r =>
          simp [gather,el,small,er] at yes
          rw [←yes] at he
          exact (List.mem_append.mp he).elim (gather_agree H leaf cs d (c::kept) l el e)
            (gather_agree H leaf cs (c*d) kept r er e)

theorem collect_agree {pool : ℕ → RowData} (ok : ∀ w, (pool w).valid = true)
    {L H : ℕ} {O : List ℕ} {xs : List Entry} (yes : collect pool L H O = some xs) :
    ∀ e ∈ xs, e.j = jump e.p := by
  apply gather_agree H _ O 1 [] xs yes
  intro w kept ys out
  unfold entries at out
  split at out
  · cases out
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have val := ok w
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
    exact val.2 z (List.mem_filter.mp hz).1
  · contradiction

theorem collect_complete {pool : ℕ → RowData} (valid : ∀ w, (pool w).valid = true)
    {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry} (pos : ∀ c ∈ O, 0 < c)
    (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (yes : collect pool L H O = some xs) :
    (⟨p,w,F.reverse,jump p⟩ : Entry) ∈ xs := by
  have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at b
  have le : 2*(1*w) ≤ H := by simp only [one_mul]; omega
  obtain ⟨ys,ey,sub⟩ := gather_sound pos sp le yes
  simp only [one_mul,List.append_nil] at ey
  exact sub _ (entries_complete (valid w) ip eq hp lo hi nf ey)
theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^56*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^56+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^56*(A:ℚ) ≤ (2^56+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^56*(A:ℚ) ≤ (2^56+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^56*A*(H-1)^O.length*(H-3)*den ≤ (2^56+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

def sweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool
  | [],_,_ => true
  | e::es,X,Y =>
    let X' := X*(e.j*e.p-1)
    let Y' := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (Y' < X') || test e) && sweep test U es X' Y'

def lowerProd (xs : List Entry) := (xs.map (fun z => z.j*z.p-1)).prod
def upperProd (xs : List Entry) := (xs.map (fun z => z.j*(z.p+1))).prod

theorem sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.p < U) :
    ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
      X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true
  | [],_,_,h,_,_ => by simp at h
  | z::zs,X,Y,mem,bound,yes => by
    simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases List.mem_cons.mp mem with eq|inTail
    · subst z
      have ok := bound [] zs rfl
      simp only [lowerProd,upperProd,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one] at ok
      exact yes.1.resolve_left (fun bad => bad.elim (not_le_of_gt hi) (not_lt_of_ge ok))
    · apply sweep_find hi inTail _ yes.2
      intro a b eq
      have lend := bound (z::a) b (by simpa only [List.cons_append,List.cons.injEq,true_and] using eq)
      simpa only [lowerProd,upperProd,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lend

theorem sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.p)
    (cs : List Entry) (agree : ∀ z ∈ cs, z.j=jump z.p) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
      e.p ≤ q ∧ ∃ z ∈ cs, z.p=q) :
    ∀ a b, cs.insertionSort descending = a ++ e::b →
      (2^56*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
      ((2^56+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
  intro a b eq
  have sorted := List.pairwise_insertionSort descending cs
  rw [eq] at sorted
  obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sorted
  have pa : ∀ z ∈ a, e.p ≤ z.p := fun z hz => cross z hz e (by simp)
  have rightOrder := (List.pairwise_cons.mp right).1
  let qs := (e::a).map Entry.p
  have qlow : ∀ q ∈ qs, 2 ≤ q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hz with rfl|rest
    · exact low
    · exact low.trans (pa _ rest)
  have qc : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := by
    intro q hq hh hn
    obtain ⟨le,z,hz,eqz⟩ := cover q hq hh hn
    have hz' := (List.perm_insertionSort descending cs).mem_iff.mpr hz
    rw [eq] at hz'
    rcases List.mem_append.mp hz' with first|rest
    · exact List.mem_map.mpr ⟨z,List.mem_cons_of_mem _ first,eqz⟩
    rcases List.mem_cons.mp rest with he|last
    · exact List.mem_map.mpr ⟨e,by simp,he ▸ eqz⟩
    · have zle := rightOrder z last
      exact List.mem_map.mpr ⟨e,by simp,le_antisymm le (eqz ▸ zle)⟩
  have correct (z : Entry) (hz : z ∈ e::a) : z.j=jump z.p := by
    apply agree z
    apply (List.perm_insertionSort descending cs).mem_iff.mp
    rw [eq]
    rcases List.mem_cons.mp hz with hz|hz
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hz))
    · exact List.mem_append_left _ hz
  have minus : ((e::a).map (fun z => z.j*z.p-1)) = (e::a).map (fun z => jump z.p*z.p-1) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have plus : ((e::a).map (fun z => z.j*(z.p+1))) = (e::a).map (fun z => jump z.p*(z.p+1)) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have h := reach_numbers s high qs qlow qc
  simp only [lowerProd,upperProd,minus,plus]
  simpa only [qs,List.map_map,Function.comp_def] using h
inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

end SeventeenClass

-- @seventeen-stage {"module":"NearLogic","imports":["NearMath","Prefixes"],"header":"import NearMath\nimport Prefixes\n","sha256":"bd9dad98139e2fda7ff9409679123ecac277c6d40d92a23433d2a5e1e4f2a6c7"}
/-! Optional duplicate elimination. The proof uses membership coverage and tolerates any remaining duplicate. -/
namespace SeventeenClass
open Finset
def selection (O : List ℕ) (cs : List Entry) : List Entry :=
  if 1 < O.count 3 then cs.eraseDups else cs
theorem mem_selection (O : List ℕ) (cs : List Entry) (e : Entry) :
    e ∈ selection O cs ↔ e ∈ cs := by
  unfold selection
  split
  · exact List.mem_eraseDups
  · rfl
open PrimePrefix
def Closes (N t : ℕ) (O : List ℕ) (z : Option (List ℕ)) : Prop :=
  ∀ R : Finset ℕ, Feasible R O N (17*O.prod) (2^t) → Wanted z R

def checkPrefix (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Option (List ℕ) → Bool) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ) → Bool
  | 0,_,_,_,_ => false
  | k+1,N,t,O,z =>
    if cut N t O z then true else
      let A := 17*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^56*A*(H-1)^O.length*(H-3)
      let Y := (2^56+1)*B*(H+1)^(O.length+1)
      decide (B*(2^56+1) < A*2^56) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => checkPrefix pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept) (advance z e.p))
          U ((selection O cs).insertionSort descending) X Y)

theorem prefix_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid = true)
    (cut : ℕ → ℕ → List ℕ → Option (List ℕ) → Bool) (closed : ∀ N t O z, cut N t O z = true → Closes N t O z) :
    ∀ k N t O z, checkPrefix pool cut k N t O z = true → Closes N t O z
  | 0,_,_,_,_,h => by simp [checkPrefix] at h
  | k+1,N,t,O,z,h => by
    intro R s
    by_cases done : cut N t O z = true
    · exact closed N t O z done R s
    let A := 17*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [checkPrefix,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨q₀,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨q₀,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least q₀ hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => checkPrefix pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept) (advance z e.p))
          U ((selection O cs).insertionSort descending) (2^56*A*(H-1)^O.length*(H-3)) ((2^56+1)*B*(H+1)^(O.length+1))) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.p=q := by
        intro q hq hh hn
        obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
        have he := collect_complete valid pos sp ip eq (s.primes q hq).1 (lb q hq) hh (free q hq) ec
        exact ⟨least q hq,_,he,rfl⟩
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      have he := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      let e : Entry := ⟨p,w,F.reverse,jump p⟩
      have reach := sorted_reach s high e (s.primes p hp).1.two_le (selection O cs) (fun z hz => collect_agree valid ec z ((mem_selection O cs _).mp hz)) (fun q hq hH hnr => by
        obtain ⟨ql,z,hz,eq⟩ := cover q hq hH hnr
        exact ⟨ql,z,(mem_selection O cs _).mpr hz,eq⟩)
      have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending (selection O cs)).mem_iff.mpr ((mem_selection O cs _).mpr he)) reach pass
      exact restore hp least (prefix_sound pool valid cut closed k _ _ _ _ recur _ (next_dyadic s hp least sp eq))


end SeventeenClass

-- @seventeen-stage {"module":"NearRaw","imports":["NearMath"],"header":"import NearMath\n","sha256":"b261f2021c13f7fe6e8ec8a0d1a45a45a489d26c0aeca0c0afee010981866626"}
/-! Primitive-recursive replay of the dyadic certificates. -/
namespace SeventeenClass

noncomputable def directSeek (w : ℕ) : RowTree → RowData :=
  RowTree.rec default fun r _ _ left right =>
    if w = r.w then r else if w < r.w then left else right

theorem directSeek_eq (w : ℕ) (tree : RowTree) : directSeek w tree = tree.seek w := by
  induction tree with
  | x => rfl
  | n r l h il ih => simp only [directSeek,RowTree.seek] at il ih ⊢; rw [il,ih]

def directGather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry) :=
  List.rec f fun c _ rest d kept => do
    let left ← rest d (c::kept)
    if H < 2*(c*d) then return left
    let right ← rest (c*d) kept
    return left ++ right

theorem directGather_eq (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) :
    directGather f H O = gather f H O := by
  induction O with
  | nil => rfl
  | cons c O ih =>
    funext d kept
    simp only [directGather] at ih ⊢
    rw [ih,gather]

def directSweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) fun e _ rest X Y =>
    let x := X*(e.j*e.p-1)
    let y := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (y < x) || test e) && rest x y

theorem directSweep_eq (test : Entry → Bool) (U : ℕ) (es : List Entry) :
    directSweep test U es = sweep test U es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext x y
    simp only [directSweep] at ih ⊢
    rw [ih,sweep]

def filterMapRaw {α β : Type} (pred : α → Bool) (pack : α → β) : List α → List β :=
  List.rec [] fun x _ out => Bool.rec out (pack x :: out) (pred x)

theorem filterMapRaw_eq {α β : Type} (pred : α → Bool) (pack : α → β) (xs : List α) :
    filterMapRaw pred pack xs = (xs.filter pred).map pack := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterMapRaw] at ih ⊢
    rw [ih,List.filter_cons]
    cases e : pred x <;> rfl

def directEntries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (filterMapRaw (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) &&
      (decide (547 < p) || decide (p ∉ fixed))) (fun z => ⟨hitPrime z,w,kept,hitJump z⟩) r.hits)
  else none

theorem directEntries_eq (r : RowData) (w L H : ℕ) (kept : List ℕ) :
    directEntries r w L H kept = entries r w L H kept := by
  simp only [directEntries,entries,filterMapRaw_eq]

end SeventeenClass

-- @seventeen-stage {"module":"NearReplay","imports":["NearLogic","NearRaw"],"header":"import NearLogic\nimport NearRaw\n","sha256":"46135041a0948c54f6cd8bc6192f21690febf0021df06da9421ed62b5012977f"}
namespace SeventeenClass
open PrimePrefix
def checkMarked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Option (List ℕ) → Bool) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ) → Bool :=
  Nat.rec (fun _ _ _ _ => false) fun _ rest N t O z =>
    if cut N t O z then true else
      let A := 17*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let x := 2^56*A*(H-1)^O.length*(H-3)
      let y := (2^56+1)*B*(H+1)^(O.length+1)
      decide (B*(2^56+1) < A*2^56) && (decide (U ≤ L) ||
        match directGather (fun w kept => directEntries (pool w) w L H kept) H O 1 [] with
        | none => false
        | some es => directSweep (fun e => rest (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept) (advance z e.p))
          U ((selection O es).insertionSort descending) x y)

theorem checkMarked_eq (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Option (List ℕ) → Bool) (k : ℕ) :
    checkMarked pool cut k = checkPrefix pool cut k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext N t O z
    simp only [checkMarked] at ih ⊢
    rw [ih,checkPrefix]
    simp only [collect,directGather_eq,directEntries_eq,directSweep_eq]
    rfl
end SeventeenClass

-- @seventeen-stage {"module":"NearPool","imports":["NearMath"],"header":"import NearMath\n","sha256":"b19330c5b1d456c19f365b471963c45d3ee790b1453643187cb3b5fd22c4e45f"}
namespace SeventeenClass
set_option maxRecDepth 8192
def t9 : RowTree := (.n ⟨35,5,[556],1667⟩ (.n ⟨15,9,[116,237,958,1916],7⟩ (.n ⟨7,15,[53,892,14334],82309⟩ (.n ⟨3,34,[21,44,93,188,767,1533,24573,3145727,206158430207],152232263235170929964124789808235628165⟩ (.n ⟨1,64,[4,12,28,124,508,32764,524287,2097148,8589934588,9223372036854775807],128517769810822996713703890411234626055662855111043⟩ .x .x) (.n ⟨5,18,[76,316,5116,20478,81919,327679,5242879],180611⟩ .x .x)) (.n ⟨11,42,[172,2952790014],42448568466815631747⟩ (.n ⟨9,8,[68,284,4604],116101⟩ .x .x) (.n ⟨13,49,[412,6655,436207615],118504628969532899971⟩ .x .x))) (.n ⟨29,34,[1854,7602175],91547026051⟩ (.n ⟨21,9,[165,332,669,10751],279941⟩ (.n ⟨19,37,[148,604,2428,159383550],3163750062862777758603⟩ .x .x) (.n ⟨27,3,[212,428],5⟩ .x .x)) (.n ⟨33,22,[525,1053,8445,33791,135166,553648127],9881733⟩ (.n ⟨31,41,[246,3966,15868,253948,1015804,1040187390,1065151889407,4260607557630,17042430230527],2564190822188675⟩ .x .x) .x))) (.n ⟨55,6,[436,1756,7036],3⟩ (.n ⟨43,51,[22012,369367187455],63087755909⟩ (.n ⟨39,18,[1247],1939980935⟩ (.n ⟨37,36,[292],47694213⟩ .x .x) (.n ⟨41,21,[653,167934,2686975,42991614],5507⟩ .x .x)) (.n ⟨47,40,[3004,3080188],1911809372880465369220483⟩ (.n ⟨45,4,[356,716,1437,2879],0⟩ .x .x) .x)) (.n ⟨63,3,[1005,2012],0⟩ (.n ⟨59,40,[966654,15466495],359507479580113102530726789⟩ (.n ⟨57,30,[453,909,3645,7294,58365,233471,239075327,956301310,7650410493,15300820989],59781⟩ .x .x) (.n ⟨61,45,[1949,7804,124927,1998847,31981564,127926271,8187281404,134140418588671],78200344755903526232475385317343⟩ .x .x)) (.n ⟨71,6,[1133],899⟩ (.n ⟨65,9,[4156,16636],50051⟩ .x .x) .x))))
theorem t9ok : t9.valid = true := by decide +kernel
def t10 : RowTree := (.n ⟨129,29,[1029,4125,8254,16511,132092,264189,2113535,33816573,138512695294],3450731092459577434914443⟩ (.n ⟨105,3,[1679,3356],11⟩ (.n ⟨87,3,[692,1389],0⟩ (.n ⟨79,44,[628,2524,40445,10354687,2779565395017727],281892551066009965⟩ (.n ⟨77,7,[1228,4927],3⟩ .x .x) (.n ⟨83,8,[1324,5309,84990],387⟩ .x .x)) (.n ⟨99,2,[789],5⟩ (.n ⟨93,13,[2973,5951,47615,380925],5882757⟩ .x .x) (.n ⟨103,42,[3292,52735,843774,216006654],6283794884940794268948283781⟩ .x .x))) (.n ⟨117,4,[932,1869,7484],5⟩ (.n ⟨111,7,[1772,3549,28413,56829],6797⟩ (.n ⟨109,6,[],6504839⟩ .x .x) (.n ⟨113,7,[],395⟩ .x .x)) (.n ⟨127,50,[17045651454],3949195⟩ (.n ⟨123,2,[1966],0⟩ .x .x) .x))) (.n ⟨157,32,[1254,20094],9896655491⟩ (.n ⟨143,27,[2287,9150,36604,146430,2342910,149946364,38386270207],2352095719523509895043⟩ (.n ⟨133,5,[4255],645⟩ (.n ⟨131,23,[2092,8585215],449⟩ .x .x) (.n ⟨141,6,[1124,2253],5⟩ .x .x)) (.n ⟨155,6,[2476],4739⟩ (.n ⟨151,35,[19324],51335⟩ .x .x) .x)) (.n ⟨171,3,[2732,5469],11⟩ (.n ⟨165,4,[2637,5279],903⟩ (.n ⟨163,9,[5214],387⟩ .x .x) (.n ⟨167,8,[10687,42748,171007],407⟩ .x .x)) (.n ⟨183,18,[11711,1499135],116869⟩ (.n ⟨177,2,[1412],0⟩ .x .x) .x))))
theorem t10ok : t10.valid = true := by decide +kernel
def t8 : RowTree := .n ⟨73,40,[37375,598015,153092094],1252180357⟩ t9 t10
theorem t8ok : t8.valid = true := by
  change (_ && t9.valid && t10.valid) = true
  rw [t9ok,t10ok]
  decide +kernel
def t12 : RowTree := (.n ⟨257,34,[16444,65791,1052668,67371007,17246978047],284023162810174000920461⟩ (.n ⟨223,38,[7132,467664894],238137950597⟩ (.n ⟨209,31,[13375,214014,54788094,224412041215],483⟩ (.n ⟨203,2,[3244],0⟩ (.n ⟨195,4,[1556,6237,12478],19⟩ .x .x) (.n ⟨205,2,[1636],0⟩ .x .x)) (.n ⟨217,7,[1735],3⟩ (.n ⟨215,11,[3438,55039],42115⟩ .x .x) (.n ⟨219,7,[112127],19⟩ .x .x))) (.n ⟨237,7,[3790,30334],11⟩ (.n ⟨231,4,[1845,7389],13⟩ (.n ⟨227,11,[3630,14527,232447],383⟩ .x .x) (.n ⟨235,7,[7518],7⟩ .x .x)) (.n ⟨247,25,[],1050930233745⟩ (.n ⟨239,5,[15294],0⟩ .x .x) .x))) (.n ⟨307,5,[2453],11⟩ (.n ⟨281,5,[4494],643⟩ (.n ⟨263,24,[4206,67327],237⟩ (.n ⟨259,9,[33148,132604,530431],11⟩ .x .x) (.n ⟨279,2,[2228],0⟩ .x .x)) (.n ⟨305,7,[],677497731⟩ (.n ⟨301,8,[2404,38527],29⟩ .x .x) .x)) (.n ⟨319,6,[10204],0⟩ (.n ⟨311,13,[],5⟩ (.n ⟨309,7,[2469,19775,39550,158205],5⟩ .x .x) (.n ⟨313,45,[10012,160254,656408574,168040595455],1990436415410994987337⟩ .x .x)) (.n ⟨329,10,[336895],5⟩ (.n ⟨327,3,[2614,5228],0⟩ .x .x) .x))))
theorem t12ok : t12.valid = true := by decide +kernel
def t13 : RowTree := (.n ⟨415,1,[3316],0⟩ (.n ⟨383,34,[6124,392188,6275071,100401148],46533861254503218413680469315977091⟩ (.n ⟨355,1,[2838],0⟩ (.n ⟨339,1,[2708],0⟩ (.n ⟨333,2,[],5⟩ .x .x) (.n ⟨341,35,[1396735,22347775,357564415],780837445135541661⟩ .x .x)) (.n ⟨381,8,[3046,6092,195070],5⟩ (.n ⟨377,7,[],0⟩ .x .x) .x)) (.n ⟨403,24,[3301375],5⟩ (.n ⟨389,3,[],387⟩ (.n ⟨385,1,[3076],0⟩ .x .x) (.n ⟨399,2,[3189],5⟩ .x .x)) (.n ⟨413,1,[],0⟩ (.n ⟨407,14,[6508],47491⟩ .x .x) .x))) (.n ⟨453,13,[7244,14494,28990,3710975],3850563⟩ (.n ⟨439,3,[3508,14044],0⟩ (.n ⟨429,14,[3430,27454,878589,14057469],943⟩ (.n ⟨427,7,[3412],0⟩ .x .x) (.n ⟨433,6,[13855],0⟩ .x .x)) (.n ⟨451,4,[14428],401⟩ (.n ⟨443,5,[],899⟩ .x .x) .x)) (.n ⟨479,3,[],3⟩ (.n ⟨465,3,[3718,14876],0⟩ (.n ⟨463,6,[],3⟩ .x .x) (.n ⟨471,5,[3765,15069],0⟩ .x .x)) (.n ⟨487,45,[62334,1045824536574],11718260015747⟩ (.n ⟨481,12,[15390,61564,985087],0⟩ .x .x) .x))))
theorem t13ok : t13.valid = true := by decide +kernel
def t11 : RowTree := .n ⟨331,7,[2644,10588],7⟩ t12 t13
theorem t11ok : t11.valid = true := by
  change (_ && t12.valid && t13.valid) = true
  rw [t12ok,t13ok]
  decide +kernel
def t7 : RowTree := .n ⟨191,36,[],13574906245⟩ t8 t11
theorem t7ok : t7.valid = true := by
  change (_ && t8.valid && t11.valid) = true
  rw [t8ok,t11ok]
  decide +kernel
def t16 : RowTree := (.n ⟨627,5,[80253],5⟩ (.n ⟨571,25,[18268,1169407,4789895167],1566490853⟩ (.n ⟨549,2,[4388],0⟩ (.n ⟨517,29,[4132,16941054,271056894],7869632129923⟩ (.n ⟨515,6,[],29⟩ .x .x) (.n ⟨523,8,[267775],770437⟩ .x .x)) (.n ⟨559,32,[4468,286207,18317311,293076988,18756927487],273039178590012407⟩ (.n ⟨553,1,[],5⟩ .x .x) (.n ⟨563,4,[9006,36028],3⟩ .x .x))) (.n ⟨611,32,[156415,2502654,640679934,10250878975],290435⟩ (.n ⟨601,30,[4807,76924,1230847,1260388350],7304984209341323⟩ (.n ⟨589,13,[301564],1123⟩ .x .x) (.n ⟨607,32,[4855,77693,5091885055,81470160894],0⟩ .x .x)) (.n ⟨619,3,[4948,19804],0⟩ (.n ⟨617,24,[9868,39487,631804,40435710],7388291⟩ .x .x) .x))) (.n ⟨657,2,[],37⟩ (.n ⟨649,2,[5188],0⟩ (.n ⟨635,6,[10156,40638,162558],0⟩ (.n ⟨631,46,[330825724],28762571974285⟩ .x .x) (.n ⟨645,3,[5158,10318],7⟩ .x .x)) (.n ⟨655,2,[],7⟩ (.n ⟨651,2,[5207],0⟩ .x .x) .x)) (.n ⟨715,2,[5716],0⟩ (.n ⟨669,5,[21407,85629],0⟩ (.n ⟨661,6,[5287],0⟩ .x .x) (.n ⟨671,25,[10732,171774,703594495],9552101⟩ .x .x)) (.n ⟨743,6,[11887,47548],0⟩ (.n ⟨741,10,[5925,11855,23709,379389,1517567,3035134],323⟩ .x .x) .x))))
theorem t16ok : t16.valid = true := by decide +kernel
def t17 : RowTree := (.n ⟨887,4,[14191],3⟩ (.n ⟨803,9,[],455⟩ (.n ⟨779,2,[],5⟩ (.n ⟨767,3,[12268],3⟩ (.n ⟨761,12,[],241⟩ .x .x) (.n ⟨777,2,[6213],0⟩ .x .x)) (.n ⟨793,37,[25372,406015,103940095,1663041534],123617521⟩ (.n ⟨791,1,[],3⟩ .x .x) .x)) (.n ⟨857,5,[54847],0⟩ (.n ⟨823,38,[6742014],4291566187487621⟩ (.n ⟨817,29,[1673212,26771454,6853492734],47767⟩ .x .x) (.n ⟨853,20,[27294,111804415,1788870655],5⟩ .x .x)) (.n ⟨869,5,[55612],3⟩ (.n ⟨859,9,[27487,109948],0⟩ .x .x) .x))) (.n ⟨913,2,[],0⟩ (.n ⟨903,4,[57789],0⟩ (.n ⟨893,11,[14287],3⟩ (.n ⟨889,8,[7108,113788],0⟩ .x .x) (.n ⟨899,8,[920575],0⟩ .x .x)) (.n ⟨911,5,[14572],0⟩ (.n ⟨907,26,[116092,1857535],603⟩ .x .x) .x)) (.n ⟨923,1,[],0⟩ (.n ⟨917,2,[],3⟩ (.n ⟨915,2,[14639],31⟩ .x .x) (.n ⟨921,2,[],0⟩ .x .x)) (.n ⟨939,7,[7509,120190],74631⟩ (.n ⟨927,1,[],0⟩ .x .x) .x))))
theorem t17ok : t17.valid = true := by decide +kernel
def t15 : RowTree := .n ⟨751,31,[24031,24608767,6299844607,6451040878590],5292278163⟩ t16 t17
theorem t15ok : t15.valid = true := by
  change (_ && t16.valid && t17.valid) = true
  rw [t16ok,t17ok]
  decide +kernel
def t19 : RowTree := (.n ⟨1143,1,[],0⟩ (.n ⟨1031,7,[263934],7⟩ (.n ⟨991,37,[31710,8118270],877573281432035⟩ (.n ⟨949,5,[30364,121468],3⟩ (.n ⟨947,6,[242431],237⟩ .x .x) (.n ⟨955,3,[30556],407⟩ .x .x)) (.n ⟨1023,5,[16365],0⟩ (.n ⟨1021,5,[32668],0⟩ .x .x) (.n ⟨1027,25,[8213,137841606655],1512095621⟩ .x .x))) (.n ⟨1057,2,[8455],0⟩ (.n ⟨1039,5,[33247,132991],31⟩ (.n ⟨1033,23,[33055],196123615877⟩ .x .x) (.n ⟨1051,30,[34439164],744534915⟩ .x .x)) (.n ⟨1133,32,[72510,1160188,74252287,4752146430,4866197946367,19464791785468],80563096452985526412008309881⟩ (.n ⟨1117,25,[2287615,585629695],391⟩ .x .x) .x))) (.n ⟨1243,3,[],5⟩ (.n ⟨1209,7,[9671],0⟩ (.n ⟨1159,9,[148351,2373628],0⟩ (.n ⟨1147,2,[9174],0⟩ .x .x) (.n ⟨1201,17,[153724,629669887],837⟩ .x .x)) (.n ⟨1221,3,[9767,39070],0⟩ (.n ⟨1213,40,[2543845375,10419590660094],648931983691⟩ .x .x) .x)) (.n ⟨1281,3,[40991],0⟩ (.n ⟨1271,4,[],13⟩ (.n ⟨1247,9,[19948],0⟩ .x .x) (.n ⟨1279,6,[10228,163708],3⟩ .x .x)) (.n ⟨1303,17,[667134],0⟩ (.n ⟨1285,2,[],0⟩ .x .x) .x))))
theorem t19ok : t19.valid = true := by decide +kernel
def t20 : RowTree := (.n ⟨1531,38,[12244,195967,783871,12541950,12842958847,205487341564],13831101503884825119355093379⟩ (.n ⟨1457,13,[23310,93247,5967870],0⟩ (.n ⟨1397,32,[22888444,1464860668,6000069312511],12270321893⟩ (.n ⟨1333,20,[42654,10919934],59781⟩ (.n ⟨1321,8,[42271],737⟩ .x .x) (.n ⟨1337,4,[21391,85564],3⟩ .x .x)) (.n ⟨1443,3,[],7⟩ (.n ⟨1417,1,[11335],0⟩ .x .x) .x)) (.n ⟨1487,18,[24363004,389808127],4261126724174947068803⟩ (.n ⟨1469,3,[],3⟩ (.n ⟨1461,11,[23372,187005,374015],30861⟩ .x .x) (.n ⟨1481,20,[23694],371⟩ .x .x)) (.n ⟨1523,20,[24367,99811327],30083⟩ (.n ⟨1517,10,[24271,1553407,6213631],0⟩ .x .x) .x))) (.n ⟨1663,34,[13623295,217972734],1499510139⟩ (.n ⟨1591,20,[12724,3336568830],11⟩ (.n ⟨1545,2,[12356],0⟩ (.n ⟨1533,3,[24524,49053],0⟩ .x .x) (.n ⟨1555,1,[12436],0⟩ .x .x)) (.n ⟨1661,23,[425214],102816997767⟩ (.n ⟨1651,35,[13204,3462397951],4141549133964381485955⟩ .x .x) .x)) (.n ⟨1727,28,[27631,110527,442110,7243563007,1854352130047],712124378760795657848189⟩ (.n ⟨1703,8,[435964],0⟩ (.n ⟨1677,7,[],231⟩ .x .x) (.n ⟨1713,5,[109631],13⟩ .x .x)) (.n ⟨1763,15,[451324],5587267⟩ (.n ⟨1739,14,[111295,1780735],653187⟩ .x .x) .x))))
theorem t20ok : t20.valid = true := by decide +kernel
def t18 : RowTree := .n ⟨1315,1,[],0⟩ t19 t20
theorem t18ok : t18.valid = true := by
  change (_ && t19.valid && t20.valid) = true
  rw [t19ok,t20ok]
  decide +kernel
def t14 : RowTree := .n ⟨941,5,[],53⟩ t15 t18
theorem t14ok : t14.valid = true := by
  change (_ && t15.valid && t18.valid) = true
  rw [t15ok,t18ok]
  decide +kernel
def t6 : RowTree := .n ⟨511,6,[4087],61⟩ t7 t14
theorem t6ok : t6.valid = true := by
  change (_ && t7.valid && t14.valid) = true
  rw [t7ok,t14ok]
  decide +kernel
def t24 : RowTree := (.n ⟨1879,5,[60127,240510],0⟩ (.n ⟨1821,4,[29133],0⟩ (.n ⟨1793,5,[114748],0⟩ (.n ⟨1777,30,[3816078442495],29323⟩ (.n ⟨1769,5,[],1411⟩ .x .x) (.n ⟨1783,45,[912894],61829⟩ .x .x)) (.n ⟨1803,3,[28844,57695],0⟩ (.n ⟨1799,3,[],0⟩ .x .x) (.n ⟨1811,20,[28974,463614,118685695],3⟩ .x .x))) (.n ⟨1837,1,[14693],0⟩ (.n ⟨1829,1,[],3⟩ (.n ⟨1823,28,[116670,7467007,489357836287],537241174389⟩ .x .x) (.n ⟨1833,1,[],0⟩ .x .x)) (.n ⟨1877,13,[30028,7688190],3⟩ (.n ⟨1841,1,[],0⟩ .x .x) .x))) (.n ⟨2013,14,[64415,515325,16490493],10338515⟩ (.n ⟨1951,35,[62431,998910,15982588,1022885884,16366174207,65464696828,1047435149310,4189740597247,67035849555967],1212327121652242912993389231⟩ (.n ⟨1905,2,[],0⟩ (.n ⟨1893,6,[484607],0⟩ .x .x) (.n ⟨1915,2,[],0⟩ .x .x)) (.n ⟨1963,17,[1005055,16080894,257294335],0⟩ (.n ⟨1957,19,[4007935,1026031615],7⟩ .x .x) .x)) (.n ⟨2053,9,[1051135],3⟩ (.n ⟨2021,29,[8278015,2119172094,542508056575],13187537224147⟩ (.n ⟨2015,1,[],3⟩ .x .x) (.n ⟨2041,5,[],63623⟩ .x .x)) (.n ⟨2101,26,[16807,268924,1075708,17211390,68845564,1101529084],12501351⟩ (.n ⟨2063,24,[2112510,8450047,8652849151],1587703683⟩ .x .x) .x))))
theorem t24ok : t24.valid = true := by decide +kernel
def t25 : RowTree := (.n ⟨2489,2,[],0⟩ (.n ⟨2435,9,[38956,155839],0⟩ (.n ⟨2379,6,[76125],9650371⟩ (.n ⟨2263,22,[],978309⟩ (.n ⟨2257,11,[18054,288894],0⟩ .x .x) (.n ⟨2287,27,[],5241⟩ .x .x)) (.n ⟨2413,25,[],20032160646007⟩ (.n ⟨2409,2,[19269],5⟩ .x .x) (.n ⟨2417,8,[154684],0⟩ .x .x))) (.n ⟨2467,11,[19735,5052415],3⟩ (.n ⟨2451,25,[39213,1254909,10039293,1285029885,41120956413,82241912829],30085⟩ (.n ⟨2449,6,[313468],59⟩ .x .x) (.n ⟨2453,3,[39247],0⟩ .x .x)) (.n ⟨2483,31,[39724,158910,10170364,41657827327,2666100948988],26702938769521028154095⟩ (.n ⟨2469,11,[19751,79005,158015,1264127],1233⟩ .x .x) .x))) (.n ⟨2559,2,[],647⟩ (.n ⟨2537,8,[162364,2597887],3⟩ (.n ⟨2501,15,[10244095],0⟩ (.n ⟨2497,8,[19975,319615],0⟩ .x .x) (.n ⟨2503,40,[80095,328073215],80908051642444235141⟩ .x .x)) (.n ⟨2557,12,[20454],0⟩ (.n ⟨2539,3,[20308],0⟩ .x .x) .x)) (.n ⟨2647,5,[],195⟩ (.n ⟨2585,1,[],0⟩ (.n ⟨2573,1,[],0⟩ .x .x) (.n ⟨2623,27,[83934,1342974,5500829694],2640344015⟩ .x .x)) (.n ⟨2681,3,[42895],0⟩ (.n ⟨2667,2,[21335,42669],0⟩ .x .x) .x))))
theorem t25ok : t25.valid = true := by decide +kernel
def t23 : RowTree := .n ⟨2111,21,[33774],2925572995⟩ t24 t25
theorem t23ok : t23.valid = true := by
  change (_ && t24.valid && t25.valid) = true
  rw [t24ok,t25ok]
  decide +kernel
def t27 : RowTree := (.n ⟨3081,1,[],0⟩ (.n ⟨2973,4,[],1413⟩ (.n ⟨2867,19,[45868,733948,187891708,3006267391],0⟩ (.n ⟨2795,3,[],0⟩ (.n ⟨2717,9,[43468],0⟩ .x .x) (.n ⟨2847,2,[22774],0⟩ .x .x)) (.n ⟨2951,4,[],651⟩ (.n ⟨2927,14,[187324],355⟩ .x .x) (.n ⟨2963,20,[189631,776732668],0⟩ .x .x))) (.n ⟨3061,37,[24484,105175159144444],11995288087171⟩ (.n ⟨2993,4,[47887],0⟩ (.n ⟨2987,27,[191164,12234750],92636983705503025371529557⟩ .x .x) (.n ⟨3055,3,[97758],0⟩ .x .x)) (.n ⟨3071,1,[],3⟩ (.n ⟨3063,2,[49005],0⟩ .x .x) .x))) (.n ⟨3343,16,[],0⟩ (.n ⟨3193,32,[1634815,26157055],63623309959⟩ (.n ⟨3139,27,[25108,100444,401791,25714687,411435007,421309448191],3787863⟩ (.n ⟨3085,1,[],0⟩ .x .x) (.n ⟨3181,20,[25444,101788,26058750,1667760127],6111561⟩ .x .x)) (.n ⟨3341,15,[],30343⟩ (.n ⟨3301,28,[105628],14018029953021558407⟩ .x .x) .x)) (.n ⟨3409,6,[109084],0⟩ (.n ⟨3397,30,[27172],12358600247405⟩ (.n ⟨3351,3,[26806],0⟩ .x .x) (.n ⟨3399,3,[108767],0⟩ .x .x)) (.n ⟨3421,5,[27364,109470,437884],3⟩ (.n ⟨3419,9,[3501054],3⟩ .x .x) .x))))
theorem t27ok : t27.valid = true := by decide +kernel
def t28 : RowTree := (.n ⟨3683,20,[58927,3771390,965476348],126851⟩ (.n ⟨3583,10,[114655],0⟩ (.n ⟨3533,5,[226108],0⟩ (.n ⟨3477,2,[55630],0⟩ (.n ⟨3443,4,[],0⟩ .x .x) (.n ⟨3503,2,[56046],0⟩ .x .x)) (.n ⟨3571,29,[1828350,29253628,1872232444,479291506684,7668664107004],133939685⟩ (.n ⟨3569,2,[],0⟩ .x .x) .x)) (.n ⟨3629,18,[3716094,59457534],3⟩ (.n ⟨3619,1,[28951],0⟩ (.n ⟨3599,34,[3864396824574],133421875697⟩ .x .x) (.n ⟨3623,13,[927484],0⟩ .x .x)) (.n ⟨3639,4,[],1413⟩ (.n ⟨3631,11,[464764,1859070,7436287,29745150],0⟩ .x .x) .x))) (.n ⟨3967,30,[31735,507775,8124414,2079850495],18006753⟩ (.n ⟨3847,7,[],577⟩ (.n ⟨3755,7,[961276],3⟩ (.n ⟨3713,18,[59407,237630,950527,3802110],21434333806833⟩ .x .x) (.n ⟨3811,3,[30484],0⟩ .x .x)) (.n ⟨3965,2,[63438],0⟩ (.n ⟨3937,30,[31492,129007615],74089⟩ .x .x) .x)) (.n ⟨4111,21,[32887,131548,34485567487],1536394902095485⟩ (.n ⟨4061,4,[],0⟩ (.n ⟨3999,8,[127967],10043629⟩ .x .x) (.n ⟨4069,30,[133332988,34133245948],15525245575⟩ .x .x)) (.n ⟨4127,21,[1056510,17309892607],93571⟩ (.n ⟨4115,9,[263359],237⟩ .x .x) .x))))
theorem t28ok : t28.valid = true := by decide +kernel
def t26 : RowTree := .n ⟨3431,22,[54894],11806121837145⟩ t27 t28
theorem t26ok : t26.valid = true := by
  change (_ && t27.valid && t28.valid) = true
  rw [t27ok,t28ok]
  decide +kernel
def t22 : RowTree := .n ⟨2683,16,[1373695],5⟩ t23 t26
theorem t22ok : t22.valid = true := by
  change (_ && t23.valid && t26.valid) = true
  rw [t23ok,t26ok]
  decide +kernel
def t31 : RowTree := (.n ⟨4847,2,[77550],0⟩ (.n ⟨4681,4,[149791],11⟩ (.n ⟨4433,7,[],0⟩ (.n ⟨4213,30,[134812,552206334,8835301374],241⟩ (.n ⟨4201,25,[137658364,8810135548],0⟩ .x .x) (.n ⟨4429,22,[2267647,9288286207],63363⟩ .x .x)) (.n ⟨4513,5,[],0⟩ (.n ⟨4453,10,[2279935],0⟩ .x .x) (.n ⟨4567,29,[36535,149651454],20722287531247⟩ .x .x))) (.n ⟨4819,9,[],237⟩ (.n ⟨4699,29,[37588,150364,615907324],15042623399811498451⟩ (.n ⟨4697,1,[],0⟩ .x .x) (.n ⟨4773,1,[],5⟩ .x .x)) (.n ⟨4841,22,[1239294,317259774],0⟩ (.n ⟨4831,23,[38644,618367],53693539⟩ .x .x) .x))) (.n ⟨4979,6,[],3715⟩ (.n ⟨4937,22,[1263871,20221951],0⟩ (.n ⟨4867,4,[38935],0⟩ (.n ⟨4859,1,[],3⟩ .x .x) (.n ⟨4873,1,[],0⟩ .x .x)) (.n ⟨4953,2,[],0⟩ (.n ⟨4943,3,[],0⟩ .x .x) .x)) (.n ⟨4993,10,[],0⟩ (.n ⟨4987,26,[39895,2614624254],20595031⟩ (.n ⟨4983,7,[159453,1275645],0⟩ .x .x) (.n ⟨4989,20,[319294,653918205,1307836415,2615672829],6135400249802987⟩ .x .x)) (.n ⟨5023,30,[],643⟩ (.n ⟨4997,9,[],63627⟩ .x .x) .x))))
theorem t31ok : t31.valid = true := by decide +kernel
def t32 : RowTree := (.n ⟨5621,1,[],0⟩ (.n ⟨5291,9,[84655],0⟩ (.n ⟨5119,10,[10483711],0⟩ (.n ⟨5093,3,[],3⟩ (.n ⟨5063,1,[],0⟩ .x .x) (.n ⟨5113,27,[163614,41885695],3416318083⟩ .x .x)) (.n ⟨5257,4,[42055],0⟩ (.n ⟨5207,8,[333247],0⟩ .x .x) .x)) (.n ⟨5461,31,[2796028,44736508,732963012604],429673923486594435⟩ (.n ⟨5349,2,[],0⟩ (.n ⟨5327,1,[],3⟩ .x .x) (.n ⟨5357,27,[342847,1371391,1404305404],88348377461⟩ .x .x)) (.n ⟨5585,2,[],0⟩ (.n ⟨5503,45,[11540627454],63111053701⟩ .x .x) .x))) (.n ⟨5909,2,[],0⟩ (.n ⟨5853,14,[2996735,383582207],0⟩ (.n ⟨5827,29,[782086701055],66372039⟩ (.n ⟨5759,1,[],0⟩ .x .x) (.n ⟨5843,8,[93487,373948,1495807],30339⟩ .x .x)) (.n ⟨5889,6,[47111,188445],0⟩ (.n ⟨5871,2,[],0⟩ .x .x) .x)) (.n ⟨5969,29,[6409164947454],1950064092403⟩ (.n ⟨5923,13,[],1247⟩ (.n ⟨5921,4,[],0⟩ .x .x) (.n ⟨5927,14,[6069247,24276990],9453911⟩ .x .x)) (.n ⟨6019,1,[48150],0⟩ (.n ⟨6007,33,[196837375,12899934273535],0⟩ .x .x) .x))))
theorem t32ok : t32.valid = true := by decide +kernel
def t30 : RowTree := .n ⟨5053,2,[],5⟩ t31 t32
theorem t30ok : t30.valid = true := by
  change (_ && t31.valid && t32.valid) = true
  rw [t31ok,t32ok]
  decide +kernel
def t34 : RowTree := (.n ⟨6721,18,[53764],753504404417⟩ (.n ⟨6283,20,[201054,51470334,823525375],0⟩ (.n ⟨6121,37,[48964,3133948,50143231,12836667388,210315958550527,841263834202111,3365055336808447],51581428328516174587⟩ (.n ⟨6077,4,[388924],237⟩ (.n ⟨6059,1,[],0⟩ .x .x) (.n ⟨6091,10,[779644],3⟩ .x .x)) (.n ⟨6143,24,[98284,6290428,100646908,402587647],26691271⟩ (.n ⟨6123,1,[],5⟩ .x .x) (.n ⟨6277,21,[50215],323⟩ .x .x))) (.n ⟨6479,4,[],5⟩ (.n ⟨6343,16,[],5⟩ (.n ⟨6331,35,[202588,810367,3241468,12965887],367063376408464878208700609⟩ .x .x) (.n ⟨6361,18,[50887,13027327],171020271959⟩ .x .x)) (.n ⟨6677,25,[1709308,109395967],8985337621430739⟩ (.n ⟨6493,3,[],255⟩ .x .x) .x))) (.n ⟨6861,8,[54887],497⟩ (.n ⟨6799,2,[54391],0⟩ (.n ⟨6787,3,[],0⟩ (.n ⟨6751,18,[13826044],1949115957981⟩ .x .x) (.n ⟨6793,31,[],3632773⟩ .x .x)) (.n ⟨6841,5,[54724,218908],0⟩ (.n ⟨6823,19,[218335,3493375],3525⟩ .x .x) .x)) (.n ⟨6913,20,[56631294],0⟩ (.n ⟨6871,11,[879487,56287228],331⟩ (.n ⟨6863,21,[439228,7027711,28110847],24762481⟩ .x .x) (.n ⟨6907,14,[],7423989⟩ .x .x)) (.n ⟨6941,3,[111054],0⟩ (.n ⟨6937,2,[55494],0⟩ .x .x) .x))))
theorem t34ok : t34.valid = true := by decide +kernel
def t35 : RowTree := (.n ⟨7519,9,[962431,3849724],0⟩ (.n ⟨7243,19,[231774],804700391⟩ (.n ⟨7181,2,[114895],0⟩ (.n ⟨7067,17,[463142908],2281⟩ (.n ⟨7037,4,[],0⟩ .x .x) (.n ⟨7097,1,[],0⟩ .x .x)) (.n ⟨7239,2,[],0⟩ (.n ⟨7217,1,[],0⟩ .x .x) .x)) (.n ⟨7493,29,[31427919871,8045547487228],234707353588818861703569⟩ (.n ⟨7277,3,[],0⟩ (.n ⟨7247,8,[1855230],3⟩ .x .x) (.n ⟨7379,16,[],0⟩ .x .x)) (.n ⟨7509,9,[60071,961150,3844607],22332029⟩ (.n ⟨7507,26,[60055,62973280255],2565009521459689⟩ .x .x) .x))) (.n ⟨7933,38,[253854,4061695],5617⟩ (.n ⟨7873,20,[251932,64495614],77189⟩ (.n ⟨7747,28,[61974,253853695],841622361231212893⟩ (.n ⟨7657,5,[61255,980095],0⟩ .x .x) (.n ⟨7869,2,[62950],0⟩ .x .x)) (.n ⟨7927,31,[66496495615,1063943929855],1089689864919⟩ (.n ⟨7891,28,[252508],35757344076873511665189981⟩ .x .x) .x)) (.n ⟨8153,13,[130447,521788,2087167,8348671,33394684,133578750],0⟩ (.n ⟨8137,13,[65094,16664574],0⟩ (.n ⟨8049,9,[64390,8242175,16484350],0⟩ .x .x) (.n ⟨8151,1,[65205],0⟩ .x .x)) (.n ⟨8191,37,[65524,1048444,4193788,4503049871556604],88419132197430492551⟩ (.n ⟨8173,3,[],343⟩ .x .x) .x))))
theorem t35ok : t35.valid = true := by decide +kernel
def t33 : RowTree := .n ⟨7009,3,[],235⟩ t34 t35
theorem t33ok : t33.valid = true := by
  change (_ && t34.valid && t35.valid) = true
  rw [t34ok,t35ok]
  decide +kernel
def t29 : RowTree := .n ⟨6031,3,[192988],3⟩ t30 t33
theorem t29ok : t29.valid = true := by
  change (_ && t30.valid && t33.valid) = true
  rw [t30ok,t33ok]
  decide +kernel
def t21 : RowTree := .n ⟨4191,4,[67055],0⟩ t22 t29
theorem t21ok : t21.valid = true := by
  change (_ && t22.valid && t29.valid) = true
  rw [t22ok,t29ok]
  decide +kernel
def t5 : RowTree := .n ⟨1767,9,[14134,226174],975⟩ t6 t21
theorem t5ok : t5.valid = true := by
  change (_ && t6.valid && t21.valid) = true
  rw [t6ok,t21ok]
  decide +kernel
def t40 : RowTree := (.n ⟨9151,14,[73207],3949265⟩ (.n ⟨8315,2,[],0⟩ (.n ⟨8255,2,[],7⟩ (.n ⟨8221,28,[1052287,4209150,16836604,4310171647,17240686590],45649⟩ (.n ⟨8213,28,[134561788],62013883083⟩ .x .x) (.n ⟨8251,2,[],0⟩ .x .x)) (.n ⟨8263,18,[264415,4230655],136100954755⟩ (.n ⟨8261,15,[33837054],82285⟩ .x .x) (.n ⟨8287,4,[66295],0⟩ .x .x))) (.n ⟨8723,6,[],62615⟩ (.n ⟨8443,27,[],813179⟩ (.n ⟨8371,8,[66967,4285950],359⟩ .x .x) (.n ⟨8447,9,[540604],479⟩ .x .x)) (.n ⟨9133,19,[292254,4676095],26233171⟩ (.n ⟨9053,26,[579390],823335305603⟩ .x .x) .x))) (.n ⟨9417,1,[],0⟩ (.n ⟨9331,1,[74644],0⟩ (.n ⟨9253,19,[],3752171⟩ (.n ⟨9211,17,[1179007,18864124],16434299⟩ .x .x) (.n ⟨9271,27,[74167,296670,1215168508],39412924741763⟩ .x .x)) (.n ⟨9397,31,[75174,19245055],54217747843⟩ (.n ⟨9343,31,[1224605695],4359002879836875⟩ .x .x) .x)) (.n ⟨9589,28,[1227388],491917172691943679⟩ (.n ⟨9577,23,[1225854],235⟩ (.n ⟨9509,2,[],0⟩ .x .x) (.n ⟨9579,1,[76630],0⟩ .x .x)) (.n ⟨9703,7,[],0⟩ (.n ⟨9661,22,[],2599306965762379⟩ .x .x) .x))))
theorem t40ok : t40.valid = true := by decide +kernel
def t41 : RowTree := (.n ⟨10111,25,[82829310],134046245071596028464064387⟩ (.n ⟨9937,1,[],0⟩ (.n ⟨9823,3,[314335],0⟩ (.n ⟨9763,12,[],341⟩ (.n ⟨9755,2,[156079],0⟩ .x .x) (.n ⟨9803,9,[2509567],5292273⟩ .x .x)) (.n ⟨9893,2,[],0⟩ (.n ⟨9871,10,[5053950],0⟩ .x .x) (.n ⟨9931,25,[79447,5084670,20338687,1301676030,83307266047],91636780245⟩ .x .x))) (.n ⟨10021,1,[],0⟩ (.n ⟨9973,22,[5106174,1307181055],237⟩ (.n ⟨9943,2,[],5⟩ .x .x) (.n ⟨9977,9,[638527,2554108],0⟩ .x .x)) (.n ⟨10105,2,[],0⟩ (.n ⟨10033,26,[321054,5136892,1315045374,21040726014],0⟩ .x .x) .x))) (.n ⟨10621,12,[339868,5437948,21751804],0⟩ (.n ⟨10439,2,[],0⟩ (.n ⟨10191,2,[163054],0⟩ (.n ⟨10187,1,[],0⟩ .x .x) (.n ⟨10199,1,[],0⟩ .x .x)) (.n ⟨10567,8,[],389⟩ (.n ⟨10481,32,[],64700891371⟩ .x .x) .x)) (.n ⟨10901,16,[],0⟩ (.n ⟨10849,9,[1388668],3785189⟩ (.n ⟨10663,30,[341214,5724654534655],3926915⟩ .x .x) (.n ⟨10867,8,[],231⟩ .x .x)) (.n ⟨11167,2,[],0⟩ (.n ⟨11137,3,[89095],0⟩ .x .x) .x))))
theorem t41ok : t41.valid = true := by decide +kernel
def t39 : RowTree := .n ⟨9739,16,[77908,4986364,19945468,319127548],7403⟩ t40 t41
theorem t39ok : t39.valid = true := by
  change (_ && t40.valid && t41.valid) = true
  rw [t40ok,t41ok]
  decide +kernel
def t43 : RowTree := (.n ⟨12241,28,[97927,391711,1566844,6267391,401113084,6417809407,25671237628],2651⟩ (.n ⟨11873,7,[189967,759871],0⟩ (.n ⟨11723,1,[],0⟩ (.n ⟨11609,2,[],0⟩ (.n ⟨11507,1,[],0⟩ .x .x) (.n ⟨11651,29,[],1088726000237⟩ .x .x)) (.n ⟨11791,7,[94324,377308],0⟩ (.n ⟨11777,5,[753724],0⟩ .x .x) (.n ⟨11811,2,[],13⟩ .x .x))) (.n ⟨12173,3,[],23⟩ (.n ⟨11901,11,[95205,97492989],15974773⟩ (.n ⟨11899,2,[],0⟩ .x .x) (.n ⟨11903,15,[12188671],443728473⟩ .x .x)) (.n ⟨12207,1,[97653],0⟩ (.n ⟨12191,1,[],0⟩ .x .x) .x))) (.n ⟨13183,38,[],1762804295⟩ (.n ⟨12883,33,[6596095,1688600575,110664127348734],149288514209107⟩ (.n ⟨12721,24,[],191249207430267221⟩ (.n ⟨12553,27,[6427135],5718505⟩ .x .x) (.n ⟨12749,2,[],5⟩ .x .x)) (.n ⟨13115,1,[],0⟩ (.n ⟨13081,28,[104644,6858211324],87785265181027640976916963⟩ .x .x) .x)) (.n ⟨13403,1,[],0⟩ (.n ⟨13343,29,[54652927],114806165298522499⟩ (.n ⟨13287,2,[106293,212589],0⟩ .x .x) (.n ⟨13373,8,[13693950],6275413⟩ .x .x)) (.n ⟨13441,18,[107527,110108670],597⟩ (.n ⟨13429,18,[1718911,110010367,1760165884],224686588139⟩ .x .x) .x))))
theorem t43ok : t43.valid = true := by decide +kernel
def t44 : RowTree := (.n ⟨14269,7,[114148,1826431],467⟩ (.n ⟨13723,26,[],27599690320368026231⟩ (.n ⟨13681,4,[109444],3⟩ (.n ⟨13657,3,[],0⟩ (.n ⟨13603,3,[],0⟩ .x .x) (.n ⟨13663,5,[437215],0⟩ .x .x)) (.n ⟨13721,9,[],0⟩ (.n ⟨13701,2,[],11⟩ .x .x) .x)) (.n ⟨14147,3,[],0⟩ (.n ⟨13847,1,[],0⟩ (.n ⟨13759,5,[],0⟩ .x .x) (.n ⟨13943,18,[892350,3569407,228442110,14620295167],973⟩ .x .x)) (.n ⟨14233,2,[],0⟩ (.n ⟨14171,1,[],0⟩ .x .x) .x))) (.n ⟨14851,17,[],386435⟩ (.n ⟨14591,19,[233455,59764734,956235775,15299772414],3⟩ (.n ⟨14459,1,[],0⟩ (.n ⟨14333,4,[229324],0⟩ .x .x) (.n ⟨14493,14,[59363325],3206919557⟩ .x .x)) (.n ⟨14731,20,[1885567,7542268],8143231⟩ (.n ⟨14711,24,[3766015],613⟩ .x .x) .x)) (.n ⟨15089,24,[15451135,1012605648895],331⟩ (.n ⟨15017,9,[961084,3844350],0⟩ (.n ⟨15013,16,[480414],0⟩ .x .x) (.n ⟨15067,1,[120534],0⟩ .x .x)) (.n ⟨15493,22,[7932415],0⟩ (.n ⟨15313,4,[490014],0⟩ .x .x) .x))))
theorem t44ok : t44.valid = true := by decide +kernel
def t42 : RowTree := .n ⟨13459,28,[430687,6891004,1764098047,28225568767],24126549982801283⟩ t43 t44
theorem t42ok : t42.valid = true := by
  change (_ && t43.valid && t44.valid) = true
  rw [t43ok,t44ok]
  decide +kernel
def t38 : RowTree := .n ⟨11467,6,[],17⟩ t39 t42
theorem t38ok : t38.valid = true := by
  change (_ && t39.valid && t42.valid) = true
  rw [t39ok,t42ok]
  decide +kernel
def t47 : RowTree := (.n ⟨16273,26,[520734,133308415],981732935119⟩ (.n ⟨16043,3,[256684],0⟩ (.n ⟨15677,17,[1027407868],11814117⟩ (.n ⟨15607,33,[1997694],7146566658691⟩ (.n ⟨15583,30,[7978495],331⟩ .x .x) (.n ⟨15637,19,[],18563401⟩ .x .x)) (.n ⟨15799,2,[],0⟩ (.n ⟨15769,7,[504607,2018428],11⟩ .x .x) (.n ⟨16027,5,[],0⟩ .x .x))) (.n ⟨16171,17,[129367,2069884,8279551,529891327],4725⟩ (.n ⟨16097,6,[],0⟩ (.n ⟨16071,1,[128565],0⟩ .x .x) (.n ⟨16103,13,[65957887],1015⟩ .x .x)) (.n ⟨16213,2,[],0⟩ (.n ⟨16211,1,[],0⟩ .x .x) .x))) (.n ⟨16509,8,[528287],329⟩ (.n ⟨16383,3,[524255],0⟩ (.n ⟨16357,1,[130854],0⟩ (.n ⟨16279,32,[33339391,136558149628],13344306571⟩ .x .x) (.n ⟨16381,38,[134193148],93258110895371044749540205511178238366716354249077⟩ .x .x)) (.n ⟨16469,8,[1054015,16864255],0⟩ (.n ⟨16447,23,[],43387⟩ .x .x) .x)) (.n ⟨16753,2,[],0⟩ (.n ⟨16637,11,[68145151],0⟩ (.n ⟨16627,1,[],0⟩ .x .x) (.n ⟨16741,7,[],455⟩ .x .x)) (.n ⟨16841,20,[4311294],29797130494623⟩ (.n ⟨16831,17,[],3450914931455910105761385⟩ .x .x) .x))))
theorem t47ok : t47.valid = true := by decide +kernel
def t48 : RowTree := (.n ⟨18829,21,[150629,38561788],13623103805677245350861⟩ (.n ⟨18361,2,[146884],0⟩ (.n ⟨18161,10,[290574,4649215],1779⟩ (.n ⟨18019,5,[144148],0⟩ (.n ⟨17701,2,[141604],0⟩ .x .x) (.n ⟨18127,21,[152060297215],30341⟩ .x .x)) (.n ⟨18301,24,[585631,599687167,614079660030],16696966300239⟩ (.n ⟨18293,22,[4683007,74928124,306905612284],20723211027431⟩ .x .x) .x)) (.n ⟨18761,15,[],70271205⟩ (.n ⟨18619,1,[],0⟩ (.n ⟨18541,22,[9492988,37971967,607551484,2430205950,9720823804],6083⟩ .x .x) (.n ⟨18631,1,[],0⟩ .x .x)) (.n ⟨18817,14,[150535,2408575],5⟩ (.n ⟨18793,9,[601375],0⟩ .x .x) .x))) (.n ⟨19177,9,[],349⟩ (.n ⟨19093,18,[],1529⟩ (.n ⟨18971,1,[],0⟩ (.n ⟨18941,5,[],495⟩ .x .x) (.n ⟨19029,3,[608927],0⟩ .x .x)) (.n ⟨19129,7,[],10437063⟩ (.n ⟨19127,1,[],0⟩ .x .x) .x)) (.n ⟨19351,2,[],0⟩ (.n ⟨19231,6,[153844],0⟩ (.n ⟨19199,2,[],0⟩ .x .x) (.n ⟨19331,13,[309295],455⟩ .x .x)) (.n ⟨19477,6,[155815,2493054],0⟩ (.n ⟨19423,22,[621535,2545811455],236993553027⟩ .x .x) .x))))
theorem t48ok : t48.valid = true := by decide +kernel
def t46 : RowTree := .n ⟨17329,5,[2218110],349⟩ t47 t48
theorem t46ok : t46.valid = true := by
  change (_ && t47.valid && t48.valid) = true
  rw [t47ok,t48ok]
  decide +kernel
def t50 : RowTree := (.n ⟨20701,2,[],0⟩ (.n ⟨19969,16,[159748,2556030,654344191,2617376767],911342321899⟩ (.n ⟨19861,16,[40675327],235⟩ (.n ⟨19751,7,[5056254],455⟩ (.n ⟨19673,16,[314767],3⟩ .x .x) (.n ⟨19781,9,[],495⟩ .x .x)) (.n ⟨19921,5,[159367,2549884],0⟩ (.n ⟨19903,7,[636894,10190335],0⟩ .x .x) (.n ⟨19939,20,[159508,2552191,10208764],62114927⟩ .x .x))) (.n ⟨20303,11,[1299390,83161084],341⟩ (.n ⟨20031,1,[],7⟩ (.n ⟨20023,27,[640734,10251774,164028414],3883987⟩ .x .x) (.n ⟨20069,1,[],0⟩ .x .x)) (.n ⟨20683,2,[],0⟩ (.n ⟨20479,19,[],100130603373⟩ .x .x) .x))) (.n ⟨21593,7,[345484,1381951],231⟩ (.n ⟨21223,1,[],0⟩ (.n ⟨20983,20,[671455],0⟩ (.n ⟨20941,28,[],8235345560041⟩ .x .x) (.n ⟨21209,1,[],0⟩ .x .x)) (.n ⟨21527,14,[88174590],37273943⟩ (.n ⟨21461,24,[343374,1406468094,360055832574],5622091⟩ .x .x) .x)) (.n ⟨22607,7,[],0⟩ (.n ⟨22237,25,[2846334,45541375],891⟩ (.n ⟨22145,1,[],0⟩ .x .x) (.n ⟨22267,2,[178135],0⟩ .x .x)) (.n ⟨22971,3,[],343⟩ (.n ⟨22889,12,[],2789⟩ .x .x) .x))))
theorem t50ok : t50.valid = true := by decide +kernel
def t51 : RowTree := (.n ⟨24571,31,[3145087,824465948668],5510299956846473593181⟩ (.n ⟨23581,10,[188644,48293887],1257⟩ (.n ⟨23371,18,[2991487],449⟩ (.n ⟨23311,20,[2983807],131233529547⟩ (.n ⟨23281,19,[744990,11919871,3051487228],93736059109⟩ .x .x) (.n ⟨23363,7,[5980924],241⟩ .x .x)) (.n ⟨23543,5,[1506748],3⟩ (.n ⟨23381,2,[374095],0⟩ .x .x) .x)) (.n ⟨24163,1,[],0⟩ (.n ⟨23699,16,[],225155⟩ (.n ⟨23591,1,[],0⟩ .x .x) (.n ⟨23799,5,[761567,3046270],0⟩ .x .x)) (.n ⟨24481,29,[50137087,802193407,3208773628],16803444080983⟩ (.n ⟨24257,28,[1552444,397426684],39140172972487⟩ .x .x) .x))) (.n ⟨26101,18,[208807,835231,13363711,53454847,13684441087],3949643⟩ (.n ⟨25363,21,[],5817035⟩ (.n ⟨25111,29,[200887,822837247],2021⟩ (.n ⟨24573,8,[786335],483⟩ .x .x) (.n ⟨25327,6,[],0⟩ .x .x)) (.n ⟨25513,8,[],0⟩ (.n ⟨25447,15,[203575,52115454,833847295],0⟩ .x .x) .x)) (.n ⟨26407,25,[211255,54081534,221517971455],0⟩ (.n ⟨26169,3,[],455⟩ (.n ⟨26161,24,[209284,53577727],85789606069701⟩ .x .x) (.n ⟨26273,15,[1681468],341⟩ .x .x)) (.n ⟨26531,19,[424494,108670975],4709⟩ (.n ⟨26471,8,[423535],0⟩ .x .x) .x))))
theorem t51ok : t51.valid = true := by decide +kernel
def t49 : RowTree := .n ⟨22997,1,[],0⟩ t50 t51
theorem t49ok : t49.valid = true := by
  change (_ && t50.valid && t51.valid) = true
  rw [t50ok,t51ok]
  decide +kernel
def t45 : RowTree := .n ⟨19627,6,[2512254],0⟩ t46 t49
theorem t45ok : t45.valid = true := by
  change (_ && t46.valid && t49.valid) = true
  rw [t46ok,t49ok]
  decide +kernel
def t37 : RowTree := .n ⟨15553,2,[],0⟩ t38 t45
theorem t37ok : t37.valid = true := by
  change (_ && t38.valid && t45.valid) = true
  rw [t38ok,t45ok]
  decide +kernel
def t55 : RowTree := (.n ⟨27683,2,[442924],0⟩ (.n ⟨27313,8,[13984254],0⟩ (.n ⟨27089,5,[],0⟩ (.n ⟨26837,8,[429391,6870271],235⟩ (.n ⟨26819,17,[439402494],15942513⟩ .x .x) (.n ⟨26881,7,[],50771⟩ .x .x)) (.n ⟨27137,2,[],0⟩ (.n ⟨27133,27,[56902025214],0⟩ .x .x) (.n ⟨27159,1,[],0⟩ .x .x))) (.n ⟨27533,1,[],0⟩ (.n ⟨27453,11,[7027967,112447487],365⟩ (.n ⟨27443,14,[28101630],3949135⟩ .x .x) (.n ⟨27515,6,[440239,1760958,7043839],3⟩ .x .x)) (.n ⟨27633,4,[],704747⟩ (.n ⟨27631,15,[884188],70533479⟩ .x .x) .x))) (.n ⟨28321,28,[],81108170940601811577⟩ (.n ⟨28117,2,[],0⟩ (.n ⟨27823,10,[],231⟩ (.n ⟨27787,25,[],47595851⟩ .x .x) (.n ⟨27959,2,[],0⟩ .x .x)) (.n ⟨28253,11,[452047],0⟩ (.n ⟨28247,2,[],0⟩ .x .x) .x)) (.n ⟨28663,7,[],0⟩ (.n ⟨28529,16,[29213695],603523⟩ (.n ⟨28423,1,[],0⟩ .x .x) (.n ⟨28537,13,[228295,3652735],0⟩ .x .x)) (.n ⟨28841,8,[461455],0⟩ (.n ⟨28829,4,[],0⟩ .x .x) .x))))
theorem t55ok : t55.valid = true := by decide +kernel
def t56 : RowTree := (.n ⟨31989,6,[255909],0⟩ (.n ⟨30451,2,[243604],0⟩ (.n ⟨29657,7,[7592190],633⟩ (.n ⟨29089,14,[930847,3723388],0⟩ (.n ⟨29023,14,[14859775],174725⟩ .x .x) (.n ⟨29167,11,[],0⟩ .x .x)) (.n ⟨30035,6,[],0⟩ (.n ⟨29987,7,[],1357⟩ .x .x) (.n ⟨30257,2,[],0⟩ .x .x))) (.n ⟨31591,1,[],23⟩ (.n ⟨31537,12,[252295],0⟩ (.n ⟨31231,32,[],51954005⟩ .x .x) (.n ⟨31561,5,[4039807],45457⟩ .x .x)) (.n ⟨31863,3,[],489⟩ (.n ⟨31597,24,[],3667⟩ .x .x) .x))) (.n ⟨32393,2,[],0⟩ (.n ⟨32239,13,[],1093880201949⟩ (.n ⟨32023,16,[262332415],14533105⟩ (.n ⟨31991,5,[],0⟩ .x .x) (.n ⟨32197,5,[],235⟩ .x .x)) (.n ⟨32341,22,[264937468],1792950509⟩ (.n ⟨32293,11,[],0⟩ .x .x) .x)) (.n ⟨32611,17,[16696828,66787327],1135915894882845121⟩ (.n ⟨32539,33,[1091827662847,69876970422270,279507881689084,1118031526756348],19045156059743473028045793307831035024458083⟩ (.n ⟨32461,1,[259684],0⟩ .x .x) (.n ⟨32581,4,[1042591],0⟩ .x .x)) (.n ⟨32703,1,[],0⟩ (.n ⟨32639,24,[33422334],5⟩ .x .x) .x))))
theorem t56ok : t56.valid = true := by decide +kernel
def t54 : RowTree := .n ⟨28983,12,[463727,7419647,118714365],45477⟩ t55 t56
theorem t54ok : t54.valid = true := by
  change (_ && t55.valid && t56.valid) = true
  rw [t55ok,t56ok]
  decide +kernel
def t58 : RowTree := (.n ⟨36607,31,[],841621485706495967⟩ (.n ⟨34099,5,[],0⟩ (.n ⟨33401,12,[],0⟩ (.n ⟨32893,2,[],0⟩ (.n ⟨32887,19,[],17⟩ .x .x) (.n ⟨33023,6,[8453887],3⟩ .x .x)) (.n ⟨33703,10,[1078495,17255935],5⟩ (.n ⟨33671,25,[538734],926155214438655⟩ .x .x) (.n ⟨33791,11,[8650495],0⟩ .x .x))) (.n ⟨35123,19,[],0⟩ (.n ⟨34831,5,[278647,4458364],0⟩ (.n ⟨34627,6,[],0⟩ .x .x) (.n ⟨34879,7,[17858047],0⟩ .x .x)) (.n ⟨35551,13,[1137631,291233790],0⟩ (.n ⟨35389,32,[1132444,4529790,296864448510,1187457794047,18999324704764],102850380007⟩ .x .x) .x))) (.n ⟨37603,30,[1203294,19252735],867⟩ (.n ⟨37069,4,[1186207],0⟩ (.n ⟨36679,3,[1173727],237⟩ (.n ⟨36661,20,[1201307647],34870039986411⟩ .x .x) (.n ⟨37027,23,[75831295],763⟩ .x .x)) (.n ⟨37591,48,[300727,19246590,1231781887,1261344653308,80726057811964,330653932797820924,21161851699060539388],9902100408877140282754461351680721363⟩ (.n ⟨37271,3,[],0⟩ .x .x) .x)) (.n ⟨38227,1,[],0⟩ (.n ⟨37657,18,[19743113215],204931⟩ (.n ⟨37633,20,[],479⟩ .x .x) (.n ⟨38051,4,[608814],0⟩ .x .x)) (.n ⟨38431,25,[],117068274463094882533⟩ (.n ⟨38399,1,[],0⟩ .x .x) .x))))
theorem t58ok : t58.valid = true := by decide +kernel
def t59 : RowTree := (.n ⟨39793,16,[20374014],0⟩ (.n ⟨39103,19,[320331774],16263494791⟩ (.n ⟨38657,2,[],0⟩ (.n ⟨38491,25,[315318268],63094342015⟩ (.n ⟨38473,21,[],0⟩ .x .x) (.n ⟨38521,2,[308164],0⟩ .x .x)) (.n ⟨38959,6,[],483⟩ (.n ⟨38681,25,[618894],2304723399⟩ .x .x) .x)) (.n ⟨39503,18,[41421897724],991⟩ (.n ⟨39449,27,[40395774],763⟩ (.n ⟨39197,16,[642203644,2568814590],329⟩ .x .x) (.n ⟨39497,6,[],12009827⟩ .x .x)) (.n ⟨39751,25,[1272030,1302560764,83363889148,333455556607],326695829739⟩ (.n ⟨39727,17,[],0⟩ .x .x) .x))) (.n ⟨40349,6,[2582334],0⟩ (.n ⟨39937,5,[319495],0⟩ (.n ⟨39877,25,[20907032575],106873197⟩ (.n ⟨39853,9,[1275294],449⟩ .x .x) (.n ⟨39919,14,[1277407,20438527,327016444,1308065788],8013767⟩ .x .x)) (.n ⟨40063,31,[20512254],7422181⟩ (.n ⟨39941,7,[639054],975⟩ .x .x) .x)) (.n ⟨40955,5,[655278],497⟩ (.n ⟨40377,1,[],0⟩ (.n ⟨40373,1,[],0⟩ .x .x) (.n ⟨40903,6,[],0⟩ .x .x)) (.n ⟨41683,2,[],0⟩ (.n ⟨41353,2,[],0⟩ .x .x) .x))))
theorem t59ok : t59.valid = true := by decide +kernel
def t57 : RowTree := .n ⟨38461,23,[1230750,4923007,19692028,20164640767,322634252284],2106963528328077⟩ t58 t59
theorem t57ok : t57.valid = true := by
  change (_ && t58.valid && t59.valid) = true
  rw [t58ok,t59ok]
  decide +kernel
def t53 : RowTree := .n ⟨32723,1,[],0⟩ t54 t57
theorem t53ok : t53.valid = true := by
  change (_ && t54.valid && t57.valid) = true
  rw [t54ok,t57ok]
  decide +kernel
def t62 : RowTree := (.n ⟨45923,4,[734767],0⟩ (.n ⟨43459,12,[1390687],95298339145⟩ (.n ⟨42613,18,[1363615,349085694],0⟩ (.n ⟨42049,2,[],0⟩ (.n ⟨41983,13,[],627⟩ .x .x) (.n ⟨42593,18,[681484,2725948,697843711],34874404426621692363249⟩ .x .x)) (.n ⟨43307,24,[2838167548,45410680830],1611524943856120655659639⟩ (.n ⟨42943,14,[1374175,351789054],0⟩ .x .x) (.n ⟨43453,6,[],5⟩ .x .x))) (.n ⟨44527,2,[],0⟩ (.n ⟨44161,19,[353284],203176311442515630720074207⟩ (.n ⟨43637,9,[11171068],231⟩ .x .x) (.n ⟨44437,12,[355494],961⟩ .x .x)) (.n ⟨45911,15,[],11813347⟩ (.n ⟨45811,23,[366487,23455230,375283711,384290521087],2410861261⟩ .x .x) .x))) (.n ⟨47099,9,[3014334],0⟩ (.n ⟨46751,8,[748015],0⟩ (.n ⟨46577,24,[2980927,3052470268],2100245102933839692907495⟩ (.n ⟨45929,2,[],0⟩ .x .x) (.n ⟨46749,7,[373989],3273⟩ .x .x)) (.n ⟨46831,9,[],485⟩ (.n ⟨46821,12,[],232740996047⟩ .x .x) .x)) (.n ⟨47461,6,[],0⟩ (.n ⟨47203,1,[],0⟩ (.n ⟨47177,5,[754831],0⟩ .x .x) (.n ⟨47407,14,[6068095],0⟩ .x .x)) (.n ⟨47791,5,[382324],0⟩ (.n ⟨47491,5,[1519710,6078847],0⟩ .x .x) .x))))
theorem t62ok : t62.valid = true := by decide +kernel
def t63 : RowTree := (.n ⟨51553,12,[],3277⟩ (.n ⟨50161,12,[1605148,6420604,410918910],5391215⟩ (.n ⟨48641,18,[],0⟩ (.n ⟨48269,7,[],0⟩ (.n ⟨48227,1,[],0⟩ .x .x) (.n ⟨48557,25,[12430590,49722367,198889468],12200615944323⟩ .x .x)) (.n ⟨49143,13,[1572575],0⟩ (.n ⟨48991,32,[100333567,410966294527],114537471738910979475292893⟩ .x .x) .x)) (.n ⟨50647,30,[405175],5434583⟩ (.n ⟨50221,23,[1645641724,26330267647],4493492991⟩ (.n ⟨50203,19,[105283321855],479⟩ .x .x) (.n ⟨50263,26,[],32687723⟩ .x .x)) (.n ⟨51181,2,[],0⟩ (.n ⟨50893,24,[26057214,416915455],111181⟩ .x .x) .x))) (.n ⟨52499,15,[53758974,860143614],0⟩ (.n ⟨52159,1,[],0⟩ (.n ⟨51689,7,[3308094],0⟩ (.n ⟨51571,18,[412564,1650268,105617407,1689878524],302759767939⟩ .x .x) (.n ⟨51987,1,[],365⟩ .x .x)) (.n ⟨52321,27,[6697087,26788351,107153404,27431272447,109725089790,438900359167,1755601436670],64720126541⟩ (.n ⟨52201,26,[106907647],30260479181171⟩ .x .x) .x)) (.n ⟨53503,9,[1712095,27393534],0⟩ (.n ⟨53141,18,[55722377215],867⟩ (.n ⟨52813,26,[432644095,6922305534],28426623⟩ .x .x) (.n ⟨53251,2,[426007],0⟩ .x .x)) (.n ⟨54583,26,[],2207242134774879⟩ (.n ⟨53651,4,[858414],0⟩ .x .x) .x))))
theorem t63ok : t63.valid = true := by decide +kernel
def t61 : RowTree := .n ⟨48211,3,[],0⟩ t62 t63
theorem t61ok : t61.valid = true := by
  change (_ && t62.valid && t63.valid) = true
  rw [t62ok,t63ok]
  decide +kernel
def t65 : RowTree := (.n ⟨57073,13,[29221374],0⟩ (.n ⟨56029,1,[],0⟩ (.n ⟨54903,11,[],3948899⟩ (.n ⟨54823,19,[],733⟩ (.n ⟨54769,3,[438150],0⟩ .x .x) (.n ⟨54879,11,[7024510,56196094,112392191],331⟩ .x .x)) (.n ⟨55273,2,[],0⟩ (.n ⟨55253,2,[],0⟩ .x .x) (.n ⟨55327,20,[7081855,1812955135],0⟩ .x .x))) (.n ⟨56579,1,[],0⟩ (.n ⟨56513,14,[3616831,14467327],0⟩ (.n ⟨56447,9,[3612607,14450431],0⟩ .x .x) (.n ⟨56543,4,[],0⟩ .x .x)) (.n ⟨57011,6,[],969⟩ (.n ⟨56803,2,[],0⟩ .x .x) .x))) (.n ⟨59329,18,[7594110],15026234503⟩ (.n ⟨58159,7,[1861087],1501⟩ (.n ⟨57337,2,[],0⟩ (.n ⟨57311,23,[],0⟩ .x .x) (.n ⟨57943,21,[],0⟩ .x .x)) (.n ⟨58367,7,[],975⟩ (.n ⟨58363,13,[],0⟩ .x .x) .x)) (.n ⟨60079,1,[480628],0⟩ (.n ⟨59783,26,[62687019007,250748076031],61483437167⟩ (.n ⟨59407,22,[498342035455],0⟩ .x .x) (.n ⟨60069,6,[],0⟩ .x .x)) (.n ⟨61087,5,[488695],235⟩ (.n ⟨60667,1,[485334],0⟩ .x .x) .x))))
theorem t65ok : t65.valid = true := by decide +kernel
def t66 : RowTree := (.n ⟨63941,12,[1023055],857⟩ (.n ⟨62983,23,[],125317⟩ (.n ⟨62651,8,[],323⟩ (.n ⟨62521,4,[2000668],0⟩ (.n ⟨61849,27,[],88861983203⟩ .x .x) (.n ⟨62647,1,[],0⟩ .x .x)) (.n ⟨62823,3,[1005165],0⟩ (.n ⟨62803,12,[32155135,514482174],0⟩ .x .x) .x)) (.n ⟨63463,29,[],96903⟩ (.n ⟨63073,5,[],0⟩ (.n ⟨63013,7,[2016414],0⟩ .x .x) (.n ⟨63127,23,[33096728575],32621051⟩ .x .x)) (.n ⟨63683,15,[1018924],583⟩ (.n ⟨63487,32,[],1210330503⟩ .x .x) .x))) (.n ⟨64993,25,[2079772,532422654],0⟩ (.n ⟨64111,3,[512884],0⟩ (.n ⟨63977,5,[1023630],0⟩ (.n ⟨63953,2,[],1003⟩ .x .x) (.n ⟨64097,5,[4102207],0⟩ .x .x)) (.n ⟨64779,3,[],0⟩ (.n ⟨64383,5,[],483⟩ .x .x) .x)) (.n ⟨65659,12,[525271,33617407],0⟩ (.n ⟨65231,5,[],0⟩ (.n ⟨65017,25,[8322174],0⟩ .x .x) (.n ⟨65489,4,[],0⟩ .x .x)) (.n ⟨65779,1,[],613⟩ (.n ⟨65749,4,[525988],1233⟩ .x .x) .x))))
theorem t66ok : t66.valid = true := by decide +kernel
def t64 : RowTree := .n ⟨61531,12,[],237⟩ t65 t66
theorem t64ok : t64.valid = true := by
  change (_ && t65.valid && t66.valid) = true
  rw [t65ok,t66ok]
  decide +kernel
def t60 : RowTree := .n ⟨54613,6,[],743⟩ t61 t64
theorem t60ok : t60.valid = true := by
  change (_ && t61.valid && t64.valid) = true
  rw [t61ok,t64ok]
  decide +kernel
def t52 : RowTree := .n ⟨41783,3,[],0⟩ t53 t60
theorem t52ok : t52.valid = true := by
  change (_ && t53.valid && t60.valid) = true
  rw [t53ok,t60ok]
  decide +kernel
def t36 : RowTree := .n ⟨26543,18,[1698750,6795007,27180028,434880508],4709991411⟩ t37 t52
theorem t36ok : t36.valid = true := by
  change (_ && t37.valid && t52.valid) = true
  rw [t37ok,t52ok]
  decide +kernel
def t4 : RowTree := .n ⟨8203,8,[],329⟩ t5 t36
theorem t4ok : t4.valid = true := by
  change (_ && t5.valid && t36.valid) = true
  rw [t5ok,t36ok]
  decide +kernel
def t72 : RowTree := (.n ⟨71539,35,[2289244,9156988],581922058967962858388534609223⟩ (.n ⟨67573,14,[34597374],0⟩ (.n ⟨66103,22,[2115294,33844735,138628038655],0⟩ (.n ⟨66047,14,[],196647747467655⟩ (.n ⟨65839,5,[8427391],0⟩ .x .x) (.n ⟨66077,5,[],241⟩ .x .x)) (.n ⟨67231,18,[2151388,34422268,2203025404],29355⟩ (.n ⟨66421,1,[],0⟩ .x .x) (.n ⟨67331,24,[4412604415],91493⟩ .x .x))) (.n ⟨69773,12,[17861884,71447548],601⟩ (.n ⟨69113,5,[4423228],0⟩ (.n ⟨68137,5,[545094],0⟩ .x .x) (.n ⟨69641,18,[1114254,73023881215],5718907⟩ .x .x)) (.n ⟨71509,25,[9153148,146450428,9372827647,2399443877884],255⟩ (.n ⟨70993,23,[2271775,36348415],5983711⟩ .x .x) .x))) (.n ⟨73063,24,[598532094],97928137⟩ (.n ⟨72343,10,[],0⟩ (.n ⟨72187,8,[],0⟩ (.n ⟨71551,26,[],12541050603207⟩ .x .x) (.n ⟨72223,11,[],485⟩ .x .x)) (.n ⟨72643,5,[2324575],0⟩ (.n ⟨72517,2,[],0⟩ .x .x) .x)) (.n ⟨74777,1,[],0⟩ (.n ⟨73993,3,[],0⟩ (.n ⟨73261,1,[586087],0⟩ .x .x) (.n ⟨74167,28,[2430304255,622157889535],1897⟩ .x .x)) (.n ⟨75181,15,[9623164,38492668],0⟩ (.n ⟨74803,3,[],0⟩ .x .x) .x))))
theorem t72ok : t72.valid = true := by decide +kernel
def t73 : RowTree := (.n ⟨78091,19,[2498910,39982591,639721468,10235543548],637⟩ (.n ⟨76669,40,[613350,2572584747007,164645423808510],491520676725015405830337709249⟩ (.n ⟨76089,5,[4869694],255⟩ (.n ⟨75751,5,[],24593779⟩ (.n ⟨75391,10,[],49475⟩ .x .x) (.n ⟨75981,4,[],5423737⟩ .x .x)) (.n ⟨76411,1,[611287],0⟩ (.n ⟨76327,21,[9769854,40017330174],125394109029⟩ .x .x) (.n ⟨76459,7,[2446687],0⟩ .x .x))) (.n ⟨77593,8,[2482975,39727614],0⟩ (.n ⟨77323,13,[39589374,633430014],0⟩ (.n ⟨77089,11,[631513084],341⟩ .x .x) (.n ⟨77353,11,[2475294,633675775],0⟩ .x .x)) (.n ⟨77915,4,[1246638,4986556],0⟩ (.n ⟨77597,23,[4966204],619907⟩ .x .x) .x))) (.n ⟨78691,22,[161159164],483⟩ (.n ⟨78383,1,[],0⟩ (.n ⟨78289,13,[626308,10020988,2565373950],1259⟩ (.n ⟨78161,22,[1250575],60258711257845⟩ .x .x) (.n ⟨78359,3,[],0⟩ .x .x)) (.n ⟨78413,17,[5018431],4829790549⟩ (.n ⟨78389,4,[],887⟩ .x .x) .x)) (.n ⟨79819,5,[],869⟩ (.n ⟨79673,6,[1274767,20396284],0⟩ (.n ⟨79573,21,[651862015],0⟩ .x .x) (.n ⟨79717,5,[],0⟩ .x .x)) (.n ⟨79859,12,[5110974],406477283⟩ (.n ⟨79823,12,[1307820030],32786119⟩ .x .x) .x))))
theorem t73ok : t73.valid = true := by decide +kernel
def t71 : RowTree := .n ⟨75373,16,[2411935,9879289855],127877⟩ t72 t73
theorem t71ok : t71.valid = true := by
  change (_ && t72.valid && t73.valid) = true
  rw [t72ok,t73ok]
  decide +kernel
def t75 : RowTree := (.n ⟨85303,6,[],0⟩ (.n ⟨82709,2,[],0⟩ (.n ⟨81169,12,[10389630],64438527⟩ (.n ⟨80441,10,[],1259⟩ (.n ⟨80263,23,[168323710974],32227⟩ .x .x) (.n ⟨80711,4,[],0⟩ .x .x)) (.n ⟨81919,5,[2621407],255⟩ (.n ⟨81905,4,[1310479],0⟩ .x .x) (.n ⟨82693,3,[],32645⟩ .x .x))) (.n ⟨84151,2,[],3⟩ (.n ⟨83801,15,[5491982335],0⟩ (.n ⟨83519,14,[],583⟩ .x .x) (.n ⟨83893,19,[42953215],11⟩ .x .x)) (.n ⟨85217,16,[87262204,5584781311,22339125247],11715923⟩ (.n ⟨84967,9,[679735],0⟩ .x .x) .x))) (.n ⟨87197,23,[22858170367],21552584226925⟩ (.n ⟨86603,10,[5542591,354725887],1779⟩ (.n ⟨85843,17,[43951615],0⟩ (.n ⟨85711,22,[],543110427641168203⟩ .x .x) (.n ⟨86371,6,[690964],0⟩ .x .x)) (.n ⟨86801,12,[],0⟩ (.n ⟨86773,4,[],0⟩ .x .x) .x)) (.n ⟨88309,8,[],2281⟩ (.n ⟨88243,9,[45180414],0⟩ (.n ⟨87263,14,[1396204,5584830,89357308,5718867964],0⟩ .x .x) (.n ⟨88279,3,[706228],0⟩ .x .x)) (.n ⟨88477,1,[],0⟩ (.n ⟨88321,9,[706564],0⟩ .x .x) .x))))
theorem t75ok : t75.valid = true := by decide +kernel
def t76 : RowTree := (.n ⟨93503,5,[],0⟩ (.n ⟨92537,3,[1480591],0⟩ (.n ⟨91697,16,[1467151],0⟩ (.n ⟨90101,22,[23065854,94477746175],2119353087⟩ (.n ⟨89047,1,[712375],0⟩ .x .x) (.n ⟨91621,13,[2931871],0⟩ .x .x)) (.n ⟨91871,1,[],0⟩ (.n ⟨91853,2,[],0⟩ .x .x) .x)) (.n ⟨93421,2,[747367],0⟩ (.n ⟨93017,22,[1488270,95249407,6095962110,1560566300671],162801⟩ (.n ⟨92597,1,[],0⟩ .x .x) (.n ⟨93391,6,[],0⟩ .x .x)) (.n ⟨93497,7,[1495951,23935231],1021⟩ (.n ⟨93487,4,[],373⟩ .x .x) .x))) (.n ⟨95119,1,[],601⟩ (.n ⟨94327,4,[754614],0⟩ (.n ⟨94159,3,[753268],979⟩ (.n ⟨93693,6,[1499087,2998174],3785461⟩ .x .x) (.n ⟨94211,3,[],383⟩ .x .x)) (.n ⟨94891,5,[12146044],365⟩ (.n ⟨94791,16,[1516653,24266495,12424445951],158724146813⟩ .x .x) .x)) (.n ⟨97051,3,[776406],0⟩ (.n ⟨95581,6,[764645],489⟩ (.n ⟨95377,23,[763015],7138099801⟩ .x .x) (.n ⟨96433,1,[],0⟩ .x .x)) (.n ⟨97343,1,[],0⟩ (.n ⟨97309,9,[],68239731⟩ .x .x) .x))))
theorem t76ok : t76.valid = true := by decide +kernel
def t74 : RowTree := .n ⟨88873,18,[],0⟩ t75 t76
theorem t74ok : t74.valid = true := by
  change (_ && t75.valid && t76.valid) = true
  rw [t75ok,t76ok]
  decide +kernel
def t70 : RowTree := .n ⟨80137,26,[2625929214,42014867455],0⟩ t71 t74
theorem t70ok : t70.valid = true := by
  change (_ && t71.valid && t74.valid) = true
  rw [t71ok,t74ok]
  decide +kernel
def t79 : RowTree := (.n ⟨103129,34,[13200510,13517324287,13841740070910],52036217137639466347083518372866688677011338150383⟩ (.n ⟨101783,4,[],0⟩ (.n ⟨101293,22,[3241375],98199300439⟩ (.n ⟨100447,28,[205715455],38977907⟩ (.n ⟨98047,26,[],1441363096584541⟩ .x .x) (.n ⟨100711,20,[3222748,51564030,206256127,211206275071],0⟩ .x .x)) (.n ⟨101443,22,[51938815],6623117787501⟩ (.n ⟨101321,14,[],329⟩ .x .x) (.n ⟨101503,20,[],18388806759497963⟩ .x .x))) (.n ⟨102349,1,[],0⟩ (.n ⟨102073,22,[13378912254],1423010070178906561⟩ (.n ⟨101981,1,[],0⟩ .x .x) (.n ⟨102331,6,[],231⟩ .x .x)) (.n ⟨103051,16,[],3657⟩ (.n ⟨102773,3,[],0⟩ .x .x) .x))) (.n ⟨105883,7,[],0⟩ (.n ⟨104637,2,[],597⟩ (.n ⟨104521,25,[856236030,3507142787068],371⟩ (.n ⟨103141,15,[825124,844931070],29545⟩ .x .x) (.n ⟨104557,17,[],76901⟩ .x .x)) (.n ⟨105347,18,[1726005247,6904020988],126954674045531⟩ (.n ⟨104705,2,[1675279],0⟩ .x .x) .x)) (.n ⟨106271,14,[1700334],0⟩ (.n ⟨106081,6,[848644,3394590,13578367],0⟩ (.n ⟨106079,1,[],0⟩ .x .x) (.n ⟨106167,2,[1698670],0⟩ .x .x)) (.n ⟨106361,1,[],3⟩ (.n ⟨106303,19,[],255⟩ .x .x) .x))))
theorem t79ok : t79.valid = true := by decide +kernel
def t80 : RowTree := (.n ⟨109061,4,[],0⟩ (.n ⟨107543,9,[],16237287⟩ (.n ⟨107393,2,[],0⟩ (.n ⟨106769,11,[109331454],3⟩ (.n ⟨106483,31,[3407454],4178443914858788352623⟩ .x .x) (.n ⟨107347,12,[],0⟩ .x .x)) (.n ⟨107489,2,[],0⟩ (.n ⟨107419,11,[13749630,219994110,879976444],0⟩ .x .x) .x)) (.n ⟨108331,12,[866647,55465471],343⟩ (.n ⟨107671,23,[13781884,882040828],456212803⟩ (.n ⟨107629,23,[3444127,220424191],2053235199⟩ .x .x) (.n ⟨108253,1,[],5⟩ .x .x)) (.n ⟨108763,6,[],0⟩ (.n ⟨108601,23,[868807,889659391,14234550268],35172859146037163795267839⟩ .x .x) .x))) (.n ⟨109951,2,[],0⟩ (.n ⟨109807,14,[878454,3598155774],1145⟩ (.n ⟨109241,9,[1747855],241⟩ (.n ⟨109081,1,[],0⟩ .x .x) (.n ⟨109759,19,[878070,224786431,3596582910,57545326591],164559045731⟩ .x .x)) (.n ⟨109821,11,[3514269,899653629],15591710810751471⟩ (.n ⟨109811,5,[],0⟩ .x .x) .x)) (.n ⟨111763,11,[],3⟩ (.n ⟨110471,11,[28280574],0⟩ (.n ⟨110059,4,[],0⟩ .x .x) (.n ⟨110527,22,[226359294],191858028619⟩ .x .x)) (.n ⟨112831,4,[],6111473⟩ (.n ⟨112561,1,[],0⟩ .x .x) .x))))
theorem t80ok : t80.valid = true := by decide +kernel
def t78 : RowTree := .n ⟨106399,6,[],961⟩ t79 t80
theorem t78ok : t78.valid = true := by
  change (_ && t79.valid && t80.valid) = true
  rw [t79ok,t80ok]
  decide +kernel
def t82 : RowTree := (.n ⟨120289,3,[],241⟩ (.n ⟨116191,9,[929527,3718111,237959167],0⟩ (.n ⟨115189,2,[],0⟩ (.n ⟨114173,1,[],0⟩ (.n ⟨114133,19,[3652254,934977534],743⟩ .x .x) (.n ⟨115043,4,[1840687],0⟩ .x .x)) (.n ⟨115931,13,[29678335],0⟩ (.n ⟨115363,21,[59065854],5423341⟩ .x .x) (.n ⟨115937,22,[1854991,7419967,29679870,1945100091388],29426760710720529757155405⟩ .x .x))) (.n ⟨117907,14,[943254,15092095,241473534],91587⟩ (.n ⟨116717,15,[29879548],4178387⟩ (.n ⟨116299,4,[930388],0⟩ .x .x) (.n ⟨117641,23,[],322596794075170096249⟩ .x .x)) (.n ⟨119879,3,[],0⟩ (.n ⟨119743,1,[],0⟩ .x .x) .x))) (.n ⟨125233,3,[],0⟩ (.n ⟨124273,23,[3976735],1145⟩ (.n ⟨122173,4,[],0⟩ (.n ⟨120949,13,[247703548,3963256828],14041437⟩ .x .x) (.n ⟨123281,3,[1972495],0⟩ .x .x)) (.n ⟨125159,19,[],262805766399⟩ (.n ⟨124939,22,[255875068],139994867307299305⟩ .x .x) .x)) (.n ⟨126151,4,[4036828],0⟩ (.n ⟨125857,28,[65985314814],0⟩ (.n ⟨125593,12,[4018974,64303615],0⟩ .x .x) (.n ⟨126137,3,[2018188],0⟩ .x .x)) (.n ⟨127409,15,[],0⟩ (.n ⟨126943,25,[64994814,1039917055,16638672894],12203043537363⟩ .x .x) .x))))
theorem t82ok : t82.valid = true := by decide +kernel
def t83 : RowTree := (.n ⟨130447,8,[1043575],0⟩ (.n ⟨128831,3,[2061294],0⟩ (.n ⟨128441,2,[],0⟩ (.n ⟨128081,3,[],0⟩ (.n ⟨127937,5,[],0⟩ .x .x) (.n ⟨128161,18,[],295028867579⟩ .x .x)) (.n ⟨128829,5,[1030630],2249⟩ (.n ⟨128771,4,[],0⟩ .x .x) .x)) (.n ⟨129821,12,[2077135],241⟩ (.n ⟨129547,1,[],237⟩ (.n ⟨129211,16,[1033687,4134750],25529798804455⟩ .x .x) (.n ⟨129701,4,[2075214],0⟩ .x .x)) (.n ⟨130183,19,[],0⟩ (.n ⟨130159,21,[1041268,66641407,68240801790],133843919⟩ .x .x) .x))) (.n ⟨131623,27,[],48615⟩ (.n ⟨131317,5,[],0⟩ (.n ⟨131071,35,[16777087,268433407,274875809791,4398012956670],1785140107785840109⟩ (.n ⟨130603,4,[],0⟩ .x .x) (.n ⟨131191,11,[4198111,16792447,1074716670],3⟩ .x .x)) (.n ⟨131443,8,[4206174],0⟩ (.n ⟨131377,15,[16816254],10272999⟩ .x .x) .x)) (.n ⟨134651,10,[551530494],0⟩ (.n ⟨132571,1,[1060567],0⟩ (.n ⟨132071,6,[],0⟩ .x .x) (.n ⟨133477,22,[1067815],0⟩ .x .x)) (.n ⟨135151,7,[69197310],329⟩ (.n ⟨134683,16,[68957694],9783025⟩ .x .x) .x))))
theorem t83ok : t83.valid = true := by decide +kernel
def t81 : RowTree := .n ⟨127439,1,[],0⟩ t82 t83
theorem t81ok : t81.valid = true := by
  change (_ && t82.valid && t83.valid) = true
  rw [t82ok,t83ok]
  decide +kernel
def t77 : RowTree := .n ⟨113011,10,[3616351,14465407],0⟩ t78 t81
theorem t77ok : t77.valid = true := by
  change (_ && t78.valid && t81.valid) = true
  rw [t78ok,t81ok]
  decide +kernel
def t69 : RowTree := .n ⟨97927,26,[200554495,821471215615],0⟩ t70 t77
theorem t69ok : t69.valid = true := by
  change (_ && t70.valid && t77.valid) = true
  rw [t70ok,t77ok]
  decide +kernel
def t87 : RowTree := (.n ⟨149641,19,[1197124,306464767],589⟩ (.n ⟨145013,20,[9280828],3785571⟩ (.n ⟨141943,23,[1162797055],22233317⟩ (.n ⟨141713,6,[2267407,9069628],0⟩ (.n ⟨139507,12,[],1755⟩ .x .x) (.n ⟨141859,16,[4539484,1162108927],7651687⟩ .x .x)) (.n ⟨143891,18,[150880649214],0⟩ (.n ⟨142423,6,[],0⟩ .x .x) (.n ⟨144847,20,[296646655,4746346495],343⟩ .x .x))) (.n ⟨149503,27,[5016488247294],1735⟩ (.n ⟨147533,8,[2360527],0⟩ (.n ⟨146407,14,[],8149601⟩ .x .x) (.n ⟨149071,1,[],601⟩ .x .x)) (.n ⟨149587,3,[],0⟩ (.n ⟨149507,4,[],1860219779⟩ .x .x) .x))) (.n ⟨152527,10,[],0⟩ (.n ⟨151457,3,[],0⟩ (.n ⟨150613,23,[77113854,315858354174],340187⟩ (.n ⟨150343,16,[4810975],455⟩ .x .x) (.n ⟨150727,14,[],57754599⟩ .x .x)) (.n ⟨152431,26,[19979436030,1278683906044],0⟩ (.n ⟨151463,16,[38774524],28407⟩ .x .x) .x)) (.n ⟨154051,29,[1232404,20191772670],230053042011⟩ (.n ⟨153337,16,[314034174],0⟩ (.n ⟨152683,33,[4885854,20012466174,320199458815],2205500798716692675⟩ .x .x) (.n ⟨153373,1,[],0⟩ .x .x)) (.n ⟨154591,17,[4946908],343⟩ (.n ⟨154129,17,[],8030605906635195335257⟩ .x .x) .x))))
theorem t87ok : t87.valid = true := by decide +kernel
def t88 : RowTree := (.n ⟨159133,10,[],329⟩ (.n ⟨156577,16,[1252614,20041855,5130715134],0⟩ (.n ⟨155147,17,[9929407,158870527,635482111,40670855167],323⟩ (.n ⟨154723,14,[4951135],0⟩ (.n ⟨154713,1,[],0⟩ .x .x) (.n ⟨154757,2,[2476108],0⟩ .x .x)) (.n ⟨155587,10,[1244695,19915135,318642175],0⟩ (.n ⟨155383,29,[20366360575],0⟩ .x .x) (.n ⟨155629,17,[19920510,318728191],329381257734922912481⟩ .x .x))) (.n ⟨157693,13,[1291821055],0⟩ (.n ⟨156997,2,[1255975],0⟩ (.n ⟨156959,2,[],0⟩ .x .x) (.n ⟨157193,7,[],0⟩ .x .x)) (.n ⟨158369,2,[],0⟩ (.n ⟨157951,6,[5054430,20217727],231⟩ .x .x) .x))) (.n ⟨159763,6,[],1759⟩ (.n ⟨159631,7,[81731071],0⟩ (.n ⟨159423,10,[2550765,10203071,40812285,81624574,163249150],0⟩ (.n ⟨159223,4,[],0⟩ .x .x) (.n ⟨159587,17,[2553391,163417084],1097⟩ .x .x)) (.n ⟨159659,11,[10218175,163490814],0⟩ (.n ⟨159641,3,[],241⟩ .x .x) .x)) (.n ⟨165373,3,[],0⟩ (.n ⟨162167,4,[10378684],0⟩ (.n ⟨160183,29,[5125855,20995506174],77023175⟩ .x .x) (.n ⟨162181,2,[1297447],0⟩ .x .x)) (.n ⟨166783,13,[],1995⟩ (.n ⟨165481,1,[],0⟩ .x .x) .x))))
theorem t88ok : t88.valid = true := by decide +kernel
def t86 : RowTree := .n ⟨154659,3,[1237269],0⟩ t87 t88
theorem t86ok : t86.valid = true := by
  change (_ && t87.valid && t88.valid) = true
  rw [t87ok,t88ok]
  decide +kernel
def t90 : RowTree := (.n ⟨174967,22,[1399734,358332414],1783⟩ (.n ⟨171413,13,[],407819830853⟩ (.n ⟨170371,25,[5451870,21807484,5582716924,5716702134270],1462771393643517599957247⟩ (.n ⟨168401,4,[],0⟩ (.n ⟨167863,21,[85945855],10155574735⟩ .x .x) (.n ⟨169291,9,[1354327],6081523⟩ .x .x)) (.n ⟨170581,23,[5589598204,89433571327],5396505904103655⟩ (.n ⟨170423,15,[698052607,11168841727],235⟩ .x .x) (.n ⟨170593,23,[22359965694],255⟩ .x .x))) (.n ⟨173459,3,[],0⟩ (.n ⟨172007,14,[2752111],4932512683775727⟩ (.n ⟨171677,19,[703188990],73859⟩ .x .x) (.n ⟨172741,6,[],365⟩ .x .x)) (.n ⟨173869,7,[],605329965505⟩ (.n ⟨173527,12,[],3⟩ .x .x) .x))) (.n ⟨185039,6,[11842495],0⟩ (.n ⟨180191,22,[2883054,11808997374],2139⟩ (.n ⟨176945,2,[],0⟩ (.n ⟨176641,13,[22610047,5788172284],3330098352276305⟩ .x .x) (.n ⟨177881,9,[2846094,45537535],0⟩ .x .x)) (.n ⟨183613,4,[],323⟩ (.n ⟨183487,13,[1467895,375781375],3035⟩ .x .x) .x)) (.n ⟨186721,27,[23900287,1566329274364],1038116843⟩ (.n ⟨186449,23,[],495⟩ (.n ⟨185497,2,[],0⟩ .x .x) (.n ⟨186521,4,[],0⟩ .x .x)) (.n ⟨187003,11,[95745535],6367⟩ (.n ⟨186821,1,[],0⟩ .x .x) .x))))
theorem t90ok : t90.valid = true := by decide +kernel
def t91 : RowTree := (.n ⟨194437,17,[398206974],5465⟩ (.n ⟨190753,25,[6400608567295],446569676129⟩ (.n ⟨189751,26,[1518004,6072030,388610044,6217760764,1591746756607],12544190109939⟩ (.n ⟨189281,13,[],5501⟩ (.n ⟨188689,4,[],2137⟩ .x .x) (.n ⟨189683,3,[3034927],0⟩ .x .x)) (.n ⟨190461,3,[],633⟩ (.n ⟨190433,2,[3046924],0⟩ .x .x) .x)) (.n ⟨192659,3,[],0⟩ (.n ⟨191243,16,[3059887,783331327,50133204991],98079427443⟩ (.n ⟨191161,6,[24468604],3⟩ .x .x) (.n ⟨191479,2,[],241⟩ .x .x)) (.n ⟨193121,5,[],0⟩ (.n ⟨193063,5,[6178014],0⟩ .x .x) .x))) (.n ⟨202057,3,[1616454],0⟩ (.n ⟨200953,21,[1646206974],5719249⟩ (.n ⟨195967,26,[],0⟩ (.n ⟨194911,8,[99794428],169923593161⟩ .x .x) (.n ⟨196583,5,[12581311],0⟩ .x .x)) (.n ⟨201409,7,[1611268],3752947⟩ (.n ⟨201361,6,[6443551,25774204],0⟩ .x .x) .x)) (.n ⟨202891,24,[1623124,25970047,103880188,106373316607],12062049217⟩ (.n ⟨202591,26,[],130089458442420821⟩ (.n ⟨202579,11,[1620630,6482527,1659527167],0⟩ .x .x) (.n ⟨202597,12,[],4179173⟩ .x .x)) (.n ⟨206987,5,[],0⟩ (.n ⟨203611,9,[1628887],2001⟩ .x .x) .x))))
theorem t91ok : t91.valid = true := by decide +kernel
def t89 : RowTree := .n ⟨188409,5,[24116349],0⟩ t90 t91
theorem t89ok : t89.valid = true := by
  change (_ && t90.valid && t91.valid) = true
  rw [t90ok,t91ok]
  decide +kernel
def t85 : RowTree := .n ⟨167473,15,[21951021054],1016568825189⟩ t86 t89
theorem t85ok : t85.valid = true := by
  change (_ && t86.valid && t89.valid) = true
  rw [t86ok,t89ok]
  decide +kernel
def t94 : RowTree := (.n ⟨215989,22,[6911644,27646590],92089402075⟩ (.n ⟨211511,11,[54146815,866349055],0⟩ (.n ⟨208807,25,[],96472218616263⟩ (.n ⟨208163,16,[53289727],3215130698563821⟩ (.n ⟨207217,3,[1657735],0⟩ .x .x) (.n ⟨208351,2,[],0⟩ .x .x)) (.n ⟨210943,30,[],349⟩ (.n ⟨209261,2,[3348175],0⟩ .x .x) (.n ⟨211201,24,[6758428,27033724,27682537471],12345380198007267⟩ .x .x))) (.n ⟨213653,14,[3500490750,14001963007],241⟩ (.n ⟨212291,17,[],5390685⟩ (.n ⟨212161,5,[6789150],467⟩ .x .x) (.n ⟨212953,24,[109031934,7145516957694],14042109⟩ .x .x)) (.n ⟨214617,2,[3433870],0⟩ (.n ⟨214527,15,[13729727,439351294],0⟩ .x .x) .x))) (.n ⟨218471,11,[],0⟩ (.n ⟨216661,9,[],495⟩ (.n ⟨216403,12,[1772773374],887⟩ (.n ⟨216281,1,[],0⟩ .x .x) (.n ⟨216449,4,[13852735],0⟩ .x .x)) (.n ⟨217853,7,[],1271⟩ (.n ⟨217201,30,[27801727,28468969470],1407203462553978729⟩ .x .x) .x)) (.n ⟨219517,15,[28098174],44893⟩ (.n ⟨218803,3,[7001694],0⟩ (.n ⟨218693,13,[3499084,13996351,223941628,3583066110],0⟩ .x .x) (.n ⟨219329,14,[14037055],0⟩ .x .x)) (.n ⟨219647,5,[],359⟩ (.n ⟨219613,9,[7027614],495⟩ .x .x) .x))))
theorem t94ok : t94.valid = true := by decide +kernel
def t95 : RowTree := (.n ⟨226173,2,[],0⟩ (.n ⟨221369,2,[],0⟩ (.n ⟨220993,18,[7071774,1810374654],0⟩ (.n ⟨220117,3,[],449⟩ (.n ⟨219871,8,[112573950],0⟩ .x .x) (.n ⟨220853,7,[3533647,56538367],0⟩ .x .x)) (.n ⟨221047,9,[28294014],881⟩ (.n ⟨221003,2,[3536044],0⟩ .x .x) .x)) (.n ⟨223901,2,[],0⟩ (.n ⟨223087,18,[456882174,116961837054],0⟩ (.n ⟨222259,19,[1778068,7112287],7107928670841⟩ .x .x) (.n ⟨223453,3,[],1271⟩ .x .x)) (.n ⟨226157,11,[3618511,926339068],0⟩ (.n ⟨226119,6,[7235807,14471614,28943229],329⟩ .x .x) .x))) (.n ⟨232711,12,[],0⟩ (.n ⟨231871,16,[1854967,118717948],0⟩ (.n ⟨228223,26,[116850174],0⟩ (.n ⟨226441,24,[7246110,115937788,118720299004],1201816488813⟩ .x .x) (.n ⟨230057,14,[],160391⟩ .x .x)) (.n ⟨232579,4,[],0⟩ (.n ⟨232381,18,[475916284],13713639⟩ .x .x) .x)) (.n ⟨237631,20,[121667068,486668287],4508402035⟩ (.n ⟨236081,2,[],0⟩ (.n ⟨235813,17,[7546014],0⟩ .x .x) (.n ⟨237539,13,[15202495],0⟩ .x .x)) (.n ⟨240287,5,[15378367],0⟩ (.n ⟨240271,8,[1922167,30754687],1655⟩ .x .x) .x))))
theorem t95ok : t95.valid = true := by decide +kernel
def t93 : RowTree := .n ⟨219859,20,[],38816605553355⟩ t94 t95
theorem t93ok : t93.valid = true := by
  change (_ && t94.valid && t95.valid) = true
  rw [t94ok,t95ok]
  decide +kernel
def t97 : RowTree := (.n ⟨251263,9,[8040414],0⟩ (.n ⟨248677,3,[],867⟩ (.n ⟨244621,10,[1956967,500983807],0⟩ (.n ⟨241673,6,[15467070],1867⟩ (.n ⟨241663,16,[],507298381⟩ .x .x) (.n ⟨241819,16,[30952828,495245311,31695699964],0⟩ .x .x)) (.n ⟨247777,20,[31715455],118605802390101⟩ (.n ⟨244777,2,[1958214],0⟩ .x .x) (.n ⟨248539,12,[31812988],0⟩ .x .x))) (.n ⟨250771,3,[],41894471⟩ (.n ⟨250477,5,[2003815],235⟩ (.n ⟨249727,23,[511440895,8183054334],0⟩ .x .x) (.n ⟨250561,16,[2004484,32071807,128287228],1501⟩ .x .x)) (.n ⟨251249,3,[],0⟩ (.n ⟨251113,12,[128569854],0⟩ .x .x) .x))) (.n ⟨255763,18,[],323⟩ (.n ⟨253951,22,[2031607,32505724,130022911,133143461887],133891400968193227⟩ (.n ⟨252499,14,[129279484,517117950],0⟩ (.n ⟨252451,4,[2019607],0⟩ .x .x) (.n ⟨253921,27,[8520174927870],6629579278953⟩ .x .x)) (.n ⟨254731,11,[32605567,2086756348],1377⟩ (.n ⟨254689,7,[32600191],0⟩ .x .x) .x)) (.n ⟨256667,18,[4106668,65706751,4205232127,16820928510],416991819⟩ (.n ⟨256153,7,[],1365⟩ (.n ⟨255909,3,[],323⟩ .x .x) (.n ⟨256421,2,[],1259⟩ .x .x)) (.n ⟨257599,2,[],1381⟩ (.n ⟨257529,3,[8240927],1241⟩ .x .x) .x))))
theorem t97ok : t97.valid = true := by decide +kernel
def t98 : RowTree := (.n ⟨263203,23,[8831627165695],845⟩ (.n ⟨260317,18,[2082534],627⟩ (.n ⟨258641,25,[],6275313⟩ (.n ⟨258301,22,[2116001790],758858471⟩ (.n ⟨257809,14,[2111971327],396507595773⟩ .x .x) (.n ⟨258421,20,[33871757308,541948116988],1525⟩ .x .x)) (.n ⟨260299,17,[8329567,33318271,136471642108],349⟩ (.n ⟨259391,5,[4150254],3⟩ .x .x) .x)) (.n ⟨262111,35,[2096887,2198746431487,2251516345843710],19606423838705448090940039493468489⟩ (.n ⟨260893,8,[],0⟩ (.n ⟨260633,1,[],3⟩ .x .x) (.n ⟨261913,5,[],0⟩ .x .x)) (.n ⟨263167,23,[],12304619⟩ (.n ⟨263071,20,[8418268,33673084,34481242108],33309305⟩ .x .x) .x))) (.n ⟨269291,17,[],16263477365⟩ (.n ⟨266827,12,[],2645⟩ (.n ⟨264127,8,[],0⟩ (.n ⟨263371,3,[2106967],0⟩ .x .x) (.n ⟨264149,3,[],0⟩ .x .x)) (.n ⟨268927,21,[2151415],0⟩ (.n ⟨266953,20,[],31201⟩ .x .x) .x)) (.n ⟨270303,4,[17299391],0⟩ (.n ⟨270169,8,[34581628],0⟩ (.n ⟨269623,9,[],2781⟩ .x .x) (.n ⟨270281,13,[4324494,69191935],0⟩ .x .x)) (.n ⟨272749,4,[2181988],0⟩ (.n ⟨272233,22,[],15044833445108564197⟩ .x .x) .x))))
theorem t98ok : t98.valid = true := by decide +kernel
def t96 : RowTree := .n ⟨257657,4,[],0⟩ t97 t98
theorem t96ok : t96.valid = true := by
  change (_ && t97.valid && t98.valid) = true
  rw [t97ok,t98ok]
  decide +kernel
def t92 : RowTree := .n ⟨240311,2,[3844975],0⟩ t93 t96
theorem t92ok : t92.valid = true := by
  change (_ && t93.valid && t96.valid) = true
  rw [t93ok,t96ok]
  decide +kernel
def t84 : RowTree := .n ⟨207119,9,[13255614],0⟩ t85 t92
theorem t84ok : t84.valid = true := by
  change (_ && t85.valid && t92.valid) = true
  rw [t85ok,t92ok]
  decide +kernel
def t68 : RowTree := .n ⟨138619,8,[],129666498795⟩ t69 t84
theorem t68ok : t68.valid = true := by
  change (_ && t69.valid && t84.valid) = true
  rw [t69ok,t84ok]
  decide +kernel
def t103 : RowTree := (.n ⟨293389,3,[],0⟩ (.n ⟨284407,25,[36404095,2385778835454],25849⟩ (.n ⟨278993,11,[17855548],7255⟩ (.n ⟨278563,14,[142624254],731989067⟩ (.n ⟨278077,4,[],0⟩ .x .x) (.n ⟨278587,17,[],9612969207⟩ .x .x)) (.n ⟨283111,24,[36238207,2319245310,148431699967],531198859832029337141577⟩ (.n ⟨280643,4,[4490284],323⟩ .x .x) (.n ⟨283681,3,[9077788],0⟩ .x .x))) (.n ⟨289591,1,[],0⟩ (.n ⟨287401,8,[2299204],0⟩ (.n ⟨286639,4,[2293108,9172444],0⟩ .x .x) (.n ⟨287771,15,[4604335],3159⟩ .x .x)) (.n ⟨292351,8,[37420927],0⟩ (.n ⟨290047,21,[2320374,594016255],3799⟩ .x .x) .x))) (.n ⟨296533,2,[],0⟩ (.n ⟨295019,3,[],0⟩ (.n ⟨294691,12,[9430111,37720444,2414108670],56510691⟩ (.n ⟨294601,9,[],0⟩ .x .x) (.n ⟨294751,9,[9432028,603650047],4461⟩ .x .x)) (.n ⟨296077,17,[155229618175],61475602773⟩ (.n ⟨295609,10,[37837948,605407228],25315⟩ .x .x) .x)) (.n ⟨299281,15,[9806839807,39227359231],183245800572633329⟩ (.n ⟨297557,4,[],737⟩ (.n ⟨297259,8,[9512287],0⟩ .x .x) (.n ⟨298967,12,[76535548],2552349045⟩ .x .x)) (.n ⟨300823,14,[9626334],0⟩ (.n ⟨300479,15,[],329⟩ .x .x) .x))))
theorem t103ok : t103.valid = true := by decide +kernel
def t104 : RowTree := (.n ⟨309387,1,[],0⟩ (.n ⟨306463,14,[156909055,2510544894],0⟩ (.n ⟨304329,7,[],7913845⟩ (.n ⟨303881,11,[],329⟩ (.n ⟨303067,10,[620681215],0⟩ .x .x) (.n ⟨303893,2,[],0⟩ .x .x)) (.n ⟨306307,2,[2450455],0⟩ (.n ⟨306053,6,[],2845897091⟩ .x .x) (.n ⟨306403,5,[9804894],0⟩ .x .x))) (.n ⟨307687,7,[],0⟩ (.n ⟨306847,24,[],627⟩ (.n ⟨306673,12,[],164558391759⟩ .x .x) (.n ⟨307297,14,[629344254],2261⟩ .x .x)) (.n ⟨308101,21,[39436927,10095853564,40383414270],106432307857117135077⟩ (.n ⟨307711,20,[10083074047],1135906924327684557⟩ .x .x) .x))) (.n ⟨313309,4,[2506468],3⟩ (.n ⟨311239,12,[2489908,637417471],24759763⟩ (.n ⟨310183,18,[],396529420737⟩ (.n ⟨309823,20,[],0⟩ .x .x) (.n ⟨311173,11,[],751⟩ .x .x)) (.n ⟨313153,14,[],231⟩ (.n ⟨312643,20,[10004574],224451⟩ .x .x) .x)) (.n ⟨313907,1,[],0⟩ (.n ⟨313727,7,[5019631,20078524],3⟩ (.n ⟨313671,2,[5018733],0⟩ .x .x) (.n ⟨313819,5,[2510550,10042207],0⟩ .x .x)) (.n ⟨315283,23,[10089055,161424895,661196374015],229⟩ (.n ⟨315209,6,[],0⟩ .x .x) .x))))
theorem t104ok : t104.valid = true := by decide +kernel
def t102 : RowTree := .n ⟨303043,1,[],0⟩ t103 t104
theorem t102ok : t102.valid = true := by
  change (_ && t103.valid && t104.valid) = true
  rw [t103ok,t104ok]
  decide +kernel
def t106 : RowTree := (.n ⟨319271,7,[5108334],0⟩ (.n ⟨318007,28,[651278334],5773410633⟩ (.n ⟨317297,3,[5076750],0⟩ (.n ⟨317119,1,[2536950],0⟩ (.n ⟨315967,20,[40443775],450807415⟩ .x .x) (.n ⟨317251,4,[],485⟩ .x .x)) (.n ⟨317633,20,[5082124,325256188,83265585151,1332249362428],0⟩ (.n ⟨317627,1,[],3⟩ .x .x) (.n ⟨317881,25,[40688764],8149971⟩ .x .x))) (.n ⟨318823,9,[],867⟩ (.n ⟨318761,10,[],16370527⟩ (.n ⟨318253,6,[],0⟩ .x .x) (.n ⟨318813,3,[],0⟩ .x .x)) (.n ⟨319253,10,[5108044],0⟩ (.n ⟨319019,14,[20417214],849⟩ .x .x) .x))) (.n ⟨324677,25,[332469247,5319507964],5432698431230382063853⟩ (.n ⟨322199,1,[],0⟩ (.n ⟨319449,3,[10222367],0⟩ (.n ⟨319423,11,[],365⟩ .x .x) (.n ⟨319789,4,[2558311],0⟩ .x .x)) (.n ⟨324629,7,[],0⟩ (.n ⟨322801,14,[10329630],12541811311223⟩ .x .x) .x)) (.n ⟨335683,27,[171869695,43998642174],2665⟩ (.n ⟨333121,3,[10659870],0⟩ (.n ⟨324847,11,[],2895⟩ .x .x) (.n ⟨333391,1,[],383⟩ .x .x)) (.n ⟨338539,5,[2708308,10833247,43332988],0⟩ (.n ⟨335743,15,[],0⟩ .x .x) .x))))
theorem t106ok : t106.valid = true := by decide +kernel
def t107 : RowTree := (.n ⟨347719,17,[44508028,11394056188,182304899068],577⟩ (.n ⟨343541,20,[87946494],715080913⟩ (.n ⟨341119,15,[2728951,174652924,698611710],28795⟩ (.n ⟨340861,24,[10907550,174520830],145633987530854088945⟩ (.n ⟨340553,13,[5448847,1394905084,5579620350],0⟩ .x .x) (.n ⟨340903,16,[10908895,2792677374],0⟩ .x .x)) (.n ⟨343423,9,[],29385⟩ (.n ⟨342847,11,[],0⟩ .x .x) .x)) (.n ⟨346597,2,[],331⟩ (.n ⟨344413,2,[],0⟩ (.n ⟨343543,17,[],255⟩ .x .x) (.n ⟨345337,6,[2762695,44203134],0⟩ .x .x)) (.n ⟨347567,1,[],0⟩ (.n ⟨347167,6,[2777335],0⟩ .x .x) .x))) (.n ⟨352729,2,[],453⟩ (.n ⟨349891,6,[44786047],1239⟩ (.n ⟨349183,21,[],2923⟩ (.n ⟨349051,13,[178714111,2859425790],125363241971⟩ .x .x) (.n ⟨349621,13,[2796967,11187868,11456380927],6078693⟩ .x .x)) (.n ⟨352213,22,[180333054],241⟩ (.n ⟨349933,21,[11197855,2866651135,45866418174],0⟩ .x .x) .x)) (.n ⟨365737,3,[],0⟩ (.n ⟨361699,6,[],0⟩ (.n ⟨355751,10,[5692014,91072255],0⟩ .x .x) (.n ⟨364109,12,[372847614,5965561855],0⟩ .x .x)) (.n ⟨366787,8,[46948735],0⟩ (.n ⟨366427,3,[],0⟩ .x .x) .x))))
theorem t107ok : t107.valid = true := by decide +kernel
def t105 : RowTree := .n ⟨338581,6,[10834591,43338364],0⟩ t106 t107
theorem t105ok : t105.valid = true := by
  change (_ && t106.valid && t107.valid) = true
  rw [t106ok,t107ok]
  decide +kernel
def t101 : RowTree := .n ⟨315341,20,[5045454,80727295],869⟩ t102 t105
theorem t101ok : t101.valid = true := by
  change (_ && t102.valid && t105.valid) = true
  rw [t102ok,t105ok]
  decide +kernel
def t110 : RowTree := (.n ⟨376779,3,[],0⟩ (.n ⟨372851,21,[5965614,24435163135],4194222317⟩ (.n ⟨370981,1,[],0⟩ (.n ⟨370031,12,[],0⟩ (.n ⟨367289,6,[],837⟩ .x .x) (.n ⟨370877,5,[5934030,23736127],0⟩ .x .x)) (.n ⟨372569,24,[],973⟩ (.n ⟨372067,5,[],341⟩ .x .x) (.n ⟨372641,20,[1526337535],22070755⟩ .x .x))) (.n ⟨374723,8,[95929084],721⟩ (.n ⟨373787,11,[23922367],1042315897⟩ (.n ⟨373381,20,[3058737150,783036710908],129763034079⟩ .x .x) (.n ⟨373987,6,[47870334],0⟩ .x .x)) (.n ⟨374783,15,[23986108,95944447],31095⟩ (.n ⟨374771,4,[],0⟩ .x .x) .x))) (.n ⟨379501,13,[3036004,48576127,194304511],2175⟩ (.n ⟨379171,7,[3033364],0⟩ (.n ⟨377359,2,[3018868],0⟩ (.n ⟨377299,10,[3018391],56509261⟩ .x .x) (.n ⟨379163,6,[6066604],0⟩ .x .x)) (.n ⟨379471,7,[3035764],0⟩ (.n ⟨379349,8,[],28537⟩ .x .x) .x)) (.n ⟨382439,6,[],0⟩ (.n ⟨380829,18,[194984445],91474517⟩ (.n ⟨379553,19,[388662268],6827690541799⟩ .x .x) (.n ⟨382307,2,[],0⟩ .x .x)) (.n ⟨384977,24,[394216444,6307463167,100919410684,25835369136127],169436365159⟩ (.n ⟨382897,2,[],0⟩ .x .x) .x))))
theorem t110ok : t110.valid = true := by decide +kernel
def t111 : RowTree := (.n ⟨404071,8,[],485⟩ (.n ⟨398653,14,[],5587273⟩ (.n ⟨391711,27,[3133687,3208896510,205369376767,210298241810431],14343568546744039438303380673⟩ (.n ⟨388111,27,[3104887,12419548,794851324,3179405310,50870484988],153988525380662576971⟩ (.n ⟨385541,2,[],0⟩ .x .x) (.n ⟨388747,21,[],455⟩ .x .x)) (.n ⟨393213,13,[1610600447],987582058193⟩ (.n ⟨393143,10,[],66766843⟩ .x .x) .x)) (.n ⟨401749,15,[3213991,51423871,822781950],3397⟩ (.n ⟨401287,11,[3210295],455⟩ (.n ⟨400801,13,[13133447167],0⟩ .x .x) (.n ⟨401719,23,[13479452868607],3752259⟩ .x .x)) (.n ⟨403987,8,[3231894],0⟩ (.n ⟨402817,6,[3222535],0⟩ .x .x) .x))) (.n ⟨407297,16,[104268028,6673154044],32686309⟩ (.n ⟨405781,21,[3246245,3324157950],1122208657162495⟩ (.n ⟨405157,12,[],960350663⟩ (.n ⟨405133,9,[],0⟩ .x .x) (.n ⟨405511,23,[207621631,212604551164],14669399621⟩ .x .x)) (.n ⟨407221,16,[3335954430],180544545299743819⟩ (.n ⟨406003,2,[],0⟩ .x .x) .x)) (.n ⟨412567,13,[52808574],51658983⟩ (.n ⟨408673,7,[209240574],0⟩ (.n ⟨408601,4,[],0⟩ .x .x) (.n ⟨408703,17,[3348094974],0⟩ .x .x)) (.n ⟨413633,20,[6618127,26472508,423560190,27107852287,1734902546430],636907⟩ (.n ⟨413501,5,[],0⟩ .x .x) .x))))
theorem t111ok : t111.valid = true := by decide +kernel
def t109 : RowTree := .n ⟨385277,7,[98630910],341⟩ t110 t111
theorem t109ok : t109.valid = true := by
  change (_ && t110.valid && t111.valid) = true
  rw [t110ok,t111ok]
  decide +kernel
def t113 : RowTree := (.n ⟨425083,8,[],0⟩ (.n ⟨420367,22,[3362934],0⟩ (.n ⟨416671,1,[],365⟩ (.n ⟨414373,5,[],0⟩ (.n ⟨414227,4,[],0⟩ .x .x) (.n ⟨416299,11,[3330388,13321564],24903⟩ .x .x)) (.n ⟨418521,2,[],449⟩ (.n ⟨418303,10,[],451205⟩ .x .x) (.n ⟨419809,1,[3358468],0⟩ .x .x))) (.n ⟨424453,1,[],0⟩ (.n ⟨423433,2,[],0⟩ (.n ⟨421327,2,[],0⟩ .x .x) (.n ⟨424307,6,[27155644],0⟩ .x .x)) (.n ⟨424687,10,[],0⟩ (.n ⟨424561,2,[],0⟩ .x .x) .x))) (.n ⟨430097,3,[],0⟩ (.n ⟨427811,1,[],0⟩ (.n ⟨427033,13,[],373⟩ (.n ⟨425491,20,[217851388,871405564,55769956350,223079825407],479⟩ .x .x) (.n ⟨427327,15,[14002651135],80823797⟩ .x .x)) (.n ⟨429727,19,[],485⟩ (.n ⟨428023,12,[],371⟩ .x .x) .x)) (.n ⟨432703,4,[],0⟩ (.n ⟨431419,20,[],196893196529⟩ (.n ⟨430133,9,[440456188],0⟩ .x .x) (.n ⟨432431,7,[6918895],0⟩ .x .x)) (.n ⟨434737,16,[],27261⟩ (.n ⟨433939,23,[888707071,910036041727],470587949291⟩ .x .x) .x))))
theorem t113ok : t113.valid = true := by decide +kernel
def t114 : RowTree := (.n ⟨441977,2,[7071631],0⟩ (.n ⟨438647,19,[28073407,114988679167],2669594609⟩ (.n ⟨436997,11,[6991950,27967807,1789939710],331⟩ (.n ⟨435737,10,[6971788,27887164],0⟩ (.n ⟨435073,7,[],0⟩ .x .x) (.n ⟨436817,3,[],489⟩ .x .x)) (.n ⟨437723,13,[112057084],282904441520866537⟩ (.n ⟨437369,2,[],0⟩ .x .x) .x)) (.n ⟨441659,18,[452258815],11⟩ (.n ⟨439221,8,[7027535],5718471⟩ (.n ⟨439121,3,[7025934],0⟩ .x .x) (.n ⟨439283,7,[112456447],0⟩ .x .x)) (.n ⟨441823,12,[3619414014],0⟩ (.n ⟨441709,3,[],583⟩ .x .x) .x))) (.n ⟨451351,20,[14443231,231091708,924366847,946551652348],1498678903375⟩ (.n ⟨446833,17,[58567294974],5390667⟩ (.n ⟨444517,18,[],1042367841⟩ (.n ⟨442067,1,[],0⟩ .x .x) (.n ⟨445183,8,[],763⟩ .x .x)) (.n ⟨450683,16,[],21469750608103⟩ (.n ⟨450119,9,[460921855],1227⟩ .x .x) .x)) (.n ⟨455857,6,[],973⟩ (.n ⟨452321,5,[],0⟩ (.n ⟨452181,1,[3617445],0⟩ .x .x) (.n ⟨455041,3,[14561310],0⟩ .x .x)) (.n ⟨457073,22,[7313167,29252671,119818944511,7668412448767],1351⟩ (.n ⟨456041,2,[],0⟩ .x .x) .x))))
theorem t114ok : t114.valid = true := by decide +kernel
def t112 : RowTree := .n ⟨434773,9,[],0⟩ t113 t114
theorem t112ok : t112.valid = true := by
  change (_ && t113.valid && t114.valid) = true
  rw [t113ok,t114ok]
  decide +kernel
def t108 : RowTree := .n ⟨413963,9,[423898108],0⟩ t109 t112
theorem t108ok : t108.valid = true := by
  change (_ && t109.valid && t112.valid) = true
  rw [t109ok,t112ok]
  decide +kernel
def t100 : RowTree := .n ⟨366973,5,[],837⟩ t101 t108
theorem t100ok : t100.valid = true := by
  change (_ && t101.valid && t108.valid) = true
  rw [t101ok,t108ok]
  decide +kernel
def t118 : RowTree := (.n ⟨475049,20,[],0⟩ (.n ⟨465139,19,[3721111,59537790,975467184124],1684886483846893⟩ (.n ⟨463747,14,[],0⟩ (.n ⟨461137,4,[],0⟩ (.n ⟨460883,11,[29496511],0⟩ .x .x) (.n ⟨463741,16,[59358844,15195865084],54084073⟩ .x .x)) (.n ⟨464383,8,[],0⟩ (.n ⟨463773,4,[],601⟩ .x .x) (.n ⟨464579,18,[],1270628711⟩ .x .x))) (.n ⟨471391,10,[],0⟩ (.n ⟨466849,2,[],359⟩ (.n ⟨465271,7,[],0⟩ .x .x) (.n ⟨466887,2,[],495⟩ .x .x)) (.n ⟨474553,26,[],41009605⟩ (.n ⟨471551,9,[],331⟩ .x .x) .x))) (.n ⟨483269,5,[],0⟩ (.n ⟨480541,13,[],9782611⟩ (.n ⟨478073,25,[1958187004,8020733984767],100170089409⟩ (.n ⟨475217,2,[7603470],0⟩ .x .x) (.n ⟨479203,4,[],0⟩ .x .x)) (.n ⟨480577,3,[],0⟩ (.n ⟨480549,3,[3844389,15377565],0⟩ .x .x) .x)) (.n ⟨489241,4,[],0⟩ (.n ⟨488683,5,[15637854],0⟩ (.n ⟨483559,14,[247582207],95323702135⟩ .x .x) (.n ⟨489229,2,[3913831],0⟩ .x .x)) (.n ⟨499423,28,[255704575],0⟩ (.n ⟨497059,1,[],0⟩ .x .x) .x))))
theorem t118ok : t118.valid = true := by decide +kernel
def t119 : RowTree := (.n ⟨507901,22,[1065145597948],78319⟩ (.n ⟨501407,8,[],5233⟩ (.n ⟨500993,5,[8015887],0⟩ (.n ⟨499711,39,[255852028,268280300306428,4292484804902908,17169939219611647],16119939907788784616061⟩ (.n ⟨499651,22,[16372563964,261961023484],22296050085629823762805⟩ .x .x) (.n ⟨500149,3,[],0⟩ .x .x)) (.n ⟨501161,14,[],231⟩ (.n ⟨501121,8,[4008967,16035871],229⟩ .x .x) .x)) (.n ⟨504043,2,[],0⟩ (.n ⟨503809,10,[64487548],7661959104217⟩ (.n ⟨501481,1,[],0⟩ .x .x) (.n ⟨503921,4,[],0⟩ .x .x)) (.n ⟨507811,11,[64999807],132040043⟩ (.n ⟨504649,13,[64595068,258380284],489⟩ .x .x) .x))) (.n ⟨512347,9,[4098774,65580414,1049286654],0⟩ (.n ⟨511779,1,[4094229],0⟩ (.n ⟨509903,2,[],0⟩ (.n ⟨509561,12,[2087161854],1501⟩ .x .x) (.n ⟨511743,5,[8187887,32751549],0⟩ .x .x)) (.n ⟨511837,5,[],0⟩ (.n ⟨511829,9,[32757055],28919⟩ .x .x) .x)) (.n ⟨515031,4,[4120247],627⟩ (.n ⟨513661,2,[4109287],0⟩ (.n ⟨513113,2,[],0⟩ .x .x) (.n ⟨515023,10,[16480734],30591⟩ .x .x)) (.n ⟨515267,1,[],0⟩ (.n ⟨515141,2,[8242255],0⟩ .x .x) .x))))
theorem t119ok : t119.valid = true := by decide +kernel
def t117 : RowTree := .n ⟨499561,7,[],41435519⟩ t118 t119
theorem t117ok : t117.valid = true := by
  change (_ && t118.valid && t119.valid) = true
  rw [t118ok,t119ok]
  decide +kernel
def t121 : RowTree := (.n ⟨522401,2,[],0⟩ (.n ⟨520519,21,[266505727,1066022910],44782974472153528877683⟩ (.n ⟨518947,1,[4151574],0⟩ (.n ⟨517471,14,[4139767,16559068],26821⟩ (.n ⟨517369,4,[16555807],0⟩ .x .x) (.n ⟨518089,5,[16578847],3752827⟩ .x .x)) (.n ⟨519313,8,[],0⟩ (.n ⟨519283,10,[16617054],0⟩ .x .x) (.n ⟨519943,16,[],5⟩ .x .x))) (.n ⟨521791,8,[16697308],1879⟩ (.n ⟨520819,4,[],751⟩ (.n ⟨520633,11,[266564095],0⟩ .x .x) (.n ⟨521761,3,[4174087],0⟩ .x .x)) (.n ⟨522097,9,[4176774],0⟩ (.n ⟨522071,2,[],365⟩ .x .x) .x))) (.n ⟨528823,11,[],27107⟩ (.n ⟨526639,5,[67409788],1773⟩ (.n ⟨524287,35,[4194294,67108734,1125897759358974],90977⟩ (.n ⟨524221,33,[1099371118591,281439006359551],11796392790324835240807⟩ .x .x) (.n ⟨526363,14,[],1759⟩ .x .x)) (.n ⟨528383,6,[135266047],0⟩ (.n ⟨528127,20,[],7941841249533⟩ .x .x) .x)) (.n ⟨538901,19,[8622415,2207338495],205397⟩ (.n ⟨537847,24,[4302774],11976959⟩ (.n ⟨535051,10,[17121628,68486527,1095784444],3851467⟩ .x .x) (.n ⟨537853,14,[],255⟩ .x .x)) (.n ⟨552233,7,[8835727,141371644],2137⟩ (.n ⟨540573,8,[17298333,276773375,553546751],1011⟩ .x .x) .x))))
theorem t121ok : t121.valid = true := by decide +kernel
def t122 : RowTree := (.n ⟨567331,2,[],11⟩ (.n ⟨565531,3,[],0⟩ (.n ⟨558211,4,[],0⟩ (.n ⟨557113,12,[],0⟩ (.n ⟨553969,9,[4431751,283632127],849⟩ .x .x) (.n ⟨557117,11,[35655484,570487807,2281951228],0⟩ .x .x)) (.n ⟨562483,15,[17999454],337430792263⟩ (.n ⟨561937,1,[4495495],0⟩ .x .x) .x)) (.n ⟨566869,19,[18139807,1160947711],20202061⟩ (.n ⟨566809,21,[18137887,72551550,18573197310,297171156990],1432677106860409317⟩ (.n ⟨565861,1,[4526884],0⟩ .x .x) (.n ⟨566851,4,[18139231],0⟩ .x .x)) (.n ⟨567281,1,[],0⟩ (.n ⟨566911,28,[1161033727],264354384067⟩ .x .x) .x))) (.n ⟨575531,10,[],0⟩ (.n ⟨572311,32,[4578484,73255804,1172092927,75013947390,19203570532348],1200287883202784883421747408605⟩ (.n ⟨569923,2,[],0⟩ (.n ⟨567943,15,[18174175],1271⟩ .x .x) (.n ⟨571903,19,[292814335,74960470015],0⟩ .x .x)) (.n ⟨573241,6,[18343708,73374844],0⟩ (.n ⟨573217,7,[],5587547⟩ .x .x) .x)) (.n ⟨579109,4,[4632871,18531484],0⟩ (.n ⟨577459,1,[],479⟩ (.n ⟨576571,1,[],0⟩ .x .x) (.n ⟨578671,14,[4629364,296279551],26231113⟩ .x .x)) (.n ⟨580093,22,[1216543195135],18761687⟩ (.n ⟨580009,7,[],31146587⟩ .x .x) .x))))
theorem t122ok : t122.valid = true := by decide +kernel
def t120 : RowTree := .n ⟨552893,2,[],0⟩ t121 t122
theorem t120ok : t120.valid = true := by
  change (_ && t121.valid && t122.valid) = true
  rw [t121ok,t122ok]
  decide +kernel
def t116 : RowTree := .n ⟨516763,18,[],230065130205⟩ t117 t120
theorem t116ok : t116.valid = true := by
  change (_ && t117.valid && t120.valid) = true
  rw [t117ok,t120ok]
  decide +kernel
def t125 : RowTree := (.n ⟨605791,2,[],0⟩ (.n ⟨597943,10,[],0⟩ (.n ⟨590131,6,[18884188],0⟩ (.n ⟨589991,19,[9439855],14205163⟩ (.n ⟨589321,2,[4714567],0⟩ .x .x) (.n ⟨590089,12,[],329⟩ .x .x)) (.n ⟨593389,1,[],0⟩ (.n ⟨590731,2,[4725847],0⟩ .x .x) (.n ⟨597887,3,[9566190],0⟩ .x .x))) (.n ⟨602143,6,[],3⟩ (.n ⟨601537,11,[],0⟩ (.n ⟨599549,1,[],0⟩ .x .x) (.n ⟨602113,17,[308281855],0⟩ .x .x)) (.n ⟨605501,21,[],479⟩ (.n ⟨602983,14,[308727295],29393⟩ .x .x) .x))) (.n ⟨618073,3,[],0⟩ (.n ⟨610663,7,[],343⟩ (.n ⟨607829,1,[],0⟩ (.n ⟨607791,1,[],0⟩ .x .x) (.n ⟨608673,3,[],597⟩ .x .x)) (.n ⟨616771,2,[],0⟩ (.n ⟨614807,15,[40291991550],18662387⟩ .x .x) .x)) (.n ⟨620713,3,[],0⟩ (.n ⟨618823,16,[],0⟩ (.n ⟨618721,11,[4949764,79196287],421636423846609865⟩ .x .x) (.n ⟨619601,15,[9913615],5292881⟩ .x .x)) (.n ⟨622477,20,[4979815],349⟩ (.n ⟨620743,5,[19863774],0⟩ .x .x) .x))))
theorem t125ok : t125.valid = true := by decide +kernel
def t126 : RowTree := (.n ⟨634111,3,[5072887],373⟩ (.n ⟨627637,4,[],0⟩ (.n ⟨627121,1,[5016964],0⟩ (.n ⟨626303,2,[],455⟩ (.n ⟨625663,20,[5125431294,82006900734],633⟩ .x .x) (.n ⟨627031,9,[5016247],4178671⟩ .x .x)) (.n ⟨627437,2,[],0⟩ (.n ⟨627413,11,[160617724,2569883647],1365⟩ .x .x) .x)) (.n ⟨632861,7,[10125775],6517⟩ (.n ⟨630491,5,[],1495⟩ (.n ⟨630463,25,[],7455471⟩ .x .x) (.n ⟨632573,10,[],0⟩ .x .x)) (.n ⟨633433,1,[],0⟩ (.n ⟨633349,2,[],0⟩ .x .x) .x))) (.n ⟨637921,9,[],7651651⟩ (.n ⟨636929,3,[],0⟩ (.n ⟨635213,1,[],0⟩ (.n ⟨634619,2,[],0⟩ .x .x) (.n ⟨636883,5,[],0⟩ .x .x)) (.n ⟨637691,9,[10203054],0⟩ (.n ⟨637373,8,[],0⟩ .x .x) .x)) (.n ⟨638513,4,[],0⟩ (.n ⟨638047,21,[81670014],5501⟩ (.n ⟨637957,2,[],0⟩ .x .x) (.n ⟨638347,14,[20917354494],2651⟩ .x .x)) (.n ⟨638859,4,[20443485],0⟩ (.n ⟨638593,12,[],509461857⟩ .x .x) .x))))
theorem t126ok : t126.valid = true := by decide +kernel
def t124 : RowTree := .n ⟨624727,14,[20471054335],14242937⟩ t125 t126
theorem t124ok : t124.valid = true := by
  change (_ && t125.valid && t126.valid) = true
  rw [t125ok,t126ok]
  decide +kernel
def t128 : RowTree := (.n ⟨688027,13,[],0⟩ (.n ⟨671101,21,[85900924],991⟩ (.n ⟨648827,19,[],4899046281173067⟩ (.n ⟨645559,8,[5164470],0⟩ (.n ⟨640603,1,[],0⟩ .x .x) (.n ⟨647089,15,[5176708,20706847],1429386386025988445⟩ .x .x)) (.n ⟨666709,11,[5333671],103826123⟩ (.n ⟨666199,5,[],0⟩ .x .x) (.n ⟨670069,19,[5489205247],939040674399355⟩ .x .x))) (.n ⟨681487,22,[5451894],2261⟩ (.n ⟨671957,2,[10751308],0⟩ (.n ⟨671743,6,[],0⟩ .x .x) (.n ⟨677077,4,[5416614],5⟩ .x .x)) (.n ⟨682603,20,[],410796267⟩ (.n ⟨682237,20,[87326334],1019810660675⟩ .x .x) .x))) (.n ⟨695539,2,[],0⟩ (.n ⟨694397,17,[177765628],93689955307⟩ (.n ⟨692623,15,[],0⟩ (.n ⟨690833,8,[11053327],69195363⟩ .x .x) (.n ⟨692813,10,[44340028,177360127],0⟩ .x .x)) (.n ⟨695533,3,[],1381⟩ (.n ⟨695353,6,[],0⟩ .x .x) .x)) (.n ⟨699007,33,[89472894],5423469⟩ (.n ⟨698357,16,[44694847,11441881084,183070097404],231⟩ (.n ⟨698093,18,[],14205259⟩ .x .x) (.n ⟨698881,38,[5591044,5725233148,1500835519397887,96053473241464830],824953693949150720303548489⟩ .x .x)) (.n ⟨699679,2,[5597428],0⟩ (.n ⟨699241,9,[1432045564],881⟩ .x .x) .x))))
theorem t128ok : t128.valid = true := by decide +kernel
def t129 : RowTree := (.n ⟨744241,3,[5953924],0⟩ (.n ⟨728171,10,[11650734],0⟩ (.n ⟨711547,1,[],0⟩ (.n ⟨704383,29,[5770305535],485⟩ (.n ⟨699997,12,[89599615],0⟩ .x .x) (.n ⟨711523,11,[364299775],583⟩ .x .x)) (.n ⟨720763,22,[1511549566974],0⟩ (.n ⟨711583,14,[],229⟩ .x .x) .x)) (.n ⟨734669,9,[47018814],1629⟩ (.n ⟨732967,6,[],613⟩ (.n ⟨732401,13,[11718414],74990165⟩ .x .x) (.n ⟨733529,5,[],0⟩ .x .x)) (.n ⟨741701,11,[3038007294],0⟩ (.n ⟨740029,11,[94723710],27084507⟩ .x .x) .x))) (.n ⟨749181,5,[5993445],0⟩ (.n ⟨746701,5,[],0⟩ (.n ⟨745597,21,[95436415,390907559935],0⟩ (.n ⟨745231,21,[95389564,1526233087,6251450728447],373⟩ .x .x) (.n ⟨745951,18,[1527707647,6110830591],488457167⟩ .x .x)) (.n ⟨747871,14,[],2511⟩ (.n ⟨747233,1,[],0⟩ .x .x) .x)) (.n ⟨754813,1,[],0⟩ (.n ⟨753339,3,[24106847],0⟩ (.n ⟨749183,8,[767163390],0⟩ .x .x) (.n ⟨754597,7,[],2243⟩ .x .x)) (.n ⟨758669,5,[48554814],0⟩ (.n ⟨758341,9,[6066727,97067647,1553082367],54509911⟩ .x .x) .x))))
theorem t129ok : t129.valid = true := by decide +kernel
def t127 : RowTree := .n ⟨699739,5,[5597908],371⟩ t128 t129
theorem t127ok : t127.valid = true := by
  change (_ && t128.valid && t129.valid) = true
  rw [t128ok,t129ok]
  decide +kernel
def t123 : RowTree := .n ⟨639007,19,[81792895],5⟩ t124 t127
theorem t123ok : t123.valid = true := by
  change (_ && t124.valid && t127.valid) = true
  rw [t124ok,t127ok]
  decide +kernel
def t115 : RowTree := .n ⟨585727,22,[19193102335],1133⟩ t116 t123
theorem t115ok : t115.valid = true := by
  change (_ && t116.valid && t123.valid) = true
  rw [t116ok,t123ok]
  decide +kernel
def t99 : RowTree := .n ⟨457087,10,[],0⟩ t100 t115
theorem t99ok : t99.valid = true := by
  change (_ && t100.valid && t115.valid) = true
  rw [t100ok,t115ok]
  decide +kernel
def t67 : RowTree := .n ⟨272779,4,[],20333181⟩ t68 t99
theorem t67ok : t67.valid = true := by
  change (_ && t68.valid && t99.valid) = true
  rw [t68ok,t99ok]
  decide +kernel
def t3 : RowTree := .n ⟨65833,27,[539303935,8628862974,138061807615],778747134555⟩ t4 t67
theorem t3ok : t3.valid = true := by
  change (_ && t4.valid && t67.valid) = true
  rw [t4ok,t67ok]
  decide +kernel
def t136 : RowTree := (.n ⟨777179,9,[],60485⟩ (.n ⟨769907,23,[12318511,788384767,12614156287,50456625148,201826500604,3229224009724],765449177⟩ (.n ⟨761701,1,[],0⟩ (.n ⟨758941,10,[6071524,388577791],0⟩ (.n ⟨758911,12,[1554249727],51758923⟩ .x .x) (.n ⟨759001,20,[6072004,24870944764],45620325028623139189⟩ .x .x)) (.n ⟨764971,13,[97916287],1643⟩ (.n ⟨762889,15,[97649790,390599167,24998346750],0⟩ .x .x) (.n ⟨765113,6,[12241807],1605⟩ .x .x))) (.n ⟨772291,10,[395412988,1581651967],0⟩ (.n ⟨771277,1,[],0⟩ (.n ⟨770047,33,[403726401535,6459622424575],248591157107783090767⟩ .x .x) (.n ⟨772171,1,[6177367],0⟩ .x .x)) (.n ⟨776371,1,[],0⟩ (.n ⟨776221,30,[397425150,1589700607,416730476183550],158156308711⟩ .x .x) .x))) (.n ⟨786431,12,[],7653961⟩ (.n ⟨783487,33,[26920408334729215],41140981⟩ (.n ⟨778433,2,[],1867⟩ (.n ⟨777367,23,[6218935,1592047614],0⟩ .x .x) (.n ⟨783421,21,[25069468,1642952916990],256149267527716337⟩ .x .x)) (.n ⟨786333,4,[],0⟩ (.n ⟨786271,27,[6441132030,412232450047,105531507212287],5395427⟩ .x .x) .x)) (.n ⟨802573,19,[],2037⟩ (.n ⟨797263,15,[25512414],1123⟩ (.n ⟨797179,14,[1632622590],453⟩ .x .x) (.n ⟨797941,3,[],365⟩ .x .x)) (.n ⟨804037,17,[26346684415],20187694583281⟩ (.n ⟨803497,21,[],0⟩ .x .x) .x))))
theorem t136ok : t136.valid = true := by decide +kernel
def t137 : RowTree := (.n ⟨817099,11,[1673418748],591⟩ (.n ⟨810343,22,[414895614],751⟩ (.n ⟨807847,7,[6462775],0⟩ (.n ⟨805633,9,[412484094],0⟩ (.n ⟨805561,2,[],731⟩ .x .x) (.n ⟨805687,21,[],6394071025⟩ .x .x)) (.n ⟨808099,1,[],0⟩ (.n ⟨807973,12,[],72958689⟩ .x .x) (.n ⟨809881,8,[25916191],0⟩ .x .x))) (.n ⟨811561,21,[6807867097084],4523912835⟩ (.n ⟨810919,6,[],0⟩ (.n ⟨810367,22,[6482934,103726975,26554105854,6797851099134],0⟩ .x .x) (.n ⟨810991,8,[103806847],47530705⟩ .x .x)) (.n ⟨816481,20,[1712284762111],63094506049⟩ (.n ⟨815593,12,[417583614],0⟩ .x .x) .x))) (.n ⟨831233,8,[212795644],0⟩ (.n ⟨825331,10,[422569470],3752527⟩ (.n ⟨820999,3,[],1217⟩ (.n ⟨818617,1,[],0⟩ .x .x) (.n ⟨825019,16,[],40913123⟩ .x .x)) (.n ⟨826991,8,[211709695],737⟩ (.n ⟨825343,13,[422575615],2627⟩ .x .x) .x)) (.n ⟨835189,9,[26726047,106904188,1710467070],1365⟩ (.n ⟨833261,1,[],0⟩ (.n ⟨832597,8,[],5423341⟩ .x .x) (.n ⟨833311,1,[],0⟩ .x .x)) (.n ⟨836981,1,[],0⟩ (.n ⟨836979,1,[],0⟩ .x .x) .x))))
theorem t137ok : t137.valid = true := by decide +kernel
def t135 : RowTree := .n ⟨804163,21,[25733214],14238287⟩ t136 t137
theorem t135ok : t135.valid = true := by
  change (_ && t136.valid && t137.valid) = true
  rw [t136ok,t137ok]
  decide +kernel
def t139 : RowTree := (.n ⟨860147,2,[],3271⟩ (.n ⟨851863,26,[6978461695],1455714481915769⟩ (.n ⟨847979,6,[],371⟩ (.n ⟨843673,21,[26997534],4045⟩ (.n ⟨840733,17,[430455294],0⟩ .x .x) (.n ⟨845939,5,[54140095],0⟩ .x .x)) (.n ⟨850883,6,[13614124,217826047],0⟩ (.n ⟨850523,3,[],0⟩ .x .x) (.n ⟨851089,1,[6808710],0⟩ .x .x))) (.n ⟨859001,1,[],0⟩ (.n ⟨854023,8,[437259774],0⟩ (.n ⟨853567,2,[],583⟩ .x .x) (.n ⟨855829,2,[],0⟩ .x .x)) (.n ⟨859771,8,[6878167,27512668],4725⟩ (.n ⟨859339,7,[],3885127⟩ .x .x) .x))) (.n ⟨865399,7,[6923188],497⟩ (.n ⟨862711,14,[110427007,441708030],453⟩ (.n ⟨860989,14,[110206591,7053221887,28212887548],20856096604613⟩ (.n ⟨860303,3,[13764847],0⟩ .x .x) (.n ⟨861031,22,[1763391487],2306818893⟩ .x .x)) (.n ⟨864973,20,[],25157⟩ (.n ⟨863971,3,[6911767],1759⟩ .x .x) .x)) (.n ⟨872297,6,[223308031],1247⟩ (.n ⟨868321,22,[111145087,444580351],4371750682621365879⟩ (.n ⟨866521,7,[6932167,110914684],0⟩ .x .x) (.n ⟨871427,13,[892341247],5295315⟩ .x .x)) (.n ⟨874003,13,[7159832574],0⟩ (.n ⟨873343,12,[],2663⟩ .x .x) .x))))
theorem t139ok : t139.valid = true := by decide +kernel
def t140 : RowTree := (.n ⟨903151,7,[],3183⟩ (.n ⟨878567,8,[14057068],365⟩ (.n ⟨877951,6,[],483⟩ (.n ⟨875921,1,[],0⟩ (.n ⟨875303,3,[],0⟩ .x .x) (.n ⟨877189,7,[7017508,28070047,112280190],27987⟩ .x .x)) (.n ⟨878449,8,[28110367],26865⟩ (.n ⟨878053,8,[449563135],0⟩ .x .x) .x)) (.n ⟨884963,1,[],0⟩ (.n ⟨883803,1,[],0⟩ (.n ⟨883411,7,[113076607],0⟩ .x .x) (.n ⟨884073,6,[],0⟩ .x .x)) (.n ⟨893593,1,[],0⟩ (.n ⟨892351,15,[456883708],3888249⟩ .x .x) .x))) (.n ⟨914087,9,[234006271],33309285⟩ (.n ⟨912881,12,[233697534],637⟩ (.n ⟨904207,9,[],2157⟩ (.n ⟨904087,7,[],0⟩ .x .x) (.n ⟨904627,6,[],1395⟩ .x .x)) (.n ⟨913183,9,[467549694],0⟩ (.n ⟨913063,10,[],0⟩ .x .x) .x)) (.n ⟨929317,8,[],237⟩ (.n ⟨923093,1,[],0⟩ (.n ⟨914099,4,[],0⟩ .x .x) (.n ⟨927593,3,[],0⟩ .x .x)) (.n ⟨930277,24,[487733067775],0⟩ (.n ⟨929527,7,[],0⟩ .x .x) .x))))
theorem t140ok : t140.valid = true := by decide +kernel
def t138 : RowTree := .n ⟨874771,13,[],10480791⟩ t139 t140
theorem t138ok : t138.valid = true := by
  change (_ && t139.valid && t140.valid) = true
  rw [t139ok,t140ok]
  decide +kernel
def t134 : RowTree := .n ⟨838867,6,[6710935,107374974],0⟩ t135 t138
theorem t134ok : t134.valid = true := by
  change (_ && t135.valid && t138.valid) = true
  rw [t135ok,t138ok]
  decide +kernel
def t143 : RowTree := (.n ⟨966479,22,[],274407⟩ (.n ⟨958093,4,[],637⟩ (.n ⟨941503,16,[30128095],961⟩ (.n ⟨937133,9,[],0⟩ (.n ⟨930847,8,[],51888363⟩ .x .x) (.n ⟨941081,16,[15057295,3854667774],0⟩ .x .x)) (.n ⟨943099,11,[7544790,30179167],5295181⟩ (.n ⟨942847,21,[1930950654,30895210494,494323367934,7909173886975],3799⟩ .x .x) (.n ⟨950527,13,[],7457277⟩ .x .x))) (.n ⟨961013,11,[246019327],341⟩ (.n ⟨959393,2,[],0⟩ (.n ⟨958649,2,[],0⟩ .x .x) (.n ⟨960997,1,[],849⟩ .x .x)) (.n ⟨966061,18,[7728484,123655804,31655886844],500646229⟩ (.n ⟨962359,11,[123181948],9781861⟩ .x .x) .x))) (.n ⟨994183,15,[509021695],81733⟩ (.n ⟨979849,10,[7838788,501682687],0⟩ (.n ⟨977353,8,[500404735],0⟩ (.n ⟨967039,21,[7736311,7921983487],17424015049087⟩ .x .x) (.n ⟨979507,2,[],0⟩ .x .x)) (.n ⟨986201,1,[],0⟩ (.n ⟨984227,2,[],0⟩ .x .x) .x)) (.n ⟨1002241,19,[32071710,2052589564,32841433087,131365732348],0⟩ (.n ⟨999241,22,[127902847,2046445567],93791⟩ (.n ⟨998299,6,[],241⟩ .x .x) (.n ⟨1001083,6,[],0⟩ .x .x)) (.n ⟨1003267,3,[],0⟩ (.n ⟨1002373,1,[],0⟩ .x .x) .x))))
theorem t143ok : t143.valid = true := by decide +kernel
def t144 : RowTree := (.n ⟨1033399,6,[8267188],467⟩ (.n ⟨1023703,1,[],0⟩ (.n ⟨1007831,4,[],0⟩ (.n ⟨1006729,21,[8053830,515445247,2061780988,527815933950,8445054943231],85737701⟩ (.n ⟨1004953,12,[],0⟩ .x .x) (.n ⟨1007491,22,[515835391,8451447062524],130200846679⟩ .x .x)) (.n ⟨1015423,25,[32493534],7941655741017⟩ (.n ⟨1009441,19,[],2692946581163488564887875⟩ .x .x) .x)) (.n ⟨1027219,6,[],0⟩ (.n ⟨1024693,10,[32790175,524642815],0⟩ (.n ⟨1023713,1,[],0⟩ .x .x) (.n ⟨1026667,18,[8213334,131413374,33641824254],373⟩ .x .x)) (.n ⟨1033213,8,[529005054],0⟩ (.n ⟨1030623,3,[],3395⟩ .x .x) .x))) (.n ⟨1040257,26,[545394262014],64440055⟩ (.n ⟨1037597,1,[],0⟩ (.n ⟨1034941,24,[529889788,2119559167],1210364739⟩ (.n ⟨1033687,11,[],14402299⟩ .x .x) (.n ⟨1035431,6,[16566894,265070334],0⟩ .x .x)) (.n ⟨1038437,6,[66459964],0⟩ (.n ⟨1037647,2,[],0⟩ .x .x) .x)) (.n ⟨1043801,2,[16700815],0⟩ (.n ⟨1041457,18,[546023407614],631⟩ (.n ⟨1041433,7,[],0⟩ .x .x) (.n ⟨1043051,18,[],132797983827⟩ .x .x)) (.n ⟨1044193,13,[8554029055],0⟩ (.n ⟨1044067,21,[8352535],12630871834305⟩ .x .x) .x))))
theorem t144ok : t144.valid = true := by decide +kernel
def t142 : RowTree := .n ⟨1004743,12,[32151775],237⟩ t143 t144
theorem t142ok : t142.valid = true := by
  change (_ && t143.valid && t144.valid) = true
  rw [t143ok,t144ok]
  decide +kernel
def t146 : RowTree := (.n ⟨1077197,8,[68940604],0⟩ (.n ⟨1051073,23,[269074684,17220780028],14231916660269826685⟩ (.n ⟨1049147,8,[],845⟩ (.n ⟨1048447,31,[8387574,34355511294,549688180735],54680306005⟩ (.n ⟨1045733,4,[],5883⟩ .x .x) (.n ⟨1048573,39,[8589910015,35184271425534],733⟩ .x .x)) (.n ⟨1049401,6,[8395204],0⟩ (.n ⟨1049353,1,[],0⟩ .x .x) (.n ⟨1049527,7,[],0⟩ .x .x))) (.n ⟨1057663,10,[],2121⟩ (.n ⟨1052683,13,[33685855],29433⟩ (.n ⟨1052287,15,[2155083775],1381⟩ .x .x) (.n ⟨1056553,20,[],28661⟩ .x .x)) (.n ⟨1075693,21,[34422175,550754815,8812077054,2255891726335],0⟩ (.n ⟨1073021,6,[17168335,274693375],0⟩ .x .x) .x))) (.n ⟨1113769,11,[35640607],688965339⟩ (.n ⟨1090609,3,[8724871,34899487],0⟩ (.n ⟨1078517,11,[69025087,276100348,1104401407],3885567⟩ (.n ⟨1077823,16,[],2372949247⟩ .x .x) (.n ⟨1081123,15,[],0⟩ .x .x)) (.n ⟨1107937,10,[],0⟩ (.n ⟨1105747,4,[8845975],0⟩ .x .x) .x)) (.n ⟨1115959,13,[2285484031],5587581⟩ (.n ⟨1114243,13,[],359⟩ (.n ⟨1114223,3,[17827567],0⟩ .x .x) (.n ⟨1115873,12,[71415868,285663487,4570615807],5292363⟩ .x .x)) (.n ⟨1122803,7,[],0⟩ (.n ⟨1116361,9,[571576828],3885927⟩ .x .x) .x))))
theorem t146ok : t146.valid = true := by decide +kernel
def t147 : RowTree := (.n ⟨1170751,14,[38363168767],0⟩ (.n ⟨1144621,20,[2400444219388],7512725340881⟩ (.n ⟨1135501,11,[9084004,36336028,581376510],521453799⟩ (.n ⟨1133561,3,[],0⟩ (.n ⟨1132447,17,[144953215],235⟩ .x .x) (.n ⟨1134871,24,[145263487],825860842628085009700602008513029588089⟩ .x .x)) (.n ⟨1139311,14,[36457951,145831807],733⟩ (.n ⟨1137559,19,[2329720828,149102133244],26354714001731⟩ .x .x) .x)) (.n ⟨1157341,16,[],88855921613⟩ (.n ⟨1151083,21,[589354495],2627⟩ (.n ⟨1149731,15,[],341⟩ .x .x) (.n ⟨1155547,18,[147910015,37864964094],235⟩ .x .x)) (.n ⟨1169023,16,[37408734,598539774],3581⟩ (.n ⟨1159891,9,[],96384205141⟩ .x .x) .x))) (.n ⟨1196009,9,[1224713215],0⟩ (.n ⟨1186561,18,[38881230847,622099693567],477557047873⟩ (.n ⟨1180217,1,[],0⟩ (.n ⟨1171313,4,[74964028],0⟩ .x .x) (.n ⟨1184257,9,[2425358334],0⟩ .x .x)) (.n ⟨1195813,14,[612256254],11977821⟩ (.n ⟨1192061,1,[],0⟩ .x .x) .x)) (.n ⟨1201429,2,[9611430],0⟩ (.n ⟨1198907,3,[19182511],0⟩ (.n ⟨1196977,10,[],731⟩ .x .x) (.n ⟨1200631,7,[9605044,38420190,614723071],0⟩ .x .x)) (.n ⟨1202403,1,[],0⟩ (.n ⟨1202083,18,[615466495],24703⟩ .x .x) .x))))
theorem t147ok : t147.valid = true := by decide +kernel
def t145 : RowTree := .n ⟨1124923,5,[35997534],0⟩ t146 t147
theorem t145ok : t145.valid = true := by
  change (_ && t146.valid && t147.valid) = true
  rw [t146ok,t147ok]
  decide +kernel
def t141 : RowTree := .n ⟨1044793,2,[],0⟩ t142 t145
theorem t141ok : t141.valid = true := by
  change (_ && t142.valid && t145.valid) = true
  rw [t142ok,t145ok]
  decide +kernel
def t133 : RowTree := .n ⟨930829,8,[29786524],1889⟩ t134 t141
theorem t133ok : t133.valid = true := by
  change (_ && t134.valid && t141.valid) = true
  rw [t134ok,t141ok]
  decide +kernel
def t151 : RowTree := (.n ⟨1227169,17,[9817350,39269404,157077631,10052968447,40211873790,643389980668],240745⟩ (.n ⟨1215563,1,[],0⟩ (.n ⟨1211513,1,[],0⟩ (.n ⟨1206253,13,[38600094],341⟩ (.n ⟨1205797,14,[9646374],323⟩ .x .x) (.n ⟨1209221,2,[],0⟩ .x .x)) (.n ⟨1214879,5,[77752255],0⟩ (.n ⟨1211521,1,[9692164],0⟩ .x .x) (.n ⟨1215399,2,[],1387⟩ .x .x))) (.n ⟨1218961,5,[],331⟩ (.n ⟨1217343,2,[],0⟩ (.n ⟨1216279,12,[9730230,155683708],489⟩ .x .x) (.n ⟨1217803,19,[],8144737⟩ .x .x)) (.n ⟨1221463,24,[39086814,625389054,40985497174014],49027⟩ (.n ⟨1221403,13,[625358335,10005733375],0⟩ .x .x) .x))) (.n ⟨1237441,6,[9899527],0⟩ (.n ⟨1232953,20,[631271935,10100350975],237⟩ (.n ⟨1231057,9,[],6225⟩ (.n ⟨1230751,11,[2520578047],3019⟩ .x .x) (.n ⟨1231081,19,[39394591,630313468,161360248830,2581763981308],28009⟩ .x .x)) (.n ⟨1236841,11,[],4783653237⟩ (.n ⟨1236727,20,[9893814],3451⟩ .x .x) .x)) (.n ⟨1241671,10,[39733470],0⟩ (.n ⟨1241129,5,[],0⟩ (.n ⟨1237783,20,[],45695821⟩ .x .x) (.n ⟨1241551,22,[2603721162750],1040116413494730717611585⟩ .x .x)) (.n ⟨1244539,1,[9956310],0⟩ (.n ⟨1241953,1,[],0⟩ .x .x) .x))))
theorem t151ok : t151.valid = true := by decide +kernel
def t152 : RowTree := (.n ⟨1265591,9,[],3821⟩ (.n ⟨1254893,10,[5140041727],603⟩ (.n ⟨1253429,6,[],0⟩ (.n ⟨1246591,9,[],10373991⟩ (.n ⟨1245259,2,[],0⟩ .x .x) (.n ⟨1248913,14,[639443455],0⟩ .x .x)) (.n ⟨1254061,7,[],591⟩ (.n ⟨1253617,1,[10028934],0⟩ .x .x) (.n ⟨1254181,2,[],0⟩ .x .x))) (.n ⟨1260823,6,[],0⟩ (.n ⟨1254909,4,[],14533973⟩ (.n ⟨1254907,8,[160628092],0⟩ .x .x) (.n ⟨1260013,2,[],0⟩ .x .x)) (.n ⟨1261363,12,[],4165⟩ (.n ⟨1261237,12,[10089894],0⟩ .x .x) .x))) (.n ⟨1275307,15,[163239295,2611828734],0⟩ (.n ⟨1271167,17,[],0⟩ (.n ⟨1268993,3,[],0⟩ (.n ⟨1266571,12,[162121084],4305⟩ .x .x) (.n ⟨1270531,26,[10164247,162627967,2602047484,41632759807,170527784173567],129090250985⟩ .x .x)) (.n ⟨1275241,1,[],1395⟩ (.n ⟨1273051,8,[10184407],1259⟩ .x .x) .x)) (.n ⟨1277743,12,[],355⟩ (.n ⟨1277011,5,[10216087],0⟩ (.n ⟨1276543,12,[],715⟩ .x .x) (.n ⟨1277389,1,[],0⟩ .x .x)) (.n ⟨1280471,1,[],0⟩ (.n ⟨1278101,4,[20449615],0⟩ .x .x) .x))))
theorem t152ok : t152.valid = true := by decide +kernel
def t150 : RowTree := .n ⟨1244953,13,[637415934],0⟩ t151 t152
theorem t150ok : t150.valid = true := by
  change (_ && t151.valid && t152.valid) = true
  rw [t151ok,t152ok]
  decide +kernel
def t154 : RowTree := (.n ⟨1342933,17,[],1586807805⟩ (.n ⟨1296977,6,[83006524,332026108],0⟩ (.n ⟨1289441,1,[],0⟩ (.n ⟨1284223,15,[],5⟩ (.n ⟨1284097,9,[2629830655],3851085⟩ .x .x) (.n ⟨1285987,12,[],3449⟩ .x .x)) (.n ⟨1294099,20,[],20103801⟩ (.n ⟨1291117,8,[],0⟩ .x .x) (.n ⟨1294177,6,[10353414,165654654],0⟩ .x .x))) (.n ⟨1331087,20,[21808529407,1395745882108],6517⟩ (.n ⟨1298657,9,[332456190],383⟩ (.n ⟨1297291,1,[],0⟩ .x .x) (.n ⟨1299313,4,[],0⟩ .x .x)) (.n ⟨1334527,14,[170819455,2733111294],0⟩ (.n ⟨1333417,8,[170677375],0⟩ .x .x) .x))) (.n ⟨1362211,11,[43590748,11159232510],887⟩ (.n ⟨1358671,19,[43477471,695639550,2782558207,712334901244],17429552013302245⟩ (.n ⟨1354459,4,[],0⟩ (.n ⟨1354201,12,[10833607],0⟩ .x .x) (.n ⟨1356457,2,[],0⟩ .x .x)) (.n ⟨1359487,5,[10875895],0⟩ (.n ⟨1359241,12,[2783725567],5719361⟩ .x .x) .x)) (.n ⟨1367003,2,[],365⟩ (.n ⟨1362973,13,[],0⟩ (.n ⟨1362967,13,[],0⟩ .x .x) (.n ⟨1364983,12,[11181940734],0⟩ .x .x)) (.n ⟨1381523,8,[],5393787⟩ (.n ⟨1374329,14,[22517006335],483410269⟩ .x .x) .x))))
theorem t154ok : t154.valid = true := by decide +kernel
def t155 : RowTree := (.n ⟨1399771,12,[],130201242749⟩ (.n ⟨1388209,15,[177690748,181955330047],355⟩ (.n ⟨1386277,3,[],0⟩ (.n ⟨1384427,9,[88603324],0⟩ (.n ⟨1381939,2,[],0⟩ .x .x) (.n ⟨1385647,8,[],0⟩ .x .x)) (.n ⟨1388197,15,[2843027455],4804528483⟩ (.n ⟨1387661,1,[],0⟩ .x .x) .x)) (.n ⟨1397761,24,[11182084,178913404,45801832447,732829319167],0⟩ (.n ⟨1396207,11,[],0⟩ (.n ⟨1390663,11,[],231⟩ .x .x) (.n ⟨1396373,7,[357471484],3291⟩ .x .x)) (.n ⟨1399723,13,[],2275⟩ (.n ⟨1399177,4,[],0⟩ .x .x) .x))) (.n ⟨1467857,19,[96197476350,1539159621631],11718647⟩ (.n ⟨1441781,22,[1511816953854,24189071261694],15877483⟩ (.n ⟨1423003,6,[],0⟩ (.n ⟨1421321,12,[22741134],3539⟩ .x .x) (.n ⟨1423057,3,[11384454],0⟩ .x .x)) (.n ⟨1465201,5,[11721607,46886430],589⟩ (.n ⟨1446811,3,[],631⟩ .x .x) .x)) (.n ⟨1490707,13,[190810494],1601⟩ (.n ⟨1469143,4,[],237⟩ (.n ⟨1469137,8,[],0⟩ .x .x) (.n ⟨1479677,17,[],3357214613029501⟩ .x .x)) (.n ⟨1493341,13,[191147647,764590588,12233449470],583⟩ (.n ⟨1491403,20,[47724894],577⟩ .x .x) .x))))
theorem t155ok : t155.valid = true := by decide +kernel
def t153 : RowTree := .n ⟨1381801,2,[11054404],0⟩ t154 t155
theorem t153ok : t153.valid = true := by
  change (_ && t154.valid && t155.valid) = true
  rw [t154ok,t155ok]
  decide +kernel
def t149 : RowTree := .n ⟨1281463,28,[656109055],349⟩ t150 t153
theorem t149ok : t149.valid = true := by
  change (_ && t150.valid && t153.valid) = true
  rw [t150ok,t153ok]
  decide +kernel
def t158 : RowTree := (.n ⟨1528693,3,[],365⟩ (.n ⟨1517309,11,[97107775],0⟩ (.n ⟨1514057,3,[],721⟩ (.n ⟨1499133,8,[],2925⟩ (.n ⟨1498831,9,[191850367,767401471],6763⟩ .x .x) (.n ⟨1507181,2,[],0⟩ .x .x)) (.n ⟨1517023,11,[],4183533⟩ (.n ⟨1516637,7,[],31082623⟩ .x .x) (.n ⟨1517293,10,[],0⟩ .x .x))) (.n ⟨1518001,10,[12144007,48576028],41695⟩ (.n ⟨1517321,7,[],0⟩ (.n ⟨1517311,10,[48553950,3107452927],3850571⟩ .x .x) (.n ⟨1517881,15,[12143047],2396079739⟩ .x .x)) (.n ⟨1518721,2,[],0⟩ (.n ⟨1518007,29,[194304895],973⟩ .x .x) .x))) (.n ⟨1556677,1,[],0⟩ (.n ⟨1554167,3,[],0⟩ (.n ⟨1544771,3,[24716334],0⟩ (.n ⟨1529333,8,[97877311],0⟩ .x .x) (.n ⟨1553371,1,[],0⟩ .x .x)) (.n ⟨1554733,24,[796023294],194251⟩ (.n ⟨1554607,20,[12436855],5587575⟩ .x .x) .x)) (.n ⟨1572607,20,[51531186174],403752441⟩ (.n ⟨1566847,22,[],0⟩ (.n ⟨1564481,14,[],42215⟩ .x .x) (.n ⟨1568767,14,[200802175],0⟩ .x .x)) (.n ⟨1572861,6,[12582887],0⟩ (.n ⟨1572663,4,[],0⟩ .x .x) .x))))
theorem t158ok : t158.valid = true := by decide +kernel
def t159 : RowTree := (.n ⟨1620631,19,[51860190,53104836604,3398709542911],234689317798104312594663⟩ (.n ⟨1607521,13,[205762687,3292203007,52675248127],731⟩ (.n ⟨1605151,10,[12841207,821837308],0⟩ (.n ⟨1595821,3,[],0⟩ (.n ⟨1595779,6,[12766230,51064927,204259710],0⟩ .x .x) (.n ⟨1605049,5,[51361567],24819⟩ .x .x)) (.n ⟨1606783,15,[822672895],16564573⟩ (.n ⟨1605673,13,[51381535,822104574],96087⟩ .x .x) .x)) (.n ⟨1615567,1,[],591⟩ (.n ⟨1610827,4,[],0⟩ (.n ⟨1607587,8,[],0⟩ .x .x) (.n ⟨1614731,1,[],0⟩ .x .x)) (.n ⟨1616413,1,[],0⟩ (.n ⟨1615693,8,[],0⟩ .x .x) .x))) (.n ⟨1628581,1,[13028647],0⟩ (.n ⟨1627067,6,[104132287],0⟩ (.n ⟨1620757,1,[],0⟩ (.n ⟨1620733,24,[51863455,212432715774],5426027⟩ .x .x) (.n ⟨1621951,1,[],0⟩ .x .x)) (.n ⟨1628509,1,[13028068],0⟩ (.n ⟨1628041,6,[13024324],1773⟩ .x .x) .x)) (.n ⟨1648033,3,[],343⟩ (.n ⟨1637203,2,[],0⟩ (.n ⟨1636141,25,[],471253540423660218951850059134451⟩ .x .x) (.n ⟨1646051,2,[],0⟩ .x .x)) (.n ⟨1650259,8,[844932604],1641⟩ (.n ⟨1649023,14,[13508796414],14436431⟩ .x .x) .x))))
theorem t159ok : t159.valid = true := by decide +kernel
def t157 : RowTree := .n ⟨1594231,19,[12753847,52239761407],1579060043826009⟩ t158 t159
theorem t157ok : t157.valid = true := by
  change (_ && t158.valid && t159.valid) = true
  rw [t158ok,t159ok]
  decide +kernel
def t161 : RowTree := (.n ⟨1694561,22,[6940921855],26201⟩ (.n ⟨1677733,7,[],2627⟩ (.n ⟨1663283,1,[],0⟩ (.n ⟨1656743,18,[],8059⟩ (.n ⟨1654531,18,[],52277100915⟩ .x .x) (.n ⟨1657657,9,[],453⟩ .x .x)) (.n ⟨1674241,30,[13393927,53575711,3511137861631],96374047205⟩ (.n ⟨1674023,1,[],0⟩ .x .x) (.n ⟨1674271,14,[],743⟩ .x .x))) (.n ⟨1687243,20,[221150314495],15762271191269⟩ (.n ⟨1685491,2,[],0⟩ (.n ⟨1681429,14,[13451428],1067937124857824473⟩ .x .x) (.n ⟨1685503,37,[231653768393916414],229⟩ .x .x)) (.n ⟨1694041,2,[13552327],0⟩ (.n ⟨1689607,24,[],3883515⟩ .x .x) .x))) (.n ⟨1703923,24,[54525534,13958537214,223336595455],0⟩ (.n ⟨1699513,13,[],10436839⟩ (.n ⟨1698371,1,[],0⟩ (.n ⟨1695007,1,[],0⟩ .x .x) (.n ⟨1698751,11,[],0⟩ .x .x)) (.n ⟨1701953,7,[108924990],1605⟩ (.n ⟨1700501,8,[],359⟩ .x .x) .x)) (.n ⟨1709293,19,[14002528254],540913190251⟩ (.n ⟨1708261,1,[13666084],0⟩ (.n ⟨1707121,1,[13656967],0⟩ .x .x) (.n ⟨1709213,18,[],2044748485⟩ .x .x)) (.n ⟨1711919,8,[],0⟩ (.n ⟨1711099,1,[13688788],0⟩ .x .x) .x))))
theorem t161ok : t161.valid = true := by decide +kernel
def t162 : RowTree := (.n ⟨1742821,12,[13942564,3569297407],0⟩ (.n ⟨1727911,11,[13823287],159813⟩ (.n ⟨1722439,11,[13779510,55118047,220472191,3527555070],0⟩ (.n ⟨1719541,7,[],235⟩ (.n ⟨1717879,1,[],0⟩ .x .x) (.n ⟨1720529,10,[],40911739⟩ .x .x)) (.n ⟨1722751,20,[13782007,55128030],20830785⟩ (.n ⟨1722709,13,[],162691⟩ .x .x) .x)) (.n ⟨1733041,9,[55457308,887316991],0⟩ (.n ⟨1729723,5,[],485⟩ (.n ⟨1729123,2,[],0⟩ .x .x) (.n ⟨1730797,9,[13846374],483⟩ .x .x)) (.n ⟨1734623,1,[],0⟩ (.n ⟨1733593,10,[],1783⟩ .x .x) .x))) (.n ⟨1750463,6,[28007404],0⟩ (.n ⟨1747831,2,[],0⟩ (.n ⟨1744403,8,[27910447],9848135⟩ (.n ⟨1742947,21,[14620899147774],20957566944081⟩ .x .x) (.n ⟨1747813,7,[55930015],0⟩ .x .x)) (.n ⟨1747987,10,[3579877375],0⟩ (.n ⟨1747841,1,[],0⟩ .x .x) .x)) (.n ⟨1756883,8,[],453⟩ (.n ⟨1754377,6,[14035014],0⟩ (.n ⟨1750879,7,[],589⟩ .x .x) (.n ⟨1756127,6,[449568508],0⟩ .x .x)) (.n ⟨1756963,4,[56222815],0⟩ (.n ⟨1756927,11,[],323⟩ .x .x) .x))))
theorem t162ok : t162.valid = true := by decide +kernel
def t160 : RowTree := .n ⟨1717537,8,[],0⟩ t161 t162
theorem t160ok : t160.valid = true := by
  change (_ && t161.valid && t162.valid) = true
  rw [t161ok,t162ok]
  decide +kernel
def t156 : RowTree := .n ⟨1654339,16,[13234710],30084383100747⟩ t157 t160
theorem t156ok : t156.valid = true := by
  change (_ && t157.valid && t160.valid) = true
  rw [t157ok,t160ok]
  decide +kernel
def t148 : RowTree := .n ⟨1498269,5,[11986149],0⟩ t149 t156
theorem t148ok : t148.valid = true := by
  change (_ && t149.valid && t156.valid) = true
  rw [t149ok,t156ok]
  decide +kernel
def t132 : RowTree := .n ⟨1202743,9,[38487774],1661⟩ t133 t148
theorem t132ok : t132.valid = true := by
  change (_ && t133.valid && t148.valid) = true
  rw [t133ok,t148ok]
  decide +kernel
def t167 : RowTree := (.n ⟨1808231,2,[],1495⟩ (.n ⟨1770463,9,[],0⟩ (.n ⟨1767341,1,[],0⟩ (.n ⟨1766777,3,[],0⟩ (.n ⟨1757181,2,[14057445],0⟩ .x .x) (.n ⟨1767323,1,[],0⟩ .x .x)) (.n ⟨1767943,13,[905186815],0⟩ (.n ⟨1767721,22,[56567071],255⟩ .x .x) (.n ⟨1769879,2,[],0⟩ .x .x))) (.n ⟨1787113,15,[57187614,14640029694],0⟩ (.n ⟨1778071,8,[227593087,910372350],0⟩ (.n ⟨1770761,8,[],0⟩ .x .x) (.n ⟨1784513,8,[],6114151⟩ .x .x)) (.n ⟨1806257,16,[115600447,462401790,118374858748],77138662998375⟩ (.n ⟨1805269,8,[57768604],0⟩ .x .x) .x))) (.n ⟨1828291,12,[234021247,936084991],142799⟩ (.n ⟨1811527,12,[231875454],479⟩ (.n ⟨1808951,3,[],0⟩ (.n ⟨1808949,3,[],3025⟩ .x .x) (.n ⟨1809253,8,[],96388591⟩ .x .x)) (.n ⟨1826593,20,[935215614],0⟩ (.n ⟨1823851,19,[14590807,933811708,956223193087],2775⟩ .x .x) .x)) (.n ⟨1854991,15,[59359711],867⟩ (.n ⟨1840427,10,[],64438507⟩ (.n ⟨1831499,1,[],0⟩ .x .x) (.n ⟨1854911,9,[],43487⟩ .x .x)) (.n ⟨1858027,4,[],0⟩ (.n ⟨1857103,13,[],231⟩ .x .x) .x))))
theorem t167ok : t167.valid = true := by decide +kernel
def t168 : RowTree := (.n ⟨1932121,9,[],26200700764503⟩ (.n ⟨1898527,8,[],0⟩ (.n ⟨1882961,15,[123401732095],42057⟩ (.n ⟨1868297,12,[],36947179⟩ (.n ⟨1866751,19,[238944124,955776508],418464717⟩ .x .x) (.n ⟨1874219,19,[],837⟩ .x .x)) (.n ⟨1886197,10,[241433214],0⟩ (.n ⟨1885567,10,[15084534],0⟩ .x .x) (.n ⟨1886503,18,[965889534],12503799⟩ .x .x))) (.n ⟨1921837,2,[],0⟩ (.n ⟨1915873,20,[],359⟩ (.n ⟨1900543,12,[],1797018075⟩ .x .x) (.n ⟨1916303,17,[125586833404],349⟩ .x .x)) (.n ⟨1931491,20,[4050630213628],2782678718868603507⟩ (.n ⟨1931201,1,[],0⟩ .x .x) .x))) (.n ⟨1966579,4,[],32784985⟩ (.n ⟨1959451,4,[],0⟩ (.n ⟨1934077,19,[247561855,63375835135],231⟩ (.n ⟨1933999,2,[],0⟩ .x .x) (.n ⟨1939387,6,[15515094],0⟩ .x .x)) (.n ⟨1959697,8,[15677575],0⟩ (.n ⟨1959679,9,[250838910,1003355644],0⟩ .x .x) .x)) (.n ⟨1982089,20,[],29114599⟩ (.n ⟨1979041,16,[],5392865⟩ (.n ⟨1974173,9,[2021553151],2925⟩ .x .x) (.n ⟨1981603,21,[],0⟩ .x .x)) (.n ⟨1984879,23,[65040515070,1040648241150],485⟩ (.n ⟨1983103,14,[],6481⟩ .x .x) .x))))
theorem t168ok : t168.valid = true := by decide +kernel
def t166 : RowTree := .n ⟨1860613,1,[],0⟩ t167 t168
theorem t166ok : t166.valid = true := by
  change (_ && t167.valid && t168.valid) = true
  rw [t167ok,t168ok]
  decide +kernel
def t170 : RowTree := (.n ⟨2038501,9,[65232030,4174850047],64499⟩ (.n ⟨2018321,3,[],0⟩ (.n ⟨2006107,5,[16048855,256781694],0⟩ (.n ⟨2000569,2,[],0⟩ (.n ⟨1994623,22,[1021246975,16339951614],241⟩ .x .x) (.n ⟨2002811,8,[],1735⟩ .x .x)) (.n ⟨2013457,16,[4123559935,65976958975],453⟩ (.n ⟨2009683,9,[64309855],0⟩ .x .x) (.n ⟨2017219,7,[1032816127],757⟩ .x .x))) (.n ⟨2023177,12,[16185414],0⟩ (.n ⟨2019571,16,[1034020350,16544325630,66177302524],12569923⟩ (.n ⟨2018357,7,[],3179⟩ .x .x) (.n ⟨2019979,16,[16159830,64639327,258557311,1034229247],507⟩ .x .x)) (.n ⟨2031103,24,[64995294],637⟩ (.n ⟨2029567,29,[259784575],1285600491⟩ .x .x) .x))) (.n ⟨2062369,7,[16498948],235⟩ (.n ⟨2053717,1,[],0⟩ (.n ⟨2049193,5,[],497⟩ (.n ⟨2046971,3,[],0⟩ .x .x) (.n ⟨2053333,16,[269134462975],0⟩ .x .x)) (.n ⟨2061251,1,[],0⟩ (.n ⟨2059969,5,[16479748],0⟩ .x .x) .x)) (.n ⟨2067433,11,[66157854],96503⟩ (.n ⟨2066719,4,[],0⟩ (.n ⟨2066671,15,[],1560265471⟩ .x .x) (.n ⟨2066797,6,[16534375],3793⟩ .x .x)) (.n ⟨2069731,13,[264925567,1059702270,4238809084,67820945407],0⟩ (.n ⟨2069503,24,[],18763745⟩ .x .x) .x))))
theorem t170ok : t170.valid = true := by decide +kernel
def t171 : RowTree := (.n ⟨2088769,10,[4277798910],483⟩ (.n ⟨2082391,11,[66636511,17058947071],100547982187⟩ (.n ⟨2080543,19,[1065238014,272700932094],0⟩ (.n ⟨2075567,1,[],0⟩ (.n ⟨2072499,1,[],0⟩ .x .x) (.n ⟨2080387,21,[266289534,68170121214],241⟩ .x .x)) (.n ⟨2082379,14,[],12403071⟩ (.n ⟨2082091,6,[66626911],0⟩ .x .x) .x)) (.n ⟨2087261,18,[33396175],255⟩ (.n ⟨2084801,1,[],0⟩ (.n ⟨2083489,19,[4369393123324],511627617219⟩ .x .x) (.n ⟨2087167,5,[],507⟩ .x .x)) (.n ⟨2088539,4,[],25793⟩ (.n ⟨2088133,14,[],0⟩ .x .x) .x))) (.n ⟨2106613,11,[],4591⟩ (.n ⟨2098801,5,[16790407],2249⟩ (.n ⟨2096893,43,[],91999⟩ (.n ⟨2091563,1,[],0⟩ .x .x) (.n ⟨2098283,2,[],371⟩ .x .x)) (.n ⟨2105087,12,[538902270],8309199⟩ (.n ⟨2104567,20,[269384575,4310153215],975⟩ .x .x) .x)) (.n ⟨2138807,5,[34220908],479⟩ (.n ⟨2112511,14,[67600350,69222760447],757⟩ (.n ⟨2107649,3,[],0⟩ .x .x) (.n ⟨2137537,6,[],0⟩ .x .x)) (.n ⟨2146303,8,[],365⟩ (.n ⟨2145911,4,[],1779⟩ .x .x) .x))))
theorem t171ok : t171.valid = true := by decide +kernel
def t169 : RowTree := .n ⟨2069887,13,[],92497⟩ t170 t171
theorem t169ok : t169.valid = true := by
  change (_ && t170.valid && t171.valid) = true
  rw [t170ok,t171ok]
  decide +kernel
def t165 : RowTree := .n ⟨1985899,11,[15887191,254195068,16268484604],721⟩ t166 t169
theorem t165ok : t165.valid = true := by
  change (_ && t166.valid && t169.valid) = true
  rw [t166ok,t169ok]
  decide +kernel
def t174 : RowTree := (.n ⟨2231801,11,[35708815,9141456894],235⟩ (.n ⟨2177821,25,[69690268,4567221665790],72859977⟩ (.n ⟨2161309,1,[],0⟩ (.n ⟨2156923,7,[1104344574],0⟩ (.n ⟨2155637,9,[],12403929⟩ .x .x) (.n ⟨2161249,2,[],229⟩ .x .x)) (.n ⟨2162413,1,[],0⟩ (.n ⟨2162289,6,[],34849251⟩ .x .x) (.n ⟨2162623,6,[],0⟩ .x .x))) (.n ⟨2217709,12,[4541868030],0⟩ (.n ⟨2208931,4,[],0⟩ (.n ⟨2179267,2,[],359⟩ .x .x) (.n ⟨2216779,3,[],231⟩ .x .x)) (.n ⟨2228501,8,[],0⟩ (.n ⟨2228369,7,[],0⟩ .x .x) .x))) (.n ⟨2293051,14,[73377630,293510524,1174042111],0⟩ (.n ⟨2279863,20,[72955614],6079965⟩ (.n ⟨2270959,12,[18167670,72670687,4650924031],0⟩ (.n ⟨2249803,15,[],93701983443⟩ .x .x) (.n ⟨2271001,11,[18168007,18604040188],371⟩ .x .x)) (.n ⟨2289247,28,[18313974],845⟩ (.n ⟨2288287,15,[],8310753⟩ .x .x) .x)) (.n ⟨2342483,9,[37479727,2398702590],0⟩ (.n ⟨2320207,19,[1216456687614],12009795⟩ (.n ⟨2302129,11,[73668127],0⟩ .x .x) (.n ⟨2320373,13,[37125967,148503871],89309773⟩ .x .x)) (.n ⟨2356657,2,[],0⟩ (.n ⟨2343151,3,[],0⟩ .x .x) .x))))
theorem t174ok : t174.valid = true := by decide +kernel
def t175 : RowTree := (.n ⟨2397623,2,[],0⟩ (.n ⟨2373247,17,[18985975],497⟩ (.n ⟨2359963,11,[75518815],178041⟩ (.n ⟨2358007,7,[18864054],455⟩ (.n ⟨2357527,9,[],7123⟩ .x .x) (.n ⟨2359541,5,[],0⟩ .x .x)) (.n ⟨2366563,4,[75730014],0⟩ (.n ⟨2360387,13,[37766191,151064767,9668145150],0⟩ .x .x) .x)) (.n ⟨2388931,4,[76445788],0⟩ (.n ⟨2380409,3,[],0⟩ (.n ⟨2378071,5,[],597⟩ .x .x) (.n ⟨2382647,8,[],2509⟩ .x .x)) (.n ⟨2391283,6,[],237⟩ (.n ⟨2389759,2,[19118071],0⟩ .x .x) .x))) (.n ⟨2411917,15,[],0⟩ (.n ⟨2405791,13,[19246324,4927059967,78832959484],867⟩ (.n ⟨2401261,7,[19210084,1229445628],0⟩ (.n ⟨2401151,2,[],371⟩ .x .x) (.n ⟨2404319,2,[],0⟩ .x .x)) (.n ⟨2411593,12,[],0⟩ (.n ⟨2406583,13,[],1487⟩ .x .x) .x)) (.n ⟨2432497,2,[],0⟩ (.n ⟨2430803,1,[],0⟩ (.n ⟨2422991,2,[38767854],0⟩ .x .x) (.n ⟨2432401,14,[19459207],22016601746481108994663⟩ .x .x)) (.n ⟨2442463,11,[],47079⟩ (.n ⟨2432557,6,[],0⟩ .x .x) .x))))
theorem t175ok : t175.valid = true := by decide +kernel
def t173 : RowTree := .n ⟨2357389,5,[18859110,75436444],329⟩ t174 t175
theorem t173ok : t173.valid = true := by
  change (_ && t174.valid && t175.valid) = true
  rw [t174ok,t175ok]
  decide +kernel
def t177 : RowTree := (.n ⟨2490349,15,[],3788243⟩ (.n ⟨2473531,10,[79152991,316611964],0⟩ (.n ⟨2464249,10,[],329⟩ (.n ⟨2446531,8,[],2645⟩ (.n ⟨2446201,21,[19569607,78278428,5009819647],132892279021⟩ .x .x) (.n ⟨2454337,20,[314155135],962380613⟩ .x .x)) (.n ⟨2467249,12,[315807870,20211703804],1487⟩ (.n ⟨2466721,7,[1262961151],125223277⟩ .x .x) (.n ⟨2473453,11,[],4178251⟩ .x .x))) (.n ⟨2482211,15,[39715374,635446014],5613⟩ (.n ⟨2478403,6,[],0⟩ (.n ⟨2474881,5,[],22036853⟩ .x .x) (.n ⟨2481151,13,[19849204,1270349308],7⟩ .x .x)) (.n ⟨2490031,8,[],1879⟩ (.n ⟨2482351,14,[],966642986959303⟩ .x .x) .x))) (.n ⟨2519203,5,[],0⟩ (.n ⟨2510593,5,[],0⟩ (.n ⟨2501143,18,[1280585214],0⟩ (.n ⟨2498471,9,[],237⟩ .x .x) (.n ⟨2505247,13,[20041974],603⟩ .x .x)) (.n ⟨2517953,17,[40287244],341829⟩ (.n ⟨2512187,2,[],0⟩ .x .x) .x)) (.n ⟨2522473,12,[],0⟩ (.n ⟨2522263,16,[],1773⟩ (.n ⟨2521543,17,[80689374],49629771⟩ .x .x) (.n ⟨2522347,6,[],341⟩ .x .x)) (.n ⟨2541061,9,[],20530935⟩ (.n ⟨2536063,9,[1298464255],2671⟩ .x .x) .x))))
theorem t177ok : t177.valid = true := by decide +kernel
def t178 : RowTree := (.n ⟨2563783,19,[21002510335],261193318895⟩ (.n ⟨2550767,5,[163249084],0⟩ (.n ⟨2547571,1,[],637⟩ (.n ⟨2542921,17,[20343367],113211321172705⟩ (.n ⟨2542591,22,[21328799203327],11977931⟩ .x .x) (.n ⟨2546053,6,[81473694],0⟩ .x .x)) (.n ⟨2550763,9,[1305990655],0⟩ (.n ⟨2550581,8,[652948734],1601⟩ .x .x) .x)) (.n ⟨2556191,6,[40899054],0⟩ (.n ⟨2554501,11,[326976127,20926472188],18566871⟩ (.n ⟨2552191,16,[],876459770229⟩ .x .x) (.n ⟨2554543,11,[],371⟩ .x .x)) (.n ⟨2562943,24,[],332620747381⟩ (.n ⟨2561023,5,[],331⟩ .x .x) .x))) (.n ⟨2593943,13,[664049407],1519⟩ (.n ⟨2582407,11,[5288769534],0⟩ (.n ⟨2571817,18,[84273299454],14912873937⟩ (.n ⟨2570669,10,[],979⟩ .x .x) (.n ⟨2578481,4,[],373⟩ .x .x)) (.n ⟨2588671,23,[331349887],3809⟩ (.n ⟨2588353,8,[82827294],0⟩ .x .x) .x)) (.n ⟨2659507,16,[340416894,5446670334],0⟩ (.n ⟨2597407,12,[],0⟩ (.n ⟨2594041,1,[],0⟩ .x .x) (.n ⟨2645833,6,[],0⟩ .x .x)) (.n ⟨2679961,12,[],355⟩ (.n ⟨2664841,7,[85274911,341099647],0⟩ .x .x) .x))))
theorem t178ok : t178.valid = true := by decide +kernel
def t176 : RowTree := .n ⟨2542153,3,[],631⟩ t177 t178
theorem t176ok : t176.valid = true := by
  change (_ && t177.valid && t178.valid) = true
  rw [t177ok,t178ok]
  decide +kernel
def t172 : RowTree := .n ⟨2443843,13,[78202974],2255⟩ t173 t176
theorem t172ok : t172.valid = true := by
  change (_ && t173.valid && t176.valid) = true
  rw [t173ok,t176ok]
  decide +kernel
def t164 : RowTree := .n ⟨2155603,12,[],1345⟩ t165 t172
theorem t164ok : t164.valid = true := by
  change (_ && t165.valid && t172.valid) = true
  rw [t165ok,t172ok]
  decide +kernel
def t182 : RowTree := (.n ⟨2772169,8,[22177348],589⟩ (.n ⟨2729983,5,[87359455],0⟩ (.n ⟨2728909,18,[21831271,1430734241788],12504649⟩ (.n ⟨2726887,14,[5584664575],5⟩ (.n ⟨2708401,12,[86668828,5546805247,22187220990],42571⟩ .x .x) (.n ⟨2727223,17,[1396338175],0⟩ .x .x)) (.n ⟨2729773,22,[357796806654],0⟩ (.n ⟨2729743,18,[],2627⟩ .x .x) (.n ⟨2729941,18,[],63086119497⟩ .x .x))) (.n ⟨2762243,7,[],0⟩ (.n ⟨2746997,8,[175807807],3067⟩ (.n ⟨2733929,7,[],1495⟩ .x .x) (.n ⟨2752093,7,[],0⟩ .x .x)) (.n ⟨2763893,1,[],0⟩ (.n ⟨2763331,8,[],0⟩ .x .x) .x))) (.n ⟨2795731,12,[1431414268],0⟩ (.n ⟨2793461,14,[],751⟩ (.n ⟨2781733,7,[89015454],0⟩ (.n ⟨2777489,3,[],0⟩ .x .x) (.n ⟨2793131,11,[],10371551⟩ .x .x)) (.n ⟨2795521,24,[22364167,357826684,1431306751,22900908028],1056167409⟩ (.n ⟨2794699,9,[],672973521⟩ .x .x) .x)) (.n ⟨2799463,12,[],0⟩ (.n ⟨2796967,8,[22375734],0⟩ (.n ⟨2795851,5,[],23019975⟩ .x .x) (.n ⟨2799319,17,[358312830,1433251324,5733005311,366912339967],6687277397⟩ .x .x)) (.n ⟨2842631,12,[],92749⟩ (.n ⟨2824099,16,[22592791,5783754751],0⟩ .x .x) .x))))
theorem t182ok : t182.valid = true := by decide +kernel
def t183 : RowTree := (.n ⟨2980927,16,[6104938494],1139⟩ (.n ⟨2959163,8,[],7113⟩ (.n ⟨2925409,16,[],31855⟩ (.n ⟨2883221,19,[],991⟩ (.n ⟨2845993,5,[],0⟩ .x .x) (.n ⟨2912683,9,[],8035⟩ .x .x)) (.n ⟨2956687,4,[23653495],0⟩ (.n ⟨2929603,8,[],631⟩ .x .x) .x)) (.n ⟨2966317,1,[],0⟩ (.n ⟨2960497,10,[378943615],0⟩ (.n ⟨2960201,8,[],0⟩ .x .x) (.n ⟨2961977,13,[47391630],6629⟩ .x .x)) (.n ⟨2979967,5,[],0⟩ (.n ⟨2966969,13,[189886015,3038176254,48610820095],0⟩ .x .x) .x))) (.n ⟨2997723,4,[191854271],0⟩ (.n ⟨2986981,20,[95583388,6117337087],15941991⟩ (.n ⟨2982761,18,[195478224895],26232135⟩ (.n ⟨2980937,14,[190779964,12209917948],0⟩ .x .x) (.n ⟨2983889,17,[782208598015],1471373721835⟩ .x .x)) (.n ⟨2988451,10,[],20627935⟩ (.n ⟨2988313,1,[],0⟩ .x .x) .x)) (.n ⟨3035761,12,[],83746027⟩ (.n ⟨3033451,7,[],0⟩ (.n ⟨3014323,12,[96458334,24693334014],0⟩ .x .x) (.n ⟨3035737,5,[],1117⟩ .x .x)) (.n ⟨3036041,19,[12435623935,198969982975],1011⟩ (.n ⟨3036001,15,[97152028,388608127],1769423739⟩ .x .x) .x))))
theorem t183ok : t183.valid = true := by decide +kernel
def t181 : RowTree := .n ⟨2845939,8,[22767510,364280188],0⟩ t182 t183
theorem t181ok : t181.valid = true := by
  change (_ && t182.valid && t183.valid) = true
  rw [t182ok,t183ok]
  decide +kernel
def t185 : RowTree := (.n ⟨3137153,17,[803111167,12849778687,205596459007],12338780127575⟩ (.n ⟨3107647,12,[],371⟩ (.n ⟨3082421,3,[49318735],0⟩ (.n ⟨3060229,11,[],0⟩ (.n ⟨3058687,13,[],0⟩ .x .x) (.n ⟨3079627,16,[],117227775⟩ .x .x)) (.n ⟨3089203,1,[],0⟩ (.n ⟨3089137,12,[24713095],7265⟩ .x .x) (.n ⟨3104887,28,[24839095],52859879653⟩ .x .x))) (.n ⟨3109289,3,[],0⟩ (.n ⟨3109087,17,[],0⟩ (.n ⟨3108143,1,[],0⟩ .x .x) (.n ⟨3109213,17,[],0⟩ .x .x)) (.n ⟨3135487,23,[401342334],136100627405⟩ (.n ⟨3128771,15,[],973⟩ .x .x) .x))) (.n ⟨3191581,10,[],4165⟩ (.n ⟨3189097,16,[6531270654],495⟩ (.n ⟨3145721,8,[805304574],0⟩ (.n ⟨3145719,7,[25165751],1991⟩ .x .x) (.n ⟨3188461,10,[],2048971786093⟩ .x .x)) (.n ⟨3191557,13,[],1033585763⟩ (.n ⟨3189181,10,[1632860670],0⟩ .x .x) .x)) (.n ⟨3232783,5,[],0⟩ (.n ⟨3221101,3,[],0⟩ (.n ⟨3216793,16,[],5619⟩ .x .x) (.n ⟨3231769,8,[25854148],1257⟩ .x .x)) (.n ⟨3241039,6,[103713244],0⟩ (.n ⟨3240151,1,[25921204],0⟩ .x .x) .x))))
theorem t185ok : t185.valid = true := by decide +kernel
def t186 : RowTree := (.n ⟨3301363,8,[],627⟩ (.n ⟨3256831,7,[],631⟩ (.n ⟨3246451,11,[],6111615⟩ (.n ⟨3242261,4,[51876174],0⟩ (.n ⟨3241601,6,[],1133⟩ .x .x) (.n ⟨3244513,12,[],231⟩ .x .x)) (.n ⟨3256081,6,[26048644,416778367],0⟩ (.n ⟨3251699,1,[],0⟩ .x .x) .x)) (.n ⟨3292091,1,[],0⟩ (.n ⟨3271291,4,[],0⟩ (.n ⟨3264841,6,[26118727],3427⟩ .x .x) (.n ⟨3287737,1,[],631⟩ .x .x)) (.n ⟨3300973,6,[],0⟩ (.n ⟨3300127,18,[],15995850113279⟩ .x .x) .x))) (.n ⟨3324919,13,[26599348],837⟩ (.n ⟨3313903,6,[],2037⟩ (.n ⟨3309053,10,[211779390,13553881087],11980153⟩ (.n ⟨3308677,7,[423510654],0⟩ .x .x) (.n ⟨3312913,6,[],0⟩ .x .x)) (.n ⟨3324889,5,[],4707⟩ (.n ⟨3314827,3,[],0⟩ .x .x) .x)) (.n ⟨3336671,7,[],0⟩ (.n ⟨3330391,10,[26643127,426290047],0⟩ (.n ⟨3329989,4,[26639910],0⟩ .x .x) (.n ⟨3336499,2,[26691988],0⟩ .x .x)) (.n ⟨3347619,3,[26780951,107123805],0⟩ (.n ⟨3340927,11,[],601⟩ .x .x) .x))))
theorem t186ok : t186.valid = true := by decide +kernel
def t184 : RowTree := .n ⟨3241471,21,[],8111339⟩ t185 t186
theorem t184ok : t184.valid = true := by
  change (_ && t185.valid && t186.valid) = true
  rw [t185ok,t186ok]
  decide +kernel
def t180 : RowTree := .n ⟨3047167,12,[390037374],0⟩ t181 t184
theorem t180ok : t180.valid = true := by
  change (_ && t181.valid && t184.valid) = true
  rw [t181ok,t184ok]
  decide +kernel
def t189 : RowTree := (.n ⟨3396521,1,[],0⟩ (.n ⟨3383713,4,[],0⟩ (.n ⟨3362857,10,[],8111853⟩ (.n ⟨3360923,12,[3441585150],1232881985⟩ (.n ⟨3357913,13,[],15565382664677⟩ .x .x) (.n ⟨3362333,20,[],143559547894153471⟩ .x .x)) (.n ⟨3366427,6,[],991⟩ (.n ⟨3362897,8,[215225407],0⟩ .x .x) (.n ⟨3371093,8,[3451999230],0⟩ .x .x))) (.n ⟨3389977,1,[27119815],0⟩ (.n ⟨3388031,18,[],3657⟩ (.n ⟨3387361,4,[],0⟩ .x .x) (.n ⟨3389111,16,[867612414,222108778495],235⟩ .x .x)) (.n ⟨3395351,1,[],0⟩ (.n ⟨3392789,2,[],0⟩ .x .x) .x))) (.n ⟨3432389,6,[219672894],0⟩ (.n ⟨3407443,22,[],1271⟩ (.n ⟨3403531,4,[27228244],449⟩ (.n ⟨3400121,4,[],0⟩ .x .x) (.n ⟨3405823,22,[],4095603⟩ .x .x)) (.n ⟨3421639,9,[437969788,7007516668],0⟩ (.n ⟨3421171,7,[437909884],5619⟩ .x .x) .x)) (.n ⟨3445471,29,[462443289509884,7399092632158204],401160263540655609168449⟩ (.n ⟨3439073,10,[3521610750],7990070853991⟩ (.n ⟨3437407,6,[],0⟩ .x .x) (.n ⟨3444877,10,[],0⟩ .x .x)) (.n ⟨3445891,20,[1764296191],166910279237⟩ (.n ⟨3445501,19,[451608707071],6978585297⟩ .x .x) .x))))
theorem t189ok : t189.valid = true := by decide +kernel
def t190 : RowTree := (.n ⟨3495491,7,[],3787⟩ (.n ⟨3468113,1,[],0⟩ (.n ⟨3461593,10,[],0⟩ (.n ⟨3456511,10,[27652084,7078934527],0⟩ (.n ⟨3455821,9,[1769380348],365⟩ .x .x) (.n ⟨3459317,4,[],1345⟩ .x .x)) (.n ⟨3467129,6,[],0⟩ (.n ⟨3466927,4,[27735414],0⟩ .x .x) .x)) (.n ⟨3485641,12,[7138592767,28554371070],59805⟩ (.n ⟨3475009,18,[1779204607,28467273724,113869094911],1525⟩ (.n ⟨3472393,24,[],4199⟩ .x .x) (.n ⟨3480361,18,[7127779327,114044469247],51598419⟩ .x .x)) (.n ⟨3493963,10,[],0⟩ (.n ⟨3485849,14,[],0⟩ .x .x) .x))) (.n ⟨3512253,6,[112392095,224784189],0⟩ (.n ⟨3508753,6,[],373⟩ (.n ⟨3499087,10,[7166130174],495⟩ (.n ⟨3496051,1,[],0⟩ .x .x) (.n ⟨3501397,6,[],0⟩ .x .x)) (.n ⟨3509263,7,[],158588756827⟩ (.n ⟨3509137,8,[],0⟩ .x .x) .x)) (.n ⟨3533507,5,[],613⟩ (.n ⟨3514267,10,[28114134],3067⟩ (.n ⟨3513653,7,[56218447,224873788,899495167],0⟩ .x .x) (.n ⟨3528949,18,[],18007511⟩ .x .x)) (.n ⟨3534523,8,[],0⟩ (.n ⟨3533521,3,[],72401245⟩ .x .x) .x))))
theorem t190ok : t190.valid = true := by decide +kernel
def t188 : RowTree := .n ⟨3451309,9,[],4701⟩ t189 t190
theorem t188ok : t188.valid = true := by
  change (_ && t189.valid && t190.valid) = true
  rw [t189ok,t190ok]
  decide +kernel
def t192 : RowTree := (.n ⟨3715447,10,[29723574],0⟩ (.n ⟨3655909,5,[116989087],0⟩ (.n ⟨3646763,3,[58348207],0⟩ (.n ⟨3610807,23,[462183294],56148309⟩ (.n ⟨3596339,6,[],0⟩ .x .x) (.n ⟨3616831,11,[1851817468],633⟩ .x .x)) (.n ⟨3647701,12,[466905724],721⟩ (.n ⟨3646871,2,[58349934],0⟩ .x .x) (.n ⟨3652963,21,[1870317055],430811673927⟩ .x .x))) (.n ⟨3710221,9,[],3291⟩ (.n ⟨3679583,5,[],0⟩ (.n ⟨3667681,14,[],541169837055959389⟩ .x .x) (.n ⟨3709793,8,[],0⟩ .x .x)) (.n ⟨3714943,8,[1902050814],0⟩ (.n ⟨3712993,3,[118815775],0⟩ .x .x) .x))) (.n ⟨3801059,13,[],0⟩ (.n ⟨3772361,6,[],47700941⟩ (.n ⟨3764323,20,[120458334,30837334015],1405⟩ (.n ⟨3723373,9,[1906366974],1233⟩ .x .x) (.n ⟨3771133,9,[],28660559⟩ .x .x)) (.n ⟨3800623,6,[],0⟩ (.n ⟨3773023,5,[],467⟩ .x .x) .x)) (.n ⟨3831433,6,[],0⟩ (.n ⟨3829813,6,[],0⟩ (.n ⟨3824393,7,[61190284],0⟩ .x .x) (.n ⟨3830983,2,[],0⟩ .x .x)) (.n ⟨3839863,7,[1966009855],1217⟩ (.n ⟨3832093,2,[],0⟩ .x .x) .x))))
theorem t192ok : t192.valid = true := by decide +kernel
def t193 : RowTree := (.n ⟨3995647,26,[],436536729233241309413954775⟩ (.n ⟨3919393,7,[125420575],41447⟩ (.n ⟨3866623,9,[],28507⟩ (.n ⟨3862351,18,[31640379390],12200383005517⟩ (.n ⟨3843421,1,[],0⟩ .x .x) (.n ⟨3862783,9,[],3425⟩ .x .x)) (.n ⟨3878773,6,[],0⟩ (.n ⟨3873109,12,[30984871,123939484,7932127228],0⟩ .x .x) .x)) (.n ⟨3971797,11,[],0⟩ (.n ⟨3964573,1,[],0⟩ (.n ⟨3962719,3,[],0⟩ .x .x) (.n ⟨3966337,18,[8123058174],0⟩ .x .x)) (.n ⟨3989017,17,[2091393744895],62667⟩ (.n ⟨3978689,2,[],0⟩ .x .x) .x))) (.n ⟨4020223,10,[],0⟩ (.n ⟨4005199,6,[32041588],3657⟩ (.n ⟨4001113,2,[],0⟩ (.n ⟨3999731,16,[16382898175],341⟩ .x .x) (.n ⟨4004831,8,[],891⟩ .x .x)) (.n ⟨4010999,7,[],0⟩ (.n ⟨4007753,7,[64124044],0⟩ .x .x) .x)) (.n ⟨4046107,9,[8286427134],0⟩ (.n ⟨4032379,13,[32259030],44533⟩ (.n ⟨4032283,1,[],0⟩ .x .x) (.n ⟨4039957,12,[],0⟩ .x .x)) (.n ⟨4063201,19,[32505604],365⟩ (.n ⟨4046353,9,[129483295],26721⟩ .x .x) .x))))
theorem t193ok : t193.valid = true := by decide +kernel
def t191 : RowTree := .n ⟨3842917,1,[30743335],0⟩ t192 t193
theorem t191ok : t191.valid = true := by
  change (_ && t192.valid && t193.valid) = true
  rw [t192ok,t193ok]
  decide +kernel
def t187 : RowTree := .n ⟨3541331,6,[],87609283⟩ t188 t191
theorem t187ok : t187.valid = true := by
  change (_ && t188.valid && t191.valid) = true
  rw [t188ok,t191ok]
  decide +kernel
def t179 : RowTree := .n ⟨3348481,23,[6857689084,1755568406527],162289⟩ t180 t187
theorem t179ok : t179.valid = true := by
  change (_ && t180.valid && t187.valid) = true
  rw [t180ok,t187ok]
  decide +kernel
def t163 : RowTree := .n ⟨2708269,7,[346658428],0⟩ t164 t179
theorem t163ok : t163.valid = true := by
  change (_ && t164.valid && t179.valid) = true
  rw [t164ok,t179ok]
  decide +kernel
def t131 : RowTree := .n ⟨1756991,6,[],0⟩ t132 t163
theorem t131ok : t131.valid = true := by
  change (_ && t132.valid && t163.valid) = true
  rw [t132ok,t163ok]
  decide +kernel
def t199 : RowTree := (.n ⟨4124737,9,[],2157⟩ (.n ⟨4107331,1,[],0⟩ (.n ⟨4101211,4,[],0⟩ (.n ⟨4098259,5,[131144284],341⟩ (.n ⟨4079647,1,[],0⟩ .x .x) (.n ⟨4099051,1,[],0⟩ .x .x)) (.n ⟨4107277,9,[],31561⟩ (.n ⟨4101361,8,[131243551],235⟩ .x .x) (.n ⟨4107307,7,[],0⟩ .x .x))) (.n ⟨4121953,1,[],0⟩ (.n ⟨4118561,5,[65896974],0⟩ (.n ⟨4111657,6,[526292095],0⟩ .x .x) (.n ⟨4120183,5,[],0⟩ .x .x)) (.n ⟨4122613,7,[],4319⟩ (.n ⟨4122481,1,[],0⟩ .x .x) .x))) (.n ⟨4134091,20,[135465893887,8669817208830],3178980467307624286557⟩ (.n ⟨4132753,13,[],1773⟩ (.n ⟨4126489,12,[33011908,528190590,2112762364],0⟩ (.n ⟨4126279,9,[33010230,528163710],4547⟩ .x .x) (.n ⟨4132453,21,[2115815935],0⟩ .x .x)) (.n ⟨4133929,7,[],25695⟩ (.n ⟨4133359,14,[33860476924],3109208561⟩ .x .x) .x)) (.n ⟨4141757,9,[],0⟩ (.n ⟨4139767,10,[33118134],0⟩ (.n ⟨4134643,10,[],0⟩ .x .x) (.n ⟨4141723,4,[],0⟩ .x .x)) (.n ⟨4143893,6,[265209150],0⟩ (.n ⟨4142269,13,[33138148],270451⟩ .x .x) .x))))
theorem t199ok : t199.valid = true := by decide +kernel
def t200 : RowTree := (.n ⟨4204063,8,[134530015],0⟩ (.n ⟨4174511,10,[66792175],6111563⟩ (.n ⟨4162489,11,[133199644],255⟩ (.n ⟨4150523,2,[],0⟩ (.n ⟨4150289,2,[],0⟩ .x .x) (.n ⟨4151087,2,[],0⟩ .x .x)) (.n ⟨4174181,3,[66786895],0⟩ (.n ⟨4169317,4,[],633⟩ .x .x) (.n ⟨4174327,10,[],122148405733⟩ .x .x))) (.n ⟨4183703,8,[66939247],733⟩ (.n ⟨4176649,4,[],2925⟩ (.n ⟨4175083,7,[],0⟩ .x .x) (.n ⟨4177031,13,[1069319935],0⟩ .x .x)) (.n ⟨4198111,12,[537358207,2149432828],479⟩ (.n ⟨4194271,28,[134216670,549751488510],467874342014262395365⟩ .x .x) .x))) (.n ⟨4276217,1,[],0⟩ (.n ⟨4216021,1,[],0⟩ (.n ⟨4209917,9,[],0⟩ (.n ⟨4209151,16,[134692828],12305345⟩ .x .x) (.n ⟨4210861,11,[538990207],0⟩ .x .x)) (.n ⟨4235263,16,[135528415,34695274494],0⟩ (.n ⟨4234747,7,[542047614],0⟩ .x .x) .x)) (.n ⟨4308821,14,[17648930815],589⟩ (.n ⟨4280407,10,[34243254],45549⟩ (.n ⟨4280281,1,[],497⟩ .x .x) (.n ⟨4302847,12,[],0⟩ .x .x)) (.n ⟨4324583,5,[],5111⟩ (.n ⟨4324573,7,[],0⟩ .x .x) .x))))
theorem t200ok : t200.valid = true := by decide +kernel
def t198 : RowTree := .n ⟨4144699,3,[],26689771⟩ t199 t200
theorem t198ok : t198.valid = true := by
  change (_ && t199.valid && t200.valid) = true
  rw [t199ok,t200ok]
  decide +kernel
def t202 : RowTree := (.n ⟨4490257,1,[],1227⟩ (.n ⟨4456727,3,[],0⟩ (.n ⟨4431139,4,[141796444],0⟩ (.n ⟨4363879,22,[34911028,139644124,142995587068],235954288602558284031⟩ (.n ⟨4355599,9,[8920266748],401399008611⟩ .x .x) (.n ⟨4389139,5,[],47891021⟩ .x .x)) (.n ⟨4431739,10,[567262590],3781⟩ (.n ⟨4431193,7,[],0⟩ .x .x) (.n ⟨4447771,9,[142328668,9109035004],1301398081⟩ .x .x))) (.n ⟨4463591,13,[71417454],11813461⟩ (.n ⟨4457011,7,[570497407],355⟩ (.n ⟨4456843,4,[],0⟩ .x .x) (.n ⟨4460621,12,[1141918974],6363⟩ .x .x)) (.n ⟨4465471,6,[35723767,142895068],0⟩ (.n ⟨4463887,13,[],14243395⟩ .x .x) .x))) (.n ⟨4534471,22,[580412284,9286596604,594342182908,38037899706364],603⟩ (.n ⟨4514977,6,[36119814,577917055],0⟩ (.n ⟨4495733,11,[71931724],1477⟩ (.n ⟨4494403,13,[],78696907⟩ .x .x) (.n ⟨4499863,12,[143995614],24683⟩ .x .x)) (.n ⟨4528969,12,[37101314047],2908778087⟩ (.n ⟨4524187,1,[],0⟩ .x .x) .x)) (.n ⟨4543543,26,[37220704254],1845215727⟩ (.n ⟨4541917,8,[],0⟩ (.n ⟨4534951,10,[],0⟩ .x .x) (.n ⟨4542001,12,[2325504511],455⟩ .x .x)) (.n ⟨4578493,19,[9601795751934],0⟩ (.n ⟨4550041,18,[145601308,9318483964,596382973948],0⟩ .x .x) .x))))
theorem t202ok : t202.valid = true := by decide +kernel
def t203 : RowTree := (.n ⟨4777111,3,[],0⟩ (.n ⟨4715881,1,[37727044],0⟩ (.n ⟨4669843,11,[],467126999⟩ (.n ⟨4632799,15,[],143109330622327⟩ (.n ⟨4579327,17,[],331⟩ .x .x) (.n ⟨4649089,2,[],0⟩ .x .x)) (.n ⟨4714777,3,[],0⟩ (.n ⟨4694059,7,[600839550],0⟩ .x .x) .x)) (.n ⟨4760771,3,[],0⟩ (.n ⟨4721009,4,[],1097⟩ (.n ⟨4716031,11,[37728244,2414607871],453⟩ .x .x) (.n ⟨4746493,37,[2430204415],14091225392764299854189⟩ .x .x)) (.n ⟨4775581,18,[611274364],1495⟩ (.n ⟨4765037,9,[76240588],479⟩ .x .x) .x))) (.n ⟨4811263,9,[],2633⟩ (.n ⟨4802521,8,[38420167,2458890751],255⟩ (.n ⟨4782439,4,[],0⟩ (.n ⟨4779391,12,[],694189167⟩ .x .x) (.n ⟨4797431,4,[],0⟩ .x .x)) (.n ⟨4807177,1,[],0⟩ (.n ⟨4805809,6,[38446468,615143551],0⟩ .x .x) .x)) (.n ⟨4811971,4,[],3153⟩ (.n ⟨4811647,16,[],12573941⟩ (.n ⟨4811581,11,[38492644,615882367],365⟩ .x .x) (.n ⟨4811689,1,[],0⟩ .x .x)) (.n ⟨4816873,12,[],3657⟩ (.n ⟨4813183,19,[154021855],0⟩ .x .x) .x))))
theorem t203ok : t203.valid = true := by decide +kernel
def t201 : RowTree := .n ⟨4578769,3,[],1605⟩ t202 t203
theorem t201ok : t201.valid = true := by
  change (_ && t202.valid && t203.valid) = true
  rw [t202ok,t203ok]
  decide +kernel
def t197 : RowTree := .n ⟨4325343,1,[],0⟩ t198 t201
theorem t197ok : t197.valid = true := by
  change (_ && t198.valid && t201.valid) = true
  rw [t198ok,t201ok]
  decide +kernel
def t206 : RowTree := (.n ⟨4922791,17,[10081875964],2980152905432636637555⟩ (.n ⟨4877479,8,[156079327],323⟩ (.n ⟨4849627,10,[],349⟩ (.n ⟨4844333,3,[],0⟩ (.n ⟨4843397,7,[77494351,1239909628],0⟩ .x .x) (.n ⟨4847063,14,[77553004,4963392508],0⟩ .x .x)) (.n ⟨4859497,13,[38875975,159235997695],3047⟩ (.n ⟨4859473,3,[],453⟩ .x .x) (.n ⟨4864801,11,[],123613⟩ .x .x))) (.n ⟨4892401,16,[626227327,10019637247],1139⟩ (.n ⟨4886071,6,[39088567],837⟩ (.n ⟨4884991,10,[156319710,10004461564],1357⟩ .x .x) (.n ⟨4888357,8,[],0⟩ .x .x)) (.n ⟨4912487,7,[],237⟩ (.n ⟨4903267,12,[],48069⟩ .x .x) .x))) (.n ⟨4971937,17,[39775495,162920431615],737⟩ (.n ⟨4951309,3,[39610471],343⟩ (.n ⟨4924057,9,[],8153⟩ (.n ⟨4923007,10,[39384054],3579⟩ .x .x) (.n ⟨4943761,7,[],0⟩ .x .x)) (.n ⟨4966081,1,[],0⟩ (.n ⟨4962301,15,[39698407,635174527],2663⟩ .x .x) .x)) (.n ⟨4986367,7,[39890934,638254974],0⟩ (.n ⟨4980109,13,[39840870,637453950,2549815804,163188211710],0⟩ (.n ⟨4978783,5,[],0⟩ .x .x) (.n ⟨4980127,18,[],0⟩ .x .x)) (.n ⟨5010023,3,[],507⟩ (.n ⟨5004701,18,[],457002177⟩ .x .x) .x))))
theorem t206ok : t206.valid = true := by decide +kernel
def t207 : RowTree := (.n ⟨5072107,11,[40576855],3851901⟩ (.n ⟨5046073,10,[],767⟩ (.n ⟨5043737,7,[],481577193⟩ (.n ⟨5018413,1,[],0⟩ (.n ⟨5010493,15,[2565372415],77391⟩ .x .x) (.n ⟨5037583,7,[],255⟩ .x .x)) (.n ⟨5045443,17,[],25973⟩ (.n ⟨5045329,5,[],1641⟩ .x .x) .x)) (.n ⟨5058563,17,[80937004,323748030,1294992124,331517984764,1326071939071],32723⟩ (.n ⟨5053831,1,[],4317⟩ (.n ⟨5049089,10,[323141695,5170267135],0⟩ .x .x) (.n ⟨5055487,17,[],0⟩ .x .x)) (.n ⟨5069713,7,[2595693055],0⟩ (.n ⟨5060537,11,[],5822955⟩ .x .x) .x))) (.n ⟨5101217,8,[],255⟩ (.n ⟨5092243,12,[],0⟩ (.n ⟨5085841,15,[162746910,650987644],254313⟩ (.n ⟨5084671,15,[162709468,10413406207],30917⟩ .x .x) (.n ⟨5088001,13,[162816028,2605056510,166723616767],0⟩ .x .x)) (.n ⟨5101151,11,[],7946605⟩ (.n ⟨5093503,7,[162992095],0⟩ .x .x) .x)) (.n ⟨5109631,7,[2616131068],0⟩ (.n ⟨5101543,2,[],0⟩ (.n ⟨5101503,1,[],0⟩ .x .x) (.n ⟨5104303,11,[],0⟩ .x .x)) (.n ⟨5111769,1,[40894150],0⟩ (.n ⟨5110369,10,[],11874269577457⟩ .x .x) .x))))
theorem t207ok : t207.valid = true := by decide +kernel
def t205 : RowTree := .n ⟨5010463,12,[],60249⟩ t206 t207
theorem t205ok : t205.valid = true := by
  change (_ && t206.valid && t207.valid) = true
  rw [t206ok,t207ok]
  decide +kernel
def t209 : RowTree := (.n ⟨5451871,20,[697839484],7806622010677967690740447233773⟩ (.n ⟨5191663,10,[2658131455],0⟩ (.n ⟨5128063,22,[10754327576575],31583⟩ (.n ⟨5124073,5,[163970334],0⟩ (.n ⟨5123971,7,[2623473150],43434225⟩ .x .x) (.n ⟨5127253,18,[164072095],0⟩ .x .x)) (.n ⟨5168521,17,[],241⟩ (.n ⟨5147911,2,[41183287],0⟩ .x .x) (.n ⟨5188759,6,[41510071],0⟩ .x .x))) (.n ⟨5411851,10,[692716924],7946605⟩ (.n ⟨5375513,1,[],0⟩ (.n ⟨5373911,2,[],0⟩ .x .x) (.n ⟨5409311,5,[],0⟩ .x .x)) (.n ⟨5437939,6,[],10274427⟩ (.n ⟨5425933,4,[],0⟩ .x .x) .x))) (.n ⟨5496161,3,[],0⟩ (.n ⟨5459263,15,[],0⟩ (.n ⟨5457817,11,[],2645⟩ (.n ⟨5453473,7,[],1661⟩ .x .x) (.n ⟨5458549,14,[698694268],139153003663463⟩ .x .x)) (.n ⟨5495171,3,[87922734],0⟩ (.n ⟨5493653,8,[],682869221⟩ .x .x) .x)) (.n ⟨5541899,1,[],0⟩ (.n ⟨5526079,4,[],95537507⟩ (.n ⟨5496821,17,[22514978815,360239661054],495⟩ .x .x) (.n ⟨5527657,4,[],0⟩ .x .x)) (.n ⟨5544337,16,[44354695],0⟩ (.n ⟨5543731,9,[],29269⟩ .x .x) .x))))
theorem t209ok : t209.valid = true := by decide +kernel
def t210 : RowTree := (.n ⟨5643499,5,[],241⟩ (.n ⟨5590639,21,[44725111,11449628671],222395293555835⟩ (.n ⟨5559409,4,[],495⟩ (.n ⟨5555251,3,[44442007],0⟩ (.n ⟨5554669,1,[],0⟩ .x .x) (.n ⟨5556073,5,[],479⟩ .x .x)) (.n ⟨5586943,16,[45768237055],869⟩ (.n ⟨5586911,9,[],467⟩ .x .x) .x)) (.n ⟨5597869,13,[179131804,45857742847],0⟩ (.n ⟨5593933,8,[],0⟩ (.n ⟨5591041,22,[45801807868,183207231487,11725262815231],45277⟩ .x .x) (.n ⟨5596837,7,[44774695],0⟩ .x .x)) (.n ⟨5636053,18,[],7376343779709⟩ (.n ⟨5599753,18,[45873176574],10442989⟩ .x .x) .x))) (.n ⟨5684461,3,[181902748],4045⟩ (.n ⟨5652511,9,[723521404],0⟩ (.n ⟨5649211,5,[],28353⟩ (.n ⟨5648197,6,[],0⟩ .x .x) (.n ⟨5651581,3,[],0⟩ .x .x)) (.n ⟨5652637,1,[],0⟩ (.n ⟨5652529,17,[2894094847],20103880203330287⟩ .x .x) .x)) (.n ⟨5722111,21,[11718883324,48000546111484],855160115974559169⟩ (.n ⟨5691877,6,[],0⟩ (.n ⟨5685283,6,[],1259⟩ .x .x) (.n ⟨5692181,1,[],0⟩ .x .x)) (.n ⟨5766463,23,[],6490876026530042463005265611⟩ (.n ⟨5766431,19,[92262894,377908822014,6046541152254],0⟩ .x .x) .x))))
theorem t210ok : t210.valid = true := by decide +kernel
def t208 : RowTree := .n ⟨5554657,3,[],0⟩ t209 t210
theorem t208ok : t208.valid = true := by
  change (_ && t209.valid && t210.valid) = true
  rw [t209ok,t210ok]
  decide +kernel
def t204 : RowTree := .n ⟨5116529,12,[83829211135],0⟩ t205 t208
theorem t204ok : t204.valid = true := by
  change (_ && t205.valid && t208.valid) = true
  rw [t205ok,t208ok]
  decide +kernel
def t196 : RowTree := .n ⟨4825069,1,[],0⟩ t197 t204
theorem t196ok : t196.valid = true := by
  change (_ && t197.valid && t204.valid) = true
  rw [t197ok,t204ok]
  decide +kernel
def t214 : RowTree := (.n ⟨6028633,13,[192916255,3086660095],0⟩ (.n ⟨5966321,10,[],507⟩ (.n ⟨5952937,14,[761975934],343⟩ (.n ⟨5913373,3,[189227934],0⟩ (.n ⟨5863807,19,[192145227774],1513605223⟩ .x .x) (.n ⟨5915279,16,[378577855,6057245694],3785087⟩ .x .x)) (.n ⟨5961367,19,[47690935],1867⟩ (.n ⟨5957683,2,[],0⟩ .x .x) (.n ⟨5965121,14,[],1377⟩ .x .x))) (.n ⟨5977481,9,[1530235135],0⟩ (.n ⟨5973547,19,[],969⟩ (.n ⟨5972011,18,[191104351],100131816155⟩ .x .x) (.n ⟨5975071,7,[191202270],0⟩ .x .x)) (.n ⟨5996527,11,[767555455,12280887294],1777⟩ (.n ⟨5980591,7,[],0⟩ .x .x) .x))) (.n ⟨6117347,10,[6264163327],1501124311⟩ (.n ⟨6090751,10,[],5587175⟩ (.n ⟨6066623,8,[],3752443⟩ (.n ⟨6029049,1,[48232390],0⟩ .x .x) (.n ⟨6072917,6,[97166668,1554666748],0⟩ .x .x)) (.n ⟨6113311,16,[782503804,3130015231],46191⟩ (.n ⟨6093309,2,[],453⟩ .x .x) .x)) (.n ⟨6160337,20,[6308185084],1094444912428007⟩ (.n ⟨6151441,13,[196846111],18793565⟩ (.n ⟨6117473,4,[],0⟩ .x .x) (.n ⟨6152191,16,[196870108,787480447,50398748671],11815139⟩ .x .x)) (.n ⟨6169189,11,[197414047,3158624764],0⟩ (.n ⟨6166739,5,[],0⟩ .x .x) .x))))
theorem t214ok : t214.valid = true := by decide +kernel
def t215 : RowTree := (.n ⟨6420121,17,[51360964],11100240244571⟩ (.n ⟨6273923,9,[401531071],349⟩ (.n ⟨6214949,19,[101825724414],0⟩ (.n ⟨6178273,8,[3163275775],0⟩ (.n ⟨6178261,16,[12653078527],881⟩ .x .x) (.n ⟨6209773,27,[813927366655],450217577⟩ .x .x)) (.n ⟨6221857,20,[203877810174,3262044962815],0⟩ (.n ⟨6216589,5,[49732708,795723391],0⟩ .x .x) (.n ⟨6267367,21,[802222975],66110401⟩ .x .x))) (.n ⟨6378067,11,[],453⟩ (.n ⟨6370447,2,[],0⟩ (.n ⟨6291437,6,[1610607870],0⟩ .x .x) (.n ⟨6375781,6,[816099967],24955⟩ .x .x)) (.n ⟨6383401,3,[51067207,204268828],0⟩ (.n ⟨6378103,17,[],65023⟩ .x .x) .x))) (.n ⟨6479047,6,[],28121⟩ (.n ⟨6433303,16,[],110805583⟩ (.n ⟨6428671,18,[],231⟩ (.n ⟨6428629,17,[822864510],143574218001208009⟩ .x .x) (.n ⟨6432169,18,[],1433317176012403⟩ .x .x)) (.n ⟨6463537,5,[],237⟩ (.n ⟨6463411,5,[],43113⟩ .x .x) .x)) (.n ⟨6495463,4,[],0⟩ (.n ⟨6492499,16,[],343799757444137289⟩ (.n ⟨6484483,7,[3320055295],0⟩ .x .x) (.n ⟨6492511,17,[850986401788],229⟩ .x .x)) (.n ⟨6512161,10,[52097287],7652095⟩ (.n ⟨6496243,19,[851475562494],231⟩ .x .x) .x))))
theorem t215ok : t215.valid = true := by decide +kernel
def t213 : RowTree := .n ⟨6177131,9,[],0⟩ t214 t215
theorem t213ok : t213.valid = true := by
  change (_ && t214.valid && t215.valid) = true
  rw [t214ok,t215ok]
  decide +kernel
def t217 : RowTree := (.n ⟨6616907,4,[423482044],0⟩ (.n ⟨6554533,19,[],2137⟩ (.n ⟨6539161,8,[3348050431],0⟩ (.n ⟨6528859,4,[],0⟩ (.n ⟨6523921,18,[835061884,855103373311],26066296492187273577⟩ .x .x) (.n ⟨6529681,5,[835799167],0⟩ .x .x)) (.n ⟨6539263,13,[209256415,3348102655],0⟩ (.n ⟨6539233,19,[],206287⟩ .x .x) (.n ⟨6547231,1,[52377847],0⟩ .x .x))) (.n ⟨6597121,4,[211107870],479⟩ (.n ⟨6567679,8,[210165727,840662908],1629⟩ (.n ⟨6565369,15,[],47101689285089⟩ .x .x) (.n ⟨6567931,5,[52543447],3787⟩ .x .x)) (.n ⟨6602713,8,[],633⟩ (.n ⟨6601543,5,[],0⟩ .x .x) .x))) (.n ⟨6671321,10,[1707858175,27325730815],1519⟩ (.n ⟨6649837,17,[851179135],87858272062297⟩ (.n ⟨6627547,11,[53020375,848326014],27721⟩ (.n ⟨6618127,10,[],116834663⟩ .x .x) (.n ⟨6629527,19,[53036214],0⟩ .x .x)) (.n ⟨6667373,5,[106677964],0⟩ (.n ⟨6660781,6,[],323⟩ .x .x) .x)) (.n ⟨6692863,10,[],0⟩ (.n ⟨6681511,12,[855233404,54734938108],879⟩ (.n ⟨6681469,5,[855228028],0⟩ .x .x) (.n ⟨6690241,4,[53521924],329⟩ .x .x)) (.n ⟨6695299,6,[],0⟩ (.n ⟨6694049,3,[],0⟩ .x .x) .x))))
theorem t217ok : t217.valid = true := by decide +kernel
def t218 : RowTree := (.n ⟨6836593,5,[],0⟩ (.n ⟨6765883,6,[],0⟩ (.n ⟨6742147,16,[862994815],130557083469555⟩ (.n ⟨6741193,21,[55223853054],0⟩ (.n ⟨6732811,6,[],47225⟩ .x .x) (.n ⟨6742051,2,[],0⟩ .x .x)) (.n ⟨6758431,17,[],27119809⟩ (.n ⟨6749383,25,[215980255],32199⟩ .x .x) .x)) (.n ⟨6807809,8,[435699775],591⟩ (.n ⟨6795007,20,[222658789375],1653⟩ (.n ⟨6794881,1,[54359044],0⟩ .x .x) (.n ⟨6807053,10,[435651391],407774284157⟩ .x .x)) (.n ⟨6815731,29,[3489654270,13958617084,14293623898110],11045050788150827874203960198253⟩ (.n ⟨6814873,28,[],591⟩ .x .x) .x))) (.n ⟨6887869,23,[14106355710],8941320670236787⟩ (.n ⟨6878167,5,[],1253⟩ (.n ⟨6865651,15,[54925204],1217⟩ (.n ⟨6863201,10,[],9559137⟩ .x .x) (.n ⟨6874699,2,[],0⟩ .x .x)) (.n ⟨6882383,1,[],0⟩ (.n ⟨6882293,6,[],757⟩ .x .x) .x)) (.n ⟨6932041,12,[],83247587⟩ (.n ⟨6913021,12,[55304167],548962910445⟩ (.n ⟨6911647,8,[],0⟩ .x .x) (.n ⟨6918503,7,[],0⟩ .x .x)) (.n ⟨6950431,20,[911006892031,3644027568127],3120054501⟩ (.n ⟨6935093,10,[],4933⟩ .x .x) .x))))
theorem t218ok : t218.valid = true := by decide +kernel
def t216 : RowTree := .n ⟨6697087,21,[857227134],473939⟩ t217 t218
theorem t216ok : t216.valid = true := by
  change (_ && t217.valid && t218.valid) = true
  rw [t217ok,t218ok]
  decide +kernel
def t212 : RowTree := .n ⟨6514303,8,[3335323135],0⟩ t213 t216
theorem t212ok : t212.valid = true := by
  change (_ && t213.valid && t216.valid) = true
  rw [t213ok,t216ok]
  decide +kernel
def t221 : RowTree := (.n ⟨7057147,1,[],2651⟩ (.n ⟨7018351,22,[],11448627453⟩ (.n ⟨6991937,20,[447483967,458223583228,1832894332924,29326309326847],0⟩ (.n ⟨6977611,16,[893134207,914569428991],31343731⟩ (.n ⟨6971791,6,[892389244],485⟩ .x .x) (.n ⟨6986923,2,[],0⟩ .x .x)) (.n ⟨6992011,10,[55936087,223744350,14319638527],1487⟩ (.n ⟨6991951,11,[],3183⟩ .x .x) (.n ⟨7001851,4,[],23021269⟩ .x .x))) (.n ⟨7026641,15,[],365⟩ (.n ⟨7024543,11,[],733⟩ (.n ⟨7018517,6,[],0⟩ .x .x) (.n ⟨7025407,6,[],0⟩ .x .x)) (.n ⟨7027711,7,[899547004],27217⟩ (.n ⟨7027591,5,[],2175⟩ .x .x) .x))) (.n ⟨7201339,3,[57610708],495⟩ (.n ⟨7072157,16,[],6152962681⟩ (.n ⟨7070143,7,[],0⟩ (.n ⟨7068151,5,[56545207,226180831],0⟩ .x .x) (.n ⟨7071481,2,[],0⟩ .x .x)) (.n ⟨7168769,2,[],0⟩ (.n ⟨7072581,3,[],0⟩ .x .x) .x)) (.n ⟨7303001,5,[],1601⟩ (.n ⟨7235751,13,[115772015,926176125,1852352255,14818818047,29637636094],14238045⟩ (.n ⟨7232437,4,[],489⟩ .x .x) (.n ⟨7278497,7,[],0⟩ .x .x)) (.n ⟨7311331,7,[],201659203915⟩ (.n ⟨7305343,8,[],0⟩ .x .x) .x))))
theorem t221ok : t221.valid = true := by decide +kernel
def t222 : RowTree := (.n ⟨7532023,22,[3856395775],1405⟩ (.n ⟨7429237,12,[],28141⟩ (.n ⟨7419583,10,[237426654],355⟩ (.n ⟨7359119,10,[],60249⟩ (.n ⟨7313407,7,[58507254],0⟩ .x .x) (.n ⟨7374127,9,[],60373⟩ .x .x)) (.n ⟨7424773,18,[],601⟩ (.n ⟨7419967,9,[15196092414],0⟩ .x .x) .x)) (.n ⟨7469887,10,[59759095],0⟩ (.n ⟨7430893,9,[],0⟩ (.n ⟨7430287,8,[],0⟩ .x .x) (.n ⟨7446631,6,[59573044,953168767],0⟩ .x .x)) (.n ⟨7528601,16,[],2943⟩ (.n ⟨7471047,6,[956294014],24943⟩ .x .x) .x))) (.n ⟨7662553,8,[],0⟩ (.n ⟨7601219,6,[],0⟩ (.n ⟨7592441,8,[121479055],0⟩ (.n ⟨7544791,10,[241433308],1755391951⟩ .x .x) (.n ⟨7593361,9,[15551203327],12567539⟩ .x .x)) (.n ⟨7661683,22,[3922781694],79177⟩ (.n ⟨7652033,4,[],0⟩ .x .x) .x)) (.n ⟨7746217,19,[],4443⟩ (.n ⟨7733189,18,[],767⟩ (.n ⟨7724071,10,[],993443613623153⟩ .x .x) (.n ⟨7736233,9,[],0⟩ .x .x)) (.n ⟨7827859,1,[],0⟩ (.n ⟨7827469,3,[62619751],0⟩ .x .x) .x))))
theorem t222ok : t222.valid = true := by decide +kernel
def t220 : RowTree := .n ⟨7313167,10,[],0⟩ t221 t222
theorem t220ok : t220.valid = true := by
  change (_ && t221.valid && t222.valid) = true
  rw [t221ok,t222ok]
  decide +kernel
def t224 : RowTree := (.n ⟨8015641,4,[],0⟩ (.n ⟨7995331,22,[1023402364],162500335756570444255⟩ (.n ⟨7928863,15,[],241⟩ (.n ⟨7881871,3,[],5831⟩ (.n ⟨7838779,6,[250840924],0⟩ .x .x) (.n ⟨7927873,5,[],0⟩ .x .x)) (.n ⟨7956677,1,[],0⟩ (.n ⟨7953247,6,[63625975,1018015615],0⟩ .x .x) (.n ⟨7977547,17,[],0⟩ .x .x))) (.n ⟨8009881,5,[64079047,256316190],0⟩ (.n ⟨8002147,2,[],0⟩ (.n ⟨7995391,25,[63963124,1023410044,65498243068,16767550226430,67070200905727],274076353771⟩ .x .x) (.n ⟨8009689,4,[],0⟩ .x .x)) (.n ⟨8015197,4,[64121575],0⟩ (.n ⟨8010397,4,[],2021⟩ .x .x) .x))) (.n ⟨8038783,5,[],0⟩ (.n ⟨8029003,15,[1052377481215],5580606643663941⟩ (.n ⟨8017951,10,[16420763647],0⟩ (.n ⟨8017307,17,[128276908,525422231548],485⟩ .x .x) (.n ⟨8026367,4,[],3019⟩ .x .x)) (.n ⟨8037943,18,[65846829054],189505⟩ (.n ⟨8033953,10,[],0⟩ .x .x) .x)) (.n ⟨8063767,2,[],0⟩ (.n ⟨8062637,3,[],0⟩ (.n ⟨8059801,15,[],835826920262353255⟩ .x .x) (.n ⟨8062849,19,[258011164,16512714750,4227254976511],9848389⟩ .x .x)) (.n ⟨8092201,6,[],758628801⟩ (.n ⟨8064757,11,[],0⟩ .x .x) .x))))
theorem t224ok : t224.valid = true := by decide +kernel
def t225 : RowTree := (.n ⟨8252557,6,[],751⟩ (.n ⟨8182961,1,[],0⟩ (.n ⟨8126431,18,[65011447,260045790,1040183164,1065147564030,4260590256127],193547587663⟩ (.n ⟨8125441,19,[],633⟩ (.n ⟨8123383,26,[],0⟩ .x .x) (.n ⟨8126401,18,[65011207],4226863792684367⟩ .x .x)) (.n ⟨8151403,5,[],0⟩ (.n ⟨8149943,4,[130399087],0⟩ .x .x) .x)) (.n ⟨8202379,9,[65619030],341⟩ (.n ⟨8197541,7,[],0⟩ (.n ⟨8183921,7,[130942735],0⟩ .x .x) (.n ⟨8197543,6,[],0⟩ .x .x)) (.n ⟨8223449,6,[526300735],0⟩ (.n ⟨8214397,3,[],0⟩ .x .x) .x))) (.n ⟨8279533,6,[],4065⟩ (.n ⟨8262403,15,[],3203297⟩ (.n ⟨8254111,8,[264131551],41183⟩ (.n ⟨8252977,10,[],81478121⟩ .x .x) (.n ⟨8257159,11,[1056916348,4227665404,67642646527],1217⟩ .x .x)) (.n ⟨8267089,7,[264546847,1058187388,4232749567],0⟩ (.n ⟨8265391,5,[],0⟩ .x .x) .x)) (.n ⟨8318473,24,[],194194205998795729⟩ (.n ⟨8300567,1,[],0⟩ (.n ⟨8284537,10,[66276294,16966731774],0⟩ .x .x) (.n ⟨8302127,6,[],2633⟩ .x .x)) (.n ⟨8329567,11,[1066184574],0⟩ (.n ⟨8321353,11,[],1015⟩ .x .x) .x))))
theorem t225ok : t225.valid = true := by decide +kernel
def t223 : RowTree := .n ⟨8117281,24,[4255793020924],710332649⟩ t224 t225
theorem t223ok : t223.valid = true := by
  change (_ && t224.valid && t225.valid) = true
  rw [t224ok,t225ok]
  decide +kernel
def t219 : RowTree := .n ⟨7838773,6,[],0⟩ t220 t223
theorem t219ok : t219.valid = true := by
  change (_ && t220.valid && t223.valid) = true
  rw [t220ok,t223ok]
  decide +kernel
def t211 : RowTree := .n ⟨6962521,3,[],1991⟩ t212 t219
theorem t211ok : t211.valid = true := by
  change (_ && t212.valid && t219.valid) = true
  rw [t212ok,t219ok]
  decide +kernel
def t195 : RowTree := .n ⟨5767157,18,[5905568764],869679744565589⟩ t196 t211
theorem t195ok : t195.valid = true := by
  change (_ && t196.valid && t211.valid) = true
  rw [t196ok,t211ok]
  decide +kernel
def t230 : RowTree := (.n ⟨8426581,18,[269650590],9651063⟩ (.n ⟨8381069,8,[],0⟩ (.n ⟨8349011,12,[133584174,2137346815],77055⟩ (.n ⟨8348021,6,[],627⟩ (.n ⟨8337583,1,[],0⟩ .x .x) (.n ⟨8348351,3,[],0⟩ .x .x)) (.n ⟨8355583,23,[],4505944447⟩ (.n ⟨8349043,22,[],1051047604082736199⟩ .x .x) (.n ⟨8360791,5,[],237⟩ .x .x))) (.n ⟨8418271,13,[],984631517⟩ (.n ⟨8395081,6,[268642590],0⟩ (.n ⟨8381173,1,[],0⟩ .x .x) (.n ⟨8404351,5,[],0⟩ .x .x)) (.n ⟨8425093,17,[269602974,4313647614],999⟩ (.n ⟨8421463,18,[],0⟩ .x .x) .x))) (.n ⟨8538337,1,[],241⟩ (.n ⟨8461303,7,[270761695],0⟩ (.n ⟨8459263,5,[],0⟩ (.n ⟨8454143,7,[135266287],0⟩ .x .x) (.n ⟨8461183,13,[],3854405⟩ .x .x)) (.n ⟨8470517,10,[135528268,542113087],0⟩ (.n ⟨8468977,6,[67751815,1084029054],0⟩ .x .x) .x)) (.n ⟨8605567,12,[1101512574],7403⟩ (.n ⟨8560813,6,[],343⟩ (.n ⟨8551037,15,[547266364,35025047548],126647050289483⟩ .x .x) (.n ⟨8605543,16,[4406038015,1127945732094],349⟩ .x .x)) (.n ⟨8609791,19,[18056040415231],4358525582528119⟩ (.n ⟨8608741,6,[],0⟩ .x .x) .x))))
theorem t230ok : t230.valid = true := by decide +kernel
def t231 : RowTree := (.n ⟨8911597,11,[],3143⟩ (.n ⟨8711413,18,[],0⟩ (.n ⟨8650741,4,[],751⟩ (.n ⟨8640979,5,[],591⟩ (.n ⟨8618357,16,[137893708,8825197564],6399672933⟩ .x .x) (.n ⟨8648981,12,[2214139134],0⟩ .x .x)) (.n ⟨8660587,1,[69284694],0⟩ (.n ⟨8658523,1,[],0⟩ .x .x) (.n ⟨8710897,4,[],229⟩ .x .x))) (.n ⟨8835667,7,[],5617⟩ (.n ⟨8727757,8,[],231⟩ (.n ⟨8724313,6,[],0⟩ .x .x) (.n ⟨8794141,7,[],0⟩ .x .x)) (.n ⟨8910217,10,[71281734,1140507775],0⟩ (.n ⟨8910151,5,[285124831],44767⟩ .x .x) .x))) (.n ⟨8930827,7,[1143145854],0⟩ (.n ⟨8920901,5,[],0⟩ (.n ⟨8914037,3,[],0⟩ (.n ⟨8913871,7,[71310964],229⟩ .x .x) (.n ⟨8920109,3,[],0⟩ .x .x)) (.n ⟨8927203,7,[],763⟩ (.n ⟨8927171,6,[],0⟩ .x .x) .x)) (.n ⟨8991457,8,[1150906495],0⟩ (.n ⟨8971523,1,[],0⟩ (.n ⟨8930941,10,[],5203⟩ .x .x) (.n ⟨8981291,16,[],737⟩ .x .x)) (.n ⟨9059551,16,[1159622524,1187453468670],5718347⟩ (.n ⟨9029467,13,[1155771774,18492348415],0⟩ .x .x) .x))))
theorem t231ok : t231.valid = true := by decide +kernel
def t229 : RowTree := .n ⟨8617631,6,[137882094],0⟩ t230 t231
theorem t229ok : t229.valid = true := by
  change (_ && t230.valid && t231.valid) = true
  rw [t230ok,t231ok]
  decide +kernel
def t233 : RowTree := (.n ⟨9239899,4,[295676767],0⟩ (.n ⟨9101023,15,[],2647⟩ (.n ⟨9085453,14,[],0⟩ (.n ⟨9081643,8,[],26433⟩ (.n ⟨9070549,21,[290257567,1161030270,1188894998527],16503339809087543113⟩ .x .x) (.n ⟨9084007,11,[72672054,18604046334],0⟩ .x .x)) (.n ⟨9087091,13,[72696727,290786910,74441449468,297765797887],36783859⟩ (.n ⟨9086977,15,[1163133054],0⟩ .x .x) (.n ⟨9087103,10,[],0⟩ .x .x))) (.n ⟨9156979,12,[1172093308],9557355⟩ (.n ⟨9149347,4,[],0⟩ (.n ⟨9114487,14,[1166654335,18666469375],0⟩ .x .x) (.n ⟨9151489,11,[18742249468],0⟩ .x .x)) (.n ⟨9187561,3,[294001951],0⟩ (.n ⟨9167749,1,[73341991],0⟩ .x .x) .x))) (.n ⟨9369931,5,[],0⟩ (.n ⟨9352183,20,[19612949282814],75317981⟩ (.n ⟨9281491,19,[],1974551504145763⟩ (.n ⟨9280403,10,[593945790,2375783164,38012530687],0⟩ .x .x) (.n ⟨9339643,8,[],8012141⟩ .x .x)) (.n ⟨9369919,2,[],2001⟩ (.n ⟨9353551,8,[],0⟩ .x .x) .x)) (.n ⟨9430111,6,[75440887],0⟩ (.n ⟨9425281,8,[],169925756381⟩ (.n ⟨9370493,1,[],0⟩ .x .x) (.n ⟨9430051,6,[],3067⟩ .x .x)) (.n ⟨9438103,4,[302019295],0⟩ (.n ⟨9432061,12,[75456487,301825951,19316860927],0⟩ .x .x) .x))))
theorem t233ok : t233.valid = true := by decide +kernel
def t234 : RowTree := (.n ⟨9611617,5,[76892935,1230286975],0⟩ (.n ⟨9549949,5,[76399588],0⟩ (.n ⟨9473449,18,[75787591,77606494207],7235814128203⟩ (.n ⟨9459001,8,[75672007,302688031],0⟩ (.n ⟨9458881,7,[],133482955083⟩ .x .x) (.n ⟨9459487,8,[75675894],0⟩ .x .x)) (.n ⟨9521213,1,[],0⟩ (.n ⟨9492991,16,[1244265316350],887⟩ .x .x) .x)) (.n ⟨9572371,3,[],0⟩ (.n ⟨9553471,11,[1222844287],0⟩ (.n ⟨9551131,8,[],7422973⟩ .x .x) (.n ⟨9568183,14,[],1558210299⟩ .x .x)) (.n ⟨9605041,10,[307361310],2511⟩ (.n ⟨9574051,6,[],341⟩ .x .x) .x))) (.n ⟨9650023,6,[],331⟩ (.n ⟨9623161,13,[307941150,4927058428,315331739644],3951715⟩ (.n ⟨9621943,8,[],467⟩ (.n ⟨9615451,17,[307694431,78769774590,315079098367],15546296907⟩ .x .x) (.n ⟨9622729,9,[],47432277⟩ .x .x)) (.n ⟨9640447,4,[],449⟩ (.n ⟨9623167,18,[315331936254],7457259⟩ .x .x) .x)) (.n ⟨9693631,7,[77549047],11400319549935⟩ (.n ⟨9690301,19,[77522404,20322034122748],924994017720945881455527674097⟩ (.n ⟨9688003,10,[310016095,4960257534],0⟩ .x .x) (.n ⟨9691933,1,[],0⟩ .x .x)) (.n ⟨9718993,18,[],68459152091⟩ (.n ⟨9698107,14,[77584854,1241357695],5371⟩ .x .x) .x))))
theorem t234ok : t234.valid = true := by decide +kernel
def t232 : RowTree := .n ⟨9441547,20,[],0⟩ t233 t234
theorem t232ok : t232.valid = true := by
  change (_ && t233.valid && t234.valid) = true
  rw [t233ok,t234ok]
  decide +kernel
def t228 : RowTree := .n ⟨9068641,2,[72549124],0⟩ t229 t232
theorem t228ok : t228.valid = true := by
  change (_ && t229.valid && t232.valid) = true
  rw [t229ok,t232ok]
  decide +kernel
def t237 : RowTree := (.n ⟨9837391,1,[],0⟩ (.n ⟨9772141,6,[],28511⟩ (.n ⟨9736963,8,[],373⟩ (.n ⟨9724803,2,[],0⟩ (.n ⟨9724751,4,[],0⟩ .x .x) (.n ⟨9724903,1,[],0⟩ .x .x)) (.n ⟨9771163,12,[312677215],365⟩ (.n ⟨9751201,10,[78009607,4992614910,19970459647],507⟩ .x .x) (.n ⟨9771703,17,[80049790975,1280796655615],0⟩ .x .x))) (.n ⟨9813589,19,[],3883487⟩ (.n ⟨9776083,9,[5005354494],0⟩ (.n ⟨9775303,5,[],0⟩ .x .x) (.n ⟨9811849,10,[],7663⟩ .x .x)) (.n ⟨9823831,3,[314362588],0⟩ (.n ⟨9817351,18,[5026483711],705384740120546669⟩ .x .x) .x))) (.n ⟨9897343,9,[],0⟩ (.n ⟨9854311,1,[78834484],0⟩ (.n ⟨9848017,22,[1260546175,5163197136895],29553⟩ (.n ⟨9846013,14,[5041158654],331⟩ .x .x) (.n ⟨9848647,12,[],66110579⟩ .x .x)) (.n ⟨9889589,3,[],0⟩ (.n ⟨9859231,19,[1261981567,80766820348],77121⟩ .x .x) .x)) (.n ⟨9928843,16,[],0⟩ (.n ⟨9924601,10,[],64611⟩ (.n ⟨9914321,19,[],113016567294710867⟩ .x .x) (.n ⟨9926447,8,[635292607],4195⟩ .x .x)) (.n ⟨9935683,27,[317941855,5087069694],6629264807405⟩ (.n ⟨9929401,15,[317740830,20335413244,1301466447870],21168071567811307⟩ .x .x) .x))))
theorem t237ok : t237.valid = true := by decide +kernel
def t238 : RowTree := (.n ⟨10034413,8,[],255⟩ (.n ⟨9973273,6,[],497⟩ (.n ⟨9960217,14,[],341⟩ (.n ⟨9943873,22,[5091262974],113083266842865⟩ (.n ⟨9943267,11,[79546134,1272738174,20363810814],0⟩ .x .x) (.n ⟨9960199,15,[20398487551],1587572807⟩ .x .x)) (.n ⟨9972733,7,[],0⟩ (.n ⟨9961453,12,[5100263934,81604222975],0⟩ .x .x) .x)) (.n ⟨10008791,5,[],0⟩ (.n ⟨9993757,2,[],0⟩ (.n ⟨9989641,6,[1278674044],0⟩ .x .x) (.n ⟨9995647,6,[],0⟩ .x .x)) (.n ⟨10031969,14,[],371⟩ (.n ⟨10010611,25,[20501731324],61360194385⟩ .x .x) .x))) (.n ⟨10098943,16,[],763⟩ (.n ⟨10074343,18,[],3487081⟩ (.n ⟨10041691,7,[5141345790],31225⟩ (.n ⟨10039277,1,[],0⟩ .x .x) (.n ⟨10071811,6,[80574484],0⟩ .x .x)) (.n ⟨10098841,15,[],5295557⟩ (.n ⟨10090873,19,[5166526974,21162094493694],2037⟩ .x .x) .x)) (.n ⟨10151881,7,[],489⟩ (.n ⟨10110943,16,[5176802815,82828845055],0⟩ (.n ⟨10105771,13,[20696619004],47987⟩ .x .x) (.n ⟨10144213,7,[],373⟩ .x .x)) (.n ⟨10172191,20,[5333157675004],3890965231747415⟩ (.n ⟨10168831,6,[],0⟩ .x .x) .x))))
theorem t238ok : t238.valid = true := by decide +kernel
def t236 : RowTree := .n ⟨9942703,4,[],0⟩ t237 t238
theorem t236ok : t236.valid = true := by
  change (_ && t237.valid && t238.valid) = true
  rw [t237ok,t238ok]
  decide +kernel
def t240 : RowTree := (.n ⟨10386671,6,[],331⟩ (.n ⟨10233047,10,[],1735975846849⟩ (.n ⟨10216007,3,[],6981⟩ (.n ⟨10185331,19,[325930588],515720395⟩ (.n ⟨10184473,5,[],1879⟩ .x .x) (.n ⟨10215809,5,[],0⟩ .x .x)) (.n ⟨10218133,7,[],373⟩ (.n ⟨10217469,4,[],1995⟩ .x .x) (.n ⟨10221523,4,[],0⟩ .x .x))) (.n ⟨10354609,16,[82836870,1325389950],249281401413829⟩ (.n ⟨10308463,3,[],29639⟩ (.n ⟨10296191,18,[],81237⟩ .x .x) (.n ⟨10336411,24,[346832400023550],448250111⟩ .x .x)) (.n ⟨10378171,7,[332101468,5313623550],0⟩ (.n ⟨10377517,6,[],1653⟩ .x .x) .x))) (.n ⟨10726481,11,[],2557⟩ (.n ⟨10654411,11,[87280934910],280135915198019⟩ (.n ⟨10471423,13,[335085534],0⟩ (.n ⟨10398217,10,[21295548414],0⟩ .x .x) (.n ⟨10642727,6,[],0⟩ .x .x)) (.n ⟨10674439,2,[],0⟩ (.n ⟨10672873,1,[],0⟩ .x .x) .x)) (.n ⟨10750883,4,[172014127],0⟩ (.n ⟨10738261,9,[21991958524],0⟩ (.n ⟨10736353,18,[87952203775],7879⟩ .x .x) (.n ⟨10738303,11,[],0⟩ .x .x)) (.n ⟨10873909,7,[],0⟩ (.n ⟨10869367,6,[],0⟩ .x .x) .x))))
theorem t240ok : t240.valid = true := by decide +kernel
def t241 : RowTree := (.n ⟨11173711,10,[],0⟩ (.n ⟨11085007,17,[88680055,22702094334,363233509375],0⟩ (.n ⟨11048497,2,[88387974],0⟩ (.n ⟨10987903,10,[5625806334],0⟩ (.n ⟨10919893,2,[],0⟩ .x .x) (.n ⟨10991651,9,[175866415],343⟩ .x .x)) (.n ⟨11074019,11,[708737215],3809⟩ (.n ⟨11052173,7,[2829356284],0⟩ .x .x) .x)) (.n ⟨11103851,9,[2842585854],1015⟩ (.n ⟨11088673,8,[],969⟩ (.n ⟨11085787,9,[22703691775],0⟩ .x .x) (.n ⟨11090113,2,[],0⟩ .x .x)) (.n ⟨11169653,8,[178714447,714857790,2859431167],0⟩ (.n ⟨11112103,9,[],3791⟩ .x .x) .x))) (.n ⟨11270773,21,[360664734,92330172415],552035⟩ (.n ⟨11193631,3,[],0⟩ (.n ⟨11184127,18,[89473015],1839305111767⟩ (.n ⟨11181277,9,[],485⟩ .x .x) (.n ⟨11191891,4,[],0⟩ .x .x)) (.n ⟨11199283,10,[],0⟩ (.n ⟨11193673,7,[],0⟩ .x .x) .x)) (.n ⟨11384281,4,[],7643⟩ (.n ⟨11303497,7,[90427975],0⟩ (.n ⟨11286871,11,[92462047231],6869⟩ .x .x) (.n ⟨11370557,7,[727715647],0⟩ .x .x)) (.n ⟨11385307,6,[],2931⟩ (.n ⟨11384419,2,[],0⟩ .x .x) .x))))
theorem t241ok : t241.valid = true := by decide +kernel
def t239 : RowTree := .n ⟨10897687,19,[87181494,1394903934],81414371⟩ t240 t241
theorem t239ok : t239.valid = true := by
  change (_ && t240.valid && t241.valid) = true
  rw [t240ok,t241ok]
  decide +kernel
def t235 : RowTree := .n ⟨10179223,1,[],0⟩ t236 t239
theorem t235ok : t235.valid = true := by
  change (_ && t236.valid && t239.valid) = true
  rw [t236ok,t239ok]
  decide +kernel
def t227 : RowTree := .n ⟨9723117,1,[],0⟩ t228 t235
theorem t227ok : t227.valid = true := by
  change (_ && t228.valid && t235.valid) = true
  rw [t228ok,t235ok]
  decide +kernel
def t245 : RowTree := (.n ⟨11922733,8,[],3963⟩ (.n ⟨11720857,11,[1500269694],6781⟩ (.n ⟨11635243,5,[],0⟩ (.n ⟨11532917,15,[184526668],73893577507045⟩ (.n ⟨11442827,11,[2929363708],0⟩ .x .x) (.n ⟨11534303,22,[184548844],15495985578611⟩ .x .x)) (.n ⟨11645519,8,[],3047⟩ (.n ⟨11635867,6,[],7389⟩ .x .x) (.n ⟨11702833,4,[],0⟩ .x .x))) (.n ⟨11754691,5,[],2369⟩ (.n ⟨11752421,4,[],0⟩ (.n ⟨11737169,9,[751178814],0⟩ .x .x) (.n ⟨11753131,3,[],3283⟩ .x .x)) (.n ⟨11922247,15,[],591⟩ (.n ⟨11847907,11,[1516532095],0⟩ .x .x) .x))) (.n ⟨11986941,4,[191791055],0⟩ (.n ⟨11961473,1,[],0⟩ (.n ⟨11935697,1,[],0⟩ (.n ⟨11931223,21,[],5980737⟩ .x .x) (.n ⟨11942071,9,[6114340348],4075⟩ .x .x)) (.n ⟨11984993,9,[],3752773⟩ (.n ⟨11966077,20,[6273670578175],0⟩ .x .x) .x)) (.n ⟨12136237,5,[1553438334],0⟩ (.n ⟨12055627,4,[],0⟩ (.n ⟨12053273,4,[771409470],0⟩ .x .x) (.n ⟨12057257,12,[],26563⟩ .x .x)) (.n ⟨12142987,2,[97143894],0⟩ (.n ⟨12138487,7,[1553726334],0⟩ .x .x) .x))))
theorem t245ok : t245.valid = true := by decide +kernel
def t246 : RowTree := (.n ⟨12354191,10,[50602766335],0⟩ (.n ⟨12229057,3,[],8033⟩ (.n ⟨12145423,5,[],0⟩ (.n ⟨12144031,17,[24870975484,99483901951],1159380582773⟩ (.n ⟨12144007,8,[97152055],1145⟩ .x .x) (.n ⟨12144421,2,[],0⟩ .x .x)) (.n ⟨12225529,9,[],0⟩ (.n ⟨12145787,10,[777330364],961⟩ .x .x) .x)) (.n ⟨12239539,11,[],436191729⟩ (.n ⟨12234053,9,[],77316685⟩ (.n ⟨12229501,1,[],0⟩ .x .x) (.n ⟨12234899,11,[],349⟩ .x .x)) (.n ⟨12319217,17,[12614878207],1094425396447⟩ (.n ⟨12302131,11,[],96401446251⟩ .x .x) .x))) (.n ⟨12437083,10,[],0⟩ (.n ⟨12392689,3,[],0⟩ (.n ⟨12357311,5,[197716974],0⟩ (.n ⟨12355699,3,[],0⟩ .x .x) (.n ⟨12358243,2,[],0⟩ .x .x)) (.n ⟨12436729,10,[],326765494727⟩ (.n ⟨12430591,18,[25457850367],15942005⟩ .x .x) .x)) (.n ⟨12535807,33,[25673332735],0⟩ (.n ⟨12474893,7,[],0⟩ (.n ⟨12451969,14,[398463007,408026120190],3753689⟩ .x .x) (.n ⟨12534271,19,[410722992124,6571567874044],272518039537⟩ .x .x)) (.n ⟨12582813,12,[6442400255,12884800511],165284927761896920403⟩ (.n ⟨12540421,9,[401293471],111333⟩ .x .x) .x))))
theorem t246ok : t246.valid = true := by decide +kernel
def t244 : RowTree := .n ⟨12143041,4,[],0⟩ t245 t246
theorem t244ok : t244.valid = true := by
  change (_ && t245.valid && t246.valid) = true
  rw [t245ok,t246ok]
  decide +kernel
def t248 : RowTree := (.n ⟨12963271,4,[103706167,414824668],0⟩ (.n ⟨12864211,9,[],51495397⟩ (.n ⟨12840241,11,[102721927,6574203390],0⟩ (.n ⟨12756769,17,[1632866428],29039221784899⟩ (.n ⟨12750739,10,[6528378367],0⟩ .x .x) (.n ⟨12824809,10,[410393887],0⟩ .x .x)) (.n ⟨12845383,9,[],0⟩ (.n ⟨12844561,15,[1683562299391],21689757069197547⟩ .x .x) (.n ⟨12855967,18,[6740229226494],513688037⟩ .x .x))) (.n ⟨12891007,14,[422412517374],0⟩ (.n ⟨12867583,5,[],0⟩ (.n ⟨12867523,14,[],331⟩ .x .x) (.n ⟨12890881,13,[412508188,26400524287],10438851⟩ .x .x)) (.n ⟨12920597,10,[206729548],95437⟩ (.n ⟨12917591,18,[206681454],597⟩ .x .x) .x))) (.n ⟨13031881,5,[],0⟩ (.n ⟨12990133,5,[],0⟩ (.n ⟨12965863,24,[],33478353⟩ (.n ⟨12965047,10,[],89637237⟩ .x .x) (.n ⟨12984703,8,[],0⟩ .x .x)) (.n ⟨13028863,18,[106732445694],1907⟩ (.n ⟨13026827,2,[],0⟩ .x .x) .x)) (.n ⟨13095067,10,[26818697214],0⟩ (.n ⟨13075129,5,[],29275⟩ (.n ⟨13064353,10,[6688948734],0⟩ .x .x) (.n ⟨13087477,5,[],0⟩ .x .x)) (.n ⟨13192579,5,[],0⟩ (.n ⟨13097383,15,[6705860095,107293761534,1716700184575],8021⟩ .x .x) .x))))
theorem t248ok : t248.valid = true := by decide +kernel
def t249 : RowTree := (.n ⟨13390537,9,[],879⟩ (.n ⟨13337869,9,[1707247230],25811⟩ (.n ⟨13321537,13,[],0⟩ (.n ⟨13222913,6,[],2925⟩ (.n ⟨13202143,14,[],0⟩ .x .x) (.n ⟨13253143,10,[6785609215],0⟩ .x .x)) (.n ⟨13322431,5,[],255⟩ (.n ⟨13322389,5,[106579108],0⟩ .x .x) .x)) (.n ⟨13380439,6,[],0⟩ (.n ⟨13363711,5,[],0⟩ (.n ⟨13346671,11,[106773367,427093468],231⟩ .x .x) (.n ⟨13379069,9,[],0⟩ .x .x)) (.n ⟨13389713,4,[],789594561⟩ (.n ⟨13383277,7,[],0⟩ .x .x) .x))) (.n ⟨13500313,16,[110594564094],0⟩ (.n ⟨13443649,4,[],255⟩ (.n ⟨13394431,16,[],0⟩ (.n ⟨13393927,18,[1714422655],92025⟩ .x .x) (.n ⟨13439743,8,[],0⟩ .x .x)) (.n ⟨13481563,20,[],229⟩ (.n ⟨13465579,5,[1723594111],0⟩ .x .x) .x)) (.n ⟨13536703,8,[],6079951⟩ (.n ⟨13523341,18,[108186727],68561543617771⟩ (.n ⟨13520383,17,[432652254],0⟩ .x .x) (.n ⟨13535881,6,[],0⟩ .x .x)) (.n ⟨13559663,2,[],999⟩ (.n ⟨13557169,10,[],0⟩ .x .x) .x))))
theorem t249ok : t249.valid = true := by decide +kernel
def t247 : RowTree := .n ⟨13200499,18,[422415964],11251315789⟩ t248 t249
theorem t247ok : t247.valid = true := by
  change (_ && t248.valid && t249.valid) = true
  rw [t248ok,t249ok]
  decide +kernel
def t243 : RowTree := .n ⟨12740407,3,[101923254],0⟩ t244 t247
theorem t243ok : t243.valid = true := by
  change (_ && t244.valid && t247.valid) = true
  rw [t244ok,t247ok]
  decide +kernel
def t252 : RowTree := (.n ⟨13674217,11,[],0⟩ (.n ⟨13658219,4,[],627⟩ (.n ⟨13621633,18,[435892255],0⟩ (.n ⟨13615613,16,[217849804,3485596924,223078203390],81361⟩ (.n ⟨13603997,7,[],591⟩ .x .x) (.n ⟨13618039,5,[1743108988],0⟩ .x .x)) (.n ⟨13631383,18,[6979268095],1351⟩ (.n ⟨13629811,27,[436153948,27913852924,111655411708,28583785398270],800596476012586923644595560295⟩ .x .x) (.n ⟨13631449,29,[1744825468,1786701283324],8995716864842749758167⟩ .x .x))) (.n ⟨13668883,7,[437404254],0⟩ (.n ⟨13663949,10,[13991883775],715⟩ (.n ⟨13663231,31,[28653872218111,117366260605386748],14436910485253081⟩ .x .x) (.n ⟨13666241,5,[],2775⟩ .x .x)) (.n ⟨13673197,4,[109385575],0⟩ (.n ⟨13671523,9,[],26617⟩ .x .x) .x))) (.n ⟨13779511,14,[112881754111],0⟩ (.n ⟨13731301,10,[],14671051579436025721⟩ (.n ⟨13684879,1,[],5345⟩ (.n ⟨13674301,10,[],63666409681⟩ .x .x) (.n ⟨13697023,7,[438304735],0⟩ .x .x)) (.n ⟨13774009,24,[1763073148,1805386907644],25816241072365⟩ (.n ⟨13749619,4,[],41961⟩ .x .x) .x)) (.n ⟨13864327,7,[110914615],5351⟩ (.n ⟨13792327,14,[],5250793827⟩ (.n ⟨13782007,22,[1764096895],5441⟩ .x .x) (.n ⟨13826041,8,[442433311,1769733244],25935⟩ .x .x)) (.n ⟨13955033,4,[223280524],0⟩ (.n ⟨13866367,5,[],849⟩ .x .x) .x))))
theorem t252ok : t252.valid = true := by decide +kernel
def t253 : RowTree := (.n ⟨14145857,8,[905334844],0⟩ (.n ⟨14054599,6,[],455⟩ (.n ⟨13984021,5,[],0⟩ (.n ⟨13982837,3,[],0⟩ (.n ⟨13975841,16,[],16729281⟩ .x .x) (.n ⟨13984009,18,[447488284],61425⟩ .x .x)) (.n ⟨14049041,3,[224784655],0⟩ (.n ⟨14003561,5,[],0⟩ .x .x) .x)) (.n ⟨14140337,1,[],0⟩ (.n ⟨14055173,7,[],425608923⟩ (.n ⟨14054611,5,[449747551],0⟩ .x .x) (.n ⟨14134201,1,[],0⟩ .x .x)) (.n ⟨14144539,7,[452625244],3437⟩ (.n ⟨14141767,16,[],613⟩ .x .x) .x))) (.n ⟨14305591,14,[7324462590,468765605887],962038803186035⟩ (.n ⟨14193901,4,[],0⟩ (.n ⟨14166157,11,[],3271⟩ (.n ⟨14165897,10,[226654348,3626469630],0⟩ .x .x) (.n ⟨14166343,3,[],365⟩ .x .x)) (.n ⟨14304133,3,[],32073⟩ (.n ⟨14296903,12,[457500894,117120229374],323⟩ .x .x) .x)) (.n ⟨14421809,10,[],0⟩ (.n ⟨14384593,2,[],0⟩ (.n ⟨14384497,6,[],0⟩ .x .x) (.n ⟨14403761,6,[230460175],0⟩ .x .x)) (.n ⟨14578601,5,[],0⟩ (.n ⟨14555407,12,[],0⟩ .x .x) .x))))
theorem t253ok : t253.valid = true := by decide +kernel
def t251 : RowTree := .n ⟨13972993,3,[],0⟩ t252 t253
theorem t251ok : t251.valid = true := by
  change (_ && t252.valid && t253.valid) = true
  rw [t252ok,t253ok]
  decide +kernel
def t255 : RowTree := (.n ⟨14946329,18,[3918090469374],5299403⟩ (.n ⟨14859967,7,[],0⟩ (.n ⟨14756257,2,[],0⟩ (.n ⟨14718191,8,[235491054],5741⟩ (.n ⟨14626813,10,[],3545⟩ .x .x) (.n ⟨14741443,1,[],0⟩ .x .x)) (.n ⟨14839927,12,[],278135⟩ (.n ⟨14839711,11,[118717687],9535798621⟩ .x .x) (.n ⟨14848333,14,[475146655],235⟩ .x .x))) (.n ⟨14939773,11,[478072734],0⟩ (.n ⟨14884447,9,[],3265⟩ (.n ⟨14864383,7,[],794676721⟩ .x .x) (.n ⟨14932193,6,[955660350],689993081⟩ .x .x)) (.n ⟨14941183,8,[],507⟩ (.n ⟨14940407,9,[239046508],63305⟩ .x .x) .x))) (.n ⟨15360523,3,[491536734],0⟩ (.n ⟨15317893,4,[],1139⟩ (.n ⟨15204323,11,[],2369⟩ (.n ⟨15202409,11,[15567266814],355⟩ .x .x) (.n ⟨15297571,7,[122380567],837⟩ .x .x)) (.n ⟨15334183,6,[],0⟩ (.n ⟨15330233,5,[],0⟩ .x .x) .x)) (.n ⟨15464549,7,[],0⟩ (.n ⟨15375403,2,[],0⟩ (.n ⟨15374539,8,[491985247],241⟩ .x .x) (.n ⟨15447511,10,[],10273759⟩ .x .x)) (.n ⟨15481393,1,[],0⟩ (.n ⟨15479941,8,[123839524,1981432447,7925729791],0⟩ .x .x) .x))))
theorem t255ok : t255.valid = true := by decide +kernel
def t256 : RowTree := (.n ⟨15990979,11,[],1381⟩ (.n ⟨15867253,14,[8124033534],0⟩ (.n ⟨15763681,9,[504437788],25051857⟩ (.n ⟨15750067,11,[2016008574],0⟩ (.n ⟨15726349,3,[],1099⟩ .x .x) (.n ⟨15758233,7,[],757⟩ .x .x)) (.n ⟨15855673,12,[8118104574],0⟩ (.n ⟨15793427,1,[],0⟩ .x .x) .x)) (.n ⟨15980641,11,[32728352767],2901⟩ (.n ⟨15895193,4,[1017292350],3679⟩ (.n ⟨15879019,9,[],2119⟩ .x .x) (.n ⟨15906493,6,[],0⟩ .x .x)) (.n ⟨15990781,23,[],338349383508444115⟩ (.n ⟨15988771,27,[],8953108710867681⟩ .x .x) .x))) (.n ⟨16029787,6,[],7165⟩ (.n ⟨16023563,11,[],4803⟩ (.n ⟨16020467,13,[1025309887],365⟩ (.n ⟨16004449,1,[],497⟩ .x .x) (.n ⟨16022441,8,[],1253⟩ .x .x)) (.n ⟨16028389,2,[128227110],0⟩ (.n ⟨16025461,1,[],0⟩ .x .x) .x)) (.n ⟨16053187,5,[],455⟩ (.n ⟨16032593,6,[],24819⟩ (.n ⟨16031011,5,[],4051⟩ .x .x) (.n ⟨16039171,10,[],91636207⟩ .x .x)) (.n ⟨16077451,12,[2057913724,131706478590],2931⟩ (.n ⟨16075903,5,[514428894],0⟩ .x .x) .x))))
theorem t256ok : t256.valid = true := by decide +kernel
def t254 : RowTree := .n ⟨15675361,9,[125402887,8025784828],304249⟩ t255 t256
theorem t254ok : t254.valid = true := by
  change (_ && t255.valid && t256.valid) = true
  rw [t255ok,t256ok]
  decide +kernel
def t250 : RowTree := .n ⟨14604553,22,[30627967533054],0⟩ t251 t254
theorem t250ok : t250.valid = true := by
  change (_ && t251.valid && t254.valid) = true
  rw [t251ok,t254ok]
  decide +kernel
def t242 : RowTree := .n ⟨13586581,14,[108692644],114752493499511489⟩ t243 t250
theorem t242ok : t242.valid = true := by
  change (_ && t243.valid && t250.valid) = true
  rw [t243ok,t250ok]
  decide +kernel
def t226 : RowTree := .n ⟨11385343,5,[],0⟩ t227 t242
theorem t226ok : t226.valid = true := by
  change (_ && t227.valid && t242.valid) = true
  rw [t227ok,t242ok]
  decide +kernel
def t194 : RowTree := .n ⟨8334847,19,[],365⟩ t195 t226
theorem t194ok : t194.valid = true := by
  change (_ && t195.valid && t226.valid) = true
  rw [t195ok,t226ok]
  decide +kernel
def t130 : RowTree := .n ⟨4076013,10,[4173837309],0⟩ t131 t194
theorem t130ok : t130.valid = true := by
  change (_ && t131.valid && t194.valid) = true
  rw [t131ok,t194ok]
  decide +kernel
def t2 : RowTree := .n ⟨758719,2,[],0⟩ t3 t130
theorem t2ok : t2.valid = true := by
  change (_ && t3.valid && t130.valid) = true
  rw [t3ok,t130ok]
  decide +kernel
def t264 : RowTree := (.n ⟨16250851,16,[],603⟩ (.n ⟨16159831,17,[517114590,8273833468],5423463⟩ (.n ⟨16127431,9,[516077791,8257244671],0⟩ (.n ⟨16121887,5,[128975095],2635⟩ (.n ⟨16121761,18,[33017366527],63094309237⟩ .x .x) (.n ⟨16123903,7,[],76489⟩ .x .x)) (.n ⟨16146427,14,[],53821811⟩ (.n ⟨16132489,2,[129059908],0⟩ .x .x) (.n ⟨16146521,9,[],30153⟩ .x .x))) (.n ⟨16248703,15,[8319335934],121393535⟩ (.n ⟨16185397,6,[2071730815],0⟩ (.n ⟨16184389,4,[],0⟩ .x .x) (.n ⟨16233571,14,[],0⟩ .x .x)) (.n ⟨16249951,7,[],241⟩ (.n ⟨16248823,16,[],276699⟩ .x .x) .x))) (.n ⟨16308007,9,[],0⟩ (.n ⟨16302793,3,[521689375],0⟩ (.n ⟨16252861,17,[],433252809321⟩ (.n ⟨16252801,14,[],61491822923⟩ .x .x) (.n ⟨16252897,19,[130023175],323⟩ .x .x)) (.n ⟨16304009,1,[],0⟩ (.n ⟨16303933,8,[],0⟩ .x .x) .x)) (.n ⟨16395103,4,[],0⟩ (.n ⟨16377733,2,[],0⟩ (.n ⟨16375647,12,[131005174,16768662525],6115685⟩ .x .x) (.n ⟨16393513,1,[],0⟩ .x .x)) (.n ⟨16405397,6,[1049945407],0⟩ (.n ⟨16404547,15,[131236375],329⟩ .x .x) .x))))
theorem t264ok : t264.valid = true := by decide +kernel
def t265 : RowTree := (.n ⟨16539241,14,[2117022847,8468091388],3660759773⟩ (.n ⟨16487141,2,[],0⟩ (.n ⟨16434487,6,[],601⟩ (.n ⟨16426687,12,[],0⟩ (.n ⟨16409797,3,[],0⟩ .x .x) (.n ⟨16432187,7,[],5607⟩ .x .x)) (.n ⟨16446851,9,[],0⟩ (.n ⟨16437461,3,[262999374],0⟩ .x .x) (.n ⟨16478929,8,[],0⟩ .x .x))) (.n ⟨16530193,6,[],0⟩ (.n ⟨16498849,3,[],485⟩ (.n ⟨16490463,3,[527694815],0⟩ .x .x) (.n ⟨16507591,3,[132060727],241⟩ .x .x)) (.n ⟨16533241,11,[529063708],0⟩ (.n ⟨16530469,6,[528975007],0⟩ .x .x) .x))) (.n ⟨16646017,28,[133168135,34091042815],0⟩ (.n ⟨16566911,2,[],0⟩ (.n ⟨16554011,4,[],3029⟩ (.n ⟨16539463,16,[8468205054],0⟩ .x .x) (.n ⟨16566769,1,[],0⟩ .x .x)) (.n ⟨16575463,2,[],0⟩ (.n ⟨16569073,9,[],8994714101⟩ .x .x) .x)) (.n ⟨16659127,11,[34117892095],0⟩ (.n ⟨16658569,12,[136466997247],26349⟩ (.n ⟨16656727,3,[],0⟩ .x .x) (.n ⟨16659019,20,[2132354431,2183530938364,34936495013887],2626038332868037⟩ .x .x)) (.n ⟨16660351,22,[545926381567],10122482767934557⟩ (.n ⟨16660279,11,[133282230],10272999⟩ .x .x) .x))))
theorem t265ok : t265.valid = true := by decide +kernel
def t263 : RowTree := .n ⟨16405433,2,[],0⟩ t264 t265
theorem t263ok : t263.valid = true := by
  change (_ && t264.valid && t265.valid) = true
  rw [t264ok,t265ok]
  decide +kernel
def t267 : RowTree := (.n ⟨16843573,19,[],3933⟩ (.n ⟨16709369,1,[],0⟩ (.n ⟨16698011,4,[],0⟩ (.n ⟨16696691,8,[267147054],81249⟩ (.n ⟨16688773,18,[],11976933⟩ .x .x) (.n ⟨16696831,6,[534298588],489⟩ .x .x)) (.n ⟨16698077,9,[],507⟩ (.n ⟨16698043,8,[],3067⟩ .x .x) (.n ⟨16699987,14,[],26232829⟩ .x .x))) (.n ⟨16814593,14,[538066975],0⟩ (.n ⟨16734811,5,[],237⟩ (.n ⟨16716121,11,[],7652815⟩ .x .x) (.n ⟨16777183,32,[],141293⟩ .x .x)) (.n ⟨16842751,17,[538968028,2207613059071],46037⟩ (.n ⟨16823287,11,[],28873⟩ .x .x) .x))) (.n ⟨16937953,4,[],235⟩ (.n ⟨16900087,15,[],33112293⟩ (.n ⟨16854217,5,[],0⟩ (.n ⟨16844683,6,[],237⟩ .x .x) (.n ⟨16898033,8,[],9875516005⟩ .x .x)) (.n ⟨16921573,4,[],0⟩ (.n ⟨16908159,5,[],469058113⟩ .x .x) .x)) (.n ⟨17209291,5,[137674324],0⟩ (.n ⟨17121631,5,[],0⟩ (.n ⟨17102063,15,[1120800800764],34961845076339⟩ .x .x) (.n ⟨17170301,6,[],1519⟩ .x .x)) (.n ⟨17234443,5,[],0⟩ (.n ⟨17211391,10,[],5292633⟩ .x .x) .x))))
theorem t267ok : t267.valid = true := by decide +kernel
def t268 : RowTree := (.n ⟨17448583,9,[558354655,8933674495],0⟩ (.n ⟨17297983,5,[553535455],0⟩ (.n ⟨17256271,13,[],16433647⟩ (.n ⟨17239423,16,[],6691468980965⟩ (.n ⟨17235317,11,[275765068,1103060284,17648964604],757⟩ .x .x) (.n ⟨17255341,2,[138042724],0⟩ .x .x)) (.n ⟨17289889,1,[138319111],0⟩ (.n ⟨17256437,7,[],25447⟩ .x .x) .x)) (.n ⟨17421751,2,[],0⟩ (.n ⟨17301471,1,[],365⟩ (.n ⟨17298677,16,[283421523964],7946707⟩ .x .x) (.n ⟨17321131,1,[138569044],0⟩ .x .x)) (.n ⟨17433019,10,[],18661617⟩ (.n ⟨17422567,14,[2230088575,570902675455],583⟩ .x .x) .x))) (.n ⟨17827741,7,[142621924],0⟩ (.n ⟨17820433,5,[],0⟩ (.n ⟨17732569,6,[],62146755⟩ (.n ⟨17553569,1,[],0⟩ .x .x) (.n ⟨17741641,5,[],1561612499⟩ .x .x)) (.n ⟨17827609,4,[],0⟩ (.n ⟨17826941,6,[],2641⟩ .x .x) .x)) (.n ⟨17963857,1,[],1381⟩ (.n ⟨17853967,4,[],235⟩ (.n ⟨17828063,6,[285249004,1140996028],0⟩ .x .x) (.n ⟨17854363,9,[571339615],0⟩ .x .x)) (.n ⟨17982931,8,[143863444],97223⟩ (.n ⟨17982883,6,[],0⟩ .x .x) .x))))
theorem t268ok : t268.valid = true := by decide +kernel
def t266 : RowTree := .n ⟨17235151,4,[],74899019⟩ t267 t268
theorem t266ok : t266.valid = true := by
  change (_ && t267.valid && t268.valid) = true
  rw [t267ok,t268ok]
  decide +kernel
def t262 : RowTree := .n ⟨16664497,18,[2133055614],613⟩ t263 t266
theorem t262ok : t262.valid = true := by
  change (_ && t263.valid && t266.valid) = true
  rw [t263ok,t266ok]
  decide +kernel
def t271 : RowTree := (.n ⟨18417031,7,[],6735⟩ (.n ⟨18297577,10,[37473437694],61679⟩ (.n ⟨18168013,5,[],0⟩ (.n ⟨18165403,8,[],0⟩ (.n ⟨18137887,11,[],0⟩ .x .x) (.n ⟨18167671,14,[],7915⟩ .x .x)) (.n ⟨18174181,9,[],1003⟩ (.n ⟨18170893,11,[],3726669649⟩ .x .x) (.n ⟨18238903,13,[583644894],6367⟩ .x .x))) (.n ⟨18395569,8,[588658207,2354632830,9418531324],4815⟩ (.n ⟨18333547,5,[],0⟩ (.n ⟨18313951,17,[],52403847813499⟩ .x .x) (.n ⟨18344407,7,[],0⟩ .x .x)) (.n ⟨18416981,10,[],12402919⟩ (.n ⟨18416651,13,[],12305151⟩ .x .x) .x))) (.n ⟨18769831,15,[2402538367,38440613887],107154133455317096135⟩ (.n ⟨18732817,4,[],27773⟩ (.n ⟨18563071,26,[594018268,9504292351,38929581473791],0⟩ (.n ⟨18540533,17,[],15042629157867209295⟩ .x .x) (.n ⟨18732031,9,[149856247],0⟩ .x .x)) (.n ⟨18743153,7,[1199561791],2665⟩ (.n ⟨18736691,1,[],0⟩ .x .x) .x)) (.n ⟨18879703,12,[9666407934],359⟩ (.n ⟨18848611,9,[],2150709459501427⟩ (.n ⟨18770371,4,[],46973⟩ .x .x) (.n ⟨18864121,11,[603651868],1285714509⟩ .x .x)) (.n ⟨18918001,8,[],383⟩ (.n ⟨18880793,3,[],975⟩ .x .x) .x))))
theorem t271ok : t271.valid = true := by decide +kernel
def t272 : RowTree := (.n ⟨19218643,2,[],0⟩ (.n ⟨19060147,10,[152481175],44025⟩ (.n ⟨18986881,14,[607580190],14719972317⟩ (.n ⟨18957217,6,[],90705⟩ (.n ⟨18946897,10,[2425202814],0⟩ .x .x) (.n ⟨18957823,9,[],371⟩ .x .x)) (.n ⟨19043161,10,[39000393724],0⟩ (.n ⟨19042379,1,[],0⟩ .x .x) .x)) (.n ⟨19133887,17,[2449137535,39186200575],5882221⟩ (.n ⟨19110697,5,[],0⟩ (.n ⟨19108267,2,[],25699⟩ .x .x) (.n ⟨19127851,12,[],43201⟩ .x .x)) (.n ⟨19211191,4,[],721⟩ (.n ⟨19134103,17,[9796660735],0⟩ .x .x) .x))) (.n ⟨19293037,9,[],0⟩ (.n ⟨19237961,8,[],0⟩ (.n ⟨19234333,8,[],0⟩ (.n ⟨19232263,8,[],633⟩ .x .x) (.n ⟨19235801,9,[307772814],0⟩ .x .x)) (.n ⟨19278463,16,[],0⟩ (.n ⟨19248193,4,[],0⟩ .x .x) .x)) (.n ⟨19375613,14,[],747913713⟩ (.n ⟨19358737,10,[154869894],0⟩ (.n ⟨19347049,3,[],0⟩ .x .x) (.n ⟨19373587,5,[],0⟩ .x .x)) (.n ⟨19387073,10,[4963090687],0⟩ (.n ⟨19380601,6,[],359⟩ .x .x) .x))))
theorem t272ok : t272.valid = true := by decide +kernel
def t270 : RowTree := .n ⟨18931291,10,[],95585⟩ t271 t272
theorem t270ok : t270.valid = true := by
  change (_ && t271.valid && t272.valid) = true
  rw [t271ok,t272ok]
  decide +kernel
def t274 : RowTree := (.n ⟨19647559,2,[],4547⟩ (.n ⟨19473799,6,[],41979⟩ (.n ⟨19396177,7,[2482710654],343⟩ (.n ⟨19388251,8,[155106004,2481696124],2781⟩ (.n ⟨19388239,11,[],11584223080736928851575⟩ .x .x) (.n ⟨19390741,15,[2482014844,39712237564],5816663⟩ .x .x)) (.n ⟨19398619,8,[],0⟩ (.n ⟨19396213,12,[],41843⟩ .x .x) (.n ⟨19437961,4,[622014748],0⟩ .x .x))) (.n ⟨19550743,9,[],1365⟩ (.n ⟨19510681,8,[],1655⟩ (.n ⟨19495943,4,[],455⟩ .x .x) (.n ⟨19544353,19,[160107339774,40987478982654],68671162563⟩ .x .x)) (.n ⟨19646911,7,[],27459⟩ (.n ⟨19574383,10,[10022084094],0⟩ .x .x) .x))) (.n ⟨19791721,8,[2533340287,10133361148],0⟩ (.n ⟨19733641,17,[],326851655789⟩ (.n ⟨19706761,16,[161437786110],527614431⟩ (.n ⟨19649821,2,[],0⟩ .x .x) (.n ⟨19728433,8,[],46163⟩ .x .x)) (.n ⟨19788247,8,[],0⟩ (.n ⟨19764883,8,[632476255],1749⟩ .x .x) .x)) (.n ⟨19856299,14,[158850390,2541606268,10166425087,650651205631],0⟩ (.n ⟨19799071,15,[],4282206193⟩ (.n ⟨19794689,4,[1266860094],0⟩ .x .x) (.n ⟨19805297,15,[316884748,20280624127,1297959944188],0⟩ .x .x)) (.n ⟨19885279,5,[],453⟩ (.n ⟨19870153,13,[],0⟩ .x .x) .x))))
theorem t274ok : t274.valid = true := by decide +kernel
def t275 : RowTree := (.n ⟨20234251,18,[161874007,647496030,41439746047,2652143747070],47351⟩ (.n ⟨20147863,10,[],0⟩ (.n ⟨20078589,8,[10280237565],5601153248379263⟩ (.n ⟨19922887,9,[],867⟩ (.n ⟨19920493,15,[637455775,10199292414],795263⟩ .x .x) (.n ⟨20063959,8,[160511671],371⟩ .x .x)) (.n ⟨20143621,7,[161148967,10313533948],849⟩ (.n ⟨20081401,4,[],0⟩ .x .x) .x)) (.n ⟨20184601,16,[161476804,645907228],0⟩ (.n ⟨20181823,15,[645818334,165329494014],0⟩ (.n ⟨20172343,7,[645514974],59233⟩ .x .x) (.n ⟨20183173,22,[645861535,10333784575],7131⟩ .x .x)) (.n ⟨20221933,15,[],0⟩ (.n ⟨20211529,15,[161692230,41393211390],75005⟩ .x .x) .x))) (.n ⟨20404901,8,[],979⟩ (.n ⟨20338253,5,[325412044],76251⟩ (.n ⟨20276693,4,[324427087],341⟩ (.n ⟨20267549,8,[],1643⟩ .x .x) (.n ⟨20335921,3,[],0⟩ .x .x)) (.n ⟨20369011,10,[162952084],16236773⟩ (.n ⟨20343241,16,[666607321084],12566851⟩ .x .x) .x)) (.n ⟨20428133,9,[326850127],29007⟩ (.n ⟨20416003,3,[653312094],0⟩ (.n ⟨20405779,15,[652984924],190437576374294356315⟩ .x .x) (.n ⟨20417503,17,[],241⟩ .x .x)) (.n ⟨20448223,9,[],5619949⟩ (.n ⟨20443891,13,[10467272190,669905420287],28009⟩ .x .x) .x))))
theorem t275ok : t275.valid = true := by decide +kernel
def t273 : RowTree := .n ⟨19886533,8,[10181904895],0⟩ t274 t275
theorem t273ok : t273.valid = true := by
  change (_ && t274.valid && t275.valid) = true
  rw [t274ok,t275ok]
  decide +kernel
def t269 : RowTree := .n ⟨19387261,9,[],30203⟩ t270 t273
theorem t269ok : t269.valid = true := by
  change (_ && t270.valid && t273.valid) = true
  rw [t270ok,t273ok]
  decide +kernel
def t261 : RowTree := .n ⟨18136291,14,[],3188045727416236818805⟩ t262 t269
theorem t261ok : t261.valid = true := by
  change (_ && t262.valid && t269.valid) = true
  rw [t262ok,t269ok]
  decide +kernel
def t279 : RowTree := (.n ⟨21318601,3,[170548807],0⟩ (.n ⟨20709217,16,[2650779775],0⟩ (.n ⟨20627591,5,[],0⟩ (.n ⟨20578147,10,[42144045055],497⟩ (.n ⟨20565161,8,[],25305⟩ .x .x) (.n ⟨20616409,13,[10555601404,675558490111],8110683⟩ .x .x)) (.n ⟨20706823,8,[],0⟩ (.n ⟨20706769,4,[],0⟩ .x .x) (.n ⟨20707327,10,[],4051⟩ .x .x))) (.n ⟨20790193,7,[],0⟩ (.n ⟨20751533,15,[84998279164,339993116671],12403403⟩ (.n ⟨20750881,2,[],0⟩ .x .x) (.n ⟨20751697,8,[166013574],0⟩ .x .x)) (.n ⟨21269071,2,[],7935⟩ (.n ⟨20793037,3,[],489⟩ .x .x) .x))) (.n ⟨21487573,10,[],0⟩ (.n ⟨21475231,15,[],2261⟩ (.n ⟨21333257,3,[],0⟩ (.n ⟨21318727,4,[],0⟩ .x .x) (.n ⟨21475189,16,[10995296764],1357⟩ .x .x)) (.n ⟨21486463,13,[687566814],45531⟩ (.n ⟨21484993,3,[],0⟩ .x .x) .x)) (.n ⟨21699907,2,[173599255],0⟩ (.n ⟨21667207,8,[173337654],0⟩ (.n ⟨21637117,4,[],0⟩ .x .x) (.n ⟨21669217,7,[],0⟩ .x .x)) (.n ⟨21706291,3,[694601310],0⟩ (.n ⟨21703963,7,[],1643⟩ .x .x) .x))))
theorem t279ok : t279.valid = true := by decide +kernel
def t280 : RowTree := (.n ⟨22148027,10,[354368430,5669894910,90718318590],3285⟩ (.n ⟨21839743,10,[],26829⟩ (.n ⟨21830401,2,[],1783⟩ (.n ⟨21814133,8,[],0⟩ (.n ⟨21795373,8,[697451934],0⟩ .x .x) (.n ⟨21815551,5,[],597⟩ .x .x)) (.n ⟨21835873,5,[],721⟩ (.n ⟨21831583,10,[698610655],0⟩ .x .x) (.n ⟨21837721,8,[174701764],331⟩ .x .x))) (.n ⟨21988051,5,[2814470524],0⟩ (.n ⟨21940853,11,[],0⟩ (.n ⟨21844889,6,[],3395⟩ .x .x) (.n ⟨21986623,12,[11257150974,180114415614],0⟩ .x .x)) (.n ⟨22106513,3,[],0⟩ (.n ⟨22043647,4,[],0⟩ .x .x) .x))) (.n ⟨22220449,6,[2844217468],0⟩ (.n ⟨22199113,4,[710371614],0⟩ (.n ⟨22170013,8,[709440415],0⟩ (.n ⟨22150831,5,[177206644],0⟩ .x .x) (.n ⟨22189409,3,[],0⟩ .x .x)) (.n ⟨22219769,9,[],159169⟩ (.n ⟨22211437,4,[],0⟩ .x .x) .x)) (.n ⟨22339327,8,[178714614],0⟩ (.n ⟨22251253,8,[712040094],0⟩ (.n ⟨22220809,10,[11377054204],0⟩ .x .x) (.n ⟨22325237,8,[],0⟩ .x .x)) (.n ⟨22365691,7,[11451233788],0⟩ (.n ⟨22357549,10,[],8307409⟩ .x .x) .x))))
theorem t280ok : t280.valid = true := by decide +kernel
def t278 : RowTree := .n ⟨21747799,5,[173982391],97637⟩ t279 t280
theorem t278ok : t278.valid = true := by
  change (_ && t279.valid && t280.valid) = true
  rw [t279ok,t280ok]
  decide +kernel
def t282 : RowTree := (.n ⟨22740979,7,[],2121⟩ (.n ⟨22399903,9,[],0⟩ (.n ⟨22395463,11,[],18567673⟩ (.n ⟨22368253,26,[2931851657215],93759096295⟩ (.n ⟨22368223,16,[11452530175,2931847725054],69189873⟩ .x .x) (.n ⟨22381999,11,[716223967,11459583487],131273048413⟩ .x .x)) (.n ⟨22399681,10,[179197447,2867159167],1735⟩ (.n ⟨22395763,11,[],38382132552419⟩ .x .x) (.n ⟨22399831,13,[],628828034690990309⟩ .x .x))) (.n ⟨22605217,13,[740727750655],343⟩ (.n ⟨22544341,30,[],14401324978544723932107660473451495⟩ (.n ⟨22541503,20,[],0⟩ .x .x) (.n ⟨22592191,13,[722950110,11567201791],0⟩ .x .x)) (.n ⟨22740313,5,[],0⟩ (.n ⟨22606993,8,[],743⟩ .x .x) .x))) (.n ⟨23302849,3,[745691167],0⟩ (.n ⟨22884257,8,[],25677⟩ (.n ⟨22768063,4,[728578015],0⟩ (.n ⟨22767841,1,[],3917⟩ .x .x) (.n ⟨22768757,2,[364300111],0⟩ .x .x)) (.n ⟨23065823,14,[369053164,5904850684,1511641776124],0⟩ (.n ⟨23065723,23,[],7457385⟩ .x .x) .x)) (.n ⟨23501897,2,[],2255⟩ (.n ⟨23472881,1,[],0⟩ (.n ⟨23454481,14,[],3273⟩ .x .x) (.n ⟨23486417,8,[375782671],14912873921⟩ .x .x)) (.n ⟨23679023,2,[],0⟩ (.n ⟨23674771,10,[12121482748],453⟩ .x .x) .x))))
theorem t282ok : t282.valid = true := by decide +kernel
def t283 : RowTree := (.n ⟨24098377,18,[49353476095],891⟩ (.n ⟨23871347,2,[],0⟩ (.n ⟨23857573,10,[12215077374],0⟩ (.n ⟨23735521,4,[],0⟩ (.n ⟨23695871,2,[],0⟩ .x .x) (.n ⟨23847391,9,[190779124],27893⟩ .x .x)) (.n ⟨23859103,9,[763491295],0⟩ (.n ⟨23858617,9,[190868934,3053902975],0⟩ .x .x) .x)) (.n ⟨23981723,4,[1534830268],0⟩ (.n ⟨23894371,8,[764619870],603⟩ (.n ⟨23894317,5,[191154535],0⟩ .x .x) (.n ⟨23895847,8,[191166774],0⟩ .x .x)) (.n ⟨24038687,3,[],0⟩ (.n ⟨23986111,9,[767555548],0⟩ .x .x) .x))) (.n ⟨24276943,6,[],3159⟩ (.n ⟨24260261,5,[],0⟩ (.n ⟨24114289,4,[771657244],449⟩ (.n ⟨24101859,2,[],0⟩ .x .x) (.n ⟨24114583,7,[],849⟩ .x .x)) (.n ⟨24267763,9,[],0⟩ (.n ⟨24264833,3,[388237327],0⟩ .x .x) .x)) (.n ⟨24288013,9,[],42831⟩ (.n ⟨24286051,4,[],28129⟩ (.n ⟨24277117,5,[],237⟩ .x .x) (.n ⟨24287861,4,[],349⟩ .x .x)) (.n ⟨24288097,21,[3108876415,795872362495],1545626181⟩ (.n ⟨24288091,4,[],235⟩ .x .x) .x))))
theorem t283ok : t283.valid = true := by decide +kernel
def t281 : RowTree := .n ⟨23680927,8,[],7031⟩ t282 t283
theorem t281ok : t281.valid = true := by
  change (_ && t282.valid && t283.valid) = true
  rw [t282ok,t283ok]
  decide +kernel
def t277 : RowTree := .n ⟨22365769,4,[178926150,715704604],0⟩ t278 t281
theorem t277ok : t277.valid = true := by
  change (_ && t278.valid && t281.valid) = true
  rw [t278ok,t281ok]
  decide +kernel
def t286 : RowTree := (.n ⟨24887809,13,[796409884],7272727895787⟩ (.n ⟨24641489,18,[],757⟩ (.n ⟨24475993,14,[],866175101420365⟩ (.n ⟨24457627,10,[3130576254],30567⟩ (.n ⟨24358547,3,[],0⟩ .x .x) (.n ⟨24468109,8,[],597⟩ .x .x)) (.n ⟨24479071,11,[],453⟩ (.n ⟨24476017,12,[3132930174],109681⟩ .x .x) (.n ⟨24638387,17,[],7060199583629671⟩ .x .x))) (.n ⟨24860369,5,[],28411⟩ (.n ⟨24818671,1,[],0⟩ (.n ⟨24648331,1,[],0⟩ .x .x) (.n ⟨24857293,6,[],973⟩ .x .x)) (.n ⟨24882853,1,[],0⟩ (.n ⟨24864953,3,[],0⟩ .x .x) .x))) (.n ⟨25100287,23,[200802295],1145⟩ (.n ⟨25072651,24,[200581204,802324831,210324640759804],5347⟩ (.n ⟨24952831,9,[],0⟩ (.n ⟨24906349,6,[797003167],857⟩ .x .x) (.n ⟨25034561,16,[],0⟩ .x .x)) (.n ⟨25083391,21,[3210674047],2414560763090887767⟩ (.n ⟨25079311,10,[],53825515⟩ .x .x) .x)) (.n ⟨25680481,13,[13148406268,210374500348,841498001404],2281⟩ (.n ⟨25480327,12,[203842614],0⟩ (.n ⟨25161727,10,[],16664908317125⟩ .x .x) (.n ⟨25521031,3,[816672988],0⟩ .x .x)) (.n ⟨25720033,10,[],0⟩ (.n ⟨25703113,15,[],4973⟩ .x .x) .x))))
theorem t286ok : t286.valid = true := by decide +kernel
def t287 : RowTree := (.n ⟨26036543,3,[],715⟩ (.n ⟨25930099,7,[207440791,829763164],0⟩ (.n ⟨25914529,4,[],0⟩ (.n ⟨25767157,5,[206137255],0⟩ (.n ⟨25729057,15,[],349⟩ .x .x) (.n ⟨25858597,2,[],0⟩ .x .x)) (.n ⟨25928269,1,[],845⟩ (.n ⟨25925551,5,[],0⟩ .x .x) .x)) (.n ⟨25970047,7,[207760374,3324166014],0⟩ (.n ⟨25932797,4,[],455⟩ (.n ⟨25931743,19,[],409823377245⟩ .x .x) (.n ⟨25954441,9,[],235⟩ .x .x)) (.n ⟨26032193,1,[],0⟩ (.n ⟨25985023,16,[],106739⟩ .x .x) .x))) (.n ⟨26186833,10,[],4165⟩ (.n ⟨26153863,9,[],0⟩ (.n ⟨26066947,6,[],25441⟩ (.n ⟨26038387,10,[],26215⟩ .x .x) (.n ⟨26067007,5,[],1147⟩ .x .x)) (.n ⟨26174941,9,[209399527],904591966785233⟩ (.n ⟨26156953,13,[],6751⟩ .x .x) .x)) (.n ⟨26404351,7,[],2175⟩ (.n ⟨26384371,24,[211074967,844299871,216140767230,885312582582270],8244093196039535804651⟩ (.n ⟨26304113,2,[],0⟩ .x .x) (.n ⟨26404339,13,[3379755391,216304345087],1060089508315485⟩ .x .x)) (.n ⟨26436701,9,[],5979⟩ (.n ⟨26407753,3,[],0⟩ .x .x) .x))))
theorem t287ok : t287.valid = true := by decide +kernel
def t285 : RowTree := .n ⟨25721881,8,[],16459842699853⟩ t286 t287
theorem t285ok : t285.valid = true := by
  change (_ && t286.valid && t287.valid) = true
  rw [t286ok,t287ok]
  decide +kernel
def t289 : RowTree := (.n ⟨26788351,13,[13715635708,54862542844],6781⟩ (.n ⟨26693329,4,[],0⟩ (.n ⟨26639509,2,[],0⟩ (.n ⟨26518489,6,[],0⟩ (.n ⟨26472413,5,[],583⟩ .x .x) (.n ⟨26605003,4,[],0⟩ .x .x)) (.n ⟨26644817,3,[],28111⟩ (.n ⟨26642843,4,[],237⟩ .x .x) (.n ⟨26693321,4,[427093134],0⟩ .x .x))) (.n ⟨26758127,3,[428130031],0⟩ (.n ⟨26726911,10,[13684178428],1653⟩ (.n ⟨26693341,5,[854186908,3416747647],0⟩ .x .x) (.n ⟨26756411,8,[428102574],1123⟩ .x .x)) (.n ⟨26779289,2,[],0⟩ (.n ⟨26766511,1,[],0⟩ .x .x) .x))) (.n ⟨26931337,2,[],4051⟩ (.n ⟨26898617,10,[27544183807],1790431683⟩ (.n ⟨26863261,8,[],7241⟩ (.n ⟨26789761,18,[],712086622729278877516667⟩ .x .x) (.n ⟨26879441,4,[],2911⟩ .x .x)) (.n ⟨26903539,18,[],2085056767866884165⟩ (.n ⟨26903509,8,[13774596607],0⟩ .x .x) .x)) (.n ⟨27046681,10,[3461975167],0⟩ (.n ⟨27038491,1,[],0⟩ (.n ⟨26997433,13,[],40911177⟩ .x .x) (.n ⟨27045031,6,[],5718483⟩ .x .x)) (.n ⟨27133931,2,[],3179⟩ (.n ⟨27109909,2,[],0⟩ .x .x) .x))))
theorem t289ok : t289.valid = true := by decide +kernel
def t290 : RowTree := (.n ⟨27512573,6,[],141259⟩ (.n ⟨27259609,21,[55827679231],94758978385357752424286811⟩ (.n ⟨27208841,7,[],2007⟩ (.n ⟨27197537,4,[],3703⟩ (.n ⟨27173161,5,[],28153⟩ .x .x) (.n ⟨27207983,4,[],1871⟩ .x .x)) (.n ⟨27257983,16,[223297396734,3572758347774],5063⟩ (.n ⟨27241603,17,[],12501625⟩ .x .x) .x)) (.n ⟨27462643,10,[],119259633⟩ (.n ⟨27348991,10,[875167711],74503747⟩ (.n ⟨27345277,4,[218762214],0⟩ .x .x) (.n ⟨27393839,7,[],0⟩ .x .x)) (.n ⟨27502591,8,[],0⟩ (.n ⟨27483181,5,[219865444],0⟩ .x .x) .x))) (.n ⟨27641569,6,[],237⟩ (.n ⟨27551647,10,[],0⟩ (.n ⟨27529169,17,[],114287⟩ (.n ⟨27527167,8,[3523477375],0⟩ .x .x) (.n ⟨27532411,5,[],0⟩ .x .x)) (.n ⟨27606751,13,[],43077⟩ (.n ⟨27584527,12,[],509461727⟩ .x .x) .x)) (.n ⟨27736973,11,[443791567],1643⟩ (.n ⟨27728653,15,[],255079⟩ (.n ⟨27690991,16,[14177787390,226844598270,907378393087],64562626871909⟩ .x .x) (.n ⟨27733639,13,[],5390913⟩ .x .x)) (.n ⟨27752437,10,[],61681⟩ (.n ⟨27737569,1,[221900550],0⟩ .x .x) .x))))
theorem t290ok : t290.valid = true := by decide +kernel
def t288 : RowTree := .n ⟨27168311,4,[],0⟩ t289 t290
theorem t288ok : t288.valid = true := by
  change (_ && t289.valid && t290.valid) = true
  rw [t289ok,t290ok]
  decide +kernel
def t284 : RowTree := .n ⟨26463701,6,[],83413867⟩ t285 t288
theorem t284ok : t284.valid = true := by
  change (_ && t285.valid && t288.valid) = true
  rw [t285ok,t288ok]
  decide +kernel
def t276 : RowTree := .n ⟨24291511,2,[],27083⟩ t277 t284
theorem t276ok : t276.valid = true := by
  change (_ && t277.valid && t284.valid) = true
  rw [t277ok,t284ok]
  decide +kernel
def t260 : RowTree := .n ⟨20502073,21,[656066334],7454949⟩ t261 t276
theorem t260ok : t260.valid = true := by
  change (_ && t261.valid && t276.valid) = true
  rw [t261ok,t276ok]
  decide +kernel
def t295 : RowTree := (.n ⟨28276243,3,[],0⟩ (.n ⟨28072969,1,[],2387⟩ (.n ⟨27951103,6,[],3791⟩ (.n ⟨27824827,10,[],0⟩ (.n ⟨27786271,11,[],0⟩ .x .x) (.n ⟨27910457,12,[1786269244,114321231871],0⟩ .x .x)) (.n ⟨28014271,14,[57373227007],1034117803791691⟩ (.n ⟨27951671,5,[447226734],0⟩ .x .x) (.n ⟨28066111,5,[],20827999⟩ .x .x))) (.n ⟨28226893,2,[],0⟩ (.n ⟨28114099,2,[],0⟩ (.n ⟨28074101,5,[],0⟩ .x .x) (.n ⟨28136839,14,[900378847,57624246268,921987940350],3698540997⟩ .x .x)) (.n ⟨28272239,6,[1809423294],0⟩ (.n ⟨28230841,13,[],8019946957431802712415⟩ .x .x) .x))) (.n ⟨28386271,6,[],8175⟩ (.n ⟨28327363,2,[],0⟩ (.n ⟨28288567,4,[],343⟩ (.n ⟨28280407,4,[226243255],0⟩ .x .x) (.n ⟨28289987,14,[463503147007],25584804404131819591⟩ .x .x)) (.n ⟨28332103,4,[906627294],0⟩ (.n ⟨28332049,8,[],0⟩ .x .x) .x)) (.n ⟨28807459,3,[230459668],0⟩ (.n ⟨28555073,12,[116961579004],7358461⟩ (.n ⟨28491739,2,[227933908],0⟩ .x .x) (.n ⟨28598923,20,[],11720857109745761⟩ .x .x)) (.n ⟨28900111,9,[],31981⟩ (.n ⟨28884211,5,[231073687,3697179007],0⟩ .x .x) .x))))
theorem t295ok : t295.valid = true := by decide +kernel
def t296 : RowTree := (.n ⟨29678153,5,[474850447],0⟩ (.n ⟨29228833,18,[],469239⟩ (.n ⟨29162453,17,[466599244,1866396991,7465587967,29862351871,1911190519807],637⟩ (.n ⟨28984447,17,[231875575,59360147455],0⟩ (.n ⟨28984321,11,[],97994916075⟩ .x .x) (.n ⟨29109037,2,[],0⟩ .x .x)) (.n ⟨29212543,24,[],30415⟩ (.n ⟨29207323,18,[],131270230347⟩ .x .x) (.n ⟨29217239,7,[],29929⟩ .x .x))) (.n ⟨29512387,11,[],0⟩ (.n ⟨29447267,10,[1884625087],3739254759⟩ (.n ⟨29438639,10,[],0⟩ .x .x) (.n ⟨29482949,16,[483048636415],101411181403⟩ .x .x)) (.n ⟨29676833,4,[474829327],0⟩ (.n ⟨29671423,5,[],29385⟩ .x .x) .x))) (.n ⟨29879533,9,[],0⟩ (.n ⟨29725139,5,[1902408894],0⟩ (.n ⟨29679487,9,[],14239091⟩ (.n ⟨29679421,14,[],451663⟩ .x .x) (.n ⟨29695453,13,[],0⟩ .x .x)) (.n ⟨29737537,4,[],0⟩ (.n ⟨29736613,4,[],1227⟩ .x .x) .x)) (.n ⟨30114583,14,[],0⟩ (.n ⟨29948221,1,[],0⟩ (.n ⟨29947627,1,[],0⟩ .x .x) (.n ⟨29988209,4,[],0⟩ .x .x)) (.n ⟨30179137,5,[],0⟩ (.n ⟨30173161,5,[3862164604],0⟩ .x .x) .x))))
theorem t296ok : t296.valid = true := by decide +kernel
def t294 : RowTree := .n ⟨28943003,3,[],0⟩ t295 t296
theorem t294ok : t294.valid = true := by
  change (_ && t295.valid && t296.valid) = true
  rw [t295ok,t296ok]
  decide +kernel
def t298 : RowTree := (.n ⟨30932933,21,[494926927,31675323390,8108882788351],63101125075⟩ (.n ⟨30713791,7,[3931365247],262854428775⟩ (.n ⟨30595141,8,[15664712191],0⟩ (.n ⟨30416767,10,[243334135],0⟩ (.n ⟨30408617,14,[486537870,1946151487,124553695228,1992859123710],0⟩ .x .x) (.n ⟨30594953,1,[],0⟩ .x .x)) (.n ⟨30660769,3,[],1233⟩ (.n ⟨30655213,9,[15695469055],0⟩ .x .x) (.n ⟨30691201,1,[],0⟩ .x .x))) (.n ⟨30913321,19,[989226271,1012967702524],123730582824837855⟩ (.n ⟨30742849,8,[3935084668],0⟩ (.n ⟨30742729,5,[983767327,3935069310],0⟩ .x .x) (.n ⟨30795487,9,[246363894],0⟩ .x .x)) (.n ⟨30929039,6,[],0⟩ (.n ⟨30913951,8,[989246430],3957⟩ .x .x) .x))) (.n ⟨31350709,3,[],6079815⟩ (.n ⟨30984769,4,[],1233⟩ (.n ⟨30949771,6,[],45990117⟩ (.n ⟨30945169,13,[247561348,1014011297788],2149⟩ .x .x) (.n ⟨30971959,3,[],0⟩ .x .x)) (.n ⟨31275283,6,[1000809055],0⟩ (.n ⟨30984871,18,[15864253951],1004567293⟩ .x .x) .x)) (.n ⟨31715329,11,[],81481951⟩ (.n ⟨31354921,3,[],2078309501⟩ (.n ⟨31350721,8,[],715189057⟩ .x .x) (.n ⟨31701673,4,[],58349⟩ .x .x)) (.n ⟨31734403,13,[],0⟩ (.n ⟨31733293,8,[],0⟩ .x .x) .x))))
theorem t298ok : t298.valid = true := by decide +kernel
def t299 : RowTree := (.n ⟨32069227,13,[],3951171⟩ (.n ⟨32039513,6,[],0⟩ (.n ⟨31981507,21,[4093632895],25315⟩ (.n ⟨31975711,10,[16371564030],255⟩ (.n ⟨31959331,11,[255674647,4090794367,261810839548],0⟩ .x .x) (.n ⟨31977481,24,[4093117564,261959524350,1072986211745791],4455454366510344070653⟩ .x .x)) (.n ⟨32024557,16,[],16635519⟩ (.n ⟨31981567,27,[],483⟩ .x .x) .x)) (.n ⟨32060671,5,[256485367],4547⟩ (.n ⟨32050819,4,[256406550],2925⟩ (.n ⟨32044933,5,[],0⟩ .x .x) (.n ⟨32056699,2,[],0⟩ .x .x)) (.n ⟨32065981,5,[],1558215031⟩ (.n ⟨32065139,9,[],30059⟩ .x .x) .x))) (.n ⟨32251777,10,[],751⟩ (.n ⟨32154889,2,[],0⟩ (.n ⟨32088097,5,[4107276415],0⟩ (.n ⟨32071807,10,[256574455],0⟩ .x .x) (.n ⟨32142463,5,[1028558814],0⟩ .x .x)) (.n ⟨32247967,16,[],6275307⟩ (.n ⟨32158453,8,[],0⟩ .x .x) .x)) (.n ⟨32300449,7,[258403591],349⟩ (.n ⟨32254963,2,[],0⟩ (.n ⟨32251903,20,[],950036813⟩ .x .x) (.n ⟨32261623,4,[1032371935],0⟩ .x .x)) (.n ⟨32370823,9,[],731935977⟩ (.n ⟨32319871,7,[],1037976389⟩ .x .x) .x))))
theorem t299ok : t299.valid = true := by decide +kernel
def t297 : RowTree := .n ⟨31890961,4,[],0⟩ t298 t299
theorem t297ok : t297.valid = true := by
  change (_ && t298.valid && t299.valid) = true
  rw [t298ok,t299ok]
  decide +kernel
def t293 : RowTree := .n ⟨30369763,8,[971832415],0⟩ t294 t297
theorem t293ok : t293.valid = true := by
  change (_ && t294.valid && t297.valid) = true
  rw [t294ok,t297ok]
  decide +kernel
def t302 : RowTree := (.n ⟨32809093,8,[],485⟩ (.n ⟨32616281,2,[],0⟩ (.n ⟨32505763,21,[68169525886975],6206933⟩ (.n ⟨32501857,18,[260014854],26236017⟩ (.n ⟨32493697,8,[],341⟩ .x .x) (.n ⟨32505727,19,[],0⟩ .x .x)) (.n ⟨32608101,4,[521729615],0⟩ (.n ⟨32505793,17,[],3213289350938879⟩ .x .x) (.n ⟨32613943,3,[],26343⟩ .x .x))) (.n ⟨32790197,4,[524643148],881⟩ (.n ⟨32751293,3,[],0⟩ (.n ⟨32636659,6,[1044373084],235⟩ .x .x) (.n ⟨32787553,2,[],0⟩ .x .x)) (.n ⟨32809033,4,[],373⟩ (.n ⟨32790307,10,[],22234057⟩ .x .x) .x))) (.n ⟨32864327,2,[],241⟩ (.n ⟨32847407,16,[2102234047,8408936190,134542979070],1537321807⟩ (.n ⟨32818771,15,[262550167,16803210750],577⟩ (.n ⟨32810887,5,[],0⟩ .x .x) (.n ⟨32819467,8,[262555734],0⟩ .x .x)) (.n ⟨32853343,10,[],47431⟩ (.n ⟨32853329,17,[33641808894,8612303077375],237⟩ .x .x) .x)) (.n ⟨33056521,10,[264452167],5091⟩ (.n ⟨32997049,2,[],0⟩ (.n ⟨32893753,6,[1052600095],0⟩ .x .x) (.n ⟨33014551,6,[],2121⟩ .x .x)) (.n ⟨33058603,5,[],0⟩ (.n ⟨33057973,8,[],0⟩ .x .x) .x))))
theorem t302ok : t302.valid = true := by decide +kernel
def t303 : RowTree := (.n ⟨33318259,8,[],597⟩ (.n ⟨33157553,4,[],46831⟩ (.n ⟨33133411,1,[265067287],0⟩ (.n ⟨33112021,17,[4238338687,271253676028],12844515777⟩ (.n ⟨33106001,12,[],67337498719⟩ .x .x) (.n ⟨33118051,6,[264944404],0⟩ .x .x)) (.n ⟨33157441,2,[265259527],0⟩ (.n ⟨33155153,9,[530482447],241⟩ .x .x) .x)) (.n ⟨33292033,25,[1117095257440254],355⟩ (.n ⟨33208513,5,[],0⟩ (.n ⟨33208447,3,[],0⟩ .x .x) (.n ⟨33288097,18,[],507⟩ .x .x)) (.n ⟨33299911,9,[17049554428],7265⟩ (.n ⟨33298249,8,[1065543967,4262175870],0⟩ .x .x) .x))) (.n ⟨33393107,2,[],3321⟩ (.n ⟨33339169,17,[1066853404,4267413630],881⟩ (.n ⟨33327103,5,[],0⟩ (.n ⟨33320557,13,[],449⟩ .x .x) (.n ⟨33333247,11,[266665975],0⟩ .x .x)) (.n ⟨33377503,11,[273428504575],3271⟩ (.n ⟨33367961,3,[],0⟩ .x .x) .x)) (.n ⟨33396451,15,[273583726590],947831373⟩ (.n ⟨33396011,9,[],235⟩ (.n ⟨33393371,8,[],0⟩ .x .x) (.n ⟨33396043,8,[],0⟩ .x .x)) (.n ⟨33416587,2,[],0⟩ (.n ⟨33410017,10,[4276482175],0⟩ .x .x) .x))))
theorem t303ok : t303.valid = true := by decide +kernel
def t301 : RowTree := .n ⟨33060259,11,[270829641727],0⟩ t302 t303
theorem t301ok : t301.valid = true := by
  change (_ && t302.valid && t303.valid) = true
  rw [t302ok,t303ok]
  decide +kernel
def t305 : RowTree := (.n ⟨33816571,9,[],7456627⟩ (.n ⟨33673207,14,[],106840301⟩ (.n ⟨33554167,34,[4294933374],294515⟩ (.n ⟨33426781,13,[1069656988],47164392457289⟩ (.n ⟨33422209,9,[],9552509⟩ .x .x) (.n ⟨33548287,29,[],73856673646117734317212493⟩ .x .x)) (.n ⟨33640447,12,[269123575],231⟩ (.n ⟨33632503,5,[1076240095],0⟩ .x .x) (.n ⟨33652723,2,[],0⟩ .x .x))) (.n ⟨33689941,17,[68996999167],4481639647⟩ (.n ⟨33685247,8,[],12204072005619⟩ (.n ⟨33683863,12,[17246137855],1347⟩ .x .x) (.n ⟨33687103,14,[1077987295,17247796735],0⟩ .x .x)) (.n ⟨33809653,20,[1081908895,276968677374],0⟩ (.n ⟨33804929,3,[],0⟩ .x .x) .x))) (.n ⟨34414591,9,[],374471646713⟩ (.n ⟨33882103,16,[17347636735],1011⟩ (.n ⟨33875897,6,[],20629109⟩ (.n ⟨33875861,8,[542013774],1133⟩ .x .x) (.n ⟨33882067,7,[271056535],0⟩ .x .x)) (.n ⟨34242121,1,[],0⟩ (.n ⟨34199957,8,[547199308],979⟩ .x .x) .x)) (.n ⟨34490357,4,[551845710],0⟩ (.n ⟨34471673,2,[551546767],0⟩ (.n ⟨34418581,3,[],5699⟩ .x .x) (.n ⟨34473427,20,[275787414,70601578494],597⟩ .x .x)) (.n ⟨34510639,4,[],2931⟩ (.n ⟨34508683,7,[],867⟩ .x .x) .x))))
theorem t305ok : t305.valid = true := by decide +kernel
def t306 : RowTree := (.n ⟨34910971,16,[4575850790908],60529⟩ (.n ⟨34824883,3,[1114396255],0⟩ (.n ⟨34602909,2,[],0⟩ (.n ⟨34581529,2,[],0⟩ (.n ⟨34579009,10,[4426113150],16368205⟩ .x .x) (.n ⟨34581571,4,[276652564],2149⟩ .x .x)) (.n ⟨34642219,3,[],455⟩ (.n ⟨34602931,1,[],0⟩ .x .x) .x)) (.n ⟨34885027,1,[279080214],0⟩ (.n ⟨34845337,17,[71363250175],0⟩ (.n ⟨34844749,16,[278757991,1141792735231],43139413⟩ .x .x) (.n ⟨34845781,16,[285456637950,1141826551807],33338808854785207637393643⟩ .x .x)) (.n ⟨34897123,9,[1116707934],0⟩ (.n ⟨34894729,7,[],0⟩ .x .x) .x))) (.n ⟨35581681,9,[18217820668],470113⟩ (.n ⟨35449531,7,[],73925⟩ (.n ⟨35107127,1,[],0⟩ (.n ⟨34911031,14,[279288244,285991165948],90581⟩ .x .x) (.n ⟨35113009,3,[],4337⟩ .x .x)) (.n ⟨35483251,10,[],20825541⟩ (.n ⟨35453899,10,[1134524767],4313⟩ .x .x) .x)) (.n ⟨35656181,2,[570498894],0⟩ (.n ⟨35638321,5,[285106567,1140426271],869⟩ (.n ⟨35582167,13,[],63102533987⟩ .x .x) (.n ⟨35655481,7,[],237⟩ .x .x)) (.n ⟨35705251,5,[],2043⟩ (.n ⟨35683573,5,[],355⟩ .x .x) .x))))
theorem t306ok : t306.valid = true := by decide +kernel
def t304 : RowTree := .n ⟨34573591,12,[276588724,4425419647],53102013653⟩ t305 t306
theorem t304ok : t304.valid = true := by
  change (_ && t305.valid && t306.valid) = true
  rw [t305ok,t306ok]
  decide +kernel
def t300 : RowTree := .n ⟨33418697,1,[],0⟩ t301 t304
theorem t300ok : t300.valid = true := by
  change (_ && t301.valid && t304.valid) = true
  rw [t301ok,t304ok]
  decide +kernel
def t292 : RowTree := .n ⟨32374537,7,[],0⟩ t293 t300
theorem t292ok : t292.valid = true := by
  change (_ && t293.valid && t300.valid) = true
  rw [t293ok,t300ok]
  decide +kernel
def t310 : RowTree := (.n ⟨36612607,8,[292900854],2403⟩ (.n ⟨36277537,5,[],0⟩ (.n ⟨36119329,10,[288954628],64611⟩ (.n ⟨35965861,15,[4603630207],41065⟩ (.n ⟨35965849,9,[287726788,18414514687,73658058750],1345⟩ .x .x) (.n ⟨35998903,8,[],0⟩ .x .x)) (.n ⟨36230611,1,[],0⟩ (.n ⟨36119689,10,[],22039379⟩ .x .x) (.n ⟨36238303,16,[],25445⟩ .x .x))) (.n ⟨36400327,13,[291202615],244943⟩ (.n ⟨36315871,13,[4648431487],113231⟩ (.n ⟨36277939,2,[290223508],0⟩ .x .x) (.n ⟨36341773,16,[],1021⟩ .x .x)) (.n ⟨36457951,12,[4666617727,18666470908],27367⟩ (.n ⟨36457879,10,[],467⟩ .x .x) .x))) (.n ⟨37412689,6,[],5979⟩ (.n ⟨37125967,17,[19464698986494],0⟩ (.n ⟨36833291,4,[],0⟩ (.n ⟨36630109,2,[],343⟩ .x .x) (.n ⟨36835969,8,[1178751007,18860016124],1217⟩ .x .x)) (.n ⟨37408297,16,[4788262014],752906227⟩ (.n ⟨37337803,5,[],0⟩ .x .x) .x)) (.n ⟨37481873,2,[],0⟩ (.n ⟨37463347,9,[4795308415],7495⟩ (.n ⟨37412863,13,[19155385855],4701⟩ .x .x) (.n ⟨37464053,9,[9590797564],0⟩ .x .x)) (.n ⟨37546969,5,[4806012031],355⟩ (.n ⟨37486591,10,[299892727,1199570911],5001396479⟩ .x .x) .x))))
theorem t310ok : t310.valid = true := by decide +kernel
def t311 : RowTree := (.n ⟨38424733,3,[1229591454],0⟩ (.n ⟨38220643,15,[],89506151⟩ (.n ⟨38086121,1,[],0⟩ (.n ⟨37894273,8,[],0⟩ (.n ⟨37766191,9,[19336289790],75757⟩ .x .x) (.n ⟨37897837,5,[],0⟩ .x .x)) (.n ⟨38210527,2,[305684214],0⟩ (.n ⟨38204521,7,[305636167,19560714750],0⟩ .x .x) .x)) (.n ⟨38273023,23,[80264346730494,1284229547687934],229⟩ (.n ⟨38268133,11,[],516217⟩ (.n ⟨38255683,12,[],485⟩ .x .x) (.n ⟨38272951,13,[4898937727,19595750908],0⟩ .x .x)) (.n ⟨38422271,2,[],0⟩ (.n ⟨38295337,2,[],0⟩ .x .x) .x))) (.n ⟨38748811,1,[],0⟩ (.n ⟨38561773,6,[],3271⟩ (.n ⟨38505463,14,[],27893⟩ (.n ⟨38489509,1,[],0⟩ .x .x) (.n ⟨38536609,2,[],0⟩ .x .x)) (.n ⟨38717473,13,[],2409⟩ (.n ⟨38590957,7,[308727654,4939642495],0⟩ .x .x) .x)) (.n ⟨38775893,5,[],31459⟩ (.n ⟨38752051,10,[],231⟩ (.n ⟨38751073,2,[],0⟩ .x .x) (.n ⟨38752181,5,[],341⟩ .x .x)) (.n ⟨38792539,5,[310340311],0⟩ (.n ⟨38776501,9,[310212007],0⟩ .x .x) .x))))
theorem t311ok : t311.valid = true := by decide +kernel
def t309 : RowTree := .n ⟨37751893,1,[],0⟩ t310 t311
theorem t309ok : t309.valid = true := by
  change (_ && t310.valid && t311.valid) = true
  rw [t310ok,t311ok]
  decide +kernel
def t313 : RowTree := (.n ⟨39227263,5,[],0⟩ (.n ⟨39019831,6,[1248634588],3277⟩ (.n ⟨38920867,4,[311366935],0⟩ (.n ⟨38875741,1,[],3271⟩ (.n ⟨38868577,2,[],0⟩ .x .x) (.n ⟨38920801,5,[],715⟩ .x .x)) (.n ⟨38969569,13,[311756551,19952419327],323⟩ (.n ⟨38920927,6,[311367415,4981878654],0⟩ .x .x) (.n ⟨39004249,9,[1248135964],27237⟩ .x .x))) (.n ⟨39088081,2,[],0⟩ (.n ⟨39079297,5,[],16536076149⟩ (.n ⟨39064873,9,[],0⟩ .x .x) (.n ⟨39079927,4,[],0⟩ .x .x)) (.n ⟨39202951,10,[5017977724],0⟩ (.n ⟨39088603,6,[],0⟩ .x .x) .x))) (.n ⟨39557143,7,[20253257214],371⟩ (.n ⟨39347521,11,[80583723004],633⟩ (.n ⟨39269407,22,[],113993⟩ (.n ⟨39253883,4,[],0⟩ .x .x) (.n ⟨39293071,8,[314344567],20300007⟩ .x .x)) (.n ⟨39454417,14,[315635334],0⟩ (.n ⟨39393241,8,[315145927,1260583708],0⟩ .x .x) .x)) (.n ⟨39570721,8,[20260209148],0⟩ (.n ⟨39561871,2,[],0⟩ (.n ⟨39559729,2,[316477830],0⟩ .x .x) (.n ⟨39562891,3,[],0⟩ .x .x)) (.n ⟨39705661,3,[],0⟩ (.n ⟨39578761,14,[5066081407],989835841605⟩ .x .x) .x))))
theorem t313ok : t313.valid = true := by decide +kernel
def t314 : RowTree := (.n ⟨40290113,6,[],2635⟩ (.n ⟨40040941,6,[],0⟩ (.n ⟨39845887,17,[20890720403454],241⟩ (.n ⟨39770431,4,[],0⟩ (.n ⟨39717631,15,[1301467332604],255⟩ .x .x) (.n ⟨39840967,6,[5099643774],231⟩ .x .x)) (.n ⟨40037561,6,[],44383⟩ (.n ⟨40035151,5,[],6007⟩ .x .x) .x)) (.n ⟨40154431,6,[321235447],0⟩ (.n ⟨40127917,6,[],0⟩ (.n ⟨40052491,6,[],0⟩ .x .x) (.n ⟨40137709,5,[],0⟩ .x .x)) (.n ⟨40289791,9,[322318327],323⟩ (.n ⟨40287241,7,[20627067388],7543⟩ .x .x) .x))) (.n ⟨40423057,7,[],0⟩ (.n ⟨40356223,13,[],1850982783⟩ (.n ⟨40346233,10,[],0⟩ (.n ⟨40319593,21,[],299864965355⟩ .x .x) (.n ⟨40353163,10,[],0⟩ .x .x)) (.n ⟨40369201,7,[322953607],331⟩ (.n ⟨40363531,24,[330658045948],1517535720444519673698882929223⟩ .x .x) .x)) (.n ⟨40468501,13,[],60660183493⟩ (.n ⟨40466483,5,[647463727],845⟩ (.n ⟨40438967,3,[],0⟩ .x .x) (.n ⟨40468457,9,[647495308],241⟩ .x .x)) (.n ⟨40515413,2,[],0⟩ (.n ⟨40484629,8,[],54980805409781082357⟩ .x .x) .x))))
theorem t314ok : t314.valid = true := by decide +kernel
def t312 : RowTree := .n ⟨39712597,8,[],30823⟩ t313 t314
theorem t312ok : t312.valid = true := by
  change (_ && t313.valid && t314.valid) = true
  rw [t313ok,t314ok]
  decide +kernel
def t308 : RowTree := .n ⟨38797201,16,[1241510430,19864166911],4184809803⟩ t309 t312
theorem t308ok : t308.valid = true := by
  change (_ && t309.valid && t312.valid) = true
  rw [t309ok,t312ok]
  decide +kernel
def t317 : RowTree := (.n ⟨40861573,10,[],0⟩ (.n ⟨40711903,2,[],0⟩ (.n ⟨40674023,6,[],0⟩ (.n ⟨40656991,9,[],24677⟩ (.n ⟨40553257,5,[],517587393⟩ .x .x) (.n ⟨40673753,1,[],0⟩ .x .x)) (.n ⟨40686727,19,[],0⟩ (.n ⟨40677367,13,[325418934],1387⟩ .x .x) (.n ⟨40704007,14,[325632055,1333788901375],0⟩ .x .x))) (.n ⟨40812431,1,[],0⟩ (.n ⟨40809217,8,[],0⟩ (.n ⟨40738021,7,[325904167],5445⟩ .x .x) (.n ⟨40809823,4,[],0⟩ .x .x)) (.n ⟨40854271,9,[326834167],489⟩ (.n ⟨40848517,1,[],0⟩ .x .x) .x))) (.n ⟨41018023,15,[],0⟩ (.n ⟨40991833,13,[],1601⟩ (.n ⟨40872661,5,[],4193⟩ (.n ⟨40869917,3,[],0⟩ .x .x) (.n ⟨40985761,5,[327886087,1311544351],0⟩ .x .x)) (.n ⟨41007103,29,[],27490640464522560115⟩ (.n ⟨41001643,13,[335885459454],0⟩ .x .x) .x)) (.n ⟨41233979,13,[],22561901⟩ (.n ⟨41143393,11,[],0⟩ (.n ⟨41025223,15,[],371⟩ .x .x) (.n ⟨41151427,12,[],5424615⟩ .x .x)) (.n ⟨41311021,2,[330488164],0⟩ (.n ⟨41255569,4,[],231⟩ .x .x) .x))))
theorem t317ok : t317.valid = true := by decide +kernel
def t318 : RowTree := (.n ⟨43250231,2,[692003694],0⟩ (.n ⟨42604199,8,[],9684077⟩ (.n ⟨41579953,8,[],31855⟩ (.n ⟨41503253,1,[],0⟩ (.n ⟨41418673,15,[1325397535,21206360574],5⟩ .x .x) (.n ⟨41503393,6,[],0⟩ .x .x)) (.n ⟨41880583,4,[],43609⟩ (.n ⟨41582677,6,[],81745⟩ .x .x) .x)) (.n ⟨42967363,5,[],0⟩ (.n ⟨42666503,2,[],0⟩ (.n ⟨42631741,13,[1364215710,21827451391],534693595⟩ .x .x) (.n ⟨42704863,5,[],975⟩ .x .x)) (.n ⟨43067869,3,[1378171807],4201⟩ (.n ⟨42967423,23,[21999320575,90109217079294],0⟩ .x .x) .x))) (.n ⟨43622281,4,[],731⟩ (.n ⟨43477453,3,[],991⟩ (.n ⟨43294681,9,[1385429791,5541719167,88667506687],0⟩ (.n ⟨43289347,13,[],0⟩ .x .x) (.n ⟨43405963,3,[],0⟩ .x .x)) (.n ⟨43590593,16,[697449487],7062278193383⟩ (.n ⟨43495693,3,[],633⟩ .x .x) .x)) (.n ⟨43663231,13,[357689188351],82659608053089⟩ (.n ⟨43655299,20,[],1447044017144781⟩ (.n ⟨43629707,3,[],0⟩ .x .x) (.n ⟨43663189,9,[22355552764],1139⟩ .x .x)) (.n ⟨43689767,6,[],157125⟩ (.n ⟨43675441,6,[],765444727⟩ .x .x) .x))))
theorem t318ok : t318.valid = true := by decide +kernel
def t316 : RowTree := .n ⟨41413459,14,[21203691007,1357036224511],26061⟩ t317 t318
theorem t316ok : t316.valid = true := by
  change (_ && t317.valid && t318.valid) = true
  rw [t317ok,t318ok]
  decide +kernel
def t320 : RowTree := (.n ⟨44502463,19,[],159680083267⟩ (.n ⟨44420401,6,[],0⟩ (.n ⟨44346241,9,[],6939869955063⟩ (.n ⟨43966543,5,[1406929374],0⟩ (.n ⟨43952117,5,[],0⟩ .x .x) (.n ⟨43966603,5,[],0⟩ .x .x)) (.n ⟨44401867,2,[],0⟩ (.n ⟨44349241,2,[],3703⟩ .x .x) (.n ⟨44404291,3,[],4831⟩ .x .x))) (.n ⟨44441491,7,[5688510847],0⟩ (.n ⟨44439527,7,[711032431,2844129727],0⟩ (.n ⟨44422687,12,[],497⟩ .x .x) (.n ⟨44441407,7,[355531254],0⟩ .x .x)) (.n ⟨44448541,4,[1422353311],0⟩ (.n ⟨44448427,5,[355587414],0⟩ .x .x) .x))) (.n ⟨44750371,7,[22912189951],1217⟩ (.n ⟨44695211,15,[183071584255],57983211⟩ (.n ⟨44678611,12,[91501795327],3395350237⟩ (.n ⟨44678527,10,[91501623295],109633⟩ .x .x) (.n ⟨44678653,6,[],0⟩ .x .x)) (.n ⟨44731051,14,[],7524046586323⟩ (.n ⟨44728351,21,[],32335⟩ .x .x) .x)) (.n ⟨44791123,22,[],11235672319⟩ (.n ⟨44782651,13,[91714869247],483⟩ (.n ⟨44772913,3,[1432733214],0⟩ .x .x) (.n ⟨44785969,1,[],0⟩ .x .x)) (.n ⟨45075073,17,[23078437374],0⟩ (.n ⟨44791513,12,[],0⟩ .x .x) .x))))
theorem t320ok : t320.valid = true := by decide +kernel
def t321 : RowTree := (.n ⟨46972867,8,[],0⟩ (.n ⟨45219319,1,[361754548],0⟩ (.n ⟨45180337,2,[],0⟩ (.n ⟨45088639,19,[],22626545⟩ (.n ⟨45083263,16,[],231⟩ .x .x) (.n ⟨45180047,1,[],0⟩ .x .x)) (.n ⟨45212569,1,[],0⟩ (.n ⟨45180377,3,[],4849⟩ .x .x) .x)) (.n ⟨46137211,20,[369097684,377956032510],85737727⟩ (.n ⟨46131667,17,[],13910357⟩ (.n ⟨45935591,2,[],0⟩ .x .x) (.n ⟨46136981,15,[],172129⟩ .x .x)) (.n ⟨46964327,2,[],0⟩ (.n ⟨46581949,1,[],0⟩ .x .x) .x))) (.n ⟨47352077,12,[],14386381583364697⟩ (.n ⟨47316263,14,[193807413244],226486153471⟩ (.n ⟨47009647,5,[6017234815],349⟩ (.n ⟨46972927,5,[],13912667⟩ .x .x) (.n ⟨47018803,6,[],0⟩ .x .x)) (.n ⟨47349481,17,[6206191173630],1341374961⟩ (.n ⟨47325407,12,[757206510],5423855⟩ .x .x) .x)) (.n ⟨47690449,7,[],93795⟩ (.n ⟨47471503,14,[24305409535],0⟩ (.n ⟨47470949,4,[],0⟩ .x .x) (.n ⟨47617489,2,[],3449⟩ .x .x)) (.n ⟨47694991,21,[6104958847,390717366270],39112673⟩ (.n ⟨47694781,16,[24419727871,390715645948],12304975⟩ .x .x) .x))))
theorem t321ok : t321.valid = true := by decide +kernel
def t319 : RowTree := .n ⟨45083221,16,[],164558950617⟩ t320 t321
theorem t319ok : t319.valid = true := by
  change (_ && t320.valid && t321.valid) = true
  rw [t320ok,t321ok]
  decide +kernel
def t315 : RowTree := .n ⟨43879187,4,[],0⟩ t316 t319
theorem t315ok : t315.valid = true := by
  change (_ && t316.valid && t319.valid) = true
  rw [t316ok,t319ok]
  decide +kernel
def t307 : RowTree := .n ⟨40535069,5,[],43097⟩ t308 t315
theorem t307ok : t307.valid = true := by
  change (_ && t308.valid && t315.valid) = true
  rw [t308ok,t315ok]
  decide +kernel
def t291 : RowTree := .n ⟨35955097,10,[4602252414],0⟩ t292 t307
theorem t291ok : t291.valid = true := by
  change (_ && t292.valid && t307.valid) = true
  rw [t292ok,t307ok]
  decide +kernel
def t259 : RowTree := .n ⟨27784489,15,[],73499120550119⟩ t260 t291
theorem t259ok : t259.valid = true := by
  change (_ && t260.valid && t291.valid) = true
  rw [t260ok,t291ok]
  decide +kernel
def t327 : RowTree := (.n ⟨48229063,7,[],241⟩ (.n ⟨47814661,8,[382517287,1530069148],0⟩ (.n ⟨47776087,10,[],0⟩ (.n ⟨47717233,8,[],0⟩ (.n ⟨47699563,18,[],2015⟩ .x .x) (.n ⟨47724881,16,[],6852461401⟩ .x .x)) (.n ⟨47791693,8,[],0⟩ (.n ⟨47788681,5,[],881⟩ .x .x) (.n ⟨47792707,2,[],0⟩ .x .x))) (.n ⟨48196627,6,[],0⟩ (.n ⟨47972291,3,[],0⟩ (.n ⟨47962531,7,[],744518725⟩ .x .x) (.n ⟨48190633,2,[],0⟩ .x .x)) (.n ⟨48203231,7,[771251694],81021⟩ (.n ⟨48196723,17,[394827554814],0⟩ .x .x) .x))) (.n ⟨48576223,18,[],191179⟩ (.n ⟨48553859,5,[],0⟩ (.n ⟨48548057,1,[],0⟩ (.n ⟨48300811,4,[],0⟩ .x .x) (.n ⟨48553273,2,[],0⟩ .x .x)) (.n ⟨48576127,7,[6217744255],0⟩ (.n ⟨48572257,2,[],0⟩ .x .x) .x)) (.n ⟨48892079,13,[50065488895],0⟩ (.n ⟨48746109,7,[24958007805],5590623⟩ (.n ⟨48583289,5,[],5099⟩ .x .x) (.n ⟨48746111,15,[779937775],0⟩ .x .x)) (.n ⟨48917689,14,[391341511,100183427071],0⟩ (.n ⟨48915037,5,[],1363⟩ .x .x) .x))))
theorem t327ok : t327.valid = true := by decide +kernel
def t328 : RowTree := (.n ⟨50063201,18,[52495071051775],3886031⟩ (.n ⟨49353433,4,[],879⟩ (.n ⟨49211527,16,[],489⟩ (.n ⟨49203337,6,[],25595⟩ (.n ⟨48936199,16,[6263833470],3753083⟩ .x .x) (.n ⟨49209343,19,[],62013981919⟩ .x .x)) (.n ⟨49277009,15,[],63507841255⟩ (.n ⟨49217527,13,[393740215],0⟩ .x .x) (.n ⟨49282931,17,[],0⟩ .x .x))) (.n ⟨49722367,10,[],237⟩ (.n ⟨49712083,2,[],0⟩ (.n ⟨49353511,8,[1579312348],4571⟩ .x .x) (.n ⟨49720547,4,[],28153⟩ .x .x)) (.n ⟨49748401,11,[],355⟩ (.n ⟨49747297,14,[1630119428095],25315⟩ .x .x) .x))) (.n ⟨50200573,13,[],26747⟩ (.n ⟨50145301,20,[1604649628,102697576444],240786383291131⟩ (.n ⟨50138623,21,[],97703936355⟩ (.n ⟨50137111,13,[1604387550,410723213311,1642892853247],11982683⟩ .x .x) (.n ⟨50142241,17,[6572243812348],1147⟩ .x .x)) (.n ⟨50200543,17,[],0⟩ (.n ⟨50200193,6,[803203087],0⟩ .x .x) .x)) (.n ⟨51027511,5,[408220087],0⟩ (.n ⟨51018313,14,[1632586015,417942020094],59135⟩ (.n ⟨50317313,11,[],1913⟩ .x .x) (.n ⟨51022123,7,[1632707935],479⟩ .x .x)) (.n ⟨51419959,7,[],229⟩ (.n ⟨51414529,5,[1645264927],32635⟩ .x .x) .x))))
theorem t328ok : t328.valid = true := by decide +kernel
def t326 : RowTree := .n ⟨48930047,13,[3131523007,12526092030],229⟩ t327 t328
theorem t326ok : t326.valid = true := by
  change (_ && t327.valid && t328.valid) = true
  rw [t327ok,t328ok]
  decide +kernel
def t330 : RowTree := (.n ⟨51876341,4,[],0⟩ (.n ⟨51711691,1,[413693527],0⟩ (.n ⟨51534187,2,[412273494],0⟩ (.n ⟨51440671,11,[105350494207],343⟩ (.n ⟨51440569,4,[1646098207],3029⟩ .x .x) (.n ⟨51470233,6,[],0⟩ .x .x)) (.n ⟨51564031,14,[],181897123571200455⟩ (.n ⟨51534313,4,[],30827⟩ .x .x) (.n ⟨51670363,6,[],0⟩ .x .x))) (.n ⟨51850111,1,[],0⟩ (.n ⟨51717157,12,[105916737534],479⟩ (.n ⟨51717067,9,[],710428125⟩ .x .x) (.n ⟨51835009,8,[],495⟩ .x .x)) (.n ⟨51860197,6,[6638105214],0⟩ (.n ⟨51856873,2,[],0⟩ .x .x) .x))) (.n ⟨51963643,7,[],0⟩ (.n ⟨51940093,18,[],7455351⟩ (.n ⟨51905407,14,[6643892095,1700836376574],0⟩ (.n ⟨51905281,8,[415242247],95581⟩ .x .x) (.n ⟨51937153,7,[],56054473⟩ .x .x)) (.n ⟨51955513,2,[],0⟩ (.n ⟨51943411,11,[415547284,1662189148],309603⟩ .x .x) .x)) (.n ⟨52249801,17,[107007592447],94692736837⟩ (.n ⟨52073039,4,[],0⟩ (.n ⟨52026577,10,[416212614],6255⟩ .x .x) (.n ⟨52107961,6,[6669819007],0⟩ .x .x)) (.n ⟨52313803,7,[],737⟩ (.n ⟨52296961,3,[418375684],0⟩ .x .x) .x))))
theorem t330ok : t330.valid = true := by decide +kernel
def t331 : RowTree := (.n ⟨52936483,8,[27103479295],6337⟩ (.n ⟨52531391,12,[],753052609⟩ (.n ⟨52520329,7,[6722602110],0⟩ (.n ⟨52349881,6,[1675196188],0⟩ (.n ⟨52337683,4,[1674805855],0⟩ .x .x) (.n ⟨52435777,3,[419486214],0⟩ .x .x)) (.n ⟨52522909,4,[],241⟩ (.n ⟨52522891,15,[420183124],758469857⟩ .x .x) .x)) (.n ⟨52821613,7,[1690291615],31945⟩ (.n ⟨52573301,2,[841172814],0⟩ (.n ⟨52541431,6,[],5423427⟩ .x .x) (.n ⟨52768741,16,[432281526270],102835470815⟩ .x .x)) (.n ⟨52935451,1,[423483604],0⟩ (.n ⟨52927391,2,[],0⟩ .x .x) .x))) (.n ⟨53386693,3,[],24825⟩ (.n ⟨53320447,1,[],1271⟩ (.n ⟨52945013,13,[],241⟩ (.n ⟨52944847,10,[],2559⟩ .x .x) (.n ⟨53016979,11,[6786173311],1545629257⟩ .x .x)) (.n ⟨53386609,13,[],38535255639511⟩ (.n ⟨53338937,4,[],0⟩ .x .x) .x)) (.n ⟨53541293,2,[],0⟩ (.n ⟨53521771,2,[],0⟩ (.n ⟨53512811,5,[],0⟩ .x .x) (.n ⟨53532979,3,[],3797⟩ .x .x)) (.n ⟨53593717,4,[],0⟩ (.n ⟨53562379,1,[428499028],0⟩ .x .x) .x))))
theorem t331ok : t331.valid = true := by decide +kernel
def t329 : RowTree := .n ⟨52314103,16,[],2153647221729⟩ t330 t331
theorem t329ok : t329.valid = true := by
  change (_ && t330.valid && t331.valid) = true
  rw [t330ok,t331ok]
  decide +kernel
def t325 : RowTree := .n ⟨51428863,8,[],3935⟩ t326 t329
theorem t325ok : t325.valid = true := by
  change (_ && t326.valid && t329.valid) = true
  rw [t326ok,t329ok]
  decide +kernel
def t334 : RowTree := (.n ⟨54525523,21,[1744816734],3752909⟩ (.n ⟨54073681,10,[1730357788],47319⟩ (.n ⟨53995063,13,[],0⟩ (.n ⟨53936251,6,[6903840124],0⟩ (.n ⟨53935937,1,[],0⟩ .x .x) (.n ⟨53994763,17,[],3752319⟩ .x .x)) (.n ⟨54001663,24,[113249695563775],7418309⟩ (.n ⟨54001561,17,[432012487,28312370413564],60439203365187⟩ .x .x) (.n ⟨54037357,1,[],849⟩ .x .x))) (.n ⟨54395027,1,[],0⟩ (.n ⟨54238609,1,[],27329⟩ (.n ⟨54233191,6,[433865527],42949⟩ .x .x) (.n ⟨54270529,6,[],331930969835⟩ .x .x)) (.n ⟨54493183,16,[],5620083⟩ (.n ⟨54462847,7,[],231⟩ .x .x) .x))) (.n ⟨55058419,3,[],0⟩ (.n ⟨54781397,6,[],0⟩ (.n ⟨54660181,12,[437281447],7360379⟩ (.n ⟨54632833,5,[1748250655],0⟩ .x .x) (.n ⟨54691307,2,[],341⟩ .x .x)) (.n ⟨55025297,5,[],0⟩ (.n ⟨54966361,4,[],29114981⟩ .x .x) .x)) (.n ⟨55211599,8,[441692788],0⟩ (.n ⟨55106047,19,[],86720892117⟩ (.n ⟨55102909,14,[1805612122110],5396880084746747⟩ .x .x) (.n ⟨55118047,8,[],1247⟩ .x .x)) (.n ⟨55221553,9,[28273435135],6981⟩ (.n ⟨55216171,2,[441729364],0⟩ .x .x) .x))))
theorem t334ok : t334.valid = true := by decide +kernel
def t335 : RowTree := (.n ⟨55985407,6,[447883254],0⟩ (.n ⟨55684873,4,[],229⟩ (.n ⟨55640833,6,[],507⟩ (.n ⟨55381783,5,[],0⟩ (.n ⟨55331113,7,[],601⟩ .x .x) (.n ⟨55539979,3,[1777279327],0⟩ .x .x)) (.n ⟨55646257,13,[],100090111⟩ (.n ⟨55641463,2,[],0⟩ .x .x) .x)) (.n ⟨55903093,4,[],0⟩ (.n ⟨55820657,7,[893130508,14290088190],0⟩ (.n ⟨55689121,2,[],0⟩ .x .x) (.n ⟨55887193,5,[],41961⟩ .x .x)) (.n ⟨55984837,1,[],1097⟩ (.n ⟨55936087,7,[],0⟩ .x .x) .x))) (.n ⟨56447779,1,[451582228],0⟩ (.n ⟨56203211,8,[],0⟩ (.n ⟨56028533,4,[],423381825⟩ (.n ⟨56014673,8,[57359025148],0⟩ .x .x) (.n ⟨56196607,6,[],0⟩ .x .x)) (.n ⟨56214833,8,[899437327],373⟩ (.n ⟨56213431,7,[449707444],0⟩ .x .x) .x)) (.n ⟨56545833,1,[],0⟩ (.n ⟨56460931,6,[],0⟩ (.n ⟨56453659,2,[],0⟩ .x .x) (.n ⟨56538241,1,[],0⟩ .x .x)) (.n ⟨56663587,10,[453308695],143201⟩ (.n ⟨56589823,8,[1810874335],0⟩ .x .x) .x))))
theorem t335ok : t335.valid = true := by decide +kernel
def t333 : RowTree := .n ⟨55221589,10,[],2608416609⟩ t334 t335
theorem t333ok : t333.valid = true := by
  change (_ && t334.valid && t335.valid) = true
  rw [t334ok,t335ok]
  decide +kernel
def t337 : RowTree := (.n ⟨58358537,4,[],3153⟩ (.n ⟨57676943,5,[],41313⟩ (.n ⟨57165113,2,[],751⟩ (.n ⟨56754001,3,[],0⟩ (.n ⟨56747791,3,[],1879⟩ .x .x) (.n ⟨57110527,8,[],763⟩ .x .x)) (.n ⟨57236741,8,[14652605695],0⟩ (.n ⟨57194551,10,[],597⟩ .x .x) (.n ⟨57321577,11,[117394589695],2925⟩ .x .x))) (.n ⟨57896173,5,[],0⟩ (.n ⟨57869281,14,[7407267967],479⟩ (.n ⟨57772927,9,[462183414],0⟩ .x .x) (.n ⟨57885797,1,[],0⟩ .x .x)) (.n ⟨57968893,14,[29680073215],0⟩ (.n ⟨57968863,8,[],0⟩ .x .x) .x))) (.n ⟨58955219,16,[3773134014],0⟩ (.n ⟨58686241,6,[7511838847],373⟩ (.n ⟨58496551,15,[],677458499⟩ (.n ⟨58450753,16,[],429513299⟩ .x .x) (.n ⟨58502173,3,[],44631⟩ .x .x)) (.n ⟨58873249,2,[],0⟩ (.n ⟨58872763,8,[],121063631⟩ .x .x) .x)) (.n ⟨59426083,8,[1901634655],3277⟩ (.n ⟨59072653,9,[],355⟩ (.n ⟨59001533,7,[],1641⟩ .x .x) (.n ⟨59347523,6,[],0⟩ .x .x)) (.n ⟨59453803,5,[],5847⟩ (.n ⟨59441689,3,[475533511],61555⟩ .x .x) .x))))
theorem t337ok : t337.valid = true := by decide +kernel
def t338 : RowTree := (.n ⟨61275943,4,[],0⟩ (.n ⟨60358481,4,[965735694],0⟩ (.n ⟨60228761,16,[246697005055],41453⟩ (.n ⟨59761627,4,[478093015],0⟩ (.n ⟨59736031,19,[7646211964,122339391487,489357565948],25052017⟩ .x .x) (.n ⟨59768831,15,[3917010108414],0⟩ .x .x)) (.n ⟨60358303,6,[],0⟩ (.n ⟨60331223,5,[965299564],483⟩ .x .x) .x)) (.n ⟨60739337,8,[971829391],229⟩ (.n ⟨60441389,2,[],0⟩ (.n ⟨60368383,9,[30908612095],0⟩ .x .x) (.n ⟨60715271,13,[],1991⟩ .x .x)) (.n ⟨60833713,16,[],3183⟩ (.n ⟨60833533,16,[1946673054],0⟩ .x .x) .x))) (.n ⟨61489837,4,[491918695],0⟩ (.n ⟨61337671,1,[],455⟩ (.n ⟨61321459,8,[490571670],8308679⟩ (.n ⟨61290403,7,[31380686334],0⟩ .x .x) (.n ⟨61336453,16,[],480272833⟩ .x .x)) (.n ⟨61486543,1,[],0⟩ (.n ⟨61411993,2,[],0⟩ .x .x) .x)) (.n ⟨61590973,12,[1970911134],1147⟩ (.n ⟨61504831,5,[],969⟩ (.n ⟨61501213,5,[],47079⟩ .x .x) (.n ⟨61575901,13,[492607204,1970428830,31526861311],0⟩ .x .x)) (.n ⟨61865807,3,[],0⟩ (.n ⟨61791937,16,[7909367934],6367⟩ .x .x) .x))))
theorem t338ok : t338.valid = true := by decide +kernel
def t336 : RowTree := .n ⟨59574253,9,[],453⟩ t337 t338
theorem t336ok : t336.valid = true := by
  change (_ && t337.valid && t338.valid) = true
  rw [t337ok,t338ok]
  decide +kernel
def t332 : RowTree := .n ⟨56664133,6,[],0⟩ t333 t336
theorem t332ok : t332.valid = true := by
  change (_ && t333.valid && t336.valid) = true
  rw [t333ok,t336ok]
  decide +kernel
def t324 : RowTree := .n ⟨53797187,13,[],2081520447457089341637⟩ t325 t332
theorem t324ok : t324.valid = true := by
  change (_ && t325.valid && t332.valid) = true
  rw [t325ok,t332ok]
  decide +kernel
def t342 : RowTree := (.n ⟨63426721,13,[],1405⟩ (.n ⟨62709727,5,[],0⟩ (.n ⟨61895551,7,[],483⟩ (.n ⟨61890463,9,[1980494815],0⟩ (.n ⟨61890337,9,[495122694],0⟩ .x .x) (.n ⟨61895473,8,[31690482175],237⟩ .x .x)) (.n ⟨62558857,5,[],6391⟩ (.n ⟨62031979,2,[496255831],0⟩ .x .x) (.n ⟨62619349,4,[2003819164],45435⟩ .x .x))) (.n ⟨63403267,8,[],0⟩ (.n ⟨63172891,1,[505383124],0⟩ (.n ⟨63054907,1,[],1133⟩ .x .x) (.n ⟨63173461,7,[],467⟩ .x .x)) (.n ⟨63422761,16,[32472453628],905220013237650265⟩ (.n ⟨63410983,15,[2029151454,8311404363775],90131963⟩ .x .x) .x))) (.n ⟨63831577,20,[8170441855],7270045106909⟩ (.n ⟨63504883,4,[],0⟩ (.n ⟨63463423,17,[2030829535,8318277779455],0⟩ (.n ⟨63463297,13,[],449⟩ .x .x) (.n ⟨63465373,3,[2030891934],0⟩ .x .x)) (.n ⟨63647447,7,[4073436604],235⟩ (.n ⟨63548767,7,[],25411⟩ .x .x) .x)) (.n ⟨63962953,21,[2046814495],0⟩ (.n ⟨63926143,32,[32730185214],3454681⟩ (.n ⟨63918661,12,[130905417724],241⟩ .x .x) (.n ⟨63955267,20,[],0⟩ .x .x)) (.n ⟨63968767,13,[],2405192817⟩ (.n ⟨63963007,16,[511704054,8187264894],275163⟩ .x .x) .x))))
theorem t342ok : t342.valid = true := by decide +kernel
def t343 : RowTree := (.n ⟨64710637,5,[],241⟩ (.n ⟨64487743,3,[],0⟩ (.n ⟨64130329,6,[],41839⟩ (.n ⟨64113319,9,[8206504830],256579⟩ (.n ⟨64100401,8,[512803207],949899647⟩ .x .x) (.n ⟨64115453,12,[],73384267⟩ .x .x)) (.n ⟨64160377,7,[],0⟩ (.n ⟨64143613,9,[],329⟩ .x .x) (.n ⟨64179839,3,[],0⟩ .x .x))) (.n ⟨64595071,4,[516760564],0⟩ (.n ⟨64503427,12,[516027415],331⟩ (.n ⟨64502791,20,[8454509821950],34418080924013⟩ .x .x) (.n ⟨64509913,2,[],0⟩ .x .x)) (.n ⟨64639327,7,[],231⟩ (.n ⟨64600897,8,[8268914814],0⟩ .x .x) .x))) (.n ⟨65003713,16,[33281901055],69853771678687⟩ (.n ⟨64979203,20,[8516954095614],589⟩ (.n ⟨64930057,12,[519440455,8311047294],91515⟩ (.n ⟨64741651,12,[],5382558661231441⟩ .x .x) (.n ⟨64946143,19,[8512620855295],3757851091⟩ .x .x)) (.n ⟨65003683,13,[2080117854],229⟩ (.n ⟨64983427,15,[2129376935934],28659⟩ .x .x) .x)) (.n ⟨65502209,3,[],0⟩ (.n ⟨65215391,2,[],329⟩ (.n ⟨65011447,23,[8321465214,133143443455],0⟩ .x .x) (.n ⟨65231989,6,[],3785053⟩ .x .x)) (.n ⟨65575037,1,[],0⟩ (.n ⟨65502809,3,[],0⟩ .x .x) .x))))
theorem t343ok : t343.valid = true := by decide +kernel
def t341 : RowTree := .n ⟨64017097,4,[],0⟩ t342 t343
theorem t341ok : t341.valid = true := by
  change (_ && t342.valid && t343.valid) = true
  rw [t342ok,t343ok]
  decide +kernel
def t345 : RowTree := (.n ⟨66105913,2,[],0⟩ (.n ⟨65948503,2,[],0⟩ (.n ⟨65694767,16,[1051116268],10277483⟩ (.n ⟨65637541,12,[],442215⟩ (.n ⟨65583103,6,[],0⟩ .x .x) (.n ⟨65638933,13,[],349⟩ .x .x)) (.n ⟨65786501,3,[],25541⟩ (.n ⟨65749741,3,[],497⟩ .x .x) (.n ⟨65786981,6,[1052591694],0⟩ .x .x))) (.n ⟨66032887,4,[],0⟩ (.n ⟨66025159,9,[],0⟩ (.n ⟨65961797,7,[1055388748,16886220031],1117⟩ .x .x) (.n ⟨66032761,9,[8452193404],1021⟩ .x .x)) (.n ⟨66095923,6,[2115069534],0⟩ (.n ⟨66056449,6,[2113806367],0⟩ .x .x) .x))) (.n ⟨66236101,5,[8478220927],887⟩ (.n ⟨66218209,10,[],6765⟩ (.n ⟨66115933,6,[],2511⟩ (.n ⟨66113041,10,[],0⟩ .x .x) (.n ⟨66120391,4,[],0⟩ .x .x)) (.n ⟨66234367,15,[529874934],121715641549⟩ (.n ⟨66231391,8,[],0⟩ .x .x) .x)) (.n ⟨66576067,22,[8521736575],373⟩ (.n ⟨66314963,6,[],0⟩ (.n ⟨66267457,1,[],0⟩ .x .x) (.n ⟨66572383,16,[],165788089631103⟩ .x .x)) (.n ⟨66624769,7,[],1259⟩ (.n ⟨66584449,26,[2234203366227964],6111469⟩ .x .x) .x))))
theorem t345ok : t345.valid = true := by decide +kernel
def t346 : RowTree := (.n ⟨67342291,5,[],9882989⟩ (.n ⟨66848101,7,[2139139231,8556556927],2417⟩ (.n ⟨66789113,3,[],0⟩ (.n ⟨66666493,17,[],1605753439⟩ (.n ⟨66626431,10,[8528183164],31247827⟩ .x .x) (.n ⟨66786763,7,[],0⟩ .x .x)) (.n ⟨66837203,9,[],12226976039361⟩ (.n ⟨66802087,2,[],0⟩ .x .x) .x)) (.n ⟨67268671,24,[538149364],1365⟩ (.n ⟨67108351,26,[2147467230,8796025782268],1280689657⟩ (.n ⟨66853519,16,[8557250430,34229001724],2017300103911⟩ .x .x) (.n ⟨67160521,3,[],0⟩ .x .x)) (.n ⟨67338211,9,[137908656127],0⟩ (.n ⟨67280893,12,[551165075455],633⟩ .x .x) .x))) (.n ⟨67412647,14,[8628818814,2208977616894],0⟩ (.n ⟨67374421,10,[],96064266483⟩ (.n ⟨67362223,12,[],30786119⟩ (.n ⟨67346143,14,[551699603455],0⟩ .x .x) (.n ⟨67362527,15,[],261729961299⟩ .x .x)) (.n ⟨67404679,3,[2156949724],255⟩ (.n ⟨67400743,12,[],26977⟩ .x .x) .x)) (.n ⟨67764223,10,[],5981175⟩ (.n ⟨67763707,5,[],0⟩ (.n ⟨67674101,3,[],0⟩ .x .x) (.n ⟨67764133,9,[],0⟩ .x .x)) (.n ⟨68672951,4,[1098767214],0⟩ (.n ⟨68440427,11,[17520749308],77253077⟩ .x .x) .x))))
theorem t346ok : t346.valid = true := by decide +kernel
def t344 : RowTree := .n ⟨66625921,4,[533007364,2132029471],0⟩ t345 t346
theorem t344ok : t344.valid = true := by
  change (_ && t345.valid && t346.valid) = true
  rw [t345ok,t346ok]
  decide +kernel
def t340 : RowTree := .n ⟨65582071,4,[],467⟩ t341 t344
theorem t340ok : t340.valid = true := by
  change (_ && t341.valid && t344.valid) = true
  rw [t341ok,t344ok]
  decide +kernel
def t349 : RowTree := (.n ⟨70966657,3,[],4317⟩ (.n ⟨69689497,14,[],349⟩ (.n ⟨69021493,5,[],323⟩ (.n ⟨68946853,15,[],25163⟩ (.n ⟨68941267,8,[],45287⟩ .x .x) (.n ⟨69013153,3,[2208420894],0⟩ .x .x)) (.n ⟨69147181,6,[553177444],383⟩ (.n ⟨69025087,6,[],613⟩ .x .x) (.n ⟨69687133,7,[2229988255],0⟩ .x .x))) (.n ⟨70354063,2,[],0⟩ (.n ⟨69821881,9,[558575044],1259⟩ (.n ⟨69691519,5,[],0⟩ .x .x) (.n ⟨69822061,17,[],3313631983114353885533⟩ .x .x)) (.n ⟨70907989,8,[567263910,9076222588],583⟩ (.n ⟨70907041,6,[],0⟩ .x .x) .x))) (.n ⟨71417621,5,[],0⟩ (.n ⟨71415811,4,[571326484],0⟩ (.n ⟨71310403,5,[2281932895],0⟩ (.n ⟨71277169,2,[],0⟩ .x .x) (.n ⟨71414209,2,[],613⟩ .x .x)) (.n ⟨71417489,3,[],0⟩ (.n ⟨71415871,7,[],12031423437⟩ .x .x) .x)) (.n ⟨71931697,6,[575453575],0⟩ (.n ⟨71763131,6,[],1511⟩ (.n ⟨71420257,3,[],3809⟩ .x .x) (.n ⟨71931563,5,[],0⟩ .x .x)) (.n ⟨71984743,3,[2303511775],0⟩ (.n ⟨71931893,9,[],744697807⟩ .x .x) .x))))
theorem t349ok : t349.valid = true := by decide +kernel
def t350 : RowTree := (.n ⟨72696727,8,[],627⟩ (.n ⟨72546049,25,[9508755734527,152140091752447],412653622227136725⟩ (.n ⟨72238657,15,[577909255,9246548094],0⟩ (.n ⟨71997697,13,[],583⟩ (.n ⟨71993653,7,[],0⟩ .x .x) (.n ⟨71997721,15,[],2599145615435473⟩ .x .x)) (.n ⟨72539977,1,[],0⟩ (.n ⟨72476629,13,[579813031],3371621321⟩ .x .x) .x)) (.n ⟨72653101,13,[2324899230,148793550847],364293144813⟩ (.n ⟨72564391,14,[9288242044,148611872764],0⟩ (.n ⟨72551449,1,[580411591],0⟩ .x .x) (.n ⟨72631681,9,[581053444],435504733⟩ .x .x)) (.n ⟨72683533,12,[],2939306463⟩ (.n ⟨72683497,12,[],1099⟩ .x .x) .x))) (.n ⟨73269247,14,[586153975,150055417854],0⟩ (.n ⟨73203583,9,[2342514654],0⟩ (.n ⟨72807961,13,[],66548956231⟩ (.n ⟨72800653,14,[2329620894],109391⟩ .x .x) (.n ⟨73092599,1,[],0⟩ .x .x)) (.n ⟨73268689,12,[],0⟩ (.n ⟨73225213,14,[],0⟩ .x .x) .x)) (.n ⟨73671811,13,[37719967228],17393003066540499⟩ (.n ⟨73499497,3,[],0⟩ (.n ⟨73491217,7,[],0⟩ .x .x) (.n ⟨73667957,12,[1178687310],5713⟩ .x .x)) (.n ⟨74161663,18,[],5365⟩ (.n ⟨74153123,7,[4745799871],1659⟩ .x .x) .x))))
theorem t350ok : t350.valid = true := by decide +kernel
def t348 : RowTree := .n ⟨71992363,11,[36860089854],0⟩ t349 t350
theorem t348ok : t348.valid = true := by
  change (_ && t349.valid && t350.valid) = true
  rw [t349ok,t350ok]
  decide +kernel
def t352 : RowTree := (.n ⟨75517669,8,[],2015⟩ (.n ⟨74973181,9,[9596567167,153545074684],0⟩ (.n ⟨74928857,9,[],0⟩ (.n ⟨74812027,1,[],2651⟩ (.n ⟨74675119,4,[],0⟩ .x .x) (.n ⟨74841541,2,[],0⟩ .x .x)) (.n ⟨74963603,6,[1199417644],3791⟩ (.n ⟨74941303,1,[],0⟩ .x .x) (.n ⟨74973041,7,[19193098494],0⟩ .x .x))) (.n ⟨75440347,3,[603522774],0⟩ (.n ⟨75397417,5,[9650869375],0⟩ (.n ⟨74978881,3,[],444191437⟩ .x .x) (.n ⟨75412873,1,[],0⟩ .x .x)) (.n ⟨75504763,9,[38658438655],341⟩ (.n ⟨75456487,12,[9658430335],0⟩ .x .x) .x))) (.n ⟨76545829,12,[2449466527],255⟩ (.n ⟨76012003,13,[],1749⟩ (.n ⟨75671521,12,[605372164],0⟩ (.n ⟨75518801,4,[1208300814],0⟩ .x .x) (.n ⟨75938761,3,[],349⟩ .x .x)) (.n ⟨76536631,6,[],0⟩ (.n ⟨76528513,10,[2448912415],0⟩ .x .x) .x)) (.n ⟨76758793,1,[],0⟩ (.n ⟨76616191,9,[],229⟩ (.n ⟨76578841,6,[],1843422049⟩ .x .x) (.n ⟨76728329,2,[],0⟩ .x .x)) (.n ⟨76888351,9,[],227925⟩ (.n ⟨76845859,3,[2459067484],255⟩ .x .x) .x))))
theorem t352ok : t352.valid = true := by decide +kernel
def t353 : RowTree := (.n ⟨77504171,5,[],591⟩ (.n ⟨77181823,8,[39517093375],80601⟩ (.n ⟨76943203,7,[],633⟩ (.n ⟨76933271,8,[],0⟩ (.n ⟨76923607,16,[9846221694],0⟩ .x .x) (.n ⟨76943143,2,[],0⟩ .x .x)) (.n ⟨77009731,1,[616077844],0⟩ (.n ⟨76980619,8,[],26109⟩ .x .x) .x)) (.n ⟨77502391,3,[620019127],0⟩ (.n ⟨77388181,2,[],0⟩ (.n ⟨77181913,7,[],0⟩ .x .x) (.n ⟨77497771,1,[619982167],0⟩ .x .x)) (.n ⟨77504081,7,[1240065294],0⟩ (.n ⟨77504023,6,[],0⟩ .x .x) .x))) (.n ⟨77939137,8,[],1755⟩ (.n ⟨77793593,1,[],0⟩ (.n ⟨77553001,14,[9926784124],28656833⟩ (.n ⟨77507377,3,[],879⟩ .x .x) (.n ⟨77585041,14,[158894163967],228063⟩ .x .x)) (.n ⟨77895661,1,[],0⟩ (.n ⟨77793727,8,[],0⟩ .x .x) .x)) (.n ⟨78167833,3,[],0⟩ (.n ⟨78162913,19,[2501213214,10244969332734],6111487⟩ (.n ⟨78009121,19,[624072964],537322967273⟩ .x .x) (.n ⟨78164551,1,[625316404],0⟩ .x .x)) (.n ⟨78171193,4,[],0⟩ (.n ⟨78169243,1,[],0⟩ .x .x) .x))))
theorem t353ok : t353.valid = true := by decide +kernel
def t351 : RowTree := .n ⟨76898627,13,[],0⟩ t352 t353
theorem t351ok : t351.valid = true := by
  change (_ && t352.valid && t353.valid) = true
  rw [t352ok,t353ok]
  decide +kernel
def t347 : RowTree := .n ⟨74243213,19,[19006262527],482850496355346151⟩ t348 t351
theorem t347ok : t347.valid = true := by
  change (_ && t348.valid && t351.valid) = true
  rw [t348ok,t351ok]
  decide +kernel
def t339 : RowTree := .n ⟨68941037,5,[1103056590],0⟩ t340 t347
theorem t339ok : t339.valid = true := by
  change (_ && t340.valid && t347.valid) = true
  rw [t340ok,t347ok]
  decide +kernel
def t323 : RowTree := .n ⟨61890259,14,[],64449⟩ t324 t339
theorem t323ok : t323.valid = true := by
  change (_ && t324.valid && t339.valid) = true
  rw [t324ok,t339ok]
  decide +kernel
def t358 : RowTree := (.n ⟨79179763,2,[],0⟩ (.n ⟨78829567,12,[630636535],0⟩ (.n ⟨78543499,14,[2513391967,2573713375231],603⟩ (.n ⟨78508543,8,[],241⟩ (.n ⟨78454627,5,[627637015,10042192254],0⟩ .x .x) (.n ⟨78538783,13,[],359⟩ .x .x)) (.n ⟨78773671,13,[10083029884],20594943⟩ (.n ⟨78586141,7,[],4317⟩ .x .x) (.n ⟨78786481,7,[],1777⟩ .x .x))) (.n ⟨79136611,9,[],118637677⟩ (.n ⟨78951967,8,[],255⟩ (.n ⟨78908833,17,[2525082654,40401322495,646421159935],1629⟩ .x .x) (.n ⟨79133251,1,[],0⟩ .x .x)) (.n ⟨79167337,10,[],237⟩ (.n ⟨79157371,10,[162114295807],845⟩ .x .x) .x))) (.n ⟨79459201,8,[635673604,2542694428],0⟩ (.n ⟨79314943,6,[],0⟩ (.n ⟨79218641,7,[1267498255,20279972094],0⟩ (.n ⟨79190281,11,[],1749⟩ .x .x) (.n ⟨79314841,2,[],0⟩ .x .x)) (.n ⟨79435207,12,[],4943⟩ (.n ⟨79411529,13,[81317405694],27223⟩ .x .x) .x)) (.n ⟨79675879,3,[],999⟩ (.n ⟨79540633,2,[],0⟩ (.n ⟨79485463,24,[2667089563222015],3067⟩ .x .x) (.n ⟨79560097,8,[10183692414],0⟩ .x .x)) (.n ⟨79691149,13,[40801868287],114099405054848495⟩ (.n ⟨79682047,15,[],26049⟩ .x .x) .x))))
theorem t358ok : t358.valid = true := by decide +kernel
def t359 : RowTree := (.n ⟨80969297,3,[1295508750],0⟩ (.n ⟨80699161,11,[2582373150],518775⟩ (.n ⟨80336771,3,[],1015⟩ (.n ⟨80084381,13,[],2858564851⟩ (.n ⟨80082943,7,[],601⟩ .x .x) (.n ⟨80103451,3,[],373⟩ .x .x)) (.n ⟨80692363,2,[],0⟩ (.n ⟨80593921,6,[],0⟩ .x .x) (.n ⟨80693143,13,[],7913979⟩ .x .x))) (.n ⟨80791169,10,[82730157054],0⟩ (.n ⟨80738401,8,[],27005⟩ (.n ⟨80727049,16,[10581055766524],14096581061⟩ .x .x) (.n ⟨80785423,12,[2585133534,661794185214],0⟩ .x .x)) (.n ⟨80967323,6,[],126581⟩ (.n ⟨80937007,14,[],3271⟩ .x .x) .x))) (.n ⟨81115397,6,[],489⟩ (.n ⟨81070109,11,[],0⟩ (.n ⟨81064693,8,[2594070175],0⟩ (.n ⟨81030563,2,[1296489006],0⟩ .x .x) (.n ⟨81070069,3,[2594242207],0⟩ .x .x)) (.n ⟨81106693,3,[],0⟩ (.n ⟨81106471,4,[],0⟩ .x .x) .x)) (.n ⟨81344821,1,[650758564],0⟩ (.n ⟨81214897,14,[649719174],231⟩ (.n ⟨81153889,8,[649231108,41550791167],601⟩ .x .x) (.n ⟨81314047,8,[650512374,10408198015],0⟩ .x .x)) (.n ⟨81354733,8,[41653623295],0⟩ (.n ⟨81347459,1,[],0⟩ .x .x) .x))))
theorem t359ok : t359.valid = true := by decide +kernel
def t357 : RowTree := .n ⟨80068801,16,[],30437⟩ t358 t359
theorem t357ok : t357.valid = true := by
  change (_ && t358.valid && t359.valid) = true
  rw [t358ok,t359ok]
  decide +kernel
def t361 : RowTree := (.n ⟨82313059,11,[2634017884,42144286204,168577144830],589⟩ (.n ⟨81739823,2,[],41673⟩ (.n ⟨81619457,6,[5223645247],583⟩ (.n ⟨81476041,8,[2607233308,10428933247,41715732990],0⟩ (.n ⟨81475771,3,[],255⟩ .x .x) (.n ⟨81482647,12,[],48503⟩ .x .x)) (.n ⟨81672503,13,[1338122289148],1007207116239087⟩ (.n ⟨81619637,2,[],7879⟩ .x .x) (.n ⟨81708541,8,[],110608975⟩ .x .x))) (.n ⟨82040743,15,[],986726773⟩ (.n ⟨81754093,5,[],0⟩ (.n ⟨81744031,16,[],2001⟩ .x .x) (.n ⟨82018303,31,[2624585694,2752077570768894,44033241132302334],8158443564117⟩ .x .x)) (.n ⟨82302697,12,[658421575],341⟩ (.n ⟨82281763,4,[],0⟩ .x .x) .x))) (.n ⟨82706431,29,[10840497324031],13361008206457570584471893153675741725677649⟩ (.n ⟨82401029,11,[],0⟩ (.n ⟨82371271,2,[658970167],0⟩ (.n ⟨82314553,1,[],0⟩ .x .x) (.n ⟨82382539,14,[],80369⟩ .x .x)) (.n ⟨82705801,20,[661646404,2710103687167],100297080876159⟩ (.n ⟨82467899,7,[],4601⟩ .x .x) .x)) (.n ⟨82837471,16,[10603196287],24827⟩ (.n ⟨82827313,2,[],0⟩ (.n ⟨82819201,4,[],0⟩ .x .x) (.n ⟨82837267,24,[662698135,694889360654335],97907⟩ .x .x)) (.n ⟨83025211,3,[664201687],2249⟩ (.n ⟨83005777,13,[664046214],0⟩ .x .x) .x))))
theorem t361ok : t361.valid = true := by decide +kernel
def t362 : RowTree := (.n ⟨85229827,8,[],1501⟩ (.n ⟨83771383,15,[],15879279⟩ (.n ⟨83122531,3,[],28754293⟩ (.n ⟨83093321,7,[],0⟩ (.n ⟨83082887,16,[21269219068,1361230020607,5444920082430],404187381949843403⟩ .x .x) (.n ⟨83117311,7,[],125275⟩ .x .x)) (.n ⟨83756053,13,[],206407⟩ (.n ⟨83165311,5,[],237⟩ .x .x) .x)) (.n ⟨85141769,4,[],0⟩ (.n ⟨85098763,9,[43570566655],0⟩ (.n ⟨84666619,1,[],3047⟩ .x .x) (.n ⟨85104223,7,[],0⟩ .x .x)) (.n ⟨85208929,13,[],271340697333831⟩ (.n ⟨85208387,10,[1363334188,21813347070],5203⟩ .x .x) .x))) (.n ⟨86121559,7,[688972471],59233⟩ (.n ⟨85753249,16,[],10728358355⟩ (.n ⟨85263421,7,[],3927713199056178425⟩ (.n ⟨85257979,3,[682063828],3271⟩ .x .x) (.n ⟨85338679,6,[],41599697⟩ .x .x)) (.n ⟨85885321,18,[2748330270,11257160794108],6007⟩ (.n ⟨85768789,14,[],48195⟩ .x .x) .x)) (.n ⟨86644099,5,[2772611167],1139⟩ (.n ⟨86548849,3,[],12080869⟩ (.n ⟨86548753,3,[],0⟩ .x .x) (.n ⟨86578651,5,[11082067327],731932109⟩ .x .x)) (.n ⟨86810263,15,[],329⟩ (.n ⟨86690581,4,[693524644],0⟩ .x .x) .x))))
theorem t362ok : t362.valid = true := by decide +kernel
def t360 : RowTree := .n ⟨83054113,7,[],0⟩ t361 t362
theorem t360ok : t360.valid = true := by
  change (_ && t361.valid && t362.valid) = true
  rw [t361ok,t362ok]
  decide +kernel
def t356 : RowTree := .n ⟨81408013,13,[666894442495],0⟩ t357 t360
theorem t356ok : t356.valid = true := by
  change (_ && t357.valid && t360.valid) = true
  rw [t357ok,t360ok]
  decide +kernel
def t365 : RowTree := (.n ⟨88686193,6,[],0⟩ (.n ⟨87948641,2,[],0⟩ (.n ⟨87350953,19,[],969⟩ (.n ⟨87271423,14,[714927497214],0⟩ (.n ⟨87271381,18,[698171047,44682947070,2859708612604],7509⟩ .x .x) (.n ⟨87337429,11,[2794797727,178867054590],3395⟩ .x .x)) (.n ⟨87379429,5,[2796141727,11184566908],0⟩ (.n ⟨87351553,13,[],950073283⟩ .x .x) (.n ⟨87485717,2,[],467⟩ .x .x))) (.n ⟨88426613,1,[],0⟩ (.n ⟨88373483,2,[],0⟩ (.n ⟨87949301,11,[360240336894],57409⟩ .x .x) (.n ⟨88417373,14,[],1063303383⟩ .x .x)) (.n ⟨88657811,11,[1418524974],0⟩ (.n ⟨88592107,17,[181436635134],235⟩ .x .x) .x))) (.n ⟨89357213,8,[5718861631],2931⟩ (.n ⟨88899619,4,[2844787804],0⟩ (.n ⟨88704841,7,[],37762901885269⟩ (.n ⟨88691339,6,[],0⟩ .x .x) (.n ⟨88882813,15,[11650048065535],0⟩ .x .x)) (.n ⟨89290091,1,[],0⟩ (.n ⟨89005027,2,[],0⟩ .x .x) .x)) (.n ⟨89391103,9,[],583⟩ (.n ⟨89390411,8,[22883945214],329⟩ (.n ⟨89379851,5,[],497⟩ .x .x) (.n ⟨89390741,9,[22884029695],0⟩ .x .x)) (.n ⟨89456671,15,[732829048831],37274857⟩ (.n ⟨89456641,12,[715653124,45801800190],489⟩ .x .x) .x))))
theorem t365ok : t365.valid = true := by decide +kernel
def t366 : RowTree := (.n ⟨91536901,9,[11716723324],0⟩ (.n ⟨89590027,6,[],0⟩ (.n ⟨89578207,4,[],0⟩ (.n ⟨89544043,9,[],129659⟩ (.n ⟨89463349,5,[11451308671],3935⟩ .x .x) (.n ⟨89550319,13,[11462440831,45849763327],3752171⟩ .x .x)) (.n ⟨89583337,1,[],0⟩ (.n ⟨89583103,16,[],0⟩ .x .x) .x)) (.n ⟨90371041,7,[],404734535⟩ (.n ⟨90166183,17,[2885317854],0⟩ (.n ⟨90144643,26,[],48276386883913⟩ .x .x) (.n ⟨90166399,29,[12101929215721470],20513827089487⟩ .x .x)) (.n ⟨90425059,7,[],0⟩ (.n ⟨90371131,4,[],0⟩ .x .x) .x))) (.n ⟨93945667,7,[12025045375],0⟩ (.n ⟨93607081,7,[],57685⟩ (.n ⟨92274421,21,[],22161542042236004385405⟩ (.n ⟨92263291,18,[738106327,755820879871],110641389⟩ .x .x) (.n ⟨93205841,2,[],0⟩ .x .x)) (.n ⟨93820927,7,[],0⟩ (.n ⟨93747281,5,[],25173⟩ .x .x) .x)) (.n ⟨94644463,8,[3028622815],0⟩ (.n ⟨94632479,7,[],0⟩ (.n ⟨94019257,2,[],0⟩ .x .x) (.n ⟨94644337,14,[12114475134],0⟩ .x .x)) (.n ⟨94735903,6,[],365⟩ (.n ⟨94690819,4,[],0⟩ .x .x) .x))))
theorem t366ok : t366.valid = true := by decide +kernel
def t364 : RowTree := .n ⟨89463313,7,[],278241⟩ t365 t366
theorem t364ok : t364.valid = true := by
  change (_ && t365.valid && t366.valid) = true
  rw [t365ok,t366ok]
  decide +kernel
def t368 : RowTree := (.n ⟨97151317,4,[],0⟩ (.n ⟨95629321,8,[],0⟩ (.n ⟨95452087,15,[195485874174],414861255⟩ (.n ⟨95435929,9,[12215798908],255⟩ (.n ⟨95389793,11,[24419787007],141901⟩ .x .x) (.n ⟨95444801,6,[],0⟩ .x .x)) (.n ⟨95530447,1,[764243574],0⟩ (.n ⟨95461841,7,[],126179⟩ .x .x) (.n ⟨95581441,7,[],0⟩ .x .x))) (.n ⟨97057669,1,[],0⟩ (.n ⟨96381697,2,[],331⟩ (.n ⟨95929027,3,[767432215],0⟩ .x .x) (.n ⟨96393127,13,[],715⟩ .x .x)) (.n ⟨97139197,4,[],5463⟩ (.n ⟨97113241,12,[],131620817⟩ .x .x) .x))) (.n ⟨97871813,7,[],0⟩ (.n ⟨97778189,14,[],0⟩ (.n ⟨97155211,7,[],237⟩ (.n ⟨97152511,11,[12435521404],4051⟩ .x .x) (.n ⟨97165567,8,[777324534],0⟩ .x .x)) (.n ⟨97814491,7,[],91548565827⟩ (.n ⟨97795969,15,[782367748,50071536124,12818313248767],1653⟩ .x .x) .x)) (.n ⟨98434321,7,[50398372350],27111⟩ (.n ⟨97916299,7,[3133321567,12533286268],0⟩ (.n ⟨97872377,4,[],231⟩ .x .x) (.n ⟨98400667,13,[],10338535⟩ .x .x)) (.n ⟨98553971,13,[],38814037⟩ (.n ⟨98435053,16,[],203215487207⟩ .x .x) .x))))
theorem t368ok : t368.valid = true := by decide +kernel
def t369 : RowTree := (.n ⟨100126211,16,[1602019375,410116960254],0⟩ (.n ⟨99441403,3,[3182124894],0⟩ (.n ⟨99356287,22,[],331⟩ (.n ⟨98876009,2,[],0⟩ (.n ⟨98664127,6,[789313015],0⟩ .x .x) (.n ⟨99123463,4,[3171950815],0⟩ .x .x)) (.n ⟨99440903,3,[],0⟩ (.n ⟨99356671,16,[50870615548],7851363⟩ .x .x) .x)) (.n ⟨99502849,17,[12736364668,3260509356030,13042037424127],209729711488656757⟩ (.n ⟨99494467,10,[],449⟩ (.n ⟨99444677,19,[6364459327,25457837310],63474247776994504277⟩ .x .x) (.n ⟨99496591,7,[12735563644],3786439⟩ .x .x)) (.n ⟨99615751,16,[3187704030],24987591⟩ (.n ⟨99551743,6,[],0⟩ .x .x) .x))) (.n ⟨100388513,7,[1606216207],2663⟩ (.n ⟨100278271,20,[205369899004,210298776584191],412724219011384011⟩ (.n ⟨100266031,7,[],29639⟩ (.n ⟨100138817,16,[1640674377727,26250790043644],602859⟩ .x .x) (.n ⟨100268101,13,[51337267708],16052362560869⟩ .x .x)) (.n ⟨100335583,26,[821949095935],2633⟩ (.n ⟨100323367,7,[],146019⟩ .x .x) .x)) (.n ⟨102036553,7,[],0⟩ (.n ⟨101926771,3,[815414164],1271⟩ (.n ⟨100646911,8,[51531218431],0⟩ .x .x) (.n ⟨102031123,6,[],0⟩ .x .x)) (.n ⟨102049621,10,[],0⟩ (.n ⟨102044119,14,[816352950,3265411804,52246588927],0⟩ .x .x) .x))))
theorem t369ok : t369.valid = true := by decide +kernel
def t367 : RowTree := .n ⟨98554111,15,[788432884,12614926204,201838819327],20105289⟩ t368 t369
theorem t367ok : t367.valid = true := by
  change (_ && t368.valid && t369.valid) = true
  rw [t368ok,t369ok]
  decide +kernel
def t363 : RowTree := .n ⟨95389649,13,[],7657059⟩ t364 t367
theorem t363ok : t363.valid = true := by
  change (_ && t364.valid && t367.valid) = true
  rw [t364ok,t367ok]
  decide +kernel
def t355 : RowTree := .n ⟨86991367,5,[],125223539⟩ t356 t363
theorem t355ok : t355.valid = true := by
  change (_ && t356.valid && t363.valid) = true
  rw [t356ok,t363ok]
  decide +kernel
def t373 : RowTree := (.n ⟨103752671,8,[1660042734],0⟩ (.n ⟨102916609,13,[],235⟩ (.n ⟨102821623,3,[],0⟩ (.n ⟨102729241,9,[],603⟩ (.n ⟨102598471,17,[840486674431,3361946697727],697483501⟩ .x .x) (.n ⟨102815683,19,[52641629694],92083315313⟩ .x .x)) (.n ⟨102858751,12,[3291480028],0⟩ (.n ⟨102854887,1,[],0⟩ .x .x) (.n ⟨102913561,14,[210766972927],109575576957775299⟩ .x .x))) (.n ⟨103712431,9,[13275191164,212403058684],0⟩ (.n ⟨103449013,1,[],0⟩ (.n ⟨103068247,8,[],4211⟩ .x .x) (.n ⟨103693087,8,[829544694],225275⟩ .x .x)) (.n ⟨103731221,2,[],0⟩ (.n ⟨103723903,19,[13595299414015],1004643803⟩ .x .x) .x))) (.n ⟨104047691,2,[],0⟩ (.n ⟨103886821,13,[53190052348],4156267581858145911⟩ (.n ⟨103810561,16,[],329⟩ (.n ⟨103771573,1,[],0⟩ .x .x) (.n ⟨103819133,1,[],0⟩ .x .x)) (.n ⟨103940083,12,[53217322494],0⟩ (.n ⟨103939303,7,[],0⟩ .x .x) .x)) (.n ⟨104395903,6,[],0⟩ (.n ⟨104197711,9,[],2397⟩ (.n ⟨104053153,10,[],2275⟩ .x .x) (.n ⟨104207939,1,[],0⟩ .x .x)) (.n ⟨104501641,2,[],0⟩ (.n ⟨104474089,15,[13372683388,213962934268],941717709⟩ .x .x) .x))))
theorem t373ok : t373.valid = true := by decide +kernel
def t374 : RowTree := (.n ⟨105603979,8,[],449⟩ (.n ⟨105085249,4,[],22070625⟩ (.n ⟨105045781,7,[840366244],59625⟩ (.n ⟨104740729,5,[],597⟩ (.n ⟨104588569,5,[],4045⟩ .x .x) (.n ⟨104777413,1,[],0⟩ .x .x)) (.n ⟨105068779,5,[],46293⟩ (.n ⟨105062441,2,[],633⟩ .x .x) .x)) (.n ⟨105538969,8,[],365⟩ (.n ⟨105200833,1,[],0⟩ (.n ⟨105186643,13,[],3427⟩ .x .x) (.n ⟨105524653,20,[],1093568196274889⟩ .x .x)) (.n ⟨105580513,2,[],0⟩ (.n ⟨105578881,12,[],8417875412201⟩ .x .x) .x))) (.n ⟨105854771,2,[],0⟩ (.n ⟨105643903,10,[54089678335],0⟩ (.n ⟨105643213,2,[],0⟩ (.n ⟨105603991,12,[844831927],751063596909⟩ .x .x) (.n ⟨105643603,7,[],0⟩ .x .x)) (.n ⟨105850019,1,[],0⟩ (.n ⟨105769961,5,[1692319374],0⟩ .x .x) .x)) (.n ⟨106390973,2,[],5321⟩ (.n ⟨106018351,2,[],0⟩ (.n ⟨105890047,16,[],0⟩ .x .x) (.n ⟨106091707,1,[],0⟩ .x .x)) (.n ⟨106702639,4,[853621110],0⟩ (.n ⟨106701961,8,[],47825239⟩ .x .x) .x))))
theorem t374ok : t374.valid = true := by decide +kernel
def t372 : RowTree := .n ⟨104580739,3,[],0⟩ t373 t374
theorem t372ok : t372.valid = true := by
  change (_ && t373.valid && t374.valid) = true
  rw [t373ok,t374ok]
  decide +kernel
def t376 : RowTree := (.n ⟨107990041,16,[55290900988],169489645909⟩ (.n ⟨107549149,7,[],0⟩ (.n ⟨107025643,9,[],453⟩ (.n ⟨106773091,6,[],2303⟩ (.n ⟨106741093,8,[3415714974],0⟩ .x .x) (.n ⟨106773367,7,[],2016690813⟩ .x .x)) (.n ⟨107085007,2,[856680055],0⟩ (.n ⟨107071333,3,[],0⟩ .x .x) (.n ⟨107146471,8,[13714748284],3752803⟩ .x .x))) (.n ⟨107725621,2,[],0⟩ (.n ⟨107594609,6,[],489⟩ (.n ⟨107549489,3,[],0⟩ .x .x) (.n ⟨107613823,15,[],0⟩ .x .x)) (.n ⟨107981953,13,[],2034221429⟩ (.n ⟨107871433,16,[],3709065593⟩ .x .x) .x))) (.n ⟨108280001,1,[],0⟩ (.n ⟨108163063,14,[],0⟩ (.n ⟨108003121,15,[221190391804],1477⟩ (.n ⟨108003019,14,[],7874241282639⟩ .x .x) (.n ⟨108161023,14,[886055100414],0⟩ .x .x)) (.n ⟨108271979,12,[],0⟩ (.n ⟨108186601,8,[],329⟩ .x .x) .x)) (.n ⟨108466339,3,[],0⟩ (.n ⟨108457309,6,[],9454051⟩ (.n ⟨108451541,14,[444217511934],0⟩ .x .x) (.n ⟨108460921,1,[],0⟩ .x .x)) (.n ⟨108720109,3,[],0⟩ (.n ⟨108477113,7,[6942535231],26215⟩ .x .x) .x))))
theorem t376ok : t376.valid = true := by decide +kernel
def t377 : RowTree := (.n ⟨109350937,6,[13996919934],0⟩ (.n ⟨109038487,16,[],6493⟩ (.n ⟨108912847,9,[],0⟩ (.n ⟨108835213,5,[],0⟩ (.n ⟨108782221,3,[3481031070],2007⟩ .x .x) (.n ⟨108864559,8,[],5103⟩ .x .x)) (.n ⟨108973063,12,[55794208254],1653⟩ (.n ⟨108931129,4,[],804539251⟩ .x .x) .x)) (.n ⟨109311401,7,[27983718654],1097⟩ (.n ⟨109265623,2,[],0⟩ (.n ⟨109051903,23,[14293651030014],24932567827555⟩ .x .x) (.n ⟨109292513,8,[],1271⟩ .x .x)) (.n ⟨109345603,4,[],4165⟩ (.n ⟨109331413,3,[3498605214],0⟩ .x .x) .x))) (.n ⟨109851571,12,[],329⟩ (.n ⟨109836161,3,[],0⟩ (.n ⟨109562797,11,[876502375,14024038014],0⟩ (.n ⟨109562189,5,[],0⟩ .x .x) (.n ⟨109575983,1,[],0⟩ .x .x)) (.n ⟨109837823,6,[],30307⟩ (.n ⟨109837821,2,[],0⟩ .x .x) .x)) (.n ⟨110206549,14,[],719350113⟩ (.n ⟨109996939,3,[],845⟩ (.n ⟨109934107,10,[],42097⟩ .x .x) (.n ⟨110186569,15,[225662093311,14442373971964],373⟩ .x .x)) (.n ⟨110276767,15,[882214135,14115426174],0⟩ (.n ⟨110242669,3,[],0⟩ .x .x) .x))))
theorem t377ok : t377.valid = true := by decide +kernel
def t375 : RowTree := .n ⟨108720127,7,[869761015],0⟩ t376 t377
theorem t375ok : t375.valid = true := by
  change (_ && t376.valid && t377.valid) = true
  rw [t376ok,t377ok]
  decide +kernel
def t371 : RowTree := .n ⟨106735073,7,[],0⟩ t372 t375
theorem t371ok : t371.valid = true := by
  change (_ && t372.valid && t375.valid) = true
  rw [t372ok,t375ok]
  decide +kernel
def t380 : RowTree := (.n ⟨111857141,3,[1789714254],0⟩ (.n ⟨111088373,10,[28438623484,113754493948],0⟩ (.n ⟨110914561,2,[887316487],0⟩ (.n ⟨110427007,15,[],2854144971⟩ (.n ⟨110423197,16,[883385574,226146707454],1345⟩ .x .x) (.n ⟨110608327,6,[],0⟩ .x .x)) (.n ⟨111087251,4,[],0⟩ (.n ⟨110947891,14,[],4709⟩ .x .x) (.n ⟨111088001,5,[],331⟩ .x .x))) (.n ⟨111371329,13,[],241⟩ (.n ⟨111276133,17,[],56558123593⟩ (.n ⟨111144601,16,[56906035711,910496571388],3755853⟩ .x .x) (.n ⟨111312853,14,[],455⟩ .x .x)) (.n ⟨111803563,2,[],0⟩ (.n ⟨111767563,5,[3576562015],0⟩ .x .x) .x))) (.n ⟨112405093,7,[3596962975],891⟩ (.n ⟨111872371,6,[],0⟩ (.n ⟨111872059,3,[894976468,3579905887],0⟩ (.n ⟨111859453,3,[],0⟩ .x .x) (.n ⟨111872071,5,[],12306771⟩ .x .x)) (.n ⟨112042417,4,[],0⟩ (.n ⟨112029203,1,[],0⟩ .x .x) .x)) (.n ⟨113064703,13,[],1345⟩ (.n ⟨112695937,7,[],453⟩ (.n ⟨112426861,7,[899414884,14390638204],0⟩ .x .x) (.n ⟨112907593,7,[],0⟩ .x .x)) (.n ⟨113105803,9,[],0⟩ (.n ⟨113072177,4,[],0⟩ .x .x) .x))))
theorem t380ok : t380.valid = true := by decide +kernel
def t381 : RowTree := (.n ⟨115736801,3,[1851788814],0⟩ (.n ⟨114322847,2,[],0⟩ (.n ⟨113328577,2,[],0⟩ (.n ⟨113159791,6,[],38979527⟩ (.n ⟨113154529,18,[14483779710,231740475390,59325561700351],100159209969⟩ .x .x) (.n ⟨113327173,7,[],0⟩ .x .x)) (.n ⟨114220543,12,[3655057375],46409⟩ (.n ⟨114207113,2,[],0⟩ .x .x) .x)) (.n ⟨115545823,8,[],0⟩ (.n ⟨114367663,13,[],16288654075⟩ (.n ⟨114324733,11,[],0⟩ .x .x) (.n ⟨115353839,7,[],0⟩ .x .x)) (.n ⟨115600447,12,[14796857214],0⟩ (.n ⟨115545853,12,[],341⟩ .x .x) .x))) (.n ⟨116861023,5,[],3791⟩ (.n ⟨116649811,12,[59724703228,238898812927],3539⟩ (.n ⟨115819703,3,[],0⟩ (.n ⟨115787071,5,[926296567],383⟩ .x .x) (.n ⟨116614097,1,[],0⟩ .x .x)) (.n ⟨116674021,5,[3733568670],0⟩ (.n ⟨116673961,4,[933391687],881⟩ .x .x) .x)) (.n ⟨116916223,19,[],0⟩ (.n ⟨116901283,16,[],0⟩ (.n ⟨116868253,5,[],0⟩ .x .x) (.n ⟨116916001,16,[239443970044],3850481⟩ .x .x)) (.n ⟨117003077,4,[],0⟩ (.n ⟨116981581,4,[3743410590],0⟩ .x .x) .x))))
theorem t381ok : t381.valid = true := by decide +kernel
def t379 : RowTree := .n ⟨113154451,3,[],3035⟩ t380 t381
theorem t379ok : t379.valid = true := by
  change (_ && t380.valid && t381.valid) = true
  rw [t380ok,t381ok]
  decide +kernel
def t383 : RowTree := (.n ⟨120458321,8,[1927333135],0⟩ (.n ⟨118881397,5,[],0⟩ (.n ⟨118002683,6,[1888042927],235⟩ (.n ⟨117746609,7,[7535782975],0⟩ (.n ⟨117380239,16,[15024670591],63641272917⟩ .x .x) (.n ⟨117765853,7,[],0⟩ .x .x)) (.n ⟨118702501,2,[949620004],0⟩ (.n ⟨118145179,3,[945161430],5245⟩ .x .x) (.n ⟨118726921,6,[],837⟩ .x .x))) (.n ⟨119518183,17,[],633069⟩ (.n ⟨118951969,8,[951615748,15225852030],0⟩ (.n ⟨118931011,9,[3805792350],4825⟩ .x .x) (.n ⟨119517287,6,[],0⟩ .x .x)) (.n ⟨119952977,4,[],757⟩ (.n ⟨119570881,7,[956567044],973⟩ .x .x) .x))) (.n ⟨121633859,4,[],0⟩ (.n ⟨120875399,2,[],0⟩ (.n ⟨120661621,7,[],6341312767⟩ (.n ⟨120497801,2,[],0⟩ .x .x) (.n ⟨120716929,4,[],0⟩ .x .x)) (.n ⟨121478743,5,[],0⟩ (.n ⟨120897379,6,[],0⟩ .x .x) .x)) (.n ⟨122624473,14,[],1395⟩ (.n ⟨121667071,8,[],5699⟩ (.n ⟨121634467,6,[],483⟩ .x .x) (.n ⟨121667537,15,[],0⟩ .x .x)) (.n ⟨122742833,15,[1963885327,2011018575868],12226398262773755⟩ (.n ⟨122689747,4,[],32723⟩ .x .x) .x))))
theorem t383ok : t383.valid = true := by decide +kernel
def t384 : RowTree := (.n ⟨125238667,3,[],757⟩ (.n ⟨123154837,15,[15763819134],1867⟩ (.n ⟨123017353,6,[],0⟩ (.n ⟨122965453,2,[],0⟩ (.n ⟨122823907,2,[],0⟩ .x .x) (.n ⟨122996311,7,[],61146691395⟩ .x .x)) (.n ⟨123154543,5,[],0⟩ (.n ⟨123151801,5,[15763430527],489⟩ .x .x) .x)) (.n ⟨123954499,5,[],507⟩ (.n ⟨123780673,7,[3960981535],0⟩ (.n ⟨123655177,13,[989241414,4051932839934],5203⟩ .x .x) (.n ⟨123780913,7,[],124755⟩ .x .x)) (.n ⟨125101171,2,[],1529⟩ (.n ⟨124063939,1,[],2007⟩ .x .x) .x))) (.n ⟨126769441,14,[],677406965⟩ (.n ⟨126065113,4,[],0⟩ (.n ⟨126015451,2,[],0⟩ (.n ⟨125792587,11,[257623218174],0⟩ .x .x) (.n ⟨126044881,4,[],1259⟩ .x .x)) (.n ⟨126346909,15,[1010775271,1035033878527],1357⟩ (.n ⟨126109447,11,[1008875575],0⟩ .x .x) .x)) (.n ⟨127009453,3,[],0⟩ (.n ⟨126903163,3,[4060901214],0⟩ (.n ⟨126801343,12,[],1537273049⟩ .x .x) (.n ⟨126903607,14,[],259937839236591209⟩ .x .x)) (.n ⟨127255423,8,[],0⟩ (.n ⟨127032139,7,[],34333840670707⟩ .x .x) .x))))
theorem t384ok : t384.valid = true := by decide +kernel
def t382 : RowTree := .n ⟨122813953,7,[62880743934],28755⟩ t383 t384
theorem t382ok : t382.valid = true := by
  change (_ && t383.valid && t384.valid) = true
  rw [t383ok,t384ok]
  decide +kernel
def t378 : RowTree := .n ⟨117378949,7,[],9850611⟩ t379 t382
theorem t378ok : t378.valid = true := by
  change (_ && t379.valid && t382.valid) = true
  rw [t379ok,t382ok]
  decide +kernel
def t370 : RowTree := .n ⟨110423119,7,[],8175⟩ t371 t378
theorem t370ok : t370.valid = true := by
  change (_ && t371.valid && t378.valid) = true
  rw [t371ok,t378ok]
  decide +kernel
def t354 : RowTree := .n ⟨102128701,4,[],440225773⟩ t355 t370
theorem t354ok : t354.valid = true := by
  change (_ && t355.valid && t370.valid) = true
  rw [t355ok,t370ok]
  decide +kernel
def t322 : RowTree := .n ⟨78177103,10,[],45531⟩ t323 t354
theorem t322ok : t322.valid = true := by
  change (_ && t323.valid && t354.valid) = true
  rw [t323ok,t354ok]
  decide +kernel
def t258 : RowTree := .n ⟨47697857,10,[],0⟩ t259 t322
theorem t258ok : t258.valid = true := by
  change (_ && t259.valid && t322.valid) = true
  rw [t259ok,t322ok]
  decide +kernel
def t391 : RowTree := (.n ⟨128238277,3,[],0⟩ (.n ⟨127926013,19,[65498118655],913639⟩ (.n ⟨127836937,12,[],32784985⟩ (.n ⟨127640353,14,[],6167413603⟩ (.n ⟨127367953,3,[],0⟩ .x .x) (.n ⟨127648057,12,[],58483374573⟩ .x .x)) (.n ⟨127880209,19,[65474667007,261898668028],0⟩ (.n ⟨127860223,17,[65464434175],1749⟩ .x .x) (.n ⟨127910473,14,[65490162175],4855⟩ .x .x))) (.n ⟨128179481,9,[],255⟩ (.n ⟨128162329,6,[],2137⟩ (.n ⟨128082667,5,[],0⟩ .x .x) (.n ⟨128163689,8,[],231⟩ .x .x)) (.n ⟨128180291,1,[],0⟩ (.n ⟨128179861,5,[16407022204],0⟩ .x .x) .x))) (.n ⟨128861311,14,[1055631859708],14906016743⟩ (.n ⟨128351711,1,[],0⟩ (.n ⟨128280433,6,[],0⟩ (.n ⟨128258723,11,[8208558268,32834233087],1247⟩ .x .x) (.n ⟨128307227,12,[2052915630],260953⟩ .x .x)) (.n ⟨128610613,4,[],0⟩ (.n ⟨128425727,12,[32876986108],306913⟩ .x .x) .x)) (.n ⟨129019447,7,[],0⟩ (.n ⟨128958847,15,[16506732414],3290433⟩ (.n ⟨128958721,15,[1031669764,16506716287,4225719369724],124422028881⟩ .x .x) (.n ⟨129006853,12,[],20627815⟩ .x .x)) (.n ⟨129059839,1,[1032478711],0⟩ (.n ⟨129019813,1,[],0⟩ .x .x) .x))))
theorem t391ok : t391.valid = true := by decide +kernel
def t392 : RowTree := (.n ⟨131389487,8,[2102231791],4677⟩ (.n ⟨130022401,12,[16642867327,66571469308],235⟩ (.n ⟨129852187,16,[],5241⟩ (.n ⟨129482587,3,[],4305⟩ (.n ⟨129278647,6,[],175095⟩ .x .x) (.n ⟨129498889,3,[4143964444],0⟩ .x .x)) (.n ⟨129891361,15,[4256280117244],2625726635339255⟩ (.n ⟨129860113,11,[1063814045694],0⟩ .x .x) (.n ⟨129950473,11,[4158415134],1897⟩ .x .x))) (.n ⟨130464907,12,[16699508095],0⟩ (.n ⟨130415597,3,[],0⟩ (.n ⟨130400819,6,[8345652415],0⟩ .x .x) (.n ⟨130447369,3,[],6901772379⟩ .x .x)) (.n ⟨131278249,3,[4200903964],0⟩ (.n ⟨131028181,7,[],0⟩ .x .x) .x))) (.n ⟨131830609,10,[],5392475⟩ (.n ⟨131574761,3,[],365⟩ (.n ⟨131474059,5,[],24762989⟩ (.n ⟨131457449,2,[],0⟩ .x .x) (.n ⟨131483929,1,[1051871431],0⟩ .x .x)) (.n ⟨131589847,4,[],0⟩ (.n ⟨131574871,13,[4311445372924],62531⟩ .x .x) .x)) (.n ⟨132047647,13,[],237⟩ (.n ⟨131990689,5,[],731⟩ (.n ⟨131834923,3,[],0⟩ .x .x) (.n ⟨132040927,4,[],0⟩ .x .x)) (.n ⟨132238483,12,[],12173943⟩ (.n ⟨132190939,15,[17326530756607],590101491831314628957⟩ .x .x) .x))))
theorem t392ok : t392.valid = true := by decide +kernel
def t390 : RowTree := .n ⟨129262471,1,[],4065⟩ t391 t392
theorem t390ok : t390.valid = true := by
  change (_ && t391.valid && t392.valid) = true
  rw [t391ok,t392ok]
  decide +kernel
def t394 : RowTree := (.n ⟨133417093,13,[],3789945⟩ (.n ⟨133105033,15,[],61486121215⟩ (.n ⟨132468733,7,[],449⟩ (.n ⟨132265927,6,[],879⟩ (.n ⟨132265039,11,[4232481247,16929924990],3688997591⟩ .x .x) (.n ⟨132423961,10,[4237566751],102418644991⟩ .x .x)) (.n ⟨132629827,8,[],0⟩ (.n ⟨132472447,7,[],467⟩ .x .x) (.n ⟨132832891,7,[],0⟩ .x .x))) (.n ⟨133168771,19,[1090918572030],56457248620867⟩ (.n ⟨133152769,16,[17043554428,1090787483647],715⟩ (.n ⟨133105663,8,[],0⟩ .x .x) (.n ⟨133154737,12,[],1773⟩ .x .x)) (.n ⟨133341289,2,[],0⟩ (.n ⟨133293313,4,[],0⟩ .x .x) .x))) (.n ⟨133584077,2,[2137345231],0⟩ (.n ⟨133510337,3,[],0⟩ (.n ⟨133486271,16,[],20824655⟩ (.n ⟨133470853,3,[],75385⟩ .x .x) (.n ⟨133510141,13,[],23465218702013674319⟩ .x .x)) (.n ⟨133577963,1,[],0⟩ (.n ⟨133573451,1,[],0⟩ .x .x) .x)) (.n ⟨133640449,8,[],0⟩ (.n ⟨133599859,2,[],0⟩ (.n ⟨133584341,7,[],7891⟩ .x .x) (.n ⟨133603657,1,[],733⟩ .x .x)) (.n ⟨133696159,10,[1069569268,68452433407],0⟩ (.n ⟨133690741,5,[1069525927,4278103708],0⟩ .x .x) .x))))
theorem t394ok : t394.valid = true := by decide +kernel
def t395 : RowTree := (.n ⟨135396343,3,[],961⟩ (.n ⟨134724797,12,[],798638315⟩ (.n ⟨134668201,3,[],0⟩ (.n ⟨134537341,19,[],25160938313391032935⟩ (.n ⟨134537153,1,[],0⟩ .x .x) (.n ⟨134609917,2,[],2645⟩ .x .x)) (.n ⟨134718943,7,[],1147⟩ (.n ⟨134717377,4,[],0⟩ .x .x) .x)) (.n ⟨134825941,15,[],3219149965991383744979⟩ (.n ⟨134741759,14,[2207608979455],0⟩ (.n ⟨134725567,8,[],0⟩ .x .x) (.n ⟨134742007,7,[1077936055],349⟩ .x .x)) (.n ⟨135356203,3,[],0⟩ (.n ⟨134825983,7,[],231⟩ .x .x) .x))) (.n ⟨137346557,3,[],0⟩ (.n ⟨136799827,8,[1094398614],0⟩ (.n ⟨135511387,3,[],0⟩ (.n ⟨135503443,6,[],97789⟩ .x .x) (.n ⟨135528271,12,[4336904668],467⟩ .x .x)) (.n ⟨136971659,4,[],3321⟩ (.n ⟨136816591,14,[],173353281814129603325⟩ .x .x) .x)) (.n ⟨137875057,15,[],4181⟩ (.n ⟨137688703,12,[4406038494,70496615935],618725⟩ (.n ⟨137363063,3,[],341⟩ .x .x) (.n ⟨137755621,2,[],869⟩ .x .x)) (.n ⟨137893877,12,[],1007524083969241⟩ (.n ⟨137876981,10,[2206031694],1357⟩ .x .x) .x))))
theorem t395ok : t395.valid = true := by decide +kernel
def t393 : RowTree := .n ⟨134516743,6,[],0⟩ t394 t395
theorem t393ok : t393.valid = true := by
  change (_ && t394.valid && t395.valid) = true
  rw [t394ok,t395ok]
  decide +kernel
def t389 : RowTree := .n ⟨132241471,2,[],237⟩ t390 t393
theorem t389ok : t389.valid = true := by
  change (_ && t390.valid && t393.valid) = true
  rw [t390ok,t393ok]
  decide +kernel
def t398 : RowTree := (.n ⟨142831733,2,[],0⟩ (.n ⟨140707999,3,[4502655967],0⟩ (.n ⟨139588663,9,[4466837215],0⟩ (.n ⟨138304783,4,[],0⟩ (.n ⟨138294361,5,[],2925⟩ .x .x) (.n ⟨139383253,14,[],3575⟩ .x .x)) (.n ⟨139644067,11,[],22724949⟩ (.n ⟨139643761,13,[],128858194194753535⟩ .x .x) (.n ⟨140258129,1,[],0⟩ .x .x))) (.n ⟨142319539,2,[],343⟩ (.n ⟨141815977,13,[],3787493⟩ (.n ⟨141815647,5,[],0⟩ .x .x) (.n ⟨141933283,12,[4541865054],0⟩ .x .x)) (.n ⟨142624493,5,[],0⟩ (.n ⟨142615517,5,[],3933⟩ .x .x) .x))) (.n ⟨143820769,7,[],1153066627669⟩ (.n ⟨143692729,7,[4598167327,73570677247],0⟩ (.n ⟨142842739,5,[],3886541⟩ (.n ⟨142834903,7,[],0⟩ .x .x) (.n ⟨143543377,5,[],0⟩ .x .x)) (.n ⟨143801491,1,[],0⟩ (.n ⟨143707883,2,[2299326124],0⟩ .x .x) .x)) (.n ⟨143984683,3,[],0⟩ (.n ⟨143963983,4,[4606847455],0⟩ (.n ⟨143863393,7,[],495⟩ .x .x) (.n ⟨143969383,9,[4607020254],0⟩ .x .x)) (.n ⟨144477313,7,[],0⟩ (.n ⟨144469993,8,[],0⟩ .x .x) .x))))
theorem t398ok : t398.valid = true := by decide +kernel
def t399 : RowTree := (.n ⟨146407423,8,[],0⟩ (.n ⟨145317721,6,[1162541767],627⟩ (.n ⟨145103071,14,[18573193087],123584841⟩ (.n ⟨144953257,11,[],0⟩ (.n ⟨144699817,2,[],0⟩ .x .x) (.n ⟨145072027,4,[],62077⟩ .x .x)) (.n ⟨145263361,7,[],8281396658411⟩ (.n ⟨145118369,1,[],0⟩ .x .x) .x)) (.n ⟨145607479,11,[18637757310],37763489385825⟩ (.n ⟨145393651,12,[1191064788991],7490552397⟩ (.n ⟨145366867,12,[],2946557805⟩ .x .x) (.n ⟨145591969,16,[74543088124],2243⟩ .x .x)) (.n ⟨146406307,1,[1171250455],0⟩ (.n ⟨145911223,14,[],0⟩ .x .x) .x))) (.n ⟨147164551,6,[],106595⟩ (.n ⟨146754469,10,[],264629171951⟩ (.n ⟨146520049,7,[],3809⟩ (.n ⟨146450389,7,[18745649788],0⟩ .x .x) (.n ⟨146538493,16,[],44023⟩ .x .x)) (.n ⟨146982361,4,[1175858887],0⟩ (.n ⟨146982307,6,[1175858454],0⟩ .x .x) .x)) (.n ⟨148157473,14,[],597⟩ (.n ⟨147338623,12,[1206997999614],235⟩ (.n ⟨147333197,3,[],1241⟩ .x .x) (.n ⟨147338741,5,[],0⟩ .x .x)) (.n ⟨148297193,1,[],0⟩ (.n ⟨148158391,1,[],255⟩ .x .x) .x))))
theorem t399ok : t399.valid = true := by decide +kernel
def t397 : RowTree := .n ⟨144692497,6,[],3533⟩ t398 t399
theorem t397ok : t397.valid = true := by
  change (_ && t398.valid && t399.valid) = true
  rw [t398ok,t399ok]
  decide +kernel
def t401 : RowTree := (.n ⟨150880633,5,[],0⟩ (.n ⟨149634943,11,[1225809453055],0⟩ (.n ⟨149425387,7,[],0⟩ (.n ⟨148504063,11,[1216545284094],0⟩ (.n ⟨148503443,13,[],10438133⟩ .x .x) (.n ⟨148504567,15,[1188036534],5981803⟩ .x .x)) (.n ⟨149607673,2,[],0⟩ (.n ⟨149434489,12,[],231⟩ .x .x) (.n ⟨149633023,7,[76612107775],0⟩ .x .x))) (.n ⟨149921791,9,[19189989244,307039827967],0⟩ (.n ⟨149882563,1,[],0⟩ (.n ⟨149857667,4,[9590890684],0⟩ .x .x) (.n ⟨149903491,6,[1199227924,4796911711],0⟩ .x .x)) (.n ⟨149945939,5,[9596540094],0⟩ (.n ⟨149945213,7,[],1907⟩ .x .x) .x))) (.n ⟨151868251,6,[],879⟩ (.n ⟨151343041,9,[19371909247],5817559⟩ (.n ⟨150912967,6,[],329⟩ (.n ⟨150885391,3,[4828332508],0⟩ .x .x) (.n ⟨151009801,3,[],0⟩ .x .x)) (.n ⟨151584289,2,[1212674310],0⟩ (.n ⟨151573393,4,[],0⟩ .x .x) .x)) (.n ⟨152664541,10,[],7019⟩ (.n ⟨151887871,11,[1215102964],443899591⟩ (.n ⟨151869331,6,[],113011⟩ .x .x) (.n ⟨151895047,16,[],3173963⟩ .x .x)) (.n ⟨153047683,6,[],0⟩ (.n ⟨152818591,14,[1222548724],349⟩ .x .x) .x))))
theorem t401ok : t401.valid = true := by decide +kernel
def t402 : RowTree := (.n ⟨154869409,9,[],125687⟩ (.n ⟨153966121,1,[],0⟩ (.n ⟨153873589,2,[1230988711],0⟩ (.n ⟨153858043,3,[],0⟩ (.n ⟨153073189,18,[19593368190],389436519984699061367023⟩ .x .x) (.n ⟨153866623,11,[],2635385967⟩ .x .x)) (.n ⟨153886217,7,[],2255⟩ (.n ⟨153875903,1,[],0⟩ .x .x) .x)) (.n ⟨154148257,7,[],0⟩ (.n ⟨153984553,3,[],0⟩ (.n ⟨153970591,8,[4927058911],78037⟩ .x .x) (.n ⟨154082659,4,[],323⟩ .x .x)) (.n ⟨154754773,1,[],0⟩ (.n ⟨154344277,1,[1234754215],0⟩ .x .x) .x))) (.n ⟨155494499,1,[],0⟩ (.n ⟨155105899,14,[],51093985641045⟩ (.n ⟨155008151,10,[],355⟩ (.n ⟨155004721,1,[],0⟩ .x .x) (.n ⟨155098051,2,[],0⟩ .x .x)) (.n ⟨155125801,7,[],10044609⟩ (.n ⟨155105969,13,[],32686423⟩ .x .x) .x)) (.n ⟨156319399,7,[],1917493036519⟩ (.n ⟨155878561,9,[],968282607⟩ (.n ⟨155850463,10,[],125511⟩ .x .x) (.n ⟨156018241,5,[],27763⟩ .x .x)) (.n ⟨156339583,12,[1280733863934],1913⟩ (.n ⟨156339523,2,[],0⟩ .x .x) .x))))
theorem t402ok : t402.valid = true := by decide +kernel
def t400 : RowTree := .n ⟨153064063,9,[4898050014,78368800255],0⟩ t401 t402
theorem t400ok : t400.valid = true := by
  change (_ && t401.valid && t402.valid) = true
  rw [t401ok,t402ok]
  decide +kernel
def t396 : RowTree := .n ⟨148486447,8,[],0⟩ t397 t400
theorem t396ok : t396.valid = true := by
  change (_ && t397.valid && t400.valid) = true
  rw [t397ok,t400ok]
  decide +kernel
def t388 : RowTree := .n ⟨138051583,10,[],2559⟩ t389 t396
theorem t388ok : t388.valid = true := by
  change (_ && t389.valid && t396.valid) = true
  rw [t389ok,t396ok]
  decide +kernel
def t406 : RowTree := (.n ⟨157559713,4,[],1097⟩ (.n ⟨156649723,7,[],0⟩ (.n ⟨156409543,1,[],0⟩ (.n ⟨156354103,3,[],355⟩ (.n ⟨156347287,9,[1250778295,320199243775],58201⟩ .x .x) (.n ⟨156354721,14,[5123431497727],131285369699⟩ .x .x)) (.n ⟨156585031,7,[],47923435⟩ (.n ⟨156556831,14,[5009818588,20039274367],0⟩ .x .x) (.n ⟨156593113,3,[],92373⟩ .x .x))) (.n ⟨157077409,8,[],3153⟩ (.n ⟨156873313,9,[],61651⟩ (.n ⟨156814057,3,[1254512455],0⟩ .x .x) (.n ⟨156880837,5,[],0⟩ .x .x)) (.n ⟨157528711,1,[],0⟩ (.n ⟨157198441,5,[],0⟩ .x .x) .x))) (.n ⟨158256841,2,[],0⟩ (.n ⟨157646449,1,[],0⟩ (.n ⟨157577737,8,[1260621894],0⟩ (.n ⟨157575217,11,[322714044414],0⟩ .x .x) (.n ⟨157578367,19,[322720495615],2641⟩ .x .x)) (.n ⟨157817983,14,[],12502007⟩ (.n ⟨157659133,7,[],0⟩ .x .x) .x)) (.n ⟨158611951,5,[],63583⟩ (.n ⟨158334523,15,[20753222598655],107617⟩ (.n ⟨158315497,15,[],0⟩ .x .x) (.n ⟨158418193,8,[],4963⟩ .x .x)) (.n ⟨158861503,14,[5083568095],0⟩ (.n ⟨158842459,8,[],99672805503⟩ .x .x) .x))))
theorem t406ok : t406.valid = true := by decide +kernel
def t407 : RowTree := (.n ⟨160169983,19,[],2001⟩ (.n ⟨159363943,14,[],229⟩ (.n ⟨159093793,8,[5091001375],341075⟩ (.n ⟨158918401,15,[1271347207,325464885247],0⟩ (.n ⟨158907961,18,[1271263687,5085054748,325443504127],0⟩ .x .x) (.n ⟨158989123,16,[],0⟩ .x .x)) (.n ⟨159353983,11,[],0⟩ (.n ⟨159101377,14,[],7389⟩ .x .x) (.n ⟨159363487,9,[],331⟩ .x .x))) (.n ⟨160137499,11,[],16433475⟩ (.n ⟨159930367,8,[],343⟩ (.n ⟨159860863,6,[],0⟩ .x .x) (.n ⟨160073681,10,[],331⟩ .x .x)) (.n ⟨160154581,6,[1281236647,5124946588,20499786367],0⟩ (.n ⟨160149821,5,[],0⟩ .x .x) .x))) (.n ⟨161438209,5,[5166022687],0⟩ (.n ⟨160628717,3,[],0⟩ (.n ⟨160492249,1,[],0⟩ (.n ⟨160335793,15,[5130745374],55657081⟩ .x .x) (.n ⟨160510639,3,[],329⟩ .x .x)) (.n ⟨161373103,7,[5163939295],534599⟩ (.n ⟨161141543,2,[2578264687],0⟩ .x .x) .x)) (.n ⟨161583001,1,[],235⟩ (.n ⟨161465383,7,[5166892254],128217⟩ (.n ⟨161454583,11,[1322635943934],355⟩ .x .x) (.n ⟨161476807,10,[],498418797⟩ .x .x)) (.n ⟨161873827,10,[],235⟩ (.n ⟨161719291,2,[],0⟩ .x .x) .x))))
theorem t407ok : t407.valid = true := by decide +kernel
def t405 : RowTree := .n ⟨158870527,9,[],255⟩ t406 t407
theorem t405ok : t405.valid = true := by
  change (_ && t406.valid && t407.valid) = true
  rw [t406ok,t407ok]
  decide +kernel
def t409 : RowTree := (.n ⟨163236821,3,[],495⟩ (.n ⟨162694871,4,[2603117935],0⟩ (.n ⟨162213307,2,[],0⟩ (.n ⟨161938547,4,[10364067007],6257⟩ (.n ⟨161937137,13,[2590994190,41455907071,165823628287],0⟩ .x .x) (.n ⟨162120961,2,[1296967684],0⟩ .x .x)) (.n ⟨162628093,12,[],47530621⟩ (.n ⟨162429643,6,[],0⟩ .x .x) (.n ⟨162679711,3,[],0⟩ .x .x))) (.n ⟨162819583,20,[83363626495,341457414127615],0⟩ (.n ⟨162745801,15,[5332854407167],9300263143⟩ (.n ⟨162705833,2,[],0⟩ .x .x) (.n ⟨162746911,13,[5207901151],601⟩ .x .x)) (.n ⟨162965503,20,[],106731⟩ (.n ⟨162965491,10,[83438331391],231687456835551⟩ .x .x) .x))) (.n ⟨163479551,6,[],100155975⟩ (.n ⟨163249573,1,[],0⟩ (.n ⟨163239197,5,[],0⟩ (.n ⟨163238689,9,[20894552188],8763601909315⟩ .x .x) (.n ⟨163246231,10,[],27719⟩ .x .x)) (.n ⟨163479549,9,[1307836390],0⟩ (.n ⟨163459637,2,[],0⟩ .x .x) .x)) (.n ⟨163586029,5,[5234752927],331⟩ (.n ⟨163508213,3,[2616131404],0⟩ (.n ⟨163490737,2,[],0⟩ .x .x) (.n ⟨163566079,2,[],0⟩ .x .x)) (.n ⟨164008393,13,[1343556755455],49091⟩ (.n ⟨163728917,3,[],0⟩ .x .x) .x))))
theorem t409ok : t409.valid = true := by decide +kernel
def t410 : RowTree := (.n ⟨165654547,6,[],349⟩ (.n ⟨164606179,6,[],9453803⟩ (.n ⟨164102143,22,[21509196087295],0⟩ (.n ⟨164081173,17,[5250597535],0⟩ (.n ⟨164027263,16,[1343711338495],0⟩ .x .x) (.n ⟨164101831,13,[1312814644,21005034367,84020137468],7412925427⟩ .x .x)) (.n ⟨164605393,7,[],4035⟩ (.n ⟨164350573,7,[],31459⟩ .x .x) .x)) (.n ⟨165392041,13,[],11231076335975⟩ (.n ⟨164625961,2,[],0⟩ (.n ⟨164609083,7,[],2929706365⟩ .x .x) (.n ⟨164929439,2,[],0⟩ .x .x)) (.n ⟨165628291,11,[1325026324,84801684990],4937⟩ (.n ⟨165411601,13,[],2449816318143851166283903904035944281⟩ .x .x) .x))) (.n ⟨170416693,6,[],0⟩ (.n ⟨166186513,6,[],0⟩ (.n ⟨166011553,17,[1359966642174],0⟩ (.n ⟨165674533,31,[5559114851680255],262268404482543⟩ .x .x) (.n ⟨166012351,6,[],0⟩ .x .x)) (.n ⟨169334953,1,[],0⟩ (.n ⟨168496823,1,[],0⟩ .x .x) .x)) (.n ⟨171527731,7,[],0⟩ (.n ⟨170526781,11,[349238847487],446549853⟩ (.n ⟨170417371,8,[5453355870,87253693951],0⟩ .x .x) (.n ⟨170552491,4,[],0⟩ .x .x)) (.n ⟨171720481,9,[1373763847],124541⟩ (.n ⟨171689261,15,[],3395⟩ .x .x) .x))))
theorem t410ok : t410.valid = true := by decide +kernel
def t408 : RowTree := .n ⟨164016583,15,[5248530655,83976490495],8301647⟩ t409 t410
theorem t408ok : t408.valid = true := by
  change (_ && t409.valid && t410.valid) = true
  rw [t409ok,t410ok]
  decide +kernel
def t404 : RowTree := .n ⟨161874007,9,[],113011⟩ t405 t408
theorem t404ok : t404.valid = true := by
  change (_ && t405.valid && t408.valid) = true
  rw [t405ok,t408ok]
  decide +kernel
def t413 : RowTree := (.n ⟨174362371,9,[22318383487],1387⟩ (.n ⟨173179231,6,[],489⟩ (.n ⟨173000797,4,[],0⟩ (.n ⟨171891703,14,[],63193⟩ (.n ⟨171864193,12,[5499654174],0⟩ .x .x) (.n ⟨172243117,11,[22047118975],0⟩ .x .x)) (.n ⟨173097283,3,[],0⟩ (.n ⟨173096809,6,[],31065⟩ .x .x) (.n ⟨173097571,5,[5539122268],323⟩ .x .x))) (.n ⟨173400491,2,[],0⟩ (.n ⟨173391223,5,[],0⟩ (.n ⟨173352841,1,[],0⟩ .x .x) (.n ⟨173392297,1,[],0⟩ .x .x)) (.n ⟨173909887,5,[],0⟩ (.n ⟨173878291,1,[1391026327],0⟩ .x .x) .x))) (.n ⟨174652663,7,[],0⟩ (.n ⟨174513151,6,[],0⟩ (.n ⟨174459871,8,[],31153499⟩ (.n ⟨174362983,6,[],4195⟩ .x .x) (.n ⟨174460927,7,[],0⟩ .x .x)) (.n ⟨174542761,15,[22341473407],857⟩ (.n ⟨174539783,7,[11170546111,44682184447],25025⟩ .x .x) .x)) (.n ⟨174702883,7,[],45368939⟩ (.n ⟨174670603,1,[],0⟩ (.n ⟨174652927,12,[],7503⟩ .x .x) (.n ⟨174673567,5,[],12075367⟩ .x .x)) (.n ⟨174717643,1,[],0⟩ (.n ⟨174717601,15,[357821646847,22900585398268],43631045⟩ .x .x) .x))))
theorem t413ok : t413.valid = true := by decide +kernel
def t414 : RowTree := (.n ⟨177385441,12,[],8095752376435⟩ (.n ⟨176327657,1,[],0⟩ (.n ⟨175898591,13,[720480628734],767⟩ (.n ⟨175797247,7,[],0⟩ (.n ⟨174971423,2,[],0⟩ .x .x) (.n ⟨175876481,7,[],480276301⟩ .x .x)) (.n ⟨175900769,6,[],1097⟩ (.n ⟨175898623,7,[],329⟩ .x .x) .x)) (.n ⟨176848417,3,[],0⟩ (.n ⟨176805961,2,[],0⟩ (.n ⟨176781889,8,[5657020447],0⟩ .x .x) (.n ⟨176834933,2,[],0⟩ .x .x)) (.n ⟨177184303,12,[],383⟩ (.n ⟨176851961,1,[],0⟩ .x .x) .x))) (.n ⟨177765913,5,[],1139⟩ (.n ⟨177758141,12,[],0⟩ (.n ⟨177734437,9,[],16629995⟩ (.n ⟨177691477,4,[],63227⟩ .x .x) (.n ⟨177758107,6,[],0⟩ .x .x)) (.n ⟨177764821,6,[1422118564],1017147647⟩ (.n ⟨177758947,1,[],0⟩ .x .x) .x)) (.n ⟨177794179,2,[1422353431],0⟩ (.n ⟨177770917,5,[1422167334],0⟩ (.n ⟨177766159,7,[],0⟩ .x .x) (.n ⟨177789649,5,[5689268767],0⟩ .x .x)) (.n ⟨178569281,2,[],0⟩ (.n ⟨178009981,4,[],1529⟩ .x .x) .x))))
theorem t414ok : t414.valid = true := by decide +kernel
def t412 : RowTree := .n ⟨174971353,1,[],0⟩ t413 t414
theorem t412ok : t412.valid = true := by
  change (_ && t413.valid && t414.valid) = true
  rw [t413ok,t414ok]
  decide +kernel
def t416 : RowTree := (.n ⟨180353653,19,[],597⟩ (.n ⟨179005639,1,[],0⟩ (.n ⟨178781867,5,[2860509868],3579⟩ (.n ⟨178780811,3,[],1867⟩ (.n ⟨178760353,16,[],5347⟩ .x .x) (.n ⟨178781471,6,[],343⟩ .x .x)) (.n ⟨178924411,3,[],0⟩ (.n ⟨178913281,8,[],5424107⟩ .x .x) (.n ⟨178987027,2,[],2645⟩ .x .x))) (.n ⟨179166091,10,[5733314910],881⟩ (.n ⟨179062117,20,[22919950974],1004841929⟩ (.n ⟨179055991,5,[],323⟩ .x .x) (.n ⟨179092153,6,[5730948895],0⟩ .x .x)) (.n ⟨179179831,6,[],1217⟩ (.n ⟨179166601,3,[1433332807],0⟩ .x .x) .x))) (.n ⟨187604617,6,[],1011⟩ (.n ⟨184526581,20,[1511641751550,386980288397308],975⟩ (.n ⟨180737527,11,[],5601701447⟩ (.n ⟨180720031,2,[],961⟩ .x .x) (.n ⟨183106187,15,[],5511835419427707⟩ .x .x)) (.n ⟨186417839,2,[],0⟩ (.n ⟨184549013,13,[2952784207],1748904526183⟩ .x .x) .x)) (.n ⟨188040869,4,[],589⟩ (.n ⟨187795409,7,[],0⟩ (.n ⟨187794703,6,[],0⟩ .x .x) (.n ⟨187857247,3,[],0⟩ .x .x)) (.n ⟨189301627,8,[],59481⟩ (.n ⟨188049517,3,[1504396135],0⟩ .x .x) .x))))
theorem t416ok : t416.valid = true := by decide +kernel
def t417 : RowTree := (.n ⟨191888887,8,[24561777535],237⟩ (.n ⟨190872823,17,[],329⟩ (.n ⟨190493983,9,[97532919294],0⟩ (.n ⟨189521813,2,[],0⟩ (.n ⟨189408181,11,[387907954684],26977⟩ .x .x) (.n ⟨189566467,1,[1516531734],0⟩ .x .x)) (.n ⟨190763257,17,[100014886486014],7712743⟩ (.n ⟨190751503,6,[],845⟩ .x .x) .x)) (.n ⟨191164951,12,[],11468371739213⟩ (.n ⟨191045287,14,[391260747775],1507⟩ (.n ⟨190940401,2,[],0⟩ .x .x) (.n ⟨191147647,14,[],73428274793467⟩ .x .x)) (.n ⟨191888863,7,[98247097854],155859⟩ (.n ⟨191249563,8,[97919776255],0⟩ .x .x) .x))) (.n ⟨194215523,7,[49719173887],495⟩ (.n ⟨194060887,8,[],231⟩ (.n ⟨192786889,10,[1542295110],781099023943⟩ (.n ⟨192786127,1,[],0⟩ .x .x) (.n ⟨192803231,11,[],0⟩ .x .x)) (.n ⟨194213401,3,[],0⟩ (.n ⟨194118509,2,[],0⟩ .x .x) .x)) (.n ⟨194331133,13,[1591960641535],0⟩ (.n ⟨194288377,2,[],455⟩ (.n ⟨194278291,1,[],0⟩ .x .x) (.n ⟨194302277,14,[3108836430,12435345724,12733794025468],0⟩ .x .x)) (.n ⟨194332591,8,[1554660727],0⟩ (.n ⟨194331931,11,[99497948668],39412705870277⟩ .x .x) .x))))
theorem t417ok : t417.valid = true := by decide +kernel
def t415 : RowTree := .n ⟨189398107,3,[1515184855],0⟩ t416 t417
theorem t415ok : t415.valid = true := by
  change (_ && t416.valid && t417.valid) = true
  rw [t416ok,t417ok]
  decide +kernel
def t411 : RowTree := .n ⟨178759361,3,[2860149774],0⟩ t412 t415
theorem t411ok : t411.valid = true := by
  change (_ && t412.valid && t415.valid) = true
  rw [t412ok,t415ok]
  decide +kernel
def t403 : RowTree := .n ⟨171812821,16,[87968164348,5629962518524,22519850074111],1025604049⟩ t404 t411
theorem t403ok : t403.valid = true := by
  change (_ && t404.valid && t411.valid) = true
  rw [t404ok,t411ok]
  decide +kernel
def t387 : RowTree := .n ⟨156347263,13,[],467⟩ t388 t403
theorem t387ok : t387.valid = true := by
  change (_ && t388.valid && t403.valid) = true
  rw [t388ok,t403ok]
  decide +kernel
def t422 : RowTree := (.n ⟨198689087,7,[],591⟩ (.n ⟨196845361,13,[403139299327],7345813373785⟩ (.n ⟨195755929,4,[],0⟩ (.n ⟨195636983,5,[],0⟩ (.n ⟨195591937,14,[1564735494],0⟩ .x .x) (.n ⟨195651763,6,[],3017⟩ .x .x)) (.n ⟨195832831,7,[25066602364],1021⟩ (.n ⟨195832519,6,[],4597⟩ .x .x) (.n ⟨196044169,4,[],229⟩ .x .x))) (.n ⟨197130737,14,[],574193780589⟩ (.n ⟨197096191,14,[403652999167],26201⟩ (.n ⟨196870111,24,[403189987324,25804159188988],873460408548215⟩ .x .x) (.n ⟨197108221,15,[],260636450586217543⟩ .x .x)) (.n ⟨198536647,10,[25412690814],631⟩ (.n ⟨197328253,5,[],0⟩ .x .x) .x))) (.n ⟨199005823,16,[],0⟩ (.n ⟨198918287,11,[203692325887],765248983⟩ (.n ⟨198848413,10,[],355⟩ (.n ⟨198712831,22,[1589702647],31080685⟩ .x .x) (.n ⟨198888649,2,[],237⟩ .x .x)) (.n ⟨198989569,12,[101882659324,407530637310],237⟩ (.n ⟨198943573,13,[],591⟩ .x .x) .x)) (.n ⟨199621133,1,[],0⟩ (.n ⟨199233409,6,[],0⟩ (.n ⟨199102471,17,[1592819764,1631047442431,104387036315644],79446245⟩ .x .x) (.n ⟨199310173,7,[],0⟩ .x .x)) (.n ⟨200277443,16,[12817756350],228605⟩ (.n ⟨200253377,8,[],0⟩ .x .x) .x))))
theorem t422ok : t422.valid = true := by decide +kernel
def t423 : RowTree := (.n ⟨204257341,5,[1634058724],0⟩ (.n ⟨200801921,15,[13159754694654],0⟩ (.n ⟨200581207,14,[],81127⟩ (.n ⟨200548351,17,[],35519237554216130445530751⟩ (.n ⟨200523871,11,[102668221948],89640135⟩ .x .x) (.n ⟨200555743,14,[6417783775],294733⟩ .x .x)) (.n ⟨200776643,15,[13158098075647],5547519087⟩ (.n ⟨200669701,9,[],30443⟩ .x .x) (.n ⟨200777791,10,[6424889310],0⟩ .x .x))) (.n ⟨204073033,8,[],0⟩ (.n ⟨201325053,5,[3221200847],0⟩ (.n ⟨201261061,12,[],12240044609⟩ .x .x) (.n ⟨204061441,8,[],6765⟩ .x .x)) (.n ⟨204099199,28,[],99513178827452402243⟩ (.n ⟨204088237,10,[417972709375],0⟩ .x .x) .x))) (.n ⟨205709311,17,[6582697951,421292668924,6740682702847],4510558585687454990695⟩ (.n ⟨205668223,8,[],7914441⟩ (.n ⟨205525321,4,[],0⟩ (.n ⟨205430689,12,[105180512767],331⟩ .x .x) (.n ⟨205526143,8,[],0⟩ .x .x)) (.n ⟨205695487,7,[],195029⟩ (.n ⟨205684201,1,[],0⟩ .x .x) .x)) (.n ⟨206669891,3,[3306718255],0⟩ (.n ⟨205747081,11,[105342505471],0⟩ (.n ⟨205716127,18,[],4450429384836943⟩ .x .x) (.n ⟨205833091,6,[],0⟩ .x .x)) (.n ⟨207334721,3,[3317355535],0⟩ (.n ⟨206863273,2,[],0⟩ .x .x) .x))))
theorem t423ok : t423.valid = true := by decide +kernel
def t421 : RowTree := .n ⟨200519821,13,[1642658373631],5299015⟩ t422 t423
theorem t421ok : t421.valid = true := by
  change (_ && t422.valid && t423.valid) = true
  rw [t422ok,t423ok]
  decide +kernel
def t425 : RowTree := (.n ⟨209425921,7,[107226071550],11733752112369⟩ (.n ⟨208266071,2,[3332257134],0⟩ (.n ⟨207505331,7,[53121364735],92143⟩ (.n ⟨207386173,5,[],0⟩ (.n ⟨207386071,2,[],0⟩ .x .x) (.n ⟨207457633,1,[],0⟩ .x .x)) (.n ⟨207854023,16,[],2025549479958097⟩ (.n ⟨207755203,5,[],0⟩ .x .x) (.n ⟨207880153,13,[],3668033507⟩ .x .x))) (.n ⟨209044513,7,[],0⟩ (.n ⟨208536053,2,[],479⟩ (.n ⟨208291733,2,[],26433⟩ .x .x) (.n ⟨208765471,10,[],690011231⟩ .x .x)) (.n ⟨209230873,18,[6695387935],1228651648373⟩ (.n ⟨209045401,3,[],6783⟩ .x .x) .x))) (.n ⟨210101053,1,[],0⟩ (.n ⟨210054613,3,[],6139⟩ (.n ⟨209509171,10,[26817173884],1913⟩ (.n ⟨209491363,3,[],0⟩ .x .x) (.n ⟨209570587,5,[],0⟩ .x .x)) (.n ⟨210091561,7,[1680732487,26891719804],0⟩ (.n ⟨210066121,2,[],3449⟩ .x .x) .x)) (.n ⟨210406361,5,[],0⟩ (.n ⟨210173731,1,[],0⟩ (.n ⟨210125437,10,[26896055935],0⟩ .x .x) (.n ⟨210373243,10,[6731943774,107711100415],0⟩ .x .x)) (.n ⟨211106209,7,[],3886273⟩ (.n ⟨211074967,14,[],53097778499⟩ .x .x) .x))))
theorem t425ok : t425.valid = true := by decide +kernel
def t426 : RowTree := (.n ⟨213470099,3,[],0⟩ (.n ⟨211730123,1,[],0⟩ (.n ⟨211287661,1,[],0⟩ (.n ⟨211261063,5,[],2409⟩ (.n ⟨211234699,4,[],47053⟩ .x .x) (.n ⟨211287193,4,[],0⟩ .x .x)) (.n ⟨211716919,1,[],29553⟩ (.n ⟨211493561,5,[3383896975],0⟩ .x .x) .x)) (.n ⟨212159113,5,[],597⟩ (.n ⟨212063093,10,[217152607230],974538305⟩ (.n ⟨211815973,10,[],0⟩ .x .x) (.n ⟨212081503,7,[],0⟩ .x .x)) (.n ⟨213158809,2,[],0⟩ (.n ⟨213131743,4,[],0⟩ .x .x) .x))) (.n ⟨214279861,2,[1714238884],0⟩ (.n ⟨214058881,18,[109598147068],5076567155⟩ (.n ⟨213546521,1,[],0⟩ (.n ⟨213505249,3,[],4065⟩ .x .x) (.n ⟨213546931,1,[],0⟩ .x .x)) (.n ⟨214233457,3,[],0⟩ (.n ⟨214059007,18,[],4815⟩ .x .x) .x)) (.n ⟨215183809,2,[1721470471],0⟩ (.n ⟨214306783,17,[109725072894],373⟩ (.n ⟨214284751,1,[],0⟩ .x .x) (.n ⟨214987883,3,[],0⟩ .x .x)) (.n ⟨215228369,11,[],7389⟩ (.n ⟨215189171,5,[],231⟩ .x .x) .x))))
theorem t426ok : t426.valid = true := by decide +kernel
def t424 : RowTree := .n ⟨211207981,10,[],485⟩ t425 t426
theorem t424ok : t424.valid = true := by
  change (_ && t425.valid && t426.valid) = true
  rw [t425ok,t426ok]
  decide +kernel
def t420 : RowTree := .n ⟨207378247,1,[],0⟩ t421 t424
theorem t420ok : t420.valid = true := by
  change (_ && t421.valid && t424.valid) = true
  rw [t421ok,t424ok]
  decide +kernel
def t429 : RowTree := (.n ⟨217413713,1,[],0⟩ (.n ⟨216398221,14,[],22234847⟩ (.n ⟨215748703,5,[],0⟩ (.n ⟨215451199,1,[],237⟩ (.n ⟨215450617,6,[],0⟩ .x .x) (.n ⟨215717353,10,[],449⟩ .x .x)) (.n ⟨215979979,13,[27645437311],492873327⟩ (.n ⟨215950723,17,[],969⟩ .x .x) (.n ⟨216299737,2,[],81479⟩ .x .x))) (.n ⟨217070051,5,[],0⟩ (.n ⟨216903103,10,[],0⟩ (.n ⟨216586441,6,[],29297⟩ .x .x) (.n ⟨216954049,4,[],0⟩ .x .x)) (.n ⟨217385941,9,[6956350108,445206407167],515331144177⟩ (.n ⟨217385009,5,[13912640574],0⟩ .x .x) .x))) (.n ⟨218571683,3,[],28659⟩ (.n ⟨217741553,6,[3483864847],0⟩ (.n ⟨217670717,4,[],5721301⟩ (.n ⟨217440253,11,[6958088094],0⟩ .x .x) (.n ⟨217708931,2,[],0⟩ .x .x)) (.n ⟨218103379,22,[6979308127],455⟩ (.n ⟨217971073,7,[6975074335],0⟩ .x .x) .x)) (.n ⟨218749753,2,[],0⟩ (.n ⟨218640853,2,[],0⟩ (.n ⟨218622611,3,[3497961775],0⟩ .x .x) (.n ⟨218691163,10,[],975⟩ .x .x)) (.n ⟨218789191,25,[28005016447,1792321052670,7169284210687,114708547371007,29365388126978047],7937579920761⟩ (.n ⟨218784043,4,[],0⟩ .x .x) .x))))
theorem t429ok : t429.valid = true := by decide +kernel
def t430 : RowTree := (.n ⟨221895773,3,[],0⟩ (.n ⟨220466689,16,[112878944764],8994231979917541⟩ (.n ⟨219701131,3,[],1133⟩ (.n ⟨219151757,4,[],373⟩ (.n ⟨219125423,11,[56096108284],438001⟩ .x .x) (.n ⟨219674429,4,[14059163455],0⟩ .x .x)) (.n ⟨220259227,1,[1762073815],0⟩ (.n ⟨219702319,10,[28121896828],0⟩ .x .x) .x)) (.n ⟨220846393,12,[],3917⟩ (.n ⟨220510207,20,[],197869716727⟩ (.n ⟨220506709,11,[28224858751],81361⟩ .x .x) (.n ⟨220846159,12,[],57467⟩ .x .x)) (.n ⟨221626493,3,[],0⟩ (.n ⟨221539181,1,[],0⟩ .x .x) .x))) (.n ⟨223613441,6,[],0⟩ (.n ⟨223282627,6,[],467⟩ (.n ⟨222246403,6,[],0⟩ (.n ⟨222175619,5,[14219239614],0⟩ .x .x) (.n ⟨222414847,15,[455505606655],341⟩ .x .x)) (.n ⟨223580683,2,[],0⟩ (.n ⟨223283551,10,[],73353305⟩ .x .x) .x)) (.n ⟨224071447,1,[],0⟩ (.n ⟨224056963,1,[],0⟩ (.n ⟨223741897,8,[28638962815],0⟩ .x .x) (.n ⟨224059121,6,[3584945934],0⟩ .x .x)) (.n ⟨224500567,13,[],941653871⟩ (.n ⟨224112499,1,[],0⟩ .x .x) .x))))
theorem t430ok : t430.valid = true := by decide +kernel
def t428 : RowTree := .n ⟨218789377,13,[],999⟩ t429 t430
theorem t428ok : t428.valid = true := by
  change (_ && t429.valid && t430.valid) = true
  rw [t429ok,t430ok]
  decide +kernel
def t432 : RowTree := (.n ⟨226633151,1,[],0⟩ (.n ⟨225815017,1,[],2021⟩ (.n ⟨224859331,7,[],0⟩ (.n ⟨224812771,7,[],627⟩ (.n ⟨224592533,1,[],0⟩ .x .x) (.n ⟨224853721,8,[1798829764],0⟩ .x .x)) (.n ⟨224882801,1,[],0⟩ (.n ⟨224873779,1,[],0⟩ .x .x) (.n ⟨225809137,2,[],0⟩ .x .x))) (.n ⟨226296703,9,[7241494495],0⟩ (.n ⟨226144307,1,[],0⟩ (.n ⟨226129361,2,[3618069775],0⟩ .x .x) (.n ⟨226181381,2,[],0⟩ .x .x)) (.n ⟨226325521,2,[],0⟩ (.n ⟨226323481,1,[],0⟩ .x .x) .x))) (.n ⟨231090961,2,[],1259⟩ (.n ⟨228645647,3,[3658330350],0⟩ (.n ⟨226656751,2,[],3657⟩ (.n ⟨226642267,2,[],0⟩ .x .x) (.n ⟨226963351,7,[],323⟩ .x .x)) (.n ⟨230167963,13,[],525680971⟩ (.n ⟨228890551,6,[1831124404],0⟩ .x .x) .x)) (.n ⟨231977311,12,[7423273950],0⟩ (.n ⟨231544031,4,[],94657⟩ (.n ⟨231091711,10,[],3437⟩ .x .x) (.n ⟨231629077,2,[],497⟩ .x .x)) (.n ⟨233228147,1,[],0⟩ (.n ⟨232913167,9,[],241⟩ .x .x) .x))))
theorem t432ok : t432.valid = true := by decide +kernel
def t433 : RowTree := (.n ⟨235493233,5,[],237⟩ (.n ⟨233831779,15,[29930467711],30277⟩ (.n ⟨233744383,11,[119677124095],0⟩ (.n ⟨233452927,8,[],2281⟩ (.n ⟨233299433,12,[59724654844],20435731136753⟩ .x .x) (.n ⟨233699593,9,[119654191614],0⟩ .x .x)) (.n ⟨233803903,7,[],0⟩ (.n ⟨233803681,15,[],2054043096676457⟩ .x .x) .x)) (.n ⟨235491761,6,[],5583⟩ (.n ⟨234748309,4,[],0⟩ (.n ⟨234389279,5,[],371⟩ .x .x) (.n ⟨234758947,4,[],0⟩ .x .x)) (.n ⟨235493171,4,[3767890734],0⟩ (.n ⟨235492321,10,[1883938567],339195⟩ .x .x) .x))) (.n ⟨238942433,11,[],224605⟩ (.n ⟨237903937,11,[487227262974],59759⟩ (.n ⟨235864003,1,[],0⟩ (.n ⟨235578107,11,[15076998844],0⟩ .x .x) (.n ⟨237707971,3,[7606655070],0⟩ .x .x)) (.n ⟨238267999,1,[],0⟩ (.n ⟨238151149,10,[487733553151],0⟩ .x .x) .x)) (.n ⟨239058943,6,[],0⟩ (.n ⟨239015171,5,[3824242734],0⟩ (.n ⟨238944127,12,[1911553015],0⟩ .x .x) (.n ⟨239034527,5,[3824552428],3⟩ .x .x)) (.n ⟨239075327,5,[15300820924],0⟩ (.n ⟨239073447,8,[],46214798288745⟩ .x .x) .x))))
theorem t433ok : t433.valid = true := by decide +kernel
def t431 : RowTree := .n ⟨233257303,5,[],0⟩ t432 t433
theorem t431ok : t431.valid = true := by
  change (_ && t432.valid && t433.valid) = true
  rw [t432ok,t433ok]
  decide +kernel
def t427 : RowTree := .n ⟨224528761,5,[],715⟩ t428 t431
theorem t427ok : t427.valid = true := by
  change (_ && t428.valid && t431.valid) = true
  rw [t428ok,t431ok]
  decide +kernel
def t419 : RowTree := .n ⟨215449909,6,[6894397084,27577588350],0⟩ t420 t427
theorem t419ok : t419.valid = true := by
  change (_ && t420.valid && t427.valid) = true
  rw [t420ok,t427ok]
  decide +kernel
def t437 : RowTree := (.n ⟨245299357,11,[502373083135],0⟩ (.n ⟨243315871,11,[],10045673⟩ (.n ⟨241368961,2,[],0⟩ (.n ⟨241018961,2,[],0⟩ (.n ⟨239141761,10,[1913134084,122440581630],66503377⟩ .x .x) (.n ⟨241024711,9,[],6616076383311⟩ .x .x)) (.n ⟨242957173,13,[],1907⟩ (.n ⟨241472383,16,[31650268184575],7954623329⟩ .x .x) (.n ⟨242957347,12,[31098540415],0⟩ .x .x))) (.n ⟨245225623,10,[],123991⟩ (.n ⟨245031943,1,[],0⟩ (.n ⟨244759433,1,[],0⟩ .x .x) (.n ⟨245101543,4,[],0⟩ .x .x)) (.n ⟨245286073,11,[],28757877⟩ (.n ⟨245231431,12,[502233970687],323⟩ .x .x) .x))) (.n ⟨247306567,19,[],1227⟩ (.n ⟨246309067,9,[],205693⟩ (.n ⟨245627827,9,[],3884515⟩ (.n ⟨245627779,4,[],0⟩ .x .x) (.n ⟨246308263,5,[],0⟩ .x .x)) (.n ⟨247169641,7,[1977357127],0⟩ (.n ⟨246309661,6,[],778085349⟩ .x .x) .x)) (.n ⟨247703473,2,[],0⟩ (.n ⟨247311607,6,[],224081⟩ (.n ⟨247310353,18,[],92607732977⟩ .x .x) (.n ⟨247461989,18,[],66967139⟩ .x .x)) (.n ⟨250840717,4,[],0⟩ (.n ⟨247878049,3,[],6889⟩ .x .x) .x))))
theorem t437ok : t437.valid = true := by decide +kernel
def t438 : RowTree := (.n ⟨255311743,27,[130719612414],5873753⟩ (.n ⟨253790833,3,[],6627⟩ (.n ⟨253582159,12,[32458516350,519336261631],1345⟩ (.n ⟨252678409,7,[],0⟩ (.n ⟨252079633,8,[129064772095],0⟩ .x .x) (.n ⟨253317121,11,[2075173855228],0⟩ .x .x)) (.n ⟨253675657,6,[],0⟩ (.n ⟨253644871,13,[2077858783228],31603⟩ .x .x) .x)) (.n ⟨254510953,8,[],231⟩ (.n ⟨254018593,12,[],1003⟩ (.n ⟨253987033,8,[8127585054],584909⟩ .x .x) (.n ⟨254062009,6,[2032496068],91001⟩ .x .x)) (.n ⟨255295627,20,[2042365015],189447789163⟩ (.n ⟨255265123,13,[130695742975],6007⟩ .x .x) .x))) (.n ⟨255850591,9,[2046804724,32748875647],231⟩ (.n ⟨255721471,23,[2045771767],261786812871⟩ (.n ⟨255658267,18,[],13100892911⟩ (.n ⟨255327769,16,[32681954430],3488979⟩ .x .x) (.n ⟨255719521,10,[],583⟩ .x .x)) (.n ⟨255850531,19,[130995471871],42566623480819⟩ (.n ⟨255813121,8,[32744079487],0⟩ .x .x) .x)) (.n ⟨256293601,8,[],1511⟩ (.n ⟨255873859,8,[],27733⟩ (.n ⟨255852511,16,[2046820084],208898210440102866911⟩ .x .x) (.n ⟨256053409,1,[2048427268],0⟩ .x .x)) (.n ⟨256338781,1,[],0⟩ (.n ⟨256327471,13,[2099834642428,8399338569727],0⟩ .x .x) .x))))
theorem t438ok : t438.valid = true := by decide +kernel
def t436 : RowTree := .n ⟨251663581,6,[],0⟩ t437 t438
theorem t436ok : t436.valid = true := by
  change (_ && t437.valid && t438.valid) = true
  rw [t437ok,t438ok]
  decide +kernel
def t440 : RowTree := (.n ⟨260045791,18,[33285861244,532573779967,2130295119868,136338887671804],158686954203⟩ (.n ⟨258087043,9,[8258785375],0⟩ (.n ⟨257917441,14,[528214919167],494912357⟩ (.n ⟨256796473,5,[],0⟩ (.n ⟨256551803,4,[],1117⟩ .x .x) (.n ⟨257755009,12,[],0⟩ .x .x)) (.n ⟨258000793,3,[],0⟩ (.n ⟨257950081,2,[],0⟩ .x .x) (.n ⟨258061753,3,[],162175⟩ .x .x))) (.n ⟨258996277,5,[],0⟩ (.n ⟨258350587,1,[],0⟩ (.n ⟨258131887,3,[],0⟩ .x .x) (.n ⟨258557311,13,[],7454955⟩ .x .x)) (.n ⟨259979263,12,[133109382654],3694485365⟩ (.n ⟨259752001,12,[],1460584206173⟩ .x .x) .x))) (.n ⟨262321301,2,[],0⟩ (.n ⟨260864789,3,[],0⟩ (.n ⟨260831467,4,[],0⟩ (.n ⟨260046847,18,[],613⟩ .x .x) (.n ⟨260844289,7,[2086754310,8347017244],1257⟩ .x .x)) (.n ⟨262010849,5,[],0⟩ (.n ⟨260894719,5,[],589⟩ .x .x) .x)) (.n ⟨262808383,1,[],0⟩ (.n ⟨262778927,9,[],964576449⟩ (.n ⟨262331383,1,[],0⟩ .x .x) (.n ⟨262779067,15,[8610744467454],1541091904247⟩ .x .x)) (.n ⟨262855837,6,[2102846695],0⟩ (.n ⟨262826881,11,[2102615047],0⟩ .x .x) .x))))
theorem t440ok : t440.valid = true := by decide +kernel
def t441 : RowTree := (.n ⟨264894491,9,[4238311854],0⟩ (.n ⟨264229087,8,[],241⟩ (.n ⟨263963209,14,[2111705670,540596652030],122012943070183⟩ (.n ⟨263149429,5,[8420781727,33683126911],0⟩ (.n ⟨263147923,4,[],0⟩ .x .x) (.n ⟨263847187,5,[2110777495],0⟩ .x .x)) (.n ⟨264228961,6,[2113831687],0⟩ (.n ⟨263983129,12,[2162549792767],763⟩ .x .x) .x)) (.n ⟨264529999,2,[],0⟩ (.n ⟨264463657,3,[2115709255],0⟩ (.n ⟨264462133,6,[],0⟩ .x .x) (.n ⟨264513871,3,[],189305⟩ .x .x)) (.n ⟨264623971,5,[33871868287],0⟩ (.n ⟨264603103,4,[],0⟩ .x .x) .x))) (.n ⟨265665223,5,[],0⟩ (.n ⟨265274609,3,[],0⟩ (.n ⟨265082147,10,[],36948695⟩ (.n ⟨264925567,8,[],0⟩ .x .x) (.n ⟨265260413,1,[],0⟩ .x .x)) (.n ⟨265616633,3,[],0⟩ (.n ⟨265275127,5,[2122201015],321139⟩ .x .x) .x)) (.n ⟨266305411,14,[2130443287],12030628315⟩ (.n ⟨265668017,4,[],3736455517⟩ (.n ⟨265665739,3,[2125325910],159979⟩ .x .x) (.n ⟨265873277,2,[],365⟩ .x .x)) (.n ⟨266384329,3,[],0⟩ (.n ⟨266309503,11,[],0⟩ .x .x) .x))))
theorem t441ok : t441.valid = true := by decide +kernel
def t439 : RowTree := .n ⟨262914851,3,[],0⟩ t440 t441
theorem t439ok : t439.valid = true := by
  change (_ && t440.valid && t441.valid) = true
  rw [t440ok,t441ok]
  decide +kernel
def t435 : RowTree := .n ⟨256483393,2,[],0⟩ t436 t439
theorem t435ok : t435.valid = true := by
  change (_ && t436.valid && t439.valid) = true
  rw [t436ok,t439ok]
  decide +kernel
def t444 : RowTree := (.n ⟨269060017,6,[],0⟩ (.n ⟨267209171,1,[],0⟩ (.n ⟨266713351,20,[8739663085567,559338437476350],7653597⟩ (.n ⟨266546143,10,[],0⟩ (.n ⟨266526949,6,[],0⟩ .x .x) (.n ⟨266568013,12,[8530176414],2275⟩ .x .x)) (.n ⟨267020239,10,[],231⟩ (.n ⟨266972351,9,[68344921855],0⟩ .x .x) (.n ⟨267169067,5,[],26109⟩ .x .x))) (.n ⟨267349081,1,[],0⟩ (.n ⟨267329983,13,[],887⟩ (.n ⟨267280009,1,[],489⟩ .x .x) (.n ⟨267347093,3,[],0⟩ .x .x)) (.n ⟨267539851,3,[],0⟩ (.n ⟨267414247,7,[],331⟩ .x .x) .x))) (.n ⟨270399473,3,[],0⟩ (.n ⟨269496781,12,[137982351868,2207717629950],235⟩ (.n ⟨269450879,2,[],0⟩ (.n ⟨269219821,1,[2153758567],0⟩ .x .x) (.n ⟨269483261,14,[],1085837164915⟩ .x .x)) (.n ⟨269597473,20,[],0⟩ (.n ⟨269496823,18,[],386249⟩ .x .x) .x)) (.n ⟨271023761,1,[],0⟩ (.n ⟨270760663,5,[8664341214],0⟩ (.n ⟨270477223,11,[],0⟩ .x .x) (.n ⟨271022257,1,[2168178054],0⟩ .x .x)) (.n ⟨273599653,7,[],0⟩ (.n ⟨271056379,10,[],62013883379⟩ .x .x) .x))))
theorem t444ok : t444.valid = true := by decide +kernel
def t445 : RowTree := (.n ⟨276618889,6,[],484472173⟩ (.n ⟨275917301,8,[],0⟩ (.n ⟨275382271,14,[2203058164],5858425⟩ (.n ⟨275378143,11,[],677474543⟩ (.n ⟨274692983,1,[],0⟩ .x .x) (.n ⟨275380171,2,[2203041364],0⟩ .x .x)) (.n ⟨275872421,3,[4413958735],0⟩ (.n ⟨275765071,13,[],488329055⟩ .x .x) .x)) (.n ⟨276267109,1,[],343⟩ (.n ⟨276065203,10,[],0⟩ (.n ⟨276052229,4,[],0⟩ .x .x) (.n ⟨276103157,10,[],29393⟩ .x .x)) (.n ⟨276588241,1,[],0⟩ (.n ⟨276583267,9,[2212666135],453⟩ .x .x) .x))) (.n ⟨279177457,10,[2233419654,35734714494],991⟩ (.n ⟨278710441,13,[8918734110,570798983167],715⟩ (.n ⟨276632029,2,[],0⟩ (.n ⟨276632011,4,[],0⟩ .x .x) (.n ⟨276778997,2,[],627⟩ .x .x)) (.n ⟨279176983,10,[],0⟩ (.n ⟨279156169,10,[],14439911⟩ .x .x) .x)) (.n ⟨282734243,10,[4523747884],1123⟩ (.n ⟨279288073,8,[],0⟩ (.n ⟨279178003,2,[],0⟩ .x .x) (.n ⟨280903969,5,[35955708031],5471⟩ .x .x)) (.n ⟨285231089,3,[],0⟩ (.n ⟨283631191,13,[9076198110],733659491⟩ .x .x) .x))))
theorem t445ok : t445.valid = true := by decide +kernel
def t443 : RowTree := .n ⟨273761581,1,[],0⟩ t444 t445
theorem t443ok : t443.valid = true := by
  change (_ && t444.valid && t445.valid) = true
  rw [t444ok,t445ok]
  decide +kernel
def t447 : RowTree := (.n ⟨290612449,5,[37198393470],0⟩ (.n ⟨288942943,11,[147938786815],2663⟩ (.n ⟨287726483,4,[],0⟩ (.n ⟨287692493,3,[],0⟩ (.n ⟨285670517,1,[],0⟩ .x .x) (.n ⟨287726221,5,[9207239070],5599281511⟩ .x .x)) (.n ⟨287938663,9,[],0⟩ (.n ⟨287922463,4,[],0⟩ .x .x) (.n ⟨288924403,6,[],479⟩ .x .x))) (.n ⟨290236927,11,[],627⟩ (.n ⟨289871299,11,[],0⟩ (.n ⟨289542601,12,[37061452927],17195168321011197⟩ .x .x) (.n ⟨289905631,19,[148431683068,9499627716607],255⟩ .x .x)) (.n ⟨290258431,16,[148612316671],492871785⟩ (.n ⟨290257567,22,[37152968575],3437⟩ .x .x) .x))) (.n ⟨290786899,13,[],70275429⟩ (.n ⟨290699263,8,[],0⟩ (.n ⟨290629939,4,[9300158047],0⟩ (.n ⟨290612533,11,[],0⟩ .x .x) (.n ⟨290635441,7,[],0⟩ .x .x)) (.n ⟨290783263,19,[],7923287⟩ (.n ⟨290734369,12,[2325874948],341⟩ .x .x) .x)) (.n ⟨292352663,1,[],0⟩ (.n ⟨291663583,10,[149331754495],0⟩ (.n ⟨290787289,20,[2326298311,148883091967,38114071543804,609825144700924],0⟩ .x .x) (.n ⟨291791233,5,[],0⟩ .x .x)) (.n ⟨293023231,21,[],5423463⟩ (.n ⟨292777987,3,[],0⟩ .x .x) .x))))
theorem t447ok : t447.valid = true := by decide +kernel
def t448 : RowTree := (.n ⟨299657633,4,[],961⟩ (.n ⟨294671861,2,[],29173⟩ (.n ⟨293510527,11,[],0⟩ (.n ⟨293076433,6,[],2121⟩ (.n ⟨293039539,12,[],1822537567⟩ .x .x) (.n ⟨293510467,6,[2348083734,37569339775],0⟩ .x .x)) (.n ⟨294671827,9,[],0⟩ (.n ⟨294666289,10,[],0⟩ .x .x) .x)) (.n ⟨296971763,5,[],0⟩ (.n ⟨294687751,5,[37720032124],0⟩ (.n ⟨294687371,6,[],0⟩ .x .x) (.n ⟨296938387,5,[],0⟩ .x .x)) (.n ⟨298868533,5,[],0⟩ (.n ⟨297009133,14,[],27371⟩ .x .x) .x))) (.n ⟨299854399,1,[],0⟩ (.n ⟨299806981,6,[2398455847,38375293564],0⟩ (.n ⟨299759377,4,[],0⟩ (.n ⟨299715301,3,[],0⟩ .x .x) (.n ⟨299769149,6,[],0⟩ .x .x)) (.n ⟨299847937,2,[],0⟩ (.n ⟨299837813,3,[],0⟩ .x .x) .x)) (.n ⟨300326311,4,[],449⟩ (.n ⟨299892727,11,[],3395⟩ (.n ⟨299854411,4,[],1782171855⟩ .x .x) (.n ⟨300290251,7,[],780124667⟩ .x .x)) (.n ⟨300370249,5,[],159699⟩ (.n ⟨300326911,11,[615069513724],467⟩ .x .x) .x))))
theorem t448ok : t448.valid = true := by decide +kernel
def t446 : RowTree := .n ⟨293023327,12,[2344186614,600111773694],0⟩ t447 t448
theorem t446ok : t446.valid = true := by
  change (_ && t447.valid && t448.valid) = true
  rw [t447ok,t448ok]
  decide +kernel
def t442 : RowTree := .n ⟨285479743,5,[],0⟩ t443 t446
theorem t442ok : t442.valid = true := by
  change (_ && t443.valid && t446.valid) = true
  rw [t443ok,t446ok]
  decide +kernel
def t434 : RowTree := .n ⟨266505727,6,[],0⟩ t435 t442
theorem t434ok : t434.valid = true := by
  change (_ && t435.valid && t442.valid) = true
  rw [t435ok,t442ok]
  decide +kernel
def t418 : RowTree := .n ⟨239136047,8,[],30715730937587⟩ t419 t434
theorem t418ok : t418.valid = true := by
  change (_ && t419.valid && t434.valid) = true
  rw [t419ok,t434ok]
  decide +kernel
def t386 : RowTree := .n ⟨194983043,1,[],0⟩ t387 t418
theorem t386ok : t386.valid = true := by
  change (_ && t387.valid && t418.valid) = true
  rw [t387ok,t418ok]
  decide +kernel
def t454 : RowTree := (.n ⟨305711071,8,[39131017084],0⟩ (.n ⟨303720121,6,[],0⟩ (.n ⟨303149761,6,[38803169407],483⟩ (.n ⟨302918851,1,[],0⟩ (.n ⟨302145563,8,[309397056508],7125⟩ .x .x) (.n ⟨303146299,8,[],28759891525861⟩ .x .x)) (.n ⟨303288157,4,[],0⟩ (.n ⟨303152233,5,[],2403⟩ .x .x) (.n ⟨303324577,5,[],489⟩ .x .x))) (.n ⟨305636041,6,[],0⟩ (.n ⟨303792127,15,[],191958467429⟩ (.n ⟨303775741,15,[9720823710,155533179390,2488530870270],5881554191483561427781⟩ .x .x) (.n ⟨304943827,1,[],77429⟩ .x .x)) (.n ⟨305637181,19,[156486236668,10015119147007,160241906352127],4224885801307706110723023⟩ (.n ⟨305636161,4,[9780357151],0⟩ .x .x) .x))) (.n ⟨307945471,14,[157668081148],0⟩ (.n ⟨306464617,7,[39227470975],0⟩ (.n ⟨306181783,10,[],28791⟩ (.n ⟨306151423,15,[],0⟩ .x .x) (.n ⟨306313459,4,[],6517⟩ .x .x)) (.n ⟨307907881,11,[39412208767,157648835070],0⟩ (.n ⟨307383751,1,[],1011⟩ .x .x) .x)) (.n ⟨308725357,4,[],0⟩ (.n ⟨308042563,10,[157717792254],757⟩ (.n ⟨308006173,16,[2523186569214],1081052132361669⟩ .x .x) (.n ⟨308295907,6,[],371⟩ .x .x)) (.n ⟨309970627,2,[],0⟩ (.n ⟨308727637,5,[2469821094],0⟩ .x .x) .x))))
theorem t454ok : t454.valid = true := by decide +kernel
def t455 : RowTree := (.n ⟨313155811,10,[],941650161⟩ (.n ⟨312033991,17,[39940350847,159761403390,639045613567,40898919268350],143680890782293⟩ (.n ⟨311347171,4,[],0⟩ (.n ⟨310216339,1,[],485⟩ (.n ⟨310155061,10,[],88333241693⟩ .x .x) (.n ⟨311137293,7,[],195638399371231573⟩ .x .x)) (.n ⟨311700799,5,[9974425564,39897702268],0⟩ (.n ⟨311700703,7,[9974422494],196573⟩ .x .x) (.n ⟨312018409,6,[9984589087],0⟩ .x .x))) (.n ⟨312712223,11,[1280869265407],435994965⟩ (.n ⟨312517033,4,[],0⟩ (.n ⟨312498961,4,[2499991684],0⟩ .x .x) (.n ⟨312694573,10,[],14442357⟩ .x .x)) (.n ⟨312811843,4,[],0⟩ (.n ⟨312762433,4,[10008397855],0⟩ .x .x) .x))) (.n ⟨315135913,12,[],1222849987⟩ (.n ⟨315097087,17,[],54192563665⟩ (.n ⟨315056821,10,[2520454564],91493⟩ (.n ⟨314031017,6,[20097985087],30463⟩ .x .x) (.n ⟨315096487,11,[],583⟩ .x .x)) (.n ⟨315132343,6,[],0⟩ (.n ⟨315106177,6,[],0⟩ .x .x) .x)) (.n ⟨315155473,8,[10084975134],1099⟩ (.n ⟨315144937,9,[2521159494,645416830974],0⟩ (.n ⟨315136543,11,[],0⟩ .x .x) (.n ⟨315145927,5,[2521167414,40338678655],0⟩ .x .x)) (.n ⟨315317641,11,[],484518613⟩ (.n ⟨315279781,11,[],3827⟩ .x .x) .x))))
theorem t455ok : t455.valid = true := by decide +kernel
def t453 : RowTree := .n ⟨310016083,4,[],0⟩ t454 t455
theorem t453ok : t453.valid = true := by
  change (_ && t454.valid && t455.valid) = true
  rw [t454ok,t455ok]
  decide +kernel
def t457 : RowTree := (.n ⟨318168163,2,[],0⟩ (.n ⟨317646257,11,[325269767164],129781⟩ (.n ⟨316836071,1,[],0⟩ (.n ⟨316489981,10,[10127679390],2868822895⟩ (.n ⟨316274323,5,[],0⟩ .x .x) (.n ⟨316630843,4,[10132186974],0⟩ .x .x)) (.n ⟨317587327,11,[2540698614],0⟩ (.n ⟨317222239,4,[],26691197⟩ .x .x) (.n ⟨317645161,4,[],0⟩ .x .x))) (.n ⟨317836801,12,[650929768444],0⟩ (.n ⟨317815921,12,[162721751551],408667211⟩ (.n ⟨317738329,4,[],0⟩ .x .x) (.n ⟨317819779,2,[],0⟩ .x .x)) (.n ⟨318166369,4,[2545330948,10181323807],0⟩ (.n ⟨317940643,13,[10174100575],9454181⟩ .x .x) .x))) (.n ⟨319780031,9,[],237⟩ (.n ⟨318642019,2,[],0⟩ (.n ⟨318202147,10,[],173155⟩ (.n ⟨318184543,9,[10181905374],231⟩ .x .x) (.n ⟨318242209,13,[2545937671,10183750687,162940011004],12855495533⟩ .x .x)) (.n ⟨319124257,1,[],0⟩ (.n ⟨318766477,7,[2550131815],5607⟩ .x .x) .x)) (.n ⟨320299031,13,[],52481274331⟩ (.n ⟨320235961,3,[],62800469⟩ (.n ⟨320146303,11,[163914907135],4601⟩ .x .x) (.n ⟨320236801,1,[],48237⟩ .x .x)) (.n ⟨320327401,6,[2562619207],147315⟩ (.n ⟨320309161,6,[],0⟩ .x .x) .x))))
theorem t457ok : t457.valid = true := by decide +kernel
def t458 : RowTree := (.n ⟨323876989,7,[],0⟩ (.n ⟨322733023,4,[],373⟩ (.n ⟨321257471,4,[5140119534],0⟩ (.n ⟨321101653,4,[],633⟩ (.n ⟨321062627,3,[],0⟩ .x .x) (.n ⟨321255021,1,[],31607⟩ .x .x)) (.n ⟨322378153,10,[10316100894],0⟩ (.n ⟨321346771,9,[41132386684],0⟩ .x .x) .x)) (.n ⟨323485079,5,[],0⟩ (.n ⟨322953733,13,[],354543⟩ (.n ⟨322909057,7,[],0⟩ .x .x) (.n ⟨322955161,3,[],881⟩ .x .x)) (.n ⟨323748031,10,[2589984247,41439747967],1003⟩ (.n ⟨323729843,2,[],0⟩ .x .x) .x))) (.n ⟨326473129,5,[],37738571⟩ (.n ⟨325493761,12,[166652805630],2043410403344613⟩ (.n ⟨324461441,2,[],495⟩ (.n ⟨324426961,4,[],1097⟩ .x .x) (.n ⟨325449293,10,[1333040304124],92779⟩ .x .x)) (.n ⟨325640191,10,[],941700465⟩ (.n ⟨325600441,4,[2604803524],41921⟩ .x .x) .x)) (.n ⟨326476771,3,[],0⟩ (.n ⟨326474357,2,[],0⟩ (.n ⟨326473631,10,[],441664461⟩ .x .x) (.n ⟨326474963,3,[],27329⟩ .x .x)) (.n ⟨326620759,4,[10451864287],0⟩ (.n ⟨326487487,5,[],627⟩ .x .x) .x))))
theorem t458ok : t458.valid = true := by decide +kernel
def t456 : RowTree := .n ⟨320339357,13,[20501718847,5248440025084],1293005812819⟩ t457 t458
theorem t456ok : t456.valid = true := by
  change (_ && t457.valid && t458.valid) = true
  rw [t457ok,t458ok]
  decide +kernel
def t452 : RowTree := .n ⟨315495391,11,[],14238671⟩ t453 t456
theorem t452ok : t452.valid = true := by
  change (_ && t453.valid && t456.valid) = true
  rw [t453ok,t456ok]
  decide +kernel
def t461 : RowTree := (.n ⟨329452369,11,[],721⟩ (.n ⟨328156033,10,[],583⟩ (.n ⟨327016429,1,[],0⟩ (.n ⟨326795263,9,[10457448414],0⟩ (.n ⟨326649983,2,[],0⟩ .x .x) (.n ⟨326959103,4,[],0⟩ .x .x)) (.n ⟨327996763,11,[167934342654],0⟩ (.n ⟨327880081,8,[10492162590,41968650364],0⟩ .x .x) (.n ⟨328070713,12,[167972205054],0⟩ .x .x))) (.n ⟨328761217,13,[42081435774],2121⟩ (.n ⟨328203349,25,[10754567340028],14236892352068468441063206309357919⟩ (.n ⟨328163911,10,[2625311287,672079689727],0⟩ .x .x) (.n ⟨328203661,13,[2625629284,672161097724,10754577563647],45797⟩ .x .x)) (.n ⟨329212201,2,[2633697604],0⟩ (.n ⟨328761343,11,[168325807614,2693212921855],0⟩ .x .x) .x))) (.n ⟨331347487,11,[],1629⟩ (.n ⟨330825097,17,[2646600774],231⟩ (.n ⟨329862497,5,[21111199807],0⟩ (.n ⟨329503651,3,[],0⟩ .x .x) (.n ⟨330783451,17,[],5561956308935259509595⟩ .x .x)) (.n ⟨331347409,12,[2650779268,42412468348],0⟩ (.n ⟨331256581,7,[],1558265173⟩ .x .x) .x)) (.n ⟨338167591,3,[],25841⟩ (.n ⟨335466499,1,[],0⟩ (.n ⟨331349383,11,[169650884095],5359⟩ .x .x) (.n ⟨336918811,1,[2695350487],0⟩ .x .x)) (.n ⟨338171339,3,[],0⟩ (.n ⟨338170019,2,[],0⟩ .x .x) .x))))
theorem t461ok : t461.valid = true := by decide +kernel
def t462 : RowTree := (.n ⟨346357321,6,[2770858564],0⟩ (.n ⟨343034521,7,[],0⟩ (.n ⟨340941109,1,[],0⟩ (.n ⟨340833547,13,[],29523⟩ (.n ⟨340416409,8,[10893325084],3657⟩ .x .x) (.n ⟨340833581,9,[],31737⟩ .x .x)) (.n ⟨341053927,6,[],0⟩ (.n ⟨341053501,12,[43654848124],394962274402463535337⟩ .x .x) .x)) (.n ⟨343801813,4,[],0⟩ (.n ⟨343722523,5,[],715⟩ (.n ⟨343440961,12,[],1537258979⟩ .x .x) (.n ⟨343799233,8,[],0⟩ .x .x)) (.n ⟨344589529,7,[11026864924],0⟩ (.n ⟨344028113,2,[],0⟩ .x .x) .x))) (.n ⟨346705459,2,[2773643668],0⟩ (.n ⟨346677361,5,[11093675548],25983⟩ (.n ⟨346571443,4,[],0⟩ (.n ⟨346357447,10,[],5965⟩ .x .x) (.n ⟨346595449,1,[],0⟩ .x .x)) (.n ⟨346702507,2,[],0⟩ (.n ⟨346681171,2,[],0⟩ .x .x) .x)) (.n ⟨347965069,3,[],0⟩ (.n ⟨346784281,2,[],0⟩ (.n ⟨346783603,4,[],589⟩ .x .x) (.n ⟨347246041,3,[11111873311],0⟩ .x .x)) (.n ⟨349048771,5,[44678242687],0⟩ (.n ⟨348725983,16,[11159231455],0⟩ .x .x) .x))))
theorem t462ok : t462.valid = true := by decide +kernel
def t460 : RowTree := .n ⟨340355047,3,[],0⟩ t461 t462
theorem t460ok : t460.valid = true := by
  change (_ && t461.valid && t462.valid) = true
  rw [t461ok,t462ok]
  decide +kernel
def t464 : RowTree := (.n ⟨351797237,5,[],696107889⟩ (.n ⟨349409413,4,[],0⟩ (.n ⟨349305469,1,[],0⟩ (.n ⟨349084543,14,[],231⟩ (.n ⟨349078433,9,[357456315388],1991⟩ .x .x) (.n ⟨349236889,7,[2793895110],129009⟩ .x .x)) (.n ⟨349406881,10,[],172395⟩ (.n ⟨349368961,4,[],0⟩ .x .x) (.n ⟨349409161,9,[],64703283523⟩ .x .x))) (.n ⟨351732821,2,[],28275⟩ (.n ⟨351076351,11,[],3935846885⟩ (.n ⟨349517401,1,[],583⟩ .x .x) (.n ⟨351690121,5,[],2789⟩ .x .x)) (.n ⟨351796577,2,[5628745230],0⟩ (.n ⟨351752291,2,[],0⟩ .x .x) .x))) (.n ⟨354769547,6,[90821004028],16368631⟩ (.n ⟨353567093,1,[],0⟩ (.n ⟨352270127,10,[],26513279280633445707⟩ (.n ⟨351827011,7,[],3850589⟩ .x .x) (.n ⟨353549617,6,[],1235252291⟩ .x .x)) (.n ⟨354727637,3,[],0⟩ (.n ⟨354631243,5,[],0⟩ .x .x) .x)) (.n ⟨355214623,1,[],0⟩ (.n ⟨354926773,2,[],0⟩ (.n ⟨354770933,9,[],6079077⟩ .x .x) (.n ⟨355057837,5,[],68403541⟩ .x .x)) (.n ⟨355283329,9,[2842266630,181905064444],20529647⟩ (.n ⟨355214809,1,[],0⟩ .x .x) .x))))
theorem t464ok : t464.valid = true := by decide +kernel
def t465 : RowTree := (.n ⟨358312609,5,[],0⟩ (.n ⟨357563393,15,[22884057148,366144914430],1545677939⟩ (.n ⟨355536289,3,[11377161244],0⟩ (.n ⟨355529641,5,[2844237127,45507794044],631⟩ (.n ⟨355513513,9,[],79435⟩ .x .x) (.n ⟨355531801,5,[],77120239⟩ .x .x)) (.n ⟨357562997,10,[],17011516160371⟩ (.n ⟨357520427,5,[22881307327],0⟩ .x .x) .x)) (.n ⟨357788551,3,[],631⟩ (.n ⟨357656479,1,[],1619⟩ (.n ⟨357563723,7,[],241⟩ .x .x) (.n ⟨357720841,4,[11447066910],229⟩ .x .x)) (.n ⟨357853567,5,[],110659⟩ (.n ⟨357826687,19,[187604238073854],597⟩ .x .x) .x))) (.n ⟨366169067,6,[],136330587326975⟩ (.n ⟨361136107,9,[],1487⟩ (.n ⟨361006481,9,[5776103694,92417659135],0⟩ (.n ⟨358398421,4,[],0⟩ .x .x) (.n ⟨361014137,3,[],2137⟩ .x .x)) (.n ⟨361766833,5,[],0⟩ (.n ⟨361434253,1,[],0⟩ .x .x) .x)) (.n ⟨369095837,13,[377954137084],279924780103131875⟩ (.n ⟨366215167,15,[],1441863235293253⟩ (.n ⟨366212363,10,[],1601⟩ .x .x) (.n ⟨369031157,8,[23617994047],77962990969845⟩ .x .x)) (.n ⟨375067423,7,[192034520574],0⟩ (.n ⟨372656561,1,[],0⟩ .x .x) .x))))
theorem t465ok : t465.valid = true := by decide +kernel
def t463 : RowTree := .n ⟨355304939,2,[],0⟩ t464 t465
theorem t463ok : t463.valid = true := by
  change (_ && t464.valid && t465.valid) = true
  rw [t464ok,t465ok]
  decide +kernel
def t459 : RowTree := .n ⟨349066223,5,[22340238271],0⟩ t460 t463
theorem t459ok : t459.valid = true := by
  change (_ && t460.valid && t463.valid) = true
  rw [t460ok,t463ok]
  decide +kernel
def t451 : RowTree := .n ⟨326632507,4,[],0⟩ t452 t459
theorem t451ok : t451.valid = true := by
  change (_ && t452.valid && t459.valid) = true
  rw [t452ok,t459ok]
  decide +kernel
def t469 : RowTree := (.n ⟨381558271,7,[],505523027⟩ (.n ⟨378991399,4,[12127724764],0⟩ (.n ⟨378578999,3,[],0⟩ (.n ⟨375283651,6,[],0⟩ (.n ⟨375282961,4,[12009054750],0⟩ .x .x) (.n ⟨378577729,8,[48457949310],830297⟩ .x .x)) (.n ⟨378810647,7,[],75985⟩ (.n ⟨378796153,12,[3103098085374],577⟩ .x .x) (.n ⟨378953903,2,[],0⟩ .x .x))) (.n ⟨381512207,11,[],1121967717302725⟩ (.n ⟨379111889,5,[],0⟩ (.n ⟨379043579,2,[],0⟩ .x .x) (.n ⟨381487423,12,[],0⟩ .x .x)) (.n ⟨381558169,15,[3052465351],1773388135⟩ (.n ⟨381526027,11,[3052208214],0⟩ .x .x) .x))) (.n ⟨382517287,5,[3060138294,48962212735],0⟩ (.n ⟨381926911,12,[],5081⟩ (.n ⟨381799001,12,[],0⟩ (.n ⟨381584383,11,[195371204094],261923991635⟩ .x .x) (.n ⟨381857491,3,[],75645⟩ .x .x)) (.n ⟨382332037,2,[],0⟩ (.n ⟨382298671,13,[],62074865375⟩ .x .x) .x)) (.n ⟨385572127,6,[],0⟩ (.n ⟨382840351,2,[],0⟩ (.n ⟨382809397,1,[3062475174],0⟩ .x .x) (.n ⟨382889893,6,[],0⟩ .x .x)) (.n ⟨385577207,4,[24676941244],0⟩ (.n ⟨385573777,9,[],597⟩ .x .x) .x))))
theorem t469ok : t469.valid = true := by decide +kernel
def t470 : RowTree := (.n ⟨391304713,4,[12521750814],0⟩ (.n ⟨388605463,2,[],0⟩ (.n ⟨388363373,1,[],0⟩ (.n ⟨388267081,6,[49698186367],1345⟩ (.n ⟨387647297,6,[],0⟩ .x .x) (.n ⟨388332941,3,[],0⟩ .x .x)) (.n ⟨388433929,4,[3107471430],343⟩ (.n ⟨388426699,1,[],0⟩ .x .x) (.n ⟨388562401,3,[],0⟩ .x .x))) (.n ⟨391112629,5,[],0⟩ (.n ⟨388645603,3,[],365⟩ (.n ⟨388610017,13,[795873314814],3483400957⟩ .x .x) (.n ⟨389853209,8,[],651999⟩ .x .x)) (.n ⟨391303039,11,[50086788990],0⟩ (.n ⟨391183873,11,[],239209⟩ .x .x) .x))) (.n ⟨394828087,7,[50537995135],371⟩ (.n ⟨393689971,9,[806277060607],68473667813⟩ (.n ⟨391489649,5,[],891⟩ (.n ⟨391489579,6,[50110666108],4175⟩ .x .x) (.n ⟨391509077,5,[],0⟩ .x .x)) (.n ⟨394671169,3,[],48217⟩ (.n ⟨393739537,7,[],0⟩ .x .x) .x)) (.n ⟨397425661,18,[13022844059644],1042641686950365⟩ (.n ⟨397353917,8,[25430650684],0⟩ (.n ⟨395485243,1,[],0⟩ .x .x) (.n ⟨397425151,22,[12717604828,50870419324,3255706836991],753627377⟩ .x .x)) (.n ⟨397986583,9,[],329⟩ (.n ⟨397764121,1,[],2899⟩ .x .x) .x))))
theorem t470ok : t470.valid = true := by decide +kernel
def t468 : RowTree := .n ⟨385833331,4,[3086666647],30327⟩ t469 t470
theorem t468ok : t468.valid = true := by
  change (_ && t469.valid && t470.valid) = true
  rw [t469ok,t470ok]
  decide +kernel
def t472 : RowTree := (.n ⟨401603459,10,[],449⟩ (.n ⟨401096887,13,[],30827⟩ (.n ⟨398526199,5,[3188209588,51011353468],0⟩ (.n ⟨398204941,23,[208774072107004,13361540614848510],923813690783973611⟩ (.n ⟨398101867,10,[],497⟩ .x .x) (.n ⟨398206849,11,[3185654791],7946477⟩ .x .x)) (.n ⟨400506563,13,[25632420028,102529680124,6561899528188],0⟩ (.n ⟨400504843,16,[],43637233⟩ .x .x) (.n ⟨401023261,10,[],88879055337⟩ .x .x))) (.n ⟨401291941,20,[],763⟩ (.n ⟨401208331,20,[51354666364,3286698647548,210348713443327],2129390077⟩ (.n ⟨401162407,19,[3209299254],0⟩ .x .x) (.n ⟨401285281,19,[205458063871],16140373027700965⟩ .x .x)) (.n ⟨401555201,12,[102798131454,1644770103295],0⟩ (.n ⟨401554051,7,[],26735⟩ .x .x) .x))) (.n ⟨408216607,9,[3265732855],5979⟩ (.n ⟨408145993,5,[13060671775],0⟩ (.n ⟨407666863,3,[13045339615],0⟩ (.n ⟨402497551,9,[51519686524],343⟩ .x .x) (.n ⟨408141001,7,[3265128004,208968192510],1753⟩ .x .x)) (.n ⟨408198613,10,[13062355614],0⟩ (.n ⟨408146503,11,[],329⟩ .x .x) .x)) (.n ⟨411262153,12,[],809242878405⟩ (.n ⟨408522307,5,[],0⟩ (.n ⟨408514681,5,[],534798835⟩ .x .x) (.n ⟨411025129,11,[],637⟩ .x .x)) (.n ⟨411410431,16,[3291283444,13165133790,52660535167],2078666141911421⟩ (.n ⟨411343291,4,[3290746324],0⟩ .x .x) .x))))
theorem t472ok : t472.valid = true := by decide +kernel
def t473 : RowTree := (.n ⟨415547287,6,[],3136635115⟩ (.n ⟨412053151,3,[],0⟩ (.n ⟨411666817,12,[3293334535],2249⟩ (.n ⟨411549793,17,[],0⟩ (.n ⟨411500281,3,[],0⟩ .x .x) (.n ⟨411551641,8,[13169652508],5321⟩ .x .x)) (.n ⟨411718273,14,[],0⟩ (.n ⟨411704233,2,[],0⟩ .x .x) .x)) (.n ⟨415010683,9,[],4849⟩ (.n ⟨413324627,1,[],0⟩ (.n ⟨412299277,3,[],0⟩ .x .x) (.n ⟨414849577,11,[],57799⟩ .x .x)) (.n ⟨415471303,7,[13295081694],0⟩ (.n ⟨415296001,9,[],702813⟩ .x .x) .x))) (.n ⟨418509703,5,[],0⟩ (.n ⟨415760383,13,[],26526145⟩ (.n ⟨415759591,4,[],226283⟩ (.n ⟨415707253,18,[54487581065215],451935⟩ .x .x) (.n ⟨415760371,15,[851477239807,13623635836924],13233350346654309⟩ .x .x)) (.n ⟨416847307,1,[3334778455],0⟩ (.n ⟨416583697,8,[],5718895⟩ .x .x) .x)) (.n ⟨419301643,5,[],2119⟩ (.n ⟨419038843,4,[],0⟩ (.n ⟨418965529,1,[],93901⟩ .x .x) (.n ⟨419116129,2,[],343⟩ .x .x)) (.n ⟨420183229,4,[],0⟩ (.n ⟨420183121,7,[],242511⟩ .x .x) .x))))
theorem t473ok : t473.valid = true := by decide +kernel
def t471 : RowTree := .n ⟨411431869,2,[],0⟩ t472 t473
theorem t471ok : t471.valid = true := by
  change (_ && t472.valid && t473.valid) = true
  rw [t472ok,t473ok]
  decide +kernel
def t467 : RowTree := .n ⟨398011903,13,[],0⟩ t468 t471
theorem t467ok : t467.valid = true := by
  change (_ && t468.valid && t471.valid) = true
  rw [t468ok,t471ok]
  decide +kernel
def t476 : RowTree := (.n ⟨426964243,4,[],145365⟩ (.n ⟨423558979,9,[],41895925⟩ (.n ⟨422469631,6,[],719370977⟩ (.n ⟨422150143,11,[],7545⟩ (.n ⟨420812513,3,[],0⟩ .x .x) (.n ⟨422418061,2,[],0⟩ .x .x)) (.n ⟨422574919,4,[],43623⟩ (.n ⟨422574451,1,[3380595607],0⟩ .x .x) (.n ⟨423491821,5,[13551738271],637⟩ .x .x))) (.n ⟨426315803,6,[6821052844,109136845567],0⟩ (.n ⟨423560161,13,[3388481284,13553925148],507⟩ (.n ⟨423560093,11,[],7059241807725543⟩ .x .x) (.n ⟨424179503,1,[],0⟩ .x .x)) (.n ⟨426940249,6,[],0⟩ (.n ⟨426837221,3,[6829395534],0⟩ .x .x) .x))) (.n ⟨428128811,1,[],0⟩ (.n ⟨427093459,1,[],329⟩ (.n ⟨427016291,7,[109316170494],0⟩ (.n ⟨426964543,4,[],0⟩ .x .x) (.n ⟨427093277,7,[],235⟩ .x .x)) (.n ⟨427578391,6,[],7371⟩ (.n ⟨427093841,1,[],0⟩ .x .x) .x)) (.n ⟨429499153,3,[],0⟩ (.n ⟨428561311,5,[3428490487],3029⟩ (.n ⟨428174011,10,[],13715403⟩ .x .x) (.n ⟨428605663,16,[],0⟩ .x .x)) (.n ⟨429974633,1,[],0⟩ (.n ⟨429812821,1,[],0⟩ .x .x) .x))))
theorem t476ok : t476.valid = true := by decide +kernel
def t477 : RowTree := (.n ⟨435453833,3,[6967261327],0⟩ (.n ⟨432589447,6,[],16631803⟩ (.n ⟨432009913,11,[],74893047⟩ (.n ⟨431488201,18,[],1407947467073⟩ (.n ⟨431433883,18,[],930567470105971⟩ .x .x) (.n ⟨431501311,11,[220928671228,883714684924],3303529⟩ .x .x)) (.n ⟨432573067,11,[],44993⟩ (.n ⟨432539521,12,[3543363756031],12567527⟩ .x .x) .x)) (.n ⟨433196749,4,[3465573991],0⟩ (.n ⟨432745261,8,[],633⟩ (.n ⟨432665371,11,[],335983⟩ .x .x) (.n ⟨432796429,15,[3462371428,886367086590],1259⟩ .x .x)) (.n ⟨434770549,4,[3478164388],0⟩ (.n ⟨433907539,4,[],961⟩ .x .x) .x))) (.n ⟨437404213,10,[],46061⟩ (.n ⟨436204183,18,[13958533854],1365⟩ (.n ⟨436127731,10,[],43190688178533⟩ (.n ⟨435890593,10,[],0⟩ .x .x) (.n ⟨436204171,22,[57174153101308],51563456723705019613773⟩ .x .x)) (.n ⟨437246177,6,[6995938830],0⟩ (.n ⟨436206367,18,[],349⟩ .x .x) .x)) (.n ⟨437541187,5,[],0⟩ (.n ⟨437499193,5,[13999974175],0⟩ (.n ⟨437487073,8,[13999586334],0⟩ .x .x) (.n ⟨437499379,2,[],4175⟩ .x .x)) (.n ⟨437578627,8,[56010064254],0⟩ (.n ⟨437574817,17,[],2124702564773455⟩ .x .x) .x))))
theorem t477ok : t477.valid = true := by decide +kernel
def t475 : RowTree := .n ⟨430456273,2,[],0⟩ t476 t477
theorem t475ok : t475.valid = true := by
  change (_ && t476.valid && t477.valid) = true
  rw [t476ok,t477ok]
  decide +kernel
def t479 : RowTree := (.n ⟨442648081,14,[3541184644,56658954364,3626173079548],0⟩ (.n ⟨441024223,20,[225804402175],3874735049589191⟩ (.n ⟨438304757,10,[],1605⟩ (.n ⟨438248737,5,[3505989895],0⟩ (.n ⟨437969233,13,[14015015454,224240247294],0⟩ .x .x) (.n ⟨438250637,2,[],1147⟩ .x .x)) (.n ⟨440847871,13,[14107131868],27005⟩ (.n ⟨440768287,18,[3526146294],3035⟩ .x .x) (.n ⟨440993911,7,[],0⟩ .x .x))) (.n ⟨441326143,9,[14122436575,225958985215],0⟩ (.n ⟨441073417,12,[],4707⟩ (.n ⟨441024511,14,[903218198527],7356999⟩ .x .x) (.n ⟨441074047,10,[],0⟩ .x .x)) (.n ⟨441692239,5,[],601⟩ (.n ⟨441687289,3,[3533498310],0⟩ .x .x) .x))) (.n ⟨446567311,10,[228642463230],1017150203⟩ (.n ⟨444801151,12,[],28820087⟩ (.n ⟨443515523,3,[],0⟩ (.n ⟨443193241,2,[3545545924],0⟩ .x .x) (.n ⟨444800929,14,[14233629727,14575236841471],19939557⟩ .x .x)) (.n ⟨446170577,1,[],0⟩ (.n ⟨445248187,10,[],3183⟩ .x .x) .x)) (.n ⟨447434803,2,[],0⟩ (.n ⟨447225601,9,[],4758545145⟩ (.n ⟨447089353,1,[],0⟩ .x .x) (.n ⟨447226901,2,[],0⟩ .x .x)) (.n ⟨448176529,6,[],505004261⟩ (.n ⟨448118231,4,[],0⟩ .x .x) .x))))
theorem t479ok : t479.valid = true := by decide +kernel
def t480 : RowTree := (.n ⟨457781101,4,[],61261⟩ (.n ⟨453183457,6,[3625467655],371⟩ (.n ⟨452288567,7,[7236617071],58861⟩ (.n ⟨449707441,16,[3597659524,57562552444],241⟩ (.n ⟨449704601,5,[7195273614],0⟩ .x .x) (.n ⟨450271189,4,[],0⟩ .x .x)) (.n ⟨452593663,15,[],5882085⟩ (.n ⟨452593441,3,[],0⟩ .x .x) .x)) (.n ⟨453313453,1,[],0⟩ (.n ⟨453284473,1,[],0⟩ (.n ⟨453238783,13,[],0⟩ .x .x) (.n ⟨453313429,3,[],867⟩ .x .x)) (.n ⟨457722913,5,[],0⟩ (.n ⟨457291231,2,[],0⟩ .x .x) .x))) (.n ⟨463926301,12,[237530266111],99860835⟩ (.n ⟨462952673,4,[7407242764],0⟩ (.n ⟨460397789,8,[],0⟩ (.n ⟨460334713,2,[],0⟩ .x .x) (.n ⟨461415497,4,[],0⟩ .x .x)) (.n ⟨463258027,1,[3706064214],0⟩ (.n ⟨463088063,10,[118550544124,474202176508],0⟩ .x .x) .x)) (.n ⟨466756153,4,[14936196894],0⟩ (.n ⟨466599247,5,[],0⟩ (.n ⟨465795487,2,[],0⟩ .x .x) (.n ⟨466681847,9,[],0⟩ .x .x)) (.n ⟨467362663,13,[],3785063⟩ (.n ⟨467343913,11,[239280083454,3828481335295],0⟩ .x .x) .x))))
theorem t480ok : t480.valid = true := by decide +kernel
def t478 : RowTree := .n ⟨449000911,4,[],47431⟩ t479 t480
theorem t478ok : t478.valid = true := by
  change (_ && t479.valid && t480.valid) = true
  rw [t479ok,t480ok]
  decide +kernel
def t474 : RowTree := .n ⟨437963671,4,[],0⟩ t475 t478
theorem t474ok : t474.valid = true := by
  change (_ && t475.valid && t478.valid) = true
  rw [t475ok,t478ok]
  decide +kernel
def t466 : RowTree := .n ⟨420249731,2,[6723995695],0⟩ t467 t474
theorem t466ok : t466.valid = true := by
  change (_ && t467.valid && t474.valid) = true
  rw [t467ok,t474ok]
  decide +kernel
def t450 : RowTree := .n ⟨375237901,1,[],94427⟩ t451 t466
theorem t450ok : t450.valid = true := by
  change (_ && t451.valid && t466.valid) = true
  rw [t451ok,t466ok]
  decide +kernel
def t485 : RowTree := (.n ⟨478069021,8,[15298208671],18007511⟩ (.n ⟨471724529,5,[],323541⟩ (.n ⟨468058111,9,[14977859551,59911438207,239645752828],3850471⟩ (.n ⟨467957533,2,[],0⟩ (.n ⟨467607139,17,[3830637682684],9454157⟩ .x .x) (.n ⟨468013331,2,[],0⟩ .x .x)) (.n ⟨471156271,7,[15077000670],6683116287⟩ (.n ⟨468778367,3,[],583⟩ .x .x) (.n ⟨471702631,4,[3773621044],0⟩ .x .x))) (.n ⟨475528309,5,[],26591⟩ (.n ⟨474611113,5,[],0⟩ (.n ⟨471728069,5,[],0⟩ .x .x) (.n ⟨475408663,5,[],467⟩ .x .x)) (.n ⟨477888253,12,[],16256615167⟩ (.n ⟨475627363,9,[],589⟩ .x .x) .x))) (.n ⟨486023089,2,[],383⟩ (.n ⟨481833283,12,[],0⟩ (.n ⟨478092977,10,[30597950527],34875932689735⟩ (.n ⟨478072813,3,[],0⟩ .x .x) (.n ⟨478283521,5,[],7261⟩ .x .x)) (.n ⟨485963839,4,[],0⟩ (.n ⟨483501439,3,[],0⟩ .x .x) .x)) (.n ⟨486666623,1,[],0⟩ (.n ⟨486538307,2,[],715⟩ (.n ⟨486537871,8,[],0⟩ .x .x) (.n ⟨486631429,11,[15572205727,996621166588],6515⟩ .x .x)) (.n ⟨489546751,9,[3916374007,62661984127,250647936510],0⟩ (.n ⟨486668263,11,[],0⟩ .x .x) .x))))
theorem t485ok : t485.valid = true := by decide +kernel
def t486 : RowTree := (.n ⟨495756739,4,[],6650181219⟩ (.n ⟨494338651,10,[],20032153015639⟩ (.n ⟨491884843,5,[],453⟩ (.n ⟨490572067,9,[],6367⟩ (.n ⟨490505401,5,[],763⟩ .x .x) (.n ⟨491061121,2,[],0⟩ .x .x)) (.n ⟨492617527,11,[63055043455],518855⟩ (.n ⟨491985133,6,[],743⟩ .x .x) (.n ⟨492727783,11,[],237⟩ .x .x))) (.n ⟨495121993,5,[15843903774],0⟩ (.n ⟨494380297,6,[],3657⟩ (.n ⟨494339281,6,[],0⟩ .x .x) (.n ⟨494436161,2,[],0⟩ .x .x)) (.n ⟨495348001,5,[],6277347⟩ (.n ⟨495123703,12,[],223737⟩ .x .x) .x))) (.n ⟨504002143,8,[],1097⟩ (.n ⟨501682441,1,[],0⟩ (.n ⟨496255009,5,[3970040068,63520641151],999⟩ (.n ⟨495757849,6,[3966062790],1271⟩ .x .x) (.n ⟨500954761,2,[],0⟩ .x .x)) (.n ⟨503327149,4,[],0⟩ (.n ⟨501682669,2,[],0⟩ .x .x) .x)) (.n ⟨507381463,7,[],2119⟩ (.n ⟨507287863,7,[],96387445⟩ (.n ⟨506605159,4,[],329⟩ .x .x) (.n ⟨507289429,11,[1038928750588],255080567926479715⟩ .x .x)) (.n ⟨507447169,12,[16238309407],3047⟩ (.n ⟨507426853,11,[16237659295],803552759⟩ .x .x) .x))))
theorem t486ok : t486.valid = true := by decide +kernel
def t484 : RowTree := .n ⟨490411183,5,[],1777⟩ t485 t486
theorem t484ok : t484.valid = true := by
  change (_ && t485.valid && t486.valid) = true
  rw [t485ok,t486ok]
  decide +kernel
def t488 : RowTree := (.n ⟨511705021,19,[4093640167,1047971883007],16947481440394141177⟩ (.n ⟨510655051,17,[65363846527,1045821544447,66932578844671],8012225⟩ (.n ⟨509518291,5,[4076146324],0⟩ (.n ⟨508124017,6,[4064992134],0⟩ (.n ⟨508039051,1,[],0⟩ .x .x) (.n ⟨508613537,1,[],0⟩ .x .x)) (.n ⟨510591253,20,[66924216713215],0⟩ (.n ⟨510226393,1,[],0⟩ .x .x) (.n ⟨510593689,10,[],0⟩ .x .x))) (.n ⟨511611391,5,[],0⟩ (.n ⟨511442941,21,[],1013019647⟩ (.n ⟨511378561,5,[4091028484],0⟩ .x .x) (.n ⟨511595011,18,[],12297650655⟩ .x .x)) (.n ⟨511703623,19,[],0⟩ (.n ⟨511701181,13,[],16047035950703⟩ .x .x) .x))) (.n ⟨513251521,5,[],255223⟩ (.n ⟨512953081,2,[],0⟩ (.n ⟨512656621,1,[],0⟩ (.n ⟨512618111,10,[],485743⟩ .x .x) (.n ⟨512907421,6,[],1097⟩ .x .x)) (.n ⟨513228907,12,[],323⟩ (.n ⟨513042589,12,[4202844889087],1578352869⟩ .x .x) .x)) (.n ⟨516026527,11,[4128212214],0⟩ (.n ⟨514279273,4,[16456936734],0⟩ (.n ⟨513684823,2,[],0⟩ .x .x) (.n ⟨515445247,12,[],480305493⟩ .x .x)) (.n ⟨516144199,4,[],0⟩ (.n ⟨516077689,5,[],0⟩ .x .x) .x))))
theorem t488ok : t488.valid = true := by decide +kernel
def t489 : RowTree := (.n ⟨520092673,15,[16642965534,68169586835454],42707⟩ (.n ⟨519503011,10,[265985541630],25634025528278598347⟩ (.n ⟨517901677,4,[],0⟩ (.n ⟨517073257,5,[],467⟩ (.n ⟨516701537,1,[],0⟩ .x .x) (.n ⟨517080841,5,[],145377⟩ .x .x)) (.n ⟨517996531,6,[],5463⟩ (.n ⟨517932571,1,[],0⟩ .x .x) .x)) (.n ⟨519962623,18,[16638803934,4259533807615],0⟩ (.n ⟨519825433,9,[266150621694],0⟩ (.n ⟨519568417,10,[],0⟩ .x .x) (.n ⟨519958657,5,[4159669255],489⟩ .x .x)) (.n ⟨520029463,10,[],0⟩ (.n ⟨520022017,3,[],0⟩ .x .x) .x))) (.n ⟨524637031,2,[],0⟩ (.n ⟨521797333,7,[],341⟩ (.n ⟨521688577,10,[],4239934711⟩ (.n ⟨521662921,3,[],2775⟩ .x .x) (.n ⟨521729661,3,[8347674573,16695349149],577⟩ .x .x)) (.n ⟨524020701,3,[],0⟩ (.n ⟨522186533,3,[],63097⟩ .x .x) .x)) (.n ⟨524954257,2,[],0⟩ (.n ⟨524661733,3,[],0⟩ (.n ⟨524642591,2,[],0⟩ .x .x) (.n ⟨524695193,1,[],0⟩ .x .x)) (.n ⟨525557947,13,[67271417214],174803⟩ (.n ⟨525112681,2,[],0⟩ .x .x) .x))))
theorem t489ok : t489.valid = true := by decide +kernel
def t487 : RowTree := .n ⟨516263761,3,[16520440351],0⟩ t488 t489
theorem t487ok : t487.valid = true := by
  change (_ && t488.valid && t489.valid) = true
  rw [t488ok,t489ok]
  decide +kernel
def t483 : RowTree := .n ⟨507707383,13,[259946180094],0⟩ t484 t487
theorem t483ok : t483.valid = true := by
  change (_ && t484.valid && t487.valid) = true
  rw [t484ok,t487ok]
  decide +kernel
def t492 : RowTree := (.n ⟨528457921,7,[],196337⟩ (.n ⟨526300177,2,[],0⟩ (.n ⟨525711517,5,[],42469⟩ (.n ⟨525653969,9,[],1139⟩ (.n ⟨525653761,17,[16820920348],26363992139461⟩ .x .x) (.n ⟨525698491,2,[4205587927],0⟩ .x .x)) (.n ⟨525902761,5,[],4855⟩ (.n ⟨525711673,5,[16822773534],0⟩ .x .x) (.n ⟨526291993,1,[],0⟩ .x .x))) (.n ⟨527990329,16,[67582762111],1941657241257754967⟩ (.n ⟨527587841,3,[],5215⟩ (.n ⟨526366301,2,[],0⟩ .x .x) (.n ⟨527926417,18,[67574581374,1081193302015],373⟩ .x .x)) (.n ⟨528190489,2,[],0⟩ (.n ⟨528150529,12,[16900816927,1081652283388],0⟩ .x .x) .x))) (.n ⟨529000447,12,[67712057215],371⟩ (.n ⟨528846991,1,[],0⟩ (.n ⟨528747361,11,[16919915551,1082874595327],613⟩ (.n ⟨528636103,1,[],0⟩ .x .x) (.n ⟨528764083,11,[],373591⟩ .x .x)) (.n ⟨528953983,12,[],12337652551⟩ (.n ⟨528927451,4,[16925678430],0⟩ .x .x) .x)) (.n ⟨529793023,16,[],2539⟩ (.n ⟨529255711,4,[],0⟩ (.n ⟨529234081,4,[],0⟩ .x .x) (.n ⟨529726331,11,[],3957⟩ .x .x)) (.n ⟨530162897,1,[],0⟩ (.n ⟨529889791,9,[],127083⟩ .x .x) .x))))
theorem t492ok : t492.valid = true := by decide +kernel
def t493 : RowTree := (.n ⟨533092339,22,[272943277564,279493916229630],78059⟩ (.n ⟨531264359,1,[],0⟩ (.n ⟨530519821,3,[],0⟩ (.n ⟨530482937,6,[],0⟩ (.n ⟨530477617,2,[],0⟩ .x .x) (.n ⟨530519693,4,[],0⟩ .x .x)) (.n ⟨531230213,4,[8499683407],255⟩ (.n ⟨530550253,4,[16977608094],0⟩ .x .x) .x)) (.n ⟨533006377,6,[],0⟩ (.n ⟨532610821,15,[68174185087,17452591382524],0⟩ (.n ⟨531330281,1,[],0⟩ .x .x) (.n ⟨532672417,17,[],323⟩ .x .x)) (.n ⟨533088607,12,[],46315⟩ (.n ⟨533021359,2,[],349⟩ .x .x) .x))) (.n ⟨534398833,3,[],0⟩ (.n ⟨534336703,8,[],26461⟩ (.n ⟨533327899,11,[17066492767,273063884287],15944265⟩ (.n ⟨533263903,10,[],0⟩ .x .x) (.n ⟨533944511,12,[],141269⟩ .x .x)) (.n ⟨534338453,5,[],845⟩ (.n ⟨534337397,1,[],0⟩ .x .x) .x)) (.n ⟨537878401,1,[],0⟩ (.n ⟨536866807,24,[281472824508415],4601⟩ (.n ⟨534562177,2,[],0⟩ .x .x) (.n ⟨537358207,6,[4298865655],0⟩ .x .x)) (.n ⟨538892281,10,[],1755⟩ (.n ⟨538770943,9,[],0⟩ .x .x) .x))))
theorem t493ok : t493.valid = true := by decide +kernel
def t491 : RowTree := .n ⟨530163953,4,[],0⟩ t492 t493
theorem t491ok : t491.valid = true := by
  change (_ && t492.valid && t493.valid) = true
  rw [t492ok,t493ok]
  decide +kernel
def t495 : RowTree := (.n ⟨551501689,1,[],0⟩ (.n ⟨542112241,2,[],2789⟩ (.n ⟨541060959,7,[17313950685,34627901374],235⟩ (.n ⟨539039701,17,[68997081727,4415813230590],782025⟩ (.n ⟨538973653,7,[],944095⟩ .x .x) (.n ⟨539238103,3,[],0⟩ .x .x)) (.n ⟨541588471,1,[],0⟩ (.n ⟨541520293,1,[],0⟩ .x .x) (.n ⟨542047099,1,[4336376791],0⟩ .x .x))) (.n ⟨550695211,8,[17622246750],0⟩ (.n ⟨550629271,3,[],631⟩ (.n ⟨546461569,5,[],3679⟩ .x .x) (.n ⟨550689121,4,[],4319⟩ .x .x)) (.n ⟨551466787,4,[],0⟩ (.n ⟨550756351,5,[17624203231],63427⟩ .x .x) .x))) (.n ⟨552206303,4,[],5345⟩ (.n ⟨551834623,4,[17658707935],0⟩ (.n ⟨551508221,5,[8824131535],0⟩ (.n ⟨551507923,10,[],0⟩ .x .x) (.n ⟨551564651,11,[],47191⟩ .x .x)) (.n ⟨552205973,3,[],0⟩ (.n ⟨552130363,4,[],0⟩ .x .x) .x)) (.n ⟨553303489,9,[17705711644],0⟩ (.n ⟨553161073,2,[],0⟩ (.n ⟨552316123,5,[],0⟩ .x .x) (.n ⟨553166533,13,[],1099⟩ .x .x)) (.n ⟨554212633,5,[],0⟩ (.n ⟨553534783,13,[],0⟩ .x .x) .x))))
theorem t495ok : t495.valid = true := by decide +kernel
def t496 : RowTree := (.n ⟨571325449,3,[18282414367],0⟩ (.n ⟨563087881,1,[],0⟩ (.n ⟨558571009,5,[],231⟩ (.n ⟨557855491,5,[],0⟩ (.n ⟨557532109,17,[4567303036924],1424937795043955⟩ .x .x) (.n ⟨558354913,6,[],0⟩ .x .x)) (.n ⟨562831513,1,[],0⟩ (.n ⟨558576499,16,[71497791868,4575858679807],96437063619⟩ .x .x) .x)) (.n ⟨570483163,12,[],0⟩ (.n ⟨569314201,7,[],121589711⟩ (.n ⟨567518887,15,[4540151094],28529407152178173⟩ .x .x) (.n ⟨570462167,2,[],0⟩ .x .x)) (.n ⟨570959477,3,[],0⟩ (.n ⟨570958091,4,[],0⟩ .x .x) .x))) (.n ⟨575455201,12,[294633062911],30729512572273013⟩ (.n ⟨575451833,2,[],0⟩ (.n ⟨575179063,5,[],4813⟩ (.n ⟨574747811,6,[],0⟩ .x .x) (.n ⟨575282761,7,[18409048350],1907⟩ .x .x)) (.n ⟨575455133,6,[],0⟩ (.n ⟨575455129,9,[],26463⟩ .x .x) .x)) (.n ⟨579707209,6,[],1257⟩ (.n ⟨575877817,12,[],0⟩ (.n ⟨575877223,4,[],0⟩ .x .x) (.n ⟨577855207,4,[],0⟩ .x .x)) (.n ⟨580471813,2,[],0⟩ (.n ⟨579811327,8,[74215849854],0⟩ .x .x) .x))))
theorem t496ok : t496.valid = true := by decide +kernel
def t494 : RowTree := .n ⟨557522143,11,[4567221395454],1021⟩ t495 t496
theorem t494ok : t494.valid = true := by
  change (_ && t495.valid && t496.valid) = true
  rw [t495ok,t496ok]
  decide +kernel
def t490 : RowTree := .n ⟨538901501,11,[8622424015],694183255⟩ t491 t494
theorem t490ok : t490.valid = true := by
  change (_ && t491.valid && t494.valid) = true
  rw [t491ok,t494ok]
  decide +kernel
def t482 : RowTree := .n ⟨525558511,12,[269085957630],4479⟩ t483 t490
theorem t482ok : t482.valid = true := by
  change (_ && t483.valid && t490.valid) = true
  rw [t483ok,t490ok]
  decide +kernel
def t500 : RowTree := (.n ⟨586074241,4,[],365⟩ (.n ⟨582405223,19,[1221392278224894],0⟩ (.n ⟨581468611,9,[18606995548,74427982207,1190847715324],343⟩ (.n ⟨581376469,5,[],0⟩ (.n ⟨581224807,9,[],0⟩ .x .x) (.n ⟨581468563,6,[18606994014],0⟩ .x .x)) (.n ⟨581574529,4,[],227183⟩ (.n ⟨581468737,6,[],28671⟩ .x .x) (.n ⟨581574577,10,[74441545854],0⟩ .x .x))) (.n ⟨585628663,14,[],0⟩ (.n ⟨585554857,1,[],0⟩ (.n ⟨582430207,12,[],767⟩ .x .x) (.n ⟨585628579,5,[],0⟩ .x .x)) (.n ⟨586046653,10,[],2509⟩ (.n ⟨585975949,13,[4687807590,4800314974207],1015⟩ .x .x) .x))) (.n ⟨593942393,13,[9731152166911],483⟩ (.n ⟨589377433,11,[4828179931135],0⟩ (.n ⟨586152307,9,[1200439924734],0⟩ (.n ⟨586149469,10,[18756783004],371⟩ .x .x) (.n ⟨587020933,6,[],0⟩ .x .x)) (.n ⟨593187949,12,[],22364531⟩ (.n ⟨593070061,3,[4744560484],60381⟩ .x .x) .x)) (.n ⟨594017171,11,[],2147562087203879761⟩ (.n ⟨593945693,10,[9503131084,2432801558524],0⟩ (.n ⟨593945689,9,[304100192764],24913⟩ .x .x) (.n ⟨593945791,4,[4751566327,19006265311],0⟩ .x .x)) (.n ⟨597631303,3,[],0⟩ (.n ⟨594018293,6,[],10043757⟩ .x .x) .x))))
theorem t500ok : t500.valid = true := by decide +kernel
def t501 : RowTree := (.n ⟨606787723,3,[],1619⟩ (.n ⟨599783743,4,[],0⟩ (.n ⟨599613961,8,[],406465⟩ (.n ⟨598735183,5,[],2633⟩ (.n ⟨598601257,6,[],0⟩ .x .x) (.n ⟨599425013,8,[38363200831],1089741074007⟩ .x .x)) (.n ⟨599780753,2,[],0⟩ (.n ⟨599659267,1,[],0⟩ .x .x) .x)) (.n ⟨606300703,6,[],0⟩ (.n ⟨605800099,2,[],359⟩ (.n ⟨600634591,12,[4920398569468],0⟩ .x .x) (.n ⟨606292111,2,[],0⟩ .x .x)) (.n ⟨606785293,2,[],0⟩ (.n ⟨606576253,12,[],1363⟩ .x .x) .x))) (.n ⟨609957559,17,[],3434518213475749371⟩ (.n ⟨607576063,12,[19442434014],383⟩ (.n ⟨607551103,10,[311066164734],155891⟩ (.n ⟨607501897,4,[],255⟩ .x .x) (.n ⟨607551487,9,[],343⟩ .x .x)) (.n ⟨609924479,2,[],0⟩ (.n ⟨609920167,1,[],41329⟩ .x .x) .x)) (.n ⟨612366631,8,[],0⟩ (.n ⟨612228103,11,[],274407⟩ (.n ⟨611274241,5,[],719364589⟩ .x .x) (.n ⟨612356561,2,[],0⟩ .x .x)) (.n ⟨614766799,5,[4918134390],2923⟩ (.n ⟨614687779,4,[4917502231],0⟩ .x .x) .x))))
theorem t501ok : t501.valid = true := by decide +kernel
def t499 : RowTree := .n ⟨598459033,4,[],0⟩ t500 t501
theorem t499ok : t499.valid = true := by
  change (_ && t500.valid && t501.valid) = true
  rw [t500ok,t501ok]
  decide +kernel
def t503 : RowTree := (.n ⟨620034883,2,[],0⟩ (.n ⟨615577001,4,[9849232014],0⟩ (.n ⟨615468149,1,[],0⟩ (.n ⟨615140413,1,[],0⟩ (.n ⟨615117133,10,[],0⟩ .x .x) (.n ⟨615432313,1,[],0⟩ .x .x)) (.n ⟨615573577,4,[4924588614],0⟩ (.n ⟨615543253,13,[],331⟩ .x .x) (.n ⟨615575249,4,[],0⟩ .x .x))) (.n ⟨620019289,3,[],0⟩ (.n ⟨616466173,5,[],0⟩ (.n ⟨616083913,6,[],637⟩ .x .x) (.n ⟨617380243,3,[],0⟩ .x .x)) (.n ⟨620032153,10,[],237⟩ (.n ⟨620032033,4,[],27371⟩ .x .x) .x))) (.n ⟨623264129,4,[],355⟩ (.n ⟨620503711,9,[4964029687,19856118750,317697900030],114665⟩ (.n ⟨620423453,8,[9926775244],613⟩ (.n ⟨620072141,3,[],0⟩ .x .x) (.n ⟨620503651,9,[19856116831],440512463077⟩ .x .x)) (.n ⟨622714909,5,[],991⟩ (.n ⟨620755771,8,[79456738684,317826954750],1381⟩ .x .x) .x)) (.n ⟨625338313,9,[],631⟩ (.n ⟨624072481,5,[],0⟩ (.n ⟨623401183,11,[],2245⟩ .x .x) (.n ⟨624301729,6,[],0⟩ .x .x)) (.n ⟨627995779,1,[5023966228],0⟩ (.n ⟨625416601,2,[],6765⟩ .x .x) .x))))
theorem t503ok : t503.valid = true := by decide +kernel
def t504 : RowTree := (.n ⟨635174653,11,[],2045⟩ (.n ⟨632476129,10,[5059809031],431440509⟩ (.n ⟨630226213,4,[],0⟩ (.n ⟨630192373,9,[],0⟩ (.n ⟨630113641,5,[],8417888060005⟩ .x .x) (.n ⟨630212227,1,[5041697815],0⟩ .x .x)) (.n ⟨631270663,12,[20200661215,323210579455],0⟩ (.n ⟨630289873,12,[],0⟩ .x .x) .x)) (.n ⟨633334921,6,[5066679364],743⟩ (.n ⟨633204001,2,[],0⟩ (.n ⟨632548627,12,[],5720049⟩ .x .x) (.n ⟨633318627,3,[10133098030],0⟩ .x .x)) (.n ⟨634514711,1,[],0⟩ (.n ⟨633748681,12,[324479324671],63088214613⟩ .x .x) .x))) (.n ⟨635961343,19,[],6078913⟩ (.n ⟨635673607,6,[5085388855],0⟩ (.n ⟨635597027,10,[40678209727,162712838908],371⟩ (.n ⟨635254471,12,[81312572284],10085229415⟩ .x .x) (.n ⟨635639353,10,[],0⟩ .x .x)) (.n ⟨635960131,14,[1302446348284],492856691⟩ (.n ⟨635880073,11,[20348162334],26319⟩ .x .x) .x)) (.n ⟨636452863,9,[],7271⟩ (.n ⟨636332611,1,[5090660884],0⟩ (.n ⟨636328801,5,[],5587581⟩ .x .x) (.n ⟨636407329,7,[20365034527],1477⟩ .x .x)) (.n ⟨636484417,9,[],0⟩ (.n ⟨636483811,8,[],355⟩ .x .x) .x))))
theorem t504ok : t504.valid = true := by decide +kernel
def t502 : RowTree := .n ⟨628067651,1,[],0⟩ t503 t504
theorem t502ok : t502.valid = true := by
  change (_ && t503.valid && t504.valid) = true
  rw [t503ok,t504ok]
  decide +kernel
def t498 : RowTree := .n ⟨614766829,1,[],0⟩ t499 t502
theorem t498ok : t498.valid = true := by
  change (_ && t499.valid && t502.valid) = true
  rw [t499ok,t502ok]
  decide +kernel
def t507 : RowTree := (.n ⟨642692147,2,[],159215⟩ (.n ⟨640601117,10,[],2149⟩ (.n ⟨639559871,1,[],0⟩ (.n ⟨637529173,5,[],0⟩ (.n ⟨637453951,8,[326376422908],1222717169⟩ .x .x) (.n ⟨637532953,11,[],231⟩ .x .x)) (.n ⟨640216751,1,[],0⟩ (.n ⟨639721459,5,[20471086684],95703563347⟩ .x .x) (.n ⟨640546243,5,[],0⟩ .x .x))) (.n ⟨642470869,3,[],30703⟩ (.n ⟨640678103,9,[],76401⟩ (.n ⟨640675001,12,[],0⟩ .x .x) (.n ⟨642437501,1,[],0⟩ .x .x)) (.n ⟨642688199,4,[],0⟩ (.n ⟨642514849,2,[],0⟩ .x .x) .x))) (.n ⟨646283383,10,[],0⟩ (.n ⟨645696523,15,[],20103499⟩ (.n ⟨645538801,4,[],0⟩ (.n ⟨644755483,7,[],0⟩ .x .x) (.n ⟨645593287,9,[82635940734,1322175051774],0⟩ .x .x)) (.n ⟨645848353,14,[5290789707775],229⟩ (.n ⟨645753217,1,[],0⟩ .x .x) .x)) (.n ⟨647754329,1,[],0⟩ (.n ⟨647098643,3,[],0⟩ (.n ⟨647097527,2,[],4943⟩ .x .x) (.n ⟨647101033,17,[84816826597375],1021⟩ .x .x)) (.n ⟨649799183,3,[],1519⟩ (.n ⟨647754439,11,[20728142047],753514759023⟩ .x .x) .x))))
theorem t507ok : t507.valid = true := by decide +kernel
def t508 : RowTree := (.n ⟨656146423,20,[],140085380238541⟩ (.n ⟨652945651,12,[83577043327],331⟩ (.n ⟨651264127,11,[],2175⟩ (.n ⟨650821613,11,[2665765326844],1879⟩ (.n ⟨650512193,1,[],0⟩ .x .x) (.n ⟨651264001,9,[],731⟩ .x .x)) (.n ⟨651849133,1,[],0⟩ (.n ⟨651808327,6,[],141901⟩ .x .x) .x)) (.n ⟨653913219,1,[],0⟩ (.n ⟨653225137,1,[5225801095],0⟩ (.n ⟨652957183,10,[],231⟩ .x .x) (.n ⟨653686913,4,[],751⟩ .x .x)) (.n ⟨656063833,22,[335904682495],3265⟩ (.n ⟨655880593,3,[20988178975],0⟩ .x .x) .x))) (.n ⟨657971507,1,[],0⟩ (.n ⟨656407321,13,[5251258567],55322609543246955353⟩ (.n ⟨656327509,11,[5376634953727],323⟩ (.n ⟨656272003,6,[21000704095],0⟩ .x .x) (.n ⟨656402167,5,[],7131⟩ .x .x)) (.n ⟨657434233,2,[],0⟩ (.n ⟨656482303,12,[336118939135],0⟩ .x .x) .x)) (.n ⟨658500547,3,[],0⟩ (.n ⟨658090691,1,[],0⟩ (.n ⟨658084961,7,[],0⟩ .x .x) (.n ⟨658369633,4,[],237⟩ .x .x)) (.n ⟨658916161,1,[],0⟩ (.n ⟨658504471,7,[5268035767],485⟩ .x .x) .x))))
theorem t508ok : t508.valid = true := by decide +kernel
def t506 : RowTree := .n ⟨650511871,10,[5204094967,20816379868],14415151953⟩ t507 t508
theorem t506ok : t506.valid = true := by
  change (_ && t507.valid && t508.valid) = true
  rw [t507ok,t508ok]
  decide +kernel
def t510 : RowTree := (.n ⟨681667081,4,[],0⟩ (.n ⟨664748951,3,[],349⟩ (.n ⟨662694817,11,[],235⟩ (.n ⟨661649563,17,[],20529393⟩ (.n ⟨661570057,19,[],157081112245875⟩ .x .x) (.n ⟨661650193,12,[],0⟩ .x .x)) (.n ⟨664663049,8,[],0⟩ (.n ⟨662694943,11,[],5980649⟩ .x .x) (.n ⟨664746721,3,[],767⟩ .x .x))) (.n ⟨677252881,2,[],0⟩ (.n ⟨676051939,3,[],7651941⟩ (.n ⟨664936291,2,[],0⟩ .x .x) (.n ⟨676345501,4,[5410764007],0⟩ .x .x)) (.n ⟨680709607,9,[87130829695,1394093275135],0⟩ (.n ⟨677334911,3,[],0⟩ .x .x) .x))) (.n ⟨692714641,6,[5541717127,22166868511,88667474047],0⟩ (.n ⟨687603583,1,[],0⟩ (.n ⟨687082567,5,[],329⟩ (.n ⟨682709359,3,[],260721⟩ .x .x) (.n ⟨687167563,3,[],241⟩ .x .x)) (.n ⟨692389801,7,[88625894527,354503578111],0⟩ (.n ⟨692001913,2,[],0⟩ .x .x) .x)) (.n ⟨693414913,4,[22189277215],0⟩ (.n ⟨693142759,2,[],1501⟩ (.n ⟨692715937,9,[],5294703⟩ .x .x) (.n ⟨693326401,4,[],3545⟩ .x .x)) (.n ⟨698096267,1,[],0⟩ (.n ⟨694483747,9,[],0⟩ .x .x) .x))))
theorem t510ok : t510.valid = true := by decide +kernel
def t511 : RowTree := (.n ⟨709530701,10,[181639859455],1043939569⟩ (.n ⟨699036437,1,[],0⟩ (.n ⟨698699389,9,[],2139⟩ (.n ⟨698473777,11,[89404643454],0⟩ (.n ⟨698169343,6,[],0⟩ .x .x) (.n ⟨698694229,6,[],329⟩ .x .x)) (.n ⟨698747893,1,[],0⟩ (.n ⟨698699431,9,[89433527167],0⟩ .x .x) .x)) (.n ⟨703652809,5,[],14402669⟩ (.n ⟨703592483,5,[],0⟩ (.n ⟨702147347,2,[],0⟩ .x .x) (.n ⟨703593077,3,[],0⟩ .x .x)) (.n ⟨708593947,2,[],0⟩ (.n ⟨703656437,4,[11258502991],0⟩ .x .x) .x))) (.n ⟨710644801,2,[5685158407],0⟩ (.n ⟨709596961,5,[5676775687],0⟩ (.n ⟨709541761,2,[5676334087],0⟩ (.n ⟨709537697,2,[11352603150],0⟩ .x .x) (.n ⟨709541887,10,[1453141784574],43509⟩ .x .x)) (.n ⟨710011153,1,[],0⟩ (.n ⟨709634161,6,[],164556522487⟩ .x .x) .x)) (.n ⟨711032597,2,[],0⟩ (.n ⟨710756863,9,[22744219614],331⟩ (.n ⟨710645857,5,[],0⟩ .x .x) (.n ⟨711026803,3,[],355⟩ .x .x)) (.n ⟨711168631,3,[],349⟩ (.n ⟨711059281,5,[],4443⟩ .x .x) .x))))
theorem t511ok : t511.valid = true := by decide +kernel
def t509 : RowTree := .n ⟨698097653,6,[],4468524613⟩ t510 t511
theorem t509ok : t509.valid = true := by
  change (_ && t510.valid && t511.valid) = true
  rw [t510ok,t511ok]
  decide +kernel
def t505 : RowTree := .n ⟨659054191,4,[],6111615⟩ t506 t509
theorem t505ok : t505.valid = true := by
  change (_ && t506.valid && t509.valid) = true
  rw [t506ok,t509ok]
  decide +kernel
def t497 : RowTree := .n ⟨637417453,6,[],0⟩ t498 t505
theorem t497ok : t497.valid = true := by
  change (_ && t498.valid && t505.valid) = true
  rw [t498ok,t505ok]
  decide +kernel
def t481 : RowTree := .n ⟨580513459,1,[],0⟩ t482 t497
theorem t481ok : t481.valid = true := by
  change (_ && t482.valid && t497.valid) = true
  rw [t482ok,t497ok]
  decide +kernel
def t449 : RowTree := .n ⟨467579263,9,[],0⟩ t450 t481
theorem t449ok : t449.valid = true := by
  change (_ && t450.valid && t481.valid) = true
  rw [t450ok,t481ok]
  decide +kernel
def t385 : RowTree := .n ⟨301607041,1,[2412856327],0⟩ t386 t449
theorem t385ok : t385.valid = true := by
  change (_ && t386.valid && t449.valid) = true
  rw [t386ok,t449ok]
  decide +kernel
def t257 : RowTree := .n ⟨127294847,6,[],483⟩ t258 t385
theorem t257ok : t257.valid = true := by
  change (_ && t258.valid && t385.valid) = true
  rw [t258ok,t385ok]
  decide +kernel
def t1 : RowTree := .n ⟨16077463,9,[],0⟩ t2 t257
theorem t1ok : t1.valid = true := by
  change (_ && t2.valid && t257.valid) = true
  rw [t2ok,t257ok]
  decide +kernel
def t520 : RowTree := (.n ⟨716662783,9,[],0⟩ (.n ⟨715704529,1,[],0⟩ (.n ⟨715037413,1,[],0⟩ (.n ⟨714230627,3,[],61639⟩ (.n ⟨711196909,4,[],0⟩ .x .x) (.n ⟨714407573,3,[],207193⟩ .x .x)) (.n ⟨715040843,5,[],0⟩ (.n ⟨715040513,3,[],25553⟩ .x .x) (.n ⟨715125917,3,[],0⟩ .x .x))) (.n ⟨716395093,1,[],0⟩ (.n ⟨716318467,1,[],0⟩ (.n ⟨715778731,9,[5726229847],3097688807⟩ .x .x) (.n ⟨716391997,3,[],0⟩ .x .x)) (.n ⟨716573371,13,[22930347870],331⟩ (.n ⟨716397049,5,[],0⟩ .x .x) .x))) (.n ⟨722967631,3,[5783741044],0⟩ (.n ⟨721418869,17,[1477465843708,94557813997567],238122778965⟩ (.n ⟨721283713,21,[369297261055,5908756176895],1641⟩ (.n ⟨716789791,5,[],0⟩ .x .x) (.n ⟨721329463,15,[],0⟩ .x .x)) (.n ⟨722028263,4,[],0⟩ (.n ⟨722012951,3,[],0⟩ .x .x) .x)) (.n ⟨732296213,6,[11716739404,46866957630],0⟩ (.n ⟨723523711,7,[],96843⟩ (.n ⟨723401341,5,[],59713⟩ .x .x) (.n ⟨727958743,5,[],0⟩ .x .x)) (.n ⟨732340801,8,[5858726404],12816985780841⟩ (.n ⟨732336737,5,[46869551167],130779⟩ .x .x) .x))))
theorem t520ok : t520.valid = true := by decide +kernel
def t521 : RowTree := (.n ⟨758640469,1,[],43585⟩ (.n ⟨757093609,8,[24226995484,96907981951],27217⟩ (.n ⟨738197503,18,[],341⟩ (.n ⟨738191861,10,[],0⟩ (.n ⟨732428939,5,[],0⟩ .x .x) (.n ⟨738196051,18,[387027331186684],96099⟩ .x .x)) (.n ⟨752158597,1,[],1133⟩ (.n ⟨740893007,1,[],0⟩ .x .x) (.n ⟨752300653,3,[],147307⟩ .x .x))) (.n ⟨757989257,3,[],0⟩ (.n ⟨757155703,9,[],0⟩ (.n ⟨757154971,14,[1550653380604,6202613522428,24810454089727],3955933⟩ .x .x) (.n ⟨757823441,2,[],0⟩ .x .x)) (.n ⟨758445397,6,[],0⟩ (.n ⟨758266051,4,[24264513630],0⟩ .x .x) .x))) (.n ⟨763689041,1,[],0⟩ (.n ⟨763116577,12,[],801623⟩ (.n ⟨763054489,12,[390683898367],0⟩ (.n ⟨763052053,8,[],474181⟩ .x .x) (.n ⟨763116337,12,[],0⟩ .x .x)) (.n ⟨763426753,8,[],161302474213⟩ (.n ⟨763168577,1,[],0⟩ .x .x) .x)) (.n ⟨764566111,15,[6116528884,97864462207,6263325581311],140891⟩ (.n ⟨763750717,9,[],3752167⟩ (.n ⟨763694681,4,[],1257⟩ .x .x) (.n ⟨764414347,4,[],0⟩ .x .x)) (.n ⟨764602537,5,[],365⟩ (.n ⟨764590531,1,[],857⟩ .x .x) .x))))
theorem t521ok : t521.valid = true := by decide +kernel
def t519 : RowTree := .n ⟨732340927,5,[],757⟩ t520 t521
theorem t519ok : t519.valid = true := by
  change (_ && t520.valid && t521.valid) = true
  rw [t520ok,t521ok]
  decide +kernel
def t523 : RowTree := (.n ⟨777218569,12,[],1405⟩ (.n ⟨771665023,6,[],2919⟩ (.n ⟨765617971,14,[6124943767],115815263238207055⟩ (.n ⟨764684287,8,[],0⟩ (.n ⟨764684227,2,[],44111⟩ .x .x) (.n ⟨764751619,5,[24472051807],0⟩ .x .x)) (.n ⟨771211261,1,[],341⟩ (.n ⟨771154031,6,[],371⟩ .x .x) (.n ⟨771212317,11,[98715176574],0⟩ .x .x))) (.n ⟨776903069,3,[],0⟩ (.n ⟨776568403,5,[],235⟩ (.n ⟨776390497,8,[6211123975],75727⟩ .x .x) (.n ⟨776862179,1,[],0⟩ .x .x)) (.n ⟨777209107,9,[],56076170095⟩ (.n ⟨777113473,4,[24867631134],0⟩ .x .x) .x))) (.n ⟨782362799,11,[801139506175],0⟩ (.n ⟨779937789,3,[],0⟩ (.n ⟨777324161,2,[],190149⟩ (.n ⟨777219103,12,[],489⟩ .x .x) (.n ⟨777344327,1,[],0⟩ .x .x)) (.n ⟨781328257,5,[],0⟩ (.n ⟨781233007,6,[6249864054],0⟩ .x .x) .x)) (.n ⟨782644063,7,[25044610014],0⟩ (.n ⟨782545429,4,[],0⟩ (.n ⟨782503321,6,[100160425084],129225⟩ .x .x) (.n ⟨782593843,5,[],0⟩ .x .x)) (.n ⟨782973893,5,[],0⟩ (.n ⟨782880751,8,[],237⟩ .x .x) .x))))
theorem t523ok : t523.valid = true := by decide +kernel
def t524 : RowTree := (.n ⟨795873097,11,[101871756415],0⟩ (.n ⟨788527601,12,[12616441614],0⟩ (.n ⟨787343497,6,[],41337⟩ (.n ⟨783232543,8,[],6645465443⟩ (.n ⟨783033113,4,[],255⟩ .x .x) (.n ⟨783330391,5,[25066572508,100266290044],0⟩ .x .x)) (.n ⟨787478323,10,[25199306335],3271⟩ (.n ⟨787383697,9,[6299069574],0⟩ .x .x) .x)) (.n ⟨794851327,17,[1627855517695],241247⟩ (.n ⟨789298523,9,[202060421887,808241687548],406637779⟩ (.n ⟨789153349,2,[],0⟩ .x .x) (.n ⟨790823471,1,[],0⟩ .x .x)) (.n ⟨795531151,5,[6364249207],1749⟩ (.n ⟨795412217,11,[12726595470,203625527551],0⟩ .x .x) .x))) (.n ⟨802120057,7,[],0⟩ (.n ⟨796788221,1,[],0⟩ (.n ⟨796413697,6,[],0⟩ (.n ⟨795955609,8,[],12598923977⟩ .x .x) (.n ⟨796651039,11,[],22069607⟩ .x .x)) (.n ⟨801105761,12,[3281329197054],0⟩ (.n ⟨796926007,12,[],503789⟩ .x .x) .x)) (.n ⟨802321771,10,[1643154987007],30564375152069⟩ (.n ⟨802224127,11,[],26563⟩ (.n ⟨802193407,12,[],231⟩ .x .x) (.n ⟨802285591,12,[1643080890367],1259⟩ .x .x)) (.n ⟨802521571,14,[25680690270],8320181870819029⟩ (.n ⟨802324813,14,[],373⟩ .x .x) .x))))
theorem t524ok : t524.valid = true := by decide +kernel
def t522 : RowTree := .n ⟨782978969,5,[],231⟩ t523 t524
theorem t522ok : t522.valid = true := by
  change (_ && t523.valid && t524.valid) = true
  rw [t523ok,t524ok]
  decide +kernel
def t518 : RowTree := .n ⟨764616613,9,[],0⟩ t519 t522
theorem t518ok : t518.valid = true := by
  change (_ && t519.valid && t522.valid) = true
  rw [t519ok,t522ok]
  decide +kernel
def t527 : RowTree := (.n ⟨822375343,3,[26316010974],0⟩ (.n ⟨816433213,10,[],0⟩ (.n ⟨803110019,3,[],0⟩ (.n ⟨802683397,19,[26302329552895],12501489⟩ (.n ⟨802668511,18,[102741569407],0⟩ .x .x) (.n ⟨803102977,3,[],0⟩ .x .x)) (.n ⟨816282001,10,[6530256007,1671745538047],24827⟩ (.n ⟨805169153,2,[12882706444],0⟩ .x .x) (.n ⟨816352951,12,[],782317037⟩ .x .x))) (.n ⟨817029547,6,[],1655⟩ (.n ⟨816441217,11,[],7357053⟩ (.n ⟨816435883,8,[],0⟩ .x .x) (.n ⟨816441271,1,[6531530167],0⟩ .x .x)) (.n ⟨820839961,10,[],14041325⟩ (.n ⟨818855923,5,[26203389534],0⟩ .x .x) .x))) (.n ⟨822984979,2,[],6139⟩ (.n ⟨822820861,16,[],120590123491⟩ (.n ⟨822715009,9,[],731⟩ (.n ⟨822670201,5,[6581361607],472297⟩ .x .x) (.n ⟨822766429,1,[],0⟩ .x .x)) (.n ⟨822870007,13,[],955498147055⟩ (.n ⟨822838609,2,[],2269⟩ .x .x) .x)) (.n ⟨824548897,5,[],29157⟩ (.n ⟨823358203,1,[],0⟩ (.n ⟨823333633,17,[],14041317⟩ .x .x) (.n ⟨824547373,1,[],0⟩ .x .x)) (.n ⟨826675561,2,[],1381⟩ (.n ⟨825024499,7,[],45990471⟩ .x .x) .x))))
theorem t527ok : t527.valid = true := by decide +kernel
def t528 : RowTree := (.n ⟨831519091,11,[106434443647],6275301⟩ (.n ⟨830552393,5,[],2015⟩ (.n ⟨830021357,7,[],0⟩ (.n ⟨828537967,3,[6628303735],0⟩ (.n ⟨827337529,4,[],0⟩ .x .x) (.n ⟨829810501,8,[],0⟩ .x .x)) (.n ⟨830486401,3,[6643891207],0⟩ (.n ⟨830482591,2,[],1641⟩ .x .x) .x)) (.n ⟨831039859,9,[],1011⟩ (.n ⟨831019393,2,[],0⟩ (.n ⟨830942593,5,[],235⟩ .x .x) (.n ⟨831039487,11,[1701968869375],2769⟩ .x .x)) (.n ⟨831518389,13,[6652147110,27247194570750],1512174053⟩ (.n ⟨831418471,13,[6651347764,425686257148],3183⟩ .x .x) .x))) (.n ⟨836708449,10,[107098681470],3883263⟩ (.n ⟨833500889,4,[],0⟩ (.n ⟨832425691,4,[],1139⟩ (.n ⟨832386731,5,[13318187695],0⟩ .x .x) (.n ⟨833166403,5,[],349⟩ .x .x)) (.n ⟨836632729,8,[],359⟩ (.n ⟨833988607,5,[],0⟩ .x .x) .x)) (.n ⟨837023743,12,[],130117⟩ (.n ⟨837019303,7,[],0⟩ (.n ⟨836949121,10,[107129487487],0⟩ .x .x) (.n ⟨837022393,6,[],3283⟩ .x .x)) (.n ⟨838959283,2,[],0⟩ (.n ⟨837025663,11,[],0⟩ .x .x) .x))))
theorem t528ok : t528.valid = true := by decide +kernel
def t526 : RowTree := .n ⟨827076319,2,[],25971⟩ t527 t528
theorem t526ok : t526.valid = true := by
  change (_ && t527.valid && t528.valid) = true
  rw [t527ok,t528ok]
  decide +kernel
def t530 : RowTree := (.n ⟨853773941,1,[],0⟩ (.n ⟨844639363,2,[],0⟩ (.n ⟨840681949,2,[6725455588],0⟩ (.n ⟨840502129,2,[6724017028],0⟩ (.n ⟨840214549,15,[1720759396348],227980080530915⟩ .x .x) (.n ⟨840641929,3,[],0⟩ .x .x)) (.n ⟨841698469,4,[],0⟩ (.n ⟨841492657,2,[6731941254],0⟩ .x .x) (.n ⟨844299859,10,[108070381948],1139⟩ .x .x))) (.n ⟨846159677,2,[13538554830],0⟩ (.n ⟨844827931,2,[],583⟩ (.n ⟨844729639,5,[],22370031⟩ .x .x) (.n ⟨845148811,7,[27044761948,108179047807],731⟩ .x .x)) (.n ⟨847120321,15,[108431401084,6939609669630,27758438678524],60381⟩ (.n ⟨846786809,4,[],1655⟩ .x .x) .x))) (.n ⟨857171641,13,[109717970044],57823⟩ (.n ⟨854031971,5,[],0⟩ (.n ⟨853880537,1,[],0⟩ (.n ⟨853820857,2,[],0⟩ .x .x) (.n ⟨853928743,8,[],0⟩ .x .x)) (.n ⟨856426387,4,[],1217⟩ (.n ⟨856131511,2,[],0⟩ .x .x) .x)) (.n ⟨862871881,12,[],27987⟩ (.n ⟨859951429,10,[],1235367791⟩ (.n ⟨859948133,5,[],97377⟩ .x .x) (.n ⟨860755697,6,[220353458428],26585⟩ .x .x)) (.n ⟨865228411,4,[],733⟩ (.n ⟨862975579,18,[],3822091591775093⟩ .x .x) .x))))
theorem t530ok : t530.valid = true := by decide +kernel
def t531 : RowTree := (.n ⟨871399231,8,[6971193847,446156406271],44265⟩ (.n ⟨867815797,8,[],2045⟩ (.n ⟨865597837,13,[1772744370175],1210088169⟩ (.n ⟨865493791,7,[],0⟩ (.n ⟨865488871,13,[6923910967,27695643871],202141024732253⟩ .x .x) (.n ⟨865592857,5,[110795885695],60257⟩ .x .x)) (.n ⟨866032201,4,[27713030428],2769⟩ (.n ⟨865599487,15,[],1661⟩ .x .x) .x)) (.n ⟨870502721,1,[],0⟩ (.n ⟨869095747,10,[1779908089854],371⟩ (.n ⟨867816713,13,[],2845881445⟩ .x .x) (.n ⟨869543119,10,[],0⟩ .x .x)) (.n ⟨870966211,4,[],0⟩ (.n ⟨870902749,3,[],3726731879⟩ .x .x) .x))) (.n ⟨874340093,8,[],13913051⟩ (.n ⟨871889281,12,[27900456988],489⟩ (.n ⟨871435849,8,[],973⟩ (.n ⟨871405051,1,[],631⟩ .x .x) (.n ⟨871779523,3,[],189821⟩ .x .x)) (.n ⟨872413567,21,[111668936575],4525539823⟩ (.n ⟨872408563,17,[446673184254],29049275505137⟩ .x .x) .x)) (.n ⟨876607009,8,[],1249790023⟩ (.n ⟨874759363,6,[27992299614],0⟩ (.n ⟨874492723,9,[],2175⟩ .x .x) (.n ⟨876501673,6,[],857⟩ .x .x)) (.n ⟨880650503,2,[],0⟩ (.n ⟨879974479,3,[28159183324],0⟩ .x .x) .x))))
theorem t531ok : t531.valid = true := by decide +kernel
def t529 : RowTree := .n ⟨865440979,1,[],0⟩ t530 t531
theorem t529ok : t529.valid = true := by
  change (_ && t530.valid && t531.valid) = true
  rw [t530ok,t531ok]
  decide +kernel
def t525 : RowTree := .n ⟨838979737,5,[6711837894],0⟩ t526 t529
theorem t525ok : t525.valid = true := by
  change (_ && t526.valid && t529.valid) = true
  rw [t526ok,t529ok]
  decide +kernel
def t517 : RowTree := .n ⟨802582351,12,[25682635228],1217⟩ t518 t525
theorem t517ok : t517.valid = true := by
  change (_ && t518.valid && t525.valid) = true
  rw [t518ok,t525ok]
  decide +kernel
def t535 : RowTree := (.n ⟨890365303,3,[28491689695],0⟩ (.n ⟨883546033,10,[],0⟩ (.n ⟨881933161,9,[],29381⟩ (.n ⟨881487049,12,[28207585567],631⟩ (.n ⟨880934899,1,[],4041⟩ .x .x) (.n ⟨881536573,17,[],0⟩ .x .x)) (.n ⟨882213649,1,[],0⟩ (.n ⟨881987191,5,[],0⟩ .x .x) (.n ⟨882704737,9,[7061637894],111181⟩ .x .x))) (.n ⟨888639281,7,[],329⟩ (.n ⟨885296161,12,[],591⟩ (.n ⟨885295339,3,[28329450847],0⟩ .x .x) (.n ⟨887690771,6,[227248837375],0⟩ .x .x)) (.n ⟨889550791,4,[7116406327],715⟩ (.n ⟨888702859,3,[],2807⟩ .x .x) .x))) (.n ⟨896236483,4,[28679567455],0⟩ (.n ⟨894454517,3,[],0⟩ (.n ⟨892383407,8,[],0⟩ (.n ⟨890496331,11,[],0⟩ .x .x) (.n ⟨894449539,1,[],0⟩ .x .x)) (.n ⟨896236471,2,[],0⟩ (.n ⟨896236451,4,[],0⟩ .x .x) .x)) (.n ⟨913764343,12,[],0⟩ (.n ⟨905235547,3,[],32465⟩ (.n ⟨899145727,9,[],467⟩ .x .x) (.n ⟨906366913,6,[29003741215],0⟩ .x .x)) (.n ⟨915107863,4,[],1519⟩ (.n ⟨915001783,1,[],0⟩ .x .x) .x))))
theorem t535ok : t535.valid = true := by decide +kernel
def t536 : RowTree := (.n ⟨943456079,5,[],0⟩ (.n ⟨934686043,5,[],0⟩ (.n ⟨926176109,9,[948404335615],303695⟩ (.n ⟨924294001,2,[],0⟩ (.n ⟨920668213,3,[],0⟩ .x .x) (.n ⟨925903523,3,[],0⟩ .x .x)) (.n ⟨933246053,8,[],0⟩ (.n ⟨933030151,5,[119427859324],272069⟩ .x .x) (.n ⟨933908593,2,[],0⟩ .x .x))) (.n ⟨941972257,2,[],0⟩ (.n ⟨935322433,9,[],767⟩ (.n ⟨934803721,24,[31366807889641470],60322924095835524113752260049748299⟩ .x .x) (.n ⟨937551613,1,[],0⟩ .x .x)) (.n ⟨942946171,11,[7543569367],228569⟩ (.n ⟨942298171,4,[],1889⟩ .x .x) .x))) (.n ⟨951552193,5,[],43585⟩ (.n ⟨951076129,3,[],0⟩ (.n ⟨949639967,1,[],0⟩ (.n ⟨949347253,2,[],0⟩ .x .x) (.n ⟨950369731,17,[7785428836351],548893286381692739⟩ .x .x)) (.n ⟨951448087,7,[],0⟩ (.n ⟨951204257,2,[],0⟩ .x .x) .x)) (.n ⟨956132327,3,[],891⟩ (.n ⟨955775201,9,[],0⟩ (.n ⟨955654883,7,[],26349⟩ .x .x) (.n ⟨956028947,2,[],126581⟩ .x .x)) (.n ⟨963597431,2,[],0⟩ (.n ⟨956566921,6,[],0⟩ .x .x) .x))))
theorem t536ok : t536.valid = true := by decide +kernel
def t534 : RowTree := .n ⟨915113911,2,[],757⟩ t535 t536
theorem t534ok : t534.valid = true := by
  change (_ && t535.valid && t536.valid) = true
  rw [t535ok,t536ok]
  decide +kernel
def t538 : RowTree := (.n ⟨985235353,3,[31527531294],0⟩ (.n ⟨980695423,13,[],114169⟩ (.n ⟨972900323,3,[],0⟩ (.n ⟨971441833,9,[31086138655],365⟩ (.n ⟨964098943,11,[493618658814],0⟩ .x .x) (.n ⟨971829631,10,[],7167⟩ .x .x)) (.n ⟨973333199,1,[],0⟩ (.n ⟨973070843,3,[],141277⟩ .x .x) (.n ⟨979093501,11,[],168810297465⟩ .x .x))) (.n ⟨983729773,5,[31479352735],0⟩ (.n ⟨982115003,2,[],0⟩ (.n ⟨980946793,12,[8035916128255],341⟩ .x .x) (.n ⟨982501591,1,[7860012724],0⟩ .x .x)) (.n ⟨985223089,9,[],96388629057⟩ (.n ⟨983769559,8,[],1357⟩ .x .x) .x))) (.n ⟨1014408793,3,[],0⟩ (.n ⟨1010041771,7,[],178173⟩ (.n ⟨990328753,4,[],0⟩ (.n ⟨989853797,14,[253402572031],229⟩ .x .x) (.n ⟨990391453,4,[],0⟩ .x .x)) (.n ⟨1014345751,2,[8114766007],0⟩ (.n ⟨1013148469,9,[],331⟩ .x .x) .x)) (.n ⟨1014720319,9,[32471050204],4443⟩ (.n ⟨1014580423,9,[],29813⟩ (.n ⟨1014410641,1,[],6517⟩ .x .x) (.n ⟨1014659143,10,[],0⟩ .x .x)) (.n ⟨1015500793,12,[],0⟩ (.n ⟨1015414657,6,[129973076095],0⟩ .x .x) .x))))
theorem t538ok : t538.valid = true := by decide +kernel
def t539 : RowTree := (.n ⟨1025814829,3,[],0⟩ (.n ⟨1022883937,9,[],627⟩ (.n ⟨1022698591,8,[523621678588],329⟩ (.n ⟨1017920143,1,[],0⟩ (.n ⟨1017426997,8,[],4523586765⟩ .x .x) (.n ⟨1021186891,11,[32677980511],5481⟩ .x .x)) (.n ⟨1022757121,4,[],80211⟩ (.n ⟨1022755171,15,[],5816561⟩ .x .x) .x)) (.n ⟨1023408223,16,[32749063135],7031⟩ (.n ⟨1023375349,8,[],110151119⟩ (.n ⟨1023279391,16,[523919048188,33530819084287],100239556967⟩ .x .x) (.n ⟨1023408163,19,[],231⟩ .x .x)) (.n ⟨1025437813,3,[],0⟩ (.n ⟨1023410041,20,[130996485247,523985940988,2095943763967],235966579017⟩ .x .x) .x))) (.n ⟨1031669641,10,[8253357127,33013428511,528214856188],0⟩ (.n ⟨1027407811,4,[],157213043521⟩ (.n ⟨1025941429,1,[],5215⟩ (.n ⟨1025875639,3,[8207005108,32828020447],0⟩ .x .x) (.n ⟨1026031597,1,[],0⟩ .x .x)) (.n ⟨1030894687,12,[],406077671⟩ (.n ⟨1030889983,10,[],449⟩ .x .x) .x)) (.n ⟨1032053053,11,[],0⟩ (.n ⟨1032052927,7,[8256423414],479⟩ (.n ⟨1031931007,3,[],0⟩ .x .x) (.n ⟨1032053023,15,[],784247⟩ .x .x)) (.n ⟨1034281261,2,[],0⟩ (.n ⟨1033371281,1,[],0⟩ .x .x) .x))))
theorem t539ok : t539.valid = true := by decide +kernel
def t537 : RowTree := .n ⟨1016248033,7,[32519937055],244183⟩ t538 t539
theorem t537ok : t537.valid = true := by
  change (_ && t538.valid && t539.valid) = true
  rw [t538ok,t539ok]
  decide +kernel
def t533 : RowTree := .n ⟨963666943,6,[],0⟩ t534 t537
theorem t533ok : t533.valid = true := by
  change (_ && t534.valid && t537.valid) = true
  rw [t534ok,t537ok]
  decide +kernel
def t542 : RowTree := (.n ⟨1049274217,4,[8394193734],0⟩ (.n ⟨1039786243,9,[],978927989⟩ (.n ⟨1039010977,11,[],4677⟩ (.n ⟨1035984937,1,[],0⟩ (.n ⟨1035866611,8,[],4178269⟩ .x .x) (.n ⟨1038999817,13,[],507⟩ .x .x)) (.n ⟨1039587403,13,[],0⟩ (.n ⟨1039135843,10,[],0⟩ .x .x) (.n ⟨1039603783,9,[],0⟩ .x .x))) (.n ⟨1040179177,13,[34084591271934],5424351⟩ (.n ⟨1039794337,12,[],108279⟩ (.n ⟨1039790113,1,[],0⟩ .x .x) (.n ⟨1039980547,2,[],0⟩ .x .x)) (.n ⟨1044361103,1,[],0⟩ (.n ⟨1043322953,9,[],355⟩ .x .x) .x))) (.n ⟨1052792057,1,[],0⟩ (.n ⟨1051307891,8,[],2403⟩ (.n ⟨1049948369,1,[],0⟩ (.n ⟨1049286139,1,[],42335⟩ .x .x) (.n ⟨1051306481,4,[],141033⟩ .x .x)) (.n ⟨1052600053,5,[],0⟩ (.n ⟨1051308031,15,[137797046239231],43270745⟩ .x .x) .x)) (.n ⟨1056915529,2,[],0⟩ (.n ⟨1056446071,6,[],0⟩ (.n ⟨1054644049,9,[134994438268],3752301⟩ .x .x) (.n ⟨1056465001,3,[],0⟩ .x .x)) (.n ⟨1057943641,1,[8463549127],0⟩ (.n ⟨1057855009,2,[],0⟩ .x .x) .x))))
theorem t542ok : t542.valid = true := by decide +kernel
def t543 : RowTree := (.n ⟨1060958033,1,[],0⟩ (.n ⟨1059584671,12,[33906709470],2911⟩ (.n ⟨1059391687,9,[135602135934],0⟩ (.n ⟨1058467939,7,[],1139⟩ (.n ⟨1058367301,3,[8466938407,33867753630],0⟩ .x .x) (.n ⟨1058525569,9,[33872818204],1347⟩ .x .x)) (.n ⟨1059584027,4,[],484469367⟩ (.n ⟨1059577963,13,[],108485⟩ .x .x) .x)) (.n ⟨1060414843,4,[33933274974],0⟩ (.n ⟨1060324397,3,[],27329⟩ (.n ⟨1059702271,4,[],108101⟩ .x .x) (.n ⟨1060328461,10,[542888172030],15565441804645⟩ .x .x)) (.n ⟨1060486627,1,[],0⟩ (.n ⟨1060425901,2,[],0⟩ .x .x) .x))) (.n ⟨1066237939,16,[34119614044,8734621196284],0⟩ (.n ⟨1064650333,2,[],0⟩ (.n ⟨1062528671,3,[],0⟩ (.n ⟨1061097223,2,[],0⟩ .x .x) (.n ⟨1063552393,2,[],0⟩ .x .x)) (.n ⟨1066011763,2,[],0⟩ (.n ⟨1065043477,11,[136325565055],0⟩ .x .x) .x)) (.n ⟨1068549697,1,[],0⟩ (.n ⟨1066853407,13,[],999⟩ (.n ⟨1066529659,4,[],43231⟩ .x .x) (.n ⟨1067888831,10,[],453⟩ .x .x)) (.n ⟨1068677621,2,[],0⟩ (.n ⟨1068676237,5,[],310393⟩ .x .x) .x))))
theorem t543ok : t543.valid = true := by decide +kernel
def t541 : RowTree := .n ⟨1058120311,10,[135439399807],3850605⟩ t542 t543
theorem t541ok : t541.valid = true := by
  change (_ && t542.valid && t543.valid) = true
  rw [t542ok,t543ok]
  decide +kernel
def t545 : RowTree := (.n ⟨1077542911,9,[],28537⟩ (.n ⟨1074570241,6,[8596561927],881⟩ (.n ⟨1069986811,5,[8559894484],190949⟩ (.n ⟨1069120543,5,[],0⟩ (.n ⟨1069120417,6,[],0⟩ .x .x) (.n ⟨1069525801,8,[],176731⟩ .x .x)) (.n ⟨1073602561,16,[8588820487],16076456740075⟩ (.n ⟨1070175787,5,[],46925⟩ .x .x) (.n ⟨1073733343,23,[140736376733695],255⟩ .x .x))) (.n ⟨1076486123,11,[],2600981482521823⟩ (.n ⟨1075755659,2,[],0⟩ (.n ⟨1074716413,6,[],0⟩ .x .x) (.n ⟨1076109007,2,[],0⟩ .x .x)) (.n ⟨1077538303,15,[551699611134],25075⟩ (.n ⟨1076884471,5,[8615075767,34460303071],0⟩ .x .x) .x))) (.n ⟨1081467923,5,[17303486767],0⟩ (.n ⟨1078411903,9,[34509180894],0⟩ (.n ⟨1078123993,5,[],355⟩ (.n ⟨1077927647,3,[],140123⟩ .x .x) (.n ⟨1078406401,7,[],0⟩ .x .x)) (.n ⟨1078585813,11,[],127092441⟩ (.n ⟨1078551559,8,[138054599548],0⟩ .x .x) .x)) (.n ⟨1084093681,8,[],143209⟩ (.n ⟨1082833243,2,[],0⟩ (.n ⟨1081604081,2,[17305665295],0⟩ .x .x) (.n ⟨1083175909,2,[],0⟩ .x .x)) (.n ⟨1093443457,12,[],43631335⟩ (.n ⟨1084226167,6,[],1759⟩ .x .x) .x))))
theorem t545ok : t545.valid = true := by decide +kernel
def t546 : RowTree := (.n ⟨1105961419,4,[],1240711399⟩ (.n ⟨1101526987,5,[8812215895],0⟩ (.n ⟨1101388321,5,[],589⟩ (.n ⟨1095773261,1,[],0⟩ (.n ⟨1095654061,6,[],0⟩ .x .x) (.n ⟨1101128311,7,[],229⟩ .x .x)) (.n ⟨1101509623,10,[],0⟩ (.n ⟨1101509503,11,[],25677⟩ .x .x) .x)) (.n ⟨1103151103,11,[],480524261⟩ (.n ⟨1102050223,10,[],3208679⟩ (.n ⟨1101917797,1,[],0⟩ .x .x) (.n ⟨1103093273,2,[],0⟩ .x .x)) (.n ⟨1104273643,3,[],0⟩ (.n ⟨1104260683,7,[],0⟩ .x .x) .x))) (.n ⟨1108539643,3,[],0⟩ (.n ⟨1106354911,8,[35403357150],0⟩ (.n ⟨1106349451,8,[],45153⟩ (.n ⟨1106040883,1,[],0⟩ .x .x) (.n ⟨1106354899,2,[],75497⟩ .x .x)) (.n ⟨1106632453,3,[35412238494],0⟩ (.n ⟨1106528287,5,[141635620735],0⟩ .x .x) .x)) (.n ⟨1116709303,9,[571755163134],26863⟩ (.n ⟨1115064949,10,[570913253884],0⟩ (.n ⟨1114979233,4,[35679335454],0⟩ .x .x) (.n ⟨1116696457,3,[],48483⟩ .x .x)) (.n ⟨1130936971,9,[],744568391⟩ (.n ⟨1117151011,8,[],0⟩ .x .x) .x))))
theorem t546ok : t546.valid = true := by decide +kernel
def t544 : RowTree := .n ⟨1094531339,5,[],27721⟩ t545 t546
theorem t544ok : t544.valid = true := by
  change (_ && t545.valid && t546.valid) = true
  rw [t545ok,t546ok]
  decide +kernel
def t540 : RowTree := .n ⟨1068707321,3,[],29297⟩ t541 t544
theorem t540ok : t540.valid = true := by
  change (_ && t541.valid && t544.valid) = true
  rw [t541ok,t544ok]
  decide +kernel
def t532 : RowTree := .n ⟨1035370477,6,[],0⟩ t533 t540
theorem t532ok : t532.valid = true := by
  change (_ && t533.valid && t540.valid) = true
  rw [t533ok,t540ok]
  decide +kernel
def t516 : RowTree := .n ⟨880756811,3,[],2369⟩ t517 t532
theorem t516ok : t516.valid = true := by
  change (_ && t517.valid && t532.valid) = true
  rw [t517ok,t532ok]
  decide +kernel
def t551 : RowTree := (.n ⟨1157524369,8,[9260194950,148163119230],0⟩ (.n ⟨1150562977,9,[],5891403⟩ (.n ⟨1140503209,5,[],604971771497⟩ (.n ⟨1135466263,9,[],0⟩ (.n ⟨1135037773,11,[],119358693⟩ .x .x) (.n ⟨1138540729,10,[145733213308],146907⟩ .x .x)) (.n ⟨1142753377,3,[],1015⟩ (.n ⟨1141916171,6,[],331⟩ .x .x) (.n ⟨1150357303,4,[],0⟩ .x .x))) (.n ⟨1151959723,13,[],3886553⟩ (.n ⟨1150907551,6,[],0⟩ (.n ⟨1150904977,3,[],0⟩ .x .x) (.n ⟨1151755063,6,[],0⟩ .x .x)) (.n ⟨1155829921,7,[147946229887],3416959⟩ (.n ⟨1155744361,2,[],81881⟩ .x .x) .x))) (.n ⟨1171256041,1,[],0⟩ (.n ⟨1162936723,9,[],449⟩ (.n ⟨1162107871,16,[],42051⟩ (.n ⟨1160819329,14,[594339496444],0⟩ .x .x) (.n ⟨1162448641,1,[],0⟩ .x .x)) (.n ⟨1171115299,1,[],0⟩ (.n ⟨1166654431,8,[37332941790],4477⟩ .x .x) .x)) (.n ⟨1172163187,1,[9377305494],0⟩ (.n ⟨1172093269,6,[150027938431],0⟩ (.n ⟨1171951897,10,[],0⟩ .x .x) (.n ⟨1172160379,10,[],583⟩ .x .x)) (.n ⟨1178611181,2,[],455⟩ (.n ⟨1176667483,2,[],0⟩ .x .x) .x))))
theorem t551ok : t551.valid = true := by decide +kernel
def t552 : RowTree := (.n ⟨1196845003,1,[],0⟩ (.n ⟨1188033209,8,[76034125374],373⟩ (.n ⟨1186585763,3,[],0⟩ (.n ⟨1186134661,1,[],0⟩ (.n ⟨1185110281,9,[9480882247,37923528990],599417⟩ .x .x) (.n ⟨1186463713,1,[],0⟩ .x .x)) (.n ⟨1187801483,3,[19004823724],0⟩ (.n ⟨1186586623,9,[37970771935],0⟩ .x .x) (.n ⟨1187890451,9,[19006247214,304099955455],0⟩ .x .x))) (.n ⟨1194809653,1,[],0⟩ (.n ⟨1188036607,26,[],230729826653⟩ (.n ⟨1188034331,9,[],0⟩ .x .x) (.n ⟨1194733027,8,[152925827454],0⟩ .x .x)) (.n ⟨1195262119,8,[611974204927],7271⟩ (.n ⟨1195257103,6,[],0⟩ .x .x) .x))) (.n ⟨1199570933,5,[76772539708],0⟩ (.n ⟨1199044369,3,[],371189⟩ (.n ⟨1197065503,7,[],0⟩ (.n ⟨1197060937,5,[],0⟩ .x .x) (.n ⟨1198628869,3,[38356123807],0⟩ .x .x)) (.n ⟨1199567473,5,[],2503⟩ (.n ⟨1199076469,9,[],626488599795252945⟩ .x .x) .x)) (.n ⟨1210736161,3,[],743⟩ (.n ⟨1207083067,2,[],1257⟩ (.n ⟨1201175491,8,[],62413⟩ .x .x) (.n ⟨1208046311,10,[],0⟩ .x .x)) (.n ⟨1215159241,3,[],46411⟩ (.n ⟨1214929627,5,[],0⟩ .x .x) .x))))
theorem t552ok : t552.valid = true := by decide +kernel
def t550 : RowTree := .n ⟨1178749357,11,[9429994855],0⟩ t551 t552
theorem t550ok : t550.valid = true := by
  change (_ && t551.valid && t552.valid) = true
  rw [t551ok,t552ok]
  decide +kernel
def t554 : RowTree := (.n ⟨1231764727,10,[],226897⟩ (.n ⟨1224734431,9,[],14240849⟩ (.n ⟨1224512503,10,[],0⟩ (.n ⟨1221162277,9,[],672581455⟩ (.n ⟨1219848701,11,[19517579214],7353415⟩ .x .x) (.n ⟨1223318809,5,[],0⟩ .x .x)) (.n ⟨1224596353,14,[],757⟩ (.n ⟨1224579073,12,[39186530334],228051⟩ .x .x) (.n ⟨1224734359,16,[],1974922344743147⟩ .x .x))) (.n ⟨1231091203,9,[],849⟩ (.n ⟨1230377041,4,[39372065310],0⟩ (.n ⟨1230376381,3,[9843011044],0⟩ .x .x) (.n ⟨1230378019,3,[],44271⟩ .x .x)) (.n ⟨1231764607,11,[],343⟩ (.n ⟨1231721041,3,[],485⟩ .x .x) .x))) (.n ⟨1245398587,10,[2550576306174],923659223001⟩ (.n ⟨1240067309,1,[],0⟩ (.n ⟨1240059511,12,[],4656884571716316215251⟩ (.n ⟨1233976717,1,[],0⟩ .x .x) (.n ⟨1240065437,6,[],969⟩ .x .x)) (.n ⟨1240848127,6,[],737⟩ (.n ⟨1240069601,4,[],973⟩ .x .x) .x)) (.n ⟨1246802143,10,[],3850737⟩ (.n ⟨1246325803,4,[39882425695],0⟩ (.n ⟨1246104823,3,[],0⟩ .x .x) (.n ⟨1246331221,11,[],241584085988093⟩ .x .x)) (.n ⟨1248562321,1,[],0⟩ (.n ⟨1246803577,8,[9974428615],331⟩ .x .x) .x))))
theorem t554ok : t554.valid = true := by decide +kernel
def t555 : RowTree := (.n ⟨1259118767,10,[],0⟩ (.n ⟨1252454911,10,[160314228607],0⟩ (.n ⟨1250832721,1,[],0⟩ (.n ⟨1250776633,9,[],2151⟩ (.n ⟨1250626453,2,[],0⟩ .x .x) (.n ⟨1250778169,3,[],0⟩ .x .x)) (.n ⟨1251207553,8,[640618267135],0⟩ (.n ⟨1250835193,3,[],272605⟩ .x .x) .x)) (.n ⟨1256139349,9,[2572573386751],237⟩ (.n ⟨1254494431,6,[10035955444],0⟩ (.n ⟨1252664641,1,[],0⟩ .x .x) (.n ⟨1255911169,12,[],79323⟩ .x .x)) (.n ⟨1256839819,11,[],705778139⟩ (.n ⟨1256620927,14,[2573559658495],7279⟩ .x .x) .x))) (.n ⟨1265861477,4,[81015134527],0⟩ (.n ⟨1261831741,16,[40378615711],11383418776691⟩ (.n ⟨1260289663,11,[],3917⟩ (.n ⟨1260232693,9,[],355⟩ .x .x) (.n ⟨1260682777,3,[],0⟩ .x .x)) (.n ⟨1265104531,2,[],2119⟩ (.n ⟨1264945273,6,[],76281⟩ .x .x) .x)) (.n ⟨1266520351,12,[162114604924],198366582123⟩ (.n ⟨1266003671,2,[],0⟩ (.n ⟨1266002539,4,[],158837⟩ .x .x) (.n ⟨1266276931,1,[10130215447],0⟩ .x .x)) (.n ⟨1270719649,1,[],0⟩ (.n ⟨1266669841,5,[],633⟩ .x .x) .x))))
theorem t555ok : t555.valid = true := by decide +kernel
def t553 : RowTree := .n ⟨1250055769,11,[],0⟩ t554 t555
theorem t553ok : t553.valid = true := by
  change (_ && t554.valid && t555.valid) = true
  rw [t554ok,t555ok]
  decide +kernel
def t549 : RowTree := .n ⟨1219840207,3,[],1495⟩ t550 t553
theorem t549ok : t549.valid = true := by
  change (_ && t550.valid && t553.valid) = true
  rw [t550ok,t553ok]
  decide +kernel
def t558 : RowTree := (.n ⟨1272971263,17,[],25849⟩ (.n ⟨1271767423,19,[10418318729215],160832842482917⟩ (.n ⟨1271276203,6,[],0⟩ (.n ⟨1271194007,5,[],26298985⟩ (.n ⟨1270892023,17,[40668544735],601⟩ .x .x) (.n ⟨1271263687,8,[],1377⟩ .x .x)) (.n ⟨1271347597,8,[],0⟩ (.n ⟨1271347213,6,[],287059⟩ .x .x) (.n ⟨1271766211,9,[40696518751],61397⟩ .x .x))) (.n ⟨1272750343,7,[],0⟩ (.n ⟨1272664993,2,[],0⟩ (.n ⟨1271919049,13,[],20033768422729⟩ .x .x) (.n ⟨1272742153,5,[],483⟩ .x .x)) (.n ⟨1272815743,8,[],495⟩ (.n ⟨1272814051,9,[2606723176447],30278854590807⟩ .x .x) .x))) (.n ⟨1280870401,2,[],0⟩ (.n ⟨1279441561,3,[],0⟩ (.n ⟨1275065983,5,[],45891⟩ (.n ⟨1275058669,4,[10200469348],1381⟩ .x .x) (.n ⟨1279208671,5,[],28151⟩ .x .x)) (.n ⟨1280588161,2,[],0⟩ (.n ⟨1279545259,3,[],0⟩ .x .x) .x)) (.n ⟨1282552807,5,[164166759295],0⟩ (.n ⟨1281203443,8,[],15823105227⟩ (.n ⟨1281201623,1,[],0⟩ .x .x) (.n ⟨1281357823,9,[],0⟩ .x .x)) (.n ⟨1289132153,4,[],1357⟩ (.n ⟨1282686343,9,[],3569⟩ .x .x) .x))))
theorem t558ok : t558.valid = true := by decide +kernel
def t559 : RowTree := (.n ⟨1301507719,1,[],0⟩ (.n ⟨1291636723,11,[41332375134,661318002174],24943⟩ (.n ⟨1291188121,9,[165272079484],455⟩ (.n ⟨1291029913,9,[],79169⟩ (.n ⟨1290971641,12,[10327773127,660977480188],0⟩ .x .x) (.n ⟨1291182103,9,[],0⟩ .x .x)) (.n ⟨1291631743,17,[],13844969⟩ (.n ⟨1291631731,14,[10333053844,165328861567],266067755491⟩ .x .x) .x)) (.n ⟨1299436993,2,[],0⟩ (.n ⟨1297846337,4,[],373⟩ (.n ⟨1293537037,9,[2649163851774],0⟩ .x .x) (.n ⟨1298029513,2,[],0⟩ .x .x)) (.n ⟨1301023741,9,[41632759711,166531038847],25843⟩ (.n ⟨1299440617,5,[166328398974],0⟩ .x .x) .x))) (.n ⟨1307171083,1,[],0⟩ (.n ⟨1301975287,11,[],243173⟩ (.n ⟨1301666101,1,[],77391⟩ (.n ⟨1301640743,10,[],1042398549⟩ .x .x) (.n ⟨1301804621,3,[],359⟩ .x .x)) (.n ⟨1305996131,3,[],74203⟩ (.n ⟨1305899809,2,[],0⟩ .x .x) .x)) (.n ⟨1308241121,1,[],0⟩ (.n ⟨1307568673,13,[41842197535],10692444757⟩ (.n ⟨1307399299,5,[],7848279⟩ .x .x) (.n ⟨1307920981,5,[],1201790835037⟩ .x .x)) (.n ⟨1312125163,13,[10748929335295],0⟩ (.n ⟨1312058953,16,[],455⟩ .x .x) .x))))
theorem t559ok : t559.valid = true := by decide +kernel
def t557 : RowTree := .n ⟨1289515081,8,[10316120647],455⟩ t558 t559
theorem t557ok : t557.valid = true := by
  change (_ && t558.valid && t559.valid) = true
  rw [t558ok,t559ok]
  decide +kernel
def t561 : RowTree := (.n ⟨1328405731,4,[],1012950351⟩ (.n ⟨1317008941,8,[],3927884755⟩ (.n ⟨1312806823,12,[10754513494014],2775⟩ (.n ⟨1312649383,14,[],483⟩ (.n ⟨1312290361,16,[],98154955237⟩ .x .x) (.n ⟨1312724197,9,[10501793574],3059⟩ .x .x)) (.n ⟨1315035343,8,[],0⟩ (.n ⟨1312814641,11,[],5620715⟩ .x .x) (.n ⟨1316864443,1,[],0⟩ .x .x))) (.n ⟨1323139483,16,[],189951⟩ (.n ⟨1320085561,1,[],0⟩ (.n ⟨1317912191,8,[],0⟩ .x .x) (.n ⟨1320693013,2,[],0⟩ .x .x)) (.n ⟨1325397457,12,[2714413991934],0⟩ (.n ⟨1325258881,4,[],945800563⟩ .x .x) .x))) (.n ⟨1354669811,2,[],0⟩ (.n ⟨1329871169,2,[],0⟩ (.n ⟨1329399451,1,[],0⟩ (.n ⟨1329384841,8,[170161259647],0⟩ .x .x) (.n ⟨1329487321,16,[],0⟩ .x .x)) (.n ⟨1352690989,7,[10821527910,173144446588],28129⟩ (.n ⟨1329876991,7,[10639015927],1233⟩ .x .x) .x)) (.n ⟨1363268353,8,[697993396734],0⟩ (.n ⟨1361667583,8,[],32623⟩ (.n ⟨1361418727,2,[],0⟩ .x .x) (.n ⟨1362263087,4,[],0⟩ .x .x)) (.n ⟨1363499489,1,[],0⟩ (.n ⟨1363338481,3,[],891⟩ .x .x) .x))))
theorem t561ok : t561.valid = true := by decide +kernel
def t562 : RowTree := (.n ⟨1384006249,6,[11072049990],495⟩ (.n ⟨1374247681,4,[],0⟩ (.n ⟨1372989521,11,[21967832334],175601⟩ (.n ⟨1363764481,3,[10910115844],507⟩ (.n ⟨1363762657,10,[174561620094],0⟩ .x .x) (.n ⟨1372301311,9,[],30823⟩ .x .x)) (.n ⟨1373755151,12,[21980082415],2636494165⟩ (.n ⟨1372993801,5,[],1897⟩ .x .x) .x)) (.n ⟨1375207381,2,[],0⟩ (.n ⟨1374965833,2,[],0⟩ (.n ⟨1374913543,11,[],5292261⟩ .x .x) (.n ⟨1375031683,7,[],255⟩ .x .x)) (.n ⟨1378123651,3,[11024989204],591⟩ (.n ⟨1375207423,14,[],0⟩ .x .x) .x))) (.n ⟨1396166143,5,[],0⟩ (.n ⟨1395508861,9,[],0⟩ (.n ⟨1385429281,6,[],229⟩ (.n ⟨1384779379,2,[],0⟩ .x .x) (.n ⟨1387125493,3,[44388015774],0⟩ .x .x)) (.n ⟨1395939677,2,[],1501⟩ (.n ⟨1395679231,8,[],96071⟩ .x .x) .x)) (.n ⟨1398072073,1,[],0⟩ (.n ⟨1397399551,9,[],20202817⟩ (.n ⟨1396263679,4,[],0⟩ .x .x) (.n ⟨1397622841,12,[44723930911,2862331578367,11449326313471],23020235⟩ .x .x)) (.n ⟨1406682299,8,[],0⟩ (.n ⟨1406194183,3,[],0⟩ .x .x) .x))))
theorem t562ok : t562.valid = true := by decide +kernel
def t560 : RowTree := .n ⟨1363759147,1,[10910073174],0⟩ t561 t562
theorem t560ok : t560.valid = true := by
  change (_ && t561.valid && t562.valid) = true
  rw [t561ok,t562ok]
  decide +kernel
def t556 : RowTree := .n ⟨1312132663,13,[671811923454],4329⟩ t557 t560
theorem t556ok : t556.valid = true := by
  change (_ && t557.valid && t560.valid) = true
  rw [t557ok,t560ok]
  decide +kernel
def t548 : RowTree := .n ⟨1270731739,16,[],7935⟩ t549 t556
theorem t548ok : t548.valid = true := by
  change (_ && t549.valid && t556.valid) = true
  rw [t549ok,t556ok]
  decide +kernel
def t566 : RowTree := (.n ⟨1428461243,3,[22855379884],0⟩ (.n ⟨1420022179,2,[],25409⟩ (.n ⟨1417474421,11,[],8307155⟩ (.n ⟨1407312793,12,[],114673⟩ (.n ⟨1407186143,5,[90059913150],0⟩ .x .x) (.n ⟨1414255111,7,[],8144195⟩ .x .x)) (.n ⟨1419061297,3,[],0⟩ (.n ⟨1418978233,12,[11624269684734],0⟩ .x .x) (.n ⟨1419426793,7,[],2557⟩ .x .x))) (.n ⟨1422128959,13,[11377031670,45508126684,182032506748,728130027007,46600321728511],5593159⟩ (.n ⟨1422066553,12,[],881⟩ (.n ⟨1422065117,2,[],495⟩ .x .x) (.n ⟨1422070753,1,[],0⟩ .x .x)) (.n ⟨1422349507,8,[],6523⟩ (.n ⟨1422308941,2,[],0⟩ .x .x) .x))) (.n ⟨1431557419,10,[183239349628],3883373⟩ (.n ⟨1431308287,23,[],47425⟩ (.n ⟨1430246411,3,[],0⟩ (.n ⟨1430081677,12,[11440653414],0⟩ .x .x) (.n ⟨1430253541,14,[],3949121⟩ .x .x)) (.n ⟨1431473209,1,[],241⟩ (.n ⟨1431388171,9,[732870743551,2931482974204],1147⟩ .x .x) .x)) (.n ⟨1432494433,10,[],0⟩ (.n ⟨1431894553,1,[],0⟩ (.n ⟨1431557461,8,[183239355007],0⟩ .x .x) (.n ⟨1432425397,4,[],0⟩ .x .x)) (.n ⟨1432627591,3,[],349⟩ (.n ⟨1432524451,5,[],0⟩ .x .x) .x))))
theorem t566ok : t566.valid = true := by decide +kernel
def t567 : RowTree := (.n ⟨1464856481,9,[],0⟩ (.n ⟨1442576341,12,[46162442910,2954396346364,11817585385471],5871⟩ (.n ⟨1433329621,4,[45866547868],2911⟩ (.n ⟨1433328727,10,[],143089⟩ (.n ⟨1433251327,10,[],349⟩ .x .x) (.n ⟨1433329351,2,[],0⟩ .x .x)) (.n ⟨1433593633,6,[45874996255],0⟩ (.n ⟨1433584267,9,[],1217⟩ .x .x) (.n ⟨1442396833,14,[46156698655],341⟩ .x .x))) (.n ⟨1445938687,7,[],0⟩ (.n ⟨1442829181,26,[193653254565920764],2284146367396077849429⟩ (.n ⟨1442576383,20,[3025301946761215],239091⟩ .x .x) (.n ⟨1444025923,8,[],1755⟩ .x .x)) (.n ⟨1464681601,8,[11717452807],92557918043⟩ (.n ⟨1464680459,5,[],0⟩ .x .x) .x))) (.n ⟨1504683493,2,[],0⟩ (.n ⟨1503133649,2,[],0⟩ (.n ⟨1476392191,14,[],86343700673⟩ (.n ⟨1476212671,9,[3023283550204],72663606346341⟩ .x .x) (.n ⟨1497961873,5,[],0⟩ .x .x)) (.n ⟨1504600289,2,[],0⟩ (.n ⟨1504409719,3,[],0⟩ .x .x) .x)) (.n ⟨1514407171,5,[],363652479715⟩ (.n ⟨1514186731,1,[12113493844],0⟩ (.n ⟨1514125369,7,[],48229⟩ .x .x) (.n ⟨1514311423,14,[48457965535,775327448575],0⟩ .x .x)) (.n ⟨1516447543,9,[],1097⟩ (.n ⟨1515265321,8,[12122122567],4759732707⟩ .x .x) .x))))
theorem t567ok : t567.valid = true := by decide +kernel
def t565 : RowTree := .n ⟨1432783951,8,[],1529⟩ t566 t567
theorem t565ok : t565.valid = true := by
  change (_ && t566.valid && t567.valid) = true
  rw [t566ok,t567ok]
  decide +kernel
def t569 : RowTree := (.n ⟨1542514949,3,[],0⟩ (.n ⟨1528346689,2,[],0⟩ (.n ⟨1526982169,13,[],3440677322659857643095⟩ (.n ⟨1525996441,5,[48831886108],0⟩ (.n ⟨1523990527,9,[],483⟩ .x .x) (.n ⟨1526234623,8,[48839507934],0⟩ .x .x)) (.n ⟨1527119681,8,[390942638334],91227⟩ (.n ⟨1527108221,8,[],0⟩ .x .x) (.n ⟨1527707647,9,[],0⟩ .x .x))) (.n ⟨1530086851,4,[],0⟩ (.n ⟨1529132221,8,[12233057767],7279⟩ (.n ⟨1528733803,3,[],0⟩ .x .x) (.n ⟨1529615371,3,[],0⟩ .x .x)) (.n ⟨1542482237,9,[],489⟩ (.n ⟨1542291937,8,[],0⟩ .x .x) .x))) (.n ⟨1554421453,1,[],0⟩ (.n ⟨1553430409,3,[49709773084],255⟩ (.n ⟨1552780993,7,[795023868415],0⟩ (.n ⟨1545412087,1,[12363296694],0⟩ .x .x) (.n ⟨1553266823,1,[],0⟩ .x .x)) (.n ⟨1554250441,1,[],0⟩ (.n ⟨1553724731,2,[],3833⟩ .x .x) .x)) (.n ⟨1562457823,12,[],837⟩ (.n ⟨1554440191,12,[],20152797151573⟩ (.n ⟨1554434071,6,[198967561087],0⟩ .x .x) (.n ⟨1554612613,4,[],0⟩ .x .x)) (.n ⟨1564540559,5,[],0⟩ (.n ⟨1562466013,5,[],0⟩ .x .x) .x))))
theorem t569ok : t569.valid = true := by decide +kernel
def t570 : RowTree := (.n ⟨1577046271,10,[12616370167,201861922687,807447690748],331⟩ (.n ⟨1574500777,6,[],0⟩ (.n ⟨1566034489,2,[],96733⟩ (.n ⟨1565214061,4,[50086849951],0⟩ (.n ⟨1565095817,1,[],0⟩ .x .x) (.n ⟨1565958367,8,[],0⟩ .x .x)) (.n ⟨1566940943,4,[],0⟩ (.n ⟨1566066179,4,[],0⟩ .x .x) .x)) (.n ⟨1576769489,4,[],0⟩ (.n ⟨1574767393,9,[50392556574],0⟩ (.n ⟨1574766643,9,[50392532575],627⟩ .x .x) (.n ⟨1574961151,9,[806380109308],0⟩ .x .x)) (.n ⟨1577045849,11,[],1477⟩ (.n ⟨1576865791,11,[201838821244],66015674727⟩ .x .x) .x))) (.n ⟨1591745371,4,[],176711⟩ (.n ⟨1591114831,11,[3258603173887],57703234557⟩ (.n ⟨1591062229,2,[],975⟩ (.n ⟨1579223659,1,[],0⟩ .x .x) (.n ⟨1591062301,4,[],0⟩ .x .x)) (.n ⟨1591547953,6,[50929534495],0⟩ (.n ⟨1591545523,4,[],0⟩ .x .x) .x)) (.n ⟨1604381431,9,[821443292668],0⟩ (.n ⟨1592047489,13,[3260513257471],240483⟩ (.n ⟨1591852417,6,[],507⟩ .x .x) (.n ⟨1604142187,2,[],0⟩ .x .x)) (.n ⟨1604445943,12,[],0⟩ (.n ⟨1604440111,9,[12835520884],0⟩ .x .x) .x))))
theorem t570ok : t570.valid = true := by decide +kernel
def t568 : RowTree := .n ⟨1564725551,7,[],0⟩ t569 t570
theorem t568ok : t568.valid = true := by
  change (_ && t569.valid && t570.valid) = true
  rw [t569ok,t570ok]
  decide +kernel
def t564 : RowTree := .n ⟨1516643017,1,[12133144135],0⟩ t565 t568
theorem t564ok : t564.valid = true := by
  change (_ && t565.valid && t568.valid) = true
  rw [t565ok,t568ok]
  decide +kernel
def t573 : RowTree := (.n ⟨1632880279,6,[52252168924],0⟩ (.n ⟨1610283007,8,[],479⟩ (.n ⟨1605172357,8,[205462061695],2175⟩ (.n ⟨1604842507,18,[],6983⟩ (.n ⟨1604640481,13,[],1783⟩ .x .x) (.n ⟨1605165697,8,[12841325574],0⟩ .x .x)) (.n ⟨1606222327,7,[],6337⟩ (.n ⟨1605365263,18,[],300524431325⟩ .x .x) (.n ⟨1606405793,5,[],0⟩ .x .x))) (.n ⟨1632564001,11,[],1620990067008237⟩ (.n ⟨1631259247,4,[],0⟩ (.n ⟨1610600063,6,[],50250059⟩ .x .x) (.n ⟨1632093769,5,[208908002431],337507⟩ .x .x)) (.n ⟨1632817663,10,[836002643455],0⟩ (.n ⟨1632707809,11,[13061662471],950745575⟩ .x .x) .x))) (.n ⟨1645674487,12,[3370341349375],0⟩ (.n ⟨1645334263,2,[],0⟩ (.n ⟨1634089411,7,[52290861151,209163444607],0⟩ (.n ⟨1632882469,8,[13063059750],631⟩ .x .x) (.n ⟨1641574729,9,[],0⟩ .x .x)) (.n ⟨1645422307,10,[],0⟩ (.n ⟨1645340401,5,[],47845⟩ .x .x) .x)) (.n ⟨1654665601,1,[],0⟩ (.n ⟨1646664601,8,[],1867⟩ (.n ⟨1645739989,4,[],120768377⟩ .x .x) (.n ⟨1653358871,2,[26453741935],0⟩ .x .x)) (.n ⟨1657075111,3,[],163397⟩ (.n ⟨1654948987,2,[13239591894],0⟩ .x .x) .x))))
theorem t573ok : t573.valid = true := by decide +kernel
def t574 : RowTree := (.n ⟨1667354191,7,[213421336447],37045073⟩ (.n ⟨1662836941,16,[13302695524,3405490055167],5982031⟩ (.n ⟨1660973023,14,[],603⟩ (.n ⟨1659424741,1,[],58051⟩ (.n ⟨1659422881,10,[53101532188,212406128764],495⟩ .x .x) (.n ⟨1660255543,8,[53128177374],41443⟩ .x .x)) (.n ⟨1662182899,3,[],483⟩ (.n ⟨1661880181,3,[13295041444],46037⟩ .x .x) .x)) (.n ⟨1664851339,7,[],27473⟩ (.n ⟨1663038169,12,[13304305348],207513368303842043⟩ (.n ⟨1663036777,16,[3405899319295],20301642214339⟩ .x .x) (.n ⟨1664773451,3,[],41289⟩ .x .x)) (.n ⟨1666333253,4,[],0⟩ (.n ⟨1666127957,1,[],0⟩ .x .x) .x))) (.n ⟨1673846953,2,[],0⟩ (.n ⟨1671597769,7,[],81403⟩ (.n ⟨1670333473,8,[53450671134],0⟩ (.n ⟨1668288511,4,[],41051⟩ .x .x) (.n ⟨1670333641,5,[],3687⟩ .x .x)) (.n ⟨1673410819,2,[],0⟩ (.n ⟨1672145161,7,[],27737⟩ .x .x) .x)) (.n ⟨1674051553,15,[],0⟩ (.n ⟨1674044683,8,[857110877695],0⟩ (.n ⟨1673846983,12,[],0⟩ .x .x) (.n ⟨1674048391,2,[],507⟩ .x .x)) (.n ⟨1676465011,8,[],93779⟩ (.n ⟨1676463373,6,[],111303⟩ .x .x) .x))))
theorem t574ok : t574.valid = true := by decide +kernel
def t572 : RowTree := .n ⟨1659280633,6,[],0⟩ t573 t574
theorem t572ok : t572.valid = true := by
  change (_ && t573.valid && t574.valid) = true
  rw [t573ok,t574ok]
  decide +kernel
def t576 : RowTree := (.n ⟨1696543327,8,[],0⟩ (.n ⟨1688587693,11,[],3885015⟩ (.n ⟨1681004501,4,[26896072014],0⟩ (.n ⟨1677959473,5,[],0⟩ (.n ⟨1677958987,2,[],1217⟩ .x .x) (.n ⟨1680421297,4,[],0⟩ .x .x)) (.n ⟨1683149161,2,[],1257⟩ (.n ⟨1682985943,8,[],0⟩ .x .x) (.n ⟨1683250033,1,[],0⟩ .x .x))) (.n ⟨1693909363,2,[],0⟩ (.n ⟨1691948441,1,[],0⟩ (.n ⟨1691055391,2,[],0⟩ .x .x) (.n ⟨1693599091,1,[],95741⟩ .x .x)) (.n ⟨1696543249,6,[13572345988],365⟩ (.n ⟨1696539931,8,[],0⟩ .x .x) .x))) (.n ⟨1710338137,12,[],1477⟩ (.n ⟨1707641671,2,[],0⟩ (.n ⟨1705263211,4,[],231⟩ (.n ⟨1697262793,8,[],81107⟩ .x .x) (.n ⟨1707246241,8,[],156659⟩ .x .x)) (.n ⟨1708063331,4,[],0⟩ (.n ⟨1707858133,8,[],0⟩ .x .x) .x)) (.n ⟨1714422271,8,[],6644973809⟩ (.n ⟨1713373141,3,[],0⟩ (.n ⟨1712158501,5,[],3179⟩ .x .x) (.n ⟨1713373183,6,[],6467⟩ .x .x)) (.n ⟨1714552831,14,[13716422647],735694203⟩ (.n ⟨1714539751,7,[],1017194447⟩ .x .x) .x))))
theorem t576ok : t576.valid = true := by decide +kernel
def t577 : RowTree := (.n ⟨1731185641,6,[],743⟩ (.n ⟨1729182851,2,[],961⟩ (.n ⟨1727834113,5,[],0⟩ (.n ⟨1725742939,12,[],341⟩ (.n ⟨1725689207,2,[],229⟩ .x .x) (.n ⟨1726005247,4,[13808041974],0⟩ .x .x)) (.n ⟨1728049849,18,[56624737452028],56545377⟩ (.n ⟨1727908993,21,[],0⟩ .x .x) .x)) (.n ⟨1730671387,8,[],0⟩ (.n ⟨1730453521,2,[],0⟩ (.n ⟨1729947391,1,[],0⟩ .x .x) (.n ⟨1730576383,14,[],507⟩ .x .x)) (.n ⟨1730985997,7,[],172159⟩ (.n ⟨1730977741,9,[],7918327⟩ .x .x) .x))) (.n ⟨1735321523,3,[27765144367],0⟩ (.n ⟨1735230463,11,[],104350151⟩ (.n ⟨1735186009,4,[],0⟩ (.n ⟨1731194023,6,[],226289⟩ .x .x) (.n ⟨1735230337,24,[222109483135,909760442925054],489⟩ .x .x)) (.n ⟨1735317589,6,[222120651388],124365⟩ (.n ⟨1735314571,15,[],55164225183377550203⟩ .x .x) .x)) (.n ⟨1739087527,10,[13912700214],0⟩ (.n ⟨1736283421,2,[],0⟩ (.n ⟨1735631833,8,[],58576835⟩ .x .x) (.n ⟨1736492959,3,[],5055302255⟩ .x .x)) (.n ⟨1740855247,3,[13926841974],0⟩ (.n ⟨1739522023,5,[],0⟩ .x .x) .x))))
theorem t577ok : t577.valid = true := by decide +kernel
def t575 : RowTree := .n ⟨1720792529,2,[],0⟩ t576 t577
theorem t575ok : t575.valid = true := by
  change (_ && t576.valid && t577.valid) = true
  rw [t576ok,t577ok]
  decide +kernel
def t571 : RowTree := .n ⟨1676465023,9,[],2303⟩ t572 t575
theorem t571ok : t571.valid = true := by
  change (_ && t572.valid && t575.valid) = true
  rw [t572ok,t575ok]
  decide +kernel
def t563 : RowTree := .n ⟨1604452351,27,[841195114201087],499367525347184339903524848199⟩ t564 t571
theorem t563ok : t563.valid = true := by
  change (_ && t564.valid && t571.valid) = true
  rw [t564ok,t571ok]
  decide +kernel
def t547 : RowTree := .n ⟨1407009103,1,[],0⟩ t548 t563
theorem t547ok : t547.valid = true := by
  change (_ && t548.valid && t563.valid) = true
  rw [t548ok,t563ok]
  decide +kernel
def t515 : RowTree := .n ⟨1134527953,2,[],0⟩ t516 t547
theorem t515ok : t515.valid = true := by
  change (_ && t516.valid && t547.valid) = true
  rw [t516ok,t547ok]
  decide +kernel
def t583 : RowTree := (.n ⟨1750272301,9,[14002178407],0⟩ (.n ⟨1748985433,12,[],37733591⟩ (.n ⟨1744615423,20,[],14599403⟩ (.n ⟨1743567361,7,[223176622204],0⟩ (.n ⟨1742798461,8,[],577⟩ .x .x) (.n ⟨1743776899,11,[223203443071],0⟩ .x .x)) (.n ⟨1744827031,14,[],18688357⟩ (.n ⟨1744817023,11,[],359⟩ .x .x) (.n ⟨1748880353,12,[111928342588],4284935493⟩ .x .x))) (.n ⟨1750031723,1,[],0⟩ (.n ⟨1749529261,3,[],0⟩ (.n ⟨1749299143,10,[],0⟩ .x .x) (.n ⟨1749614521,8,[],0⟩ .x .x)) (.n ⟨1750168099,3,[],0⟩ (.n ⟨1750115147,7,[],0⟩ .x .x) .x))) (.n ⟨1763070649,8,[56418260764],0⟩ (.n ⟨1753213999,7,[56102847967,224411391868],6009⟩ (.n ⟨1753002529,1,[14024020228],0⟩ (.n ⟨1750314889,15,[896161223164],29577065743309⟩ .x .x) (.n ⟨1753003373,10,[],75211⟩ .x .x)) (.n ⟨1761869777,1,[],0⟩ (.n ⟨1761512489,2,[],0⟩ .x .x) .x)) (.n ⟨1764084589,6,[],2409⟩ (.n ⟨1763758651,7,[],736599⟩ (.n ⟨1763305429,16,[],121061605⟩ .x .x) (.n ⟨1763973751,8,[225788640127,903154560511],0⟩ .x .x)) (.n ⟨1767089617,8,[],3449⟩ (.n ⟨1765409473,8,[903889650174],1991⟩ .x .x) .x))))
theorem t583ok : t583.valid = true := by decide +kernel
def t584 : RowTree := (.n ⟨1810373623,7,[],0⟩ (.n ⟨1786260767,1,[],0⟩ (.n ⟨1778992981,6,[],0⟩ (.n ⟨1775377687,2,[],0⟩ (.n ⟨1774061269,3,[],0⟩ .x .x) (.n ⟨1777395913,3,[],0⟩ .x .x)) (.n ⟨1781002939,8,[56992094047],237⟩ (.n ⟨1779093391,4,[],721⟩ .x .x) (.n ⟨1781944831,7,[],601⟩ .x .x))) (.n ⟨1798832081,5,[28781313294],0⟩ (.n ⟨1796004409,5,[],4512661869⟩ (.n ⟨1788909023,6,[28622544364,457960709887],76281⟩ .x .x) (.n ⟨1798687333,3,[57557994654],0⟩ .x .x)) (.n ⟨1810153663,3,[57924917215],0⟩ (.n ⟨1809154267,9,[],0⟩ .x .x) .x))) (.n ⟨1834289713,1,[],0⟩ (.n ⟨1815682327,1,[],0⟩ (.n ⟨1810576673,3,[],0⟩ (.n ⟨1810493059,4,[],360403⟩ .x .x) (.n ⟨1810890751,5,[],235⟩ .x .x)) (.n ⟨1831115647,9,[],1147⟩ (.n ⟨1820745691,2,[],0⟩ .x .x) .x)) (.n ⟨1851816961,3,[],0⟩ (.n ⟨1841342491,7,[],3885517⟩ (.n ⟨1841189653,4,[],0⟩ .x .x) (.n ⟨1845662129,2,[],0⟩ .x .x)) (.n ⟨1852903999,3,[14823231988],0⟩ (.n ⟨1851816991,10,[948130299388],57929⟩ .x .x) .x))))
theorem t584ok : t584.valid = true := by decide +kernel
def t582 : RowTree := .n ⟨1767091987,10,[],5526102985⟩ t583 t584
theorem t582ok : t582.valid = true := by
  change (_ && t583.valid && t584.valid) = true
  rw [t583ok,t584ok]
  decide +kernel
def t586 : RowTree := (.n ⟨1906376077,1,[],0⟩ (.n ⟨1885892341,9,[],857⟩ (.n ⟨1869605659,15,[59827381087,3828952389630,15315809558527],0⟩ (.n ⟨1869374593,5,[],1351⟩ (.n ⟨1863295009,15,[59625440287,954007044604],405611561415⟩ .x .x) (.n ⟨1869381001,11,[239280768127],51918057601351⟩ .x .x)) (.n ⟨1885886221,4,[60348359068],0⟩ (.n ⟨1877986249,7,[],6095⟩ .x .x) (.n ⟨1885891129,11,[241394064510,15449220128767],0⟩ .x .x))) (.n ⟨1898469973,1,[],0⟩ (.n ⟨1886908913,15,[30190542607,123660462522364],9683179⟩ (.n ⟨1886566949,4,[],0⟩ .x .x) (.n ⟨1886912453,4,[120762396990],0⟩ .x .x)) (.n ⟨1902914371,3,[],0⟩ (.n ⟨1899279743,12,[486215614207,1944862456828,31117799309308],0⟩ .x .x) .x))) (.n ⟨1927333841,10,[30837341454],255⟩ (.n ⟨1912602623,5,[],24643⟩ (.n ⟨1911552991,16,[978715131391],54553734323611149939⟩ (.n ⟨1911548579,3,[],0⟩ .x .x) (.n ⟨1912276169,7,[],0⟩ .x .x)) (.n ⟨1927077221,3,[],0⟩ (.n ⟨1913088329,7,[],0⟩ .x .x) .x)) (.n ⟨1942888481,7,[],1239⟩ (.n ⟨1928185481,7,[],302696656357⟩ (.n ⟨1927427641,10,[],0⟩ .x .x) (.n ⟨1942881163,12,[62172197214],41695⟩ .x .x)) (.n ⟨1946142179,8,[124553099454],0⟩ (.n ⟨1944091921,2,[],4571⟩ .x .x) .x))))
theorem t586ok : t586.valid = true := by decide +kernel
def t587 : RowTree := (.n ⟨2005998739,2,[],0⟩ (.n ⟨1977730319,7,[],1773⟩ (.n ⟨1967459533,4,[],0⟩ (.n ⟨1964229947,1,[],0⟩ (.n ⟨1960253593,1,[],0⟩ .x .x) (.n ⟨1967459059,3,[62958689887],0⟩ .x .x)) (.n ⟨1977341983,10,[],0⟩ (.n ⟨1967667277,2,[15741338215],0⟩ .x .x) .x)) (.n ⟨1980739429,3,[],0⟩ (.n ⟨1979348933,13,[],28721381⟩ (.n ⟨1978492297,4,[],0⟩ .x .x) (.n ⟨1980495871,11,[],8691569159129⟩ .x .x)) (.n ⟨1985007691,1,[],0⟩ (.n ⟨1983031777,4,[],0⟩ .x .x) .x))) (.n ⟨2028267697,1,[],0⟩ (.n ⟨2013670471,5,[],0⟩ (.n ⟨2013302317,2,[],0⟩ (.n ⟨2012945833,5,[],25575⟩ .x .x) (.n ⟨2013571141,1,[],1655⟩ .x .x)) (.n ⟨2016634561,3,[],0⟩ (.n ⟨2013686569,11,[16109492551,16496120373244],0⟩ .x .x) .x)) (.n ⟨2029308943,3,[],3657⟩ (.n ⟨2028641689,4,[],0⟩ (.n ⟨2028288529,3,[],0⟩ .x .x) (.n ⟨2029070761,3,[],0⟩ .x .x)) (.n ⟨2029528129,1,[],59129⟩ (.n ⟨2029526143,6,[],0⟩ .x .x) .x))))
theorem t587ok : t587.valid = true := by decide +kernel
def t585 : RowTree := .n ⟨1946520847,3,[],0⟩ t586 t587
theorem t585ok : t585.valid = true := by
  change (_ && t586.valid && t587.valid) = true
  rw [t586ok,t587ok]
  decide +kernel
def t581 : RowTree := .n ⟨1855818487,9,[237544766334],341⟩ t582 t585
theorem t581ok : t581.valid = true := by
  change (_ && t582.valid && t585.valid) = true
  rw [t582ok,t585ok]
  decide +kernel
def t590 : RowTree := (.n ⟨2042479393,13,[],89833713⟩ (.n ⟨2031896263,4,[],0⟩ (.n ⟨2030829187,8,[16246633495],0⟩ (.n ⟨2030683003,3,[],6599⟩ (.n ⟨2029796383,2,[],0⟩ .x .x) (.n ⟨2030764543,10,[1039751446014],143945⟩ .x .x)) (.n ⟨2031008383,9,[64992268255],0⟩ (.n ⟨2030854333,3,[],961⟩ .x .x) (.n ⟨2031882607,3,[16255060855],0⟩ .x .x))) (.n ⟨2034853003,3,[],0⟩ (.n ⟨2032514419,9,[],33374579⟩ (.n ⟨2032152187,3,[],343⟩ .x .x) (.n ⟨2034599309,5,[],235⟩ .x .x)) (.n ⟨2036974717,3,[],229⟩ (.n ⟨2034992501,4,[],0⟩ .x .x) .x))) (.n ⟨2045765923,7,[],0⟩ (.n ⟨2045520097,3,[],75881⟩ (.n ⟨2042610463,11,[16733064912894],811746784617⟩ (.n ⟨2042609977,10,[16340879814],0⟩ .x .x) (.n ⟨2045513857,4,[],0⟩ .x .x)) (.n ⟨2045763583,15,[268142324350974],6245⟩ (.n ⟨2045625097,8,[],0⟩ .x .x) .x)) (.n ⟨2046820351,16,[67070209261567],740049393⟩ (.n ⟨2046804187,11,[],0⟩ (.n ⟨2046445507,3,[],0⟩ .x .x) (.n ⟨2046816223,20,[16767518498815],591⟩ .x .x)) (.n ⟨2049557227,1,[],0⟩ (.n ⟨2047804321,1,[],975⟩ .x .x) .x))))
theorem t590ok : t590.valid = true := by decide +kernel
def t591 : RowTree := (.n ⟨2063858077,1,[],0⟩ (.n ⟨2054371741,2,[],0⟩ (.n ⟨2052169883,2,[],0⟩ (.n ⟨2051626207,4,[],0⟩ (.n ⟨2050877473,1,[],0⟩ .x .x) (.n ⟨2051799053,6,[],7175848291⟩ .x .x)) (.n ⟨2053011937,2,[],0⟩ (.n ⟨2053005667,4,[],0⟩ .x .x) .x)) (.n ⟨2063339281,9,[264107427967],8239171569⟩ (.n ⟨2054802241,3,[],0⟩ (.n ⟨2054715643,5,[],0⟩ .x .x) (.n ⟨2061663517,6,[],0⟩ .x .x)) (.n ⟨2063600521,1,[],226379⟩ (.n ⟨2063585281,3,[16508682247],0⟩ .x .x) .x))) (.n ⟨2068317901,10,[],2125621171907301⟩ (.n ⟨2064696343,9,[66070282975],0⟩ (.n ⟨2064117919,7,[],731⟩ (.n ⟨2064105853,7,[],4933⟩ .x .x) (.n ⟨2064462793,7,[],0⟩ .x .x)) (.n ⟨2067334561,1,[],0⟩ (.n ⟨2064951967,2,[],1907⟩ .x .x) .x)) (.n ⟨2077761823,7,[],47709⟩ (.n ⟨2071986157,4,[],0⟩ (.n ⟨2068458367,11,[16547666934],87177773399⟩ .x .x) (.n ⟨2077753897,10,[],35637587⟩ .x .x)) (.n ⟨2079326563,10,[],1139⟩ (.n ⟨2078020963,4,[],0⟩ .x .x) .x))))
theorem t591ok : t591.valid = true := by decide +kernel
def t589 : RowTree := .n ⟨2050875583,9,[],0⟩ t590 t591
theorem t589ok : t589.valid = true := by
  change (_ && t590.valid && t591.valid) = true
  rw [t590ok,t591ok]
  decide +kernel
def t593 : RowTree := (.n ⟨2105182781,9,[],0⟩ (.n ⟨2088748033,4,[],0⟩ (.n ⟨2080358881,13,[1065143747070],6830901543277⟩ (.n ⟨2079846529,3,[],2033⟩ (.n ⟨2079833983,8,[],0⟩ .x .x) (.n ⟨2080112641,4,[66563604510],767⟩ .x .x)) (.n ⟨2086918637,1,[],0⟩ (.n ⟨2080366303,12,[1065147547134],0⟩ .x .x) (.n ⟨2088746129,1,[],0⟩ .x .x))) (.n ⟨2102232497,5,[],0⟩ (.n ⟨2096082773,10,[],0⟩ (.n ⟨2088750077,1,[],0⟩ .x .x) (.n ⟨2098395827,6,[33574333231],4591⟩ .x .x)) (.n ⟨2102846539,1,[],1147⟩ (.n ⟨2102234047,4,[],0⟩ .x .x) .x))) (.n ⟨2115695413,7,[],323⟩ (.n ⟨2111692489,4,[],0⟩ (.n ⟨2109302089,1,[],260687⟩ (.n ⟨2105464981,12,[],15503242161337085⟩ .x .x) (.n ⟨2110777493,3,[],0⟩ .x .x)) (.n ⟨2113048351,4,[16904386804],0⟩ (.n ⟨2112891511,14,[],908905202064933621⟩ .x .x) .x)) (.n ⟨2115855433,4,[],485⟩ (.n ⟨2115709843,2,[],0⟩ (.n ⟨2115709129,4,[],0⟩ .x .x) (.n ⟨2115743491,1,[],0⟩ .x .x)) (.n ⟨2116391119,8,[16931128948],0⟩ (.n ⟨2116001749,13,[16928013991],28997⟩ .x .x) .x))))
theorem t593ok : t593.valid = true := by decide +kernel
def t594 : RowTree := (.n ⟨2130434143,24,[],3850689⟩ (.n ⟨2119166033,9,[],11209932667⟩ (.n ⟨2117738149,2,[],0⟩ (.n ⟨2117022847,7,[],979⟩ (.n ⟨2116936993,1,[],0⟩ .x .x) (.n ⟨2117051263,9,[],331⟩ .x .x)) (.n ⟨2118911387,7,[542441315070],5425349⟩ (.n ⟨2118528431,12,[33896454895],237⟩ .x .x) .x)) (.n ⟨2120898349,5,[],20824395⟩ (.n ⟨2120655779,2,[],0⟩ (.n ⟨2120651461,1,[],0⟩ .x .x) (.n ⟨2120835541,1,[],0⟩ .x .x)) (.n ⟨2122201003,3,[],0⟩ (.n ⟨2122200973,3,[],3957⟩ .x .x) .x))) (.n ⟨2132354419,10,[],31095⟩ (.n ⟨2132134579,2,[],0⟩ (.n ⟨2130702241,24,[17873625864470524],234467958152079292784347⟩ (.n ⟨2130476233,4,[],343⟩ .x .x) (.n ⟨2132045791,6,[],637⟩ .x .x)) (.n ⟨2132215579,11,[],31080679⟩ (.n ⟨2132213089,15,[68230818844],583⟩ .x .x) .x)) (.n ⟨2132918383,3,[],0⟩ (.n ⟨2132527723,1,[],0⟩ (.n ⟨2132515639,8,[1091848007167],0⟩ .x .x) (.n ⟨2132544103,5,[],26079⟩ .x .x)) (.n ⟨2133323803,3,[],0⟩ (.n ⟨2133055249,11,[273031071870,4368497149948],24677⟩ .x .x) .x))))
theorem t594ok : t594.valid = true := by decide +kernel
def t592 : RowTree := .n ⟨2116654579,2,[],0⟩ t593 t594
theorem t592ok : t592.valid = true := by
  change (_ && t593.valid && t594.valid) = true
  rw [t593ok,t594ok]
  decide +kernel
def t588 : RowTree := .n ⟨2079453283,2,[],0⟩ t589 t592
theorem t588ok : t588.valid = true := by
  change (_ && t589.valid && t592.valid) = true
  rw [t589ok,t592ok]
  decide +kernel
def t580 : RowTree := .n ⟨2029541407,4,[],231⟩ t581 t588
theorem t580ok : t580.valid = true := by
  change (_ && t581.valid && t588.valid) = true
  rw [t581ok,t588ok]
  decide +kernel
def t598 : RowTree := (.n ⟨2147477503,33,[281474171273214],1022516349927⟩ (.n ⟨2139133771,9,[273809122684],14099279427⟩ (.n ⟨2137352443,7,[],235⟩ (.n ⟨2134669757,3,[],2503⟩ (.n ⟨2133704809,1,[],341⟩ .x .x) (.n ⟨2135774833,11,[],122924625379⟩ .x .x)) (.n ⟨2137665961,2,[],0⟩ (.n ⟨2137651241,8,[],48963⟩ .x .x) (.n ⟨2139029377,8,[],0⟩ .x .x))) (.n ⟨2142055679,8,[],495⟩ (.n ⟨2139660427,10,[],174803⟩ (.n ⟨2139312607,11,[273832013694,4381312219135],0⟩ .x .x) (.n ⟨2139973621,4,[],61917⟩ .x .x)) (.n ⟨2147205121,14,[1099369021950],30950133⟩ (.n ⟨2147074051,11,[17176592407],29791201313099⟩ .x .x) .x))) (.n ⟨2154814561,1,[],0⟩ (.n ⟨2153380657,6,[],479⟩ (.n ⟨2151511307,1,[],0⟩ (.n ⟨2147483647,28,[],43097⟩ .x .x) (.n ⟨2152717643,2,[],0⟩ .x .x)) (.n ⟨2154814531,10,[17238516244],591⟩ (.n ⟨2153768929,5,[],1252128603⟩ .x .x) .x)) (.n ⟨2156247943,10,[],0⟩ (.n ⟨2155600897,10,[17244807174],0⟩ (.n ⟨2155585633,1,[],0⟩ .x .x) (.n ⟨2155960789,1,[],0⟩ .x .x)) (.n ⟨2157215743,7,[],4555⟩ (.n ⟨2157204703,9,[],0⟩ .x .x) .x))))
theorem t598ok : t598.valid = true := by decide +kernel
def t599 : RowTree := (.n ⟨2208821131,9,[],128937210408288587⟩ (.n ⟨2202781057,3,[],7899⟩ (.n ⟨2189064053,8,[],433537355⟩ (.n ⟨2168448917,1,[],0⟩ (.n ⟨2168438107,2,[17347504854],0⟩ .x .x) (.n ⟨2185846657,3,[],0⟩ .x .x)) (.n ⟨2191568513,1,[],0⟩ (.n ⟨2191546417,6,[],141807⟩ .x .x) (.n ⟨2202533887,9,[],613⟩ .x .x))) (.n ⟨2206299391,8,[70601580508],731⟩ (.n ⟨2203051873,4,[],0⟩ (.n ⟨2203019263,13,[70496616414],0⟩ .x .x) (.n ⟨2206031861,10,[35296509775],47083⟩ .x .x)) (.n ⟨2208543073,11,[],5883769⟩ (.n ⟨2208521137,1,[],0⟩ .x .x) .x))) (.n ⟨2252064337,3,[],0⟩ (.n ⟨2213537603,1,[],0⟩ (.n ⟨2212705441,1,[17701643527],0⟩ (.n ⟨2212666009,4,[17701328070],0⟩ .x .x) (.n ⟨2212937929,3,[70814013724],0⟩ .x .x)) (.n ⟨2230132249,5,[],3821⟩ (.n ⟨2229683527,9,[],221391⟩ .x .x) .x)) (.n ⟨2281906117,4,[],237⟩ (.n ⟨2269055863,4,[72609787615],0⟩ (.n ⟨2269049527,9,[4647013431294],0⟩ .x .x) (.n ⟨2269055893,1,[],0⟩ .x .x)) (.n ⟨2285364211,1,[],0⟩ (.n ⟨2285307233,1,[],0⟩ .x .x) .x))))
theorem t599ok : t599.valid = true := by decide +kernel
def t597 : RowTree := .n ⟨2163732449,2,[],0⟩ t598 t599
theorem t597ok : t597.valid = true := by
  change (_ && t598.valid && t599.valid) = true
  rw [t598ok,t599ok]
  decide +kernel
def t601 : RowTree := (.n ⟨2325871777,7,[18606974214],0⟩ (.n ⟨2316340681,3,[],0⟩ (.n ⟨2301539603,12,[2356776553468,9427106213887],7167⟩ (.n ⟨2299325137,7,[],0⟩ (.n ⟨2299202569,1,[],0⟩ .x .x) (.n ⟨2300713783,2,[],0⟩ .x .x)) (.n ⟨2311542091,3,[73969346910],0⟩ (.n ⟨2303930059,2,[],0⟩ .x .x) (.n ⟨2311637023,9,[73972384734],0⟩ .x .x))) (.n ⟨2322071509,9,[18576572071],94948714439⟩ (.n ⟨2322060511,12,[],2198509962967753⟩ (.n ⟨2321649151,11,[18573193207,74292772828],8144253⟩ .x .x) (.n ⟨2322067123,3,[],0⟩ .x .x)) (.n ⟨2325168283,2,[],0⟩ (.n ⟨2324476543,4,[],241⟩ .x .x) .x))) (.n ⟨2354647691,3,[],1257⟩ (.n ⟨2343206869,8,[],34724863⟩ (.n ⟨2329705249,7,[],1210084719⟩ (.n ⟨2329620991,8,[],141118298081646165⟩ .x .x) (.n ⟨2333293321,8,[],238275⟩ .x .x)) (.n ⟨2346684619,10,[18773476951,75093907804,4806010099708],0⟩ (.n ⟨2344597489,3,[18756779910],1239⟩ .x .x) .x)) (.n ⟨2357510017,10,[],0⟩ (.n ⟨2357374613,8,[],28629⟩ (.n ⟨2354649077,6,[],0⟩ .x .x) (.n ⟨2357498713,10,[1207039341054],0⟩ .x .x)) (.n ⟨2372738707,2,[],371⟩ (.n ⟨2370220561,6,[],0⟩ .x .x) .x))))
theorem t601ok : t601.valid = true := by decide +kernel
def t602 : RowTree := (.n ⟨2430031081,8,[19440248644],16267732813⟩ (.n ⟨2394117307,2,[],343⟩ (.n ⟨2376073087,13,[],130043⟩ (.n ⟨2375779769,4,[],0⟩ (.n ⟨2375774977,8,[],0⟩ .x .x) (.n ⟨2375782771,7,[],64833905⟩ .x .x)) (.n ⟨2389450471,1,[],5617⟩ (.n ⟨2383768537,6,[],485⟩ .x .x) .x)) (.n ⟨2397798289,1,[],0⟩ (.n ⟨2396877331,1,[],0⟩ (.n ⟨2394418729,5,[],0⟩ .x .x) (.n ⟨2397722281,5,[],4313⟩ .x .x)) (.n ⟨2414607583,12,[],2031206743⟩ (.n ⟨2398730371,1,[],0⟩ .x .x) .x))) (.n ⟨2442316627,8,[19538533014],0⟩ (.n ⟨2430318409,3,[],229⟩ (.n ⟨2430205927,12,[],3581⟩ (.n ⟨2430187411,2,[],0⟩ .x .x) (.n ⟨2430205951,6,[19441647607],31827⟩ .x .x)) (.n ⟨2439698687,2,[],0⟩ (.n ⟨2432376169,9,[4981506394111],418667135⟩ .x .x) .x)) (.n ⟨2448364909,7,[313390708350],8045⟩ (.n ⟨2446176547,3,[],0⟩ (.n ⟨2442323341,3,[],1529⟩ .x .x) (.n ⟨2448364801,4,[],0⟩ .x .x)) (.n ⟨2449008643,8,[],207451⟩ (.n ⟨2448903073,7,[],0⟩ .x .x) .x))))
theorem t602ok : t602.valid = true := by decide +kernel
def t600 : RowTree := .n ⟨2375769469,1,[],43485⟩ t601 t602
theorem t600ok : t600.valid = true := by
  change (_ && t601.valid && t602.valid) = true
  rw [t601ok,t602ok]
  decide +kernel
def t596 : RowTree := .n ⟨2296420181,2,[],2033⟩ t597 t600
theorem t596ok : t596.valid = true := by
  change (_ && t597.valid && t600.valid) = true
  rw [t597ok,t600ok]
  decide +kernel
def t605 : RowTree := (.n ⟨2481247177,9,[317599638655],0⟩ (.n ⟨2462182337,3,[39394917390],0⟩ (.n ⟨2459043007,12,[],733⟩ (.n ⟨2449454191,6,[19595633524],0⟩ (.n ⟨2449165183,13,[],168379958209⟩ .x .x) (.n ⟨2451410671,2,[],0⟩ .x .x)) (.n ⟨2461555423,10,[],479⟩ (.n ⟨2461542943,4,[],0⟩ .x .x) (.n ⟨2462158271,3,[],0⟩ .x .x))) (.n ⟨2467935859,2,[],0⟩ (.n ⟨2464041193,1,[],0⟩ (.n ⟨2462306353,2,[],0⟩ .x .x) (.n ⟨2464049353,13,[],7360119⟩ .x .x)) (.n ⟨2480130827,7,[634913491710],5117⟩ (.n ⟨2479922341,3,[],0⟩ .x .x) .x))) (.n ⟨2494060321,7,[319239721084],0⟩ (.n ⟨2492207863,13,[],412729573⟩ (.n ⟨2482132831,11,[79428250588],23965795554761655369⟩ (.n ⟨2481693811,6,[19853550484],0⟩ .x .x) (.n ⟨2483008987,6,[],627⟩ .x .x)) (.n ⟨2493607153,9,[79795428895],1347⟩ (.n ⟨2492876593,1,[],0⟩ .x .x) .x)) (.n ⟨2501665339,2,[],46309⟩ (.n ⟨2497366681,11,[],5718647⟩ (.n ⟨2496131689,2,[],0⟩ .x .x) (.n ⟨2501433283,4,[],0⟩ .x .x)) (.n ⟨2502099403,4,[],591⟩ (.n ⟨2501673991,1,[],212983⟩ .x .x) .x))))
theorem t605ok : t605.valid = true := by decide +kernel
def t606 : RowTree := (.n ⟨2523509431,6,[],6627⟩ (.n ⟨2520468991,11,[5161920493567],190433⟩ (.n ⟨2513382379,1,[],0⟩ (.n ⟨2511813397,2,[],25983⟩ (.n ⟨2508988861,5,[20071910887],0⟩ .x .x) (.n ⟨2513242111,9,[1286779960830,5147119843324],0⟩ .x .x)) (.n ⟨2517069727,1,[],0⟩ (.n ⟨2515272719,7,[],124405⟩ .x .x) .x)) (.n ⟨2520841489,3,[],31147349⟩ (.n ⟨2520757471,7,[],28655847⟩ (.n ⟨2520756871,3,[],3019⟩ .x .x) (.n ⟨2520768511,32,[5286434724380668],103486208777704938737781554957299⟩ .x .x)) (.n ⟨2521749973,2,[],0⟩ (.n ⟨2521253257,6,[],193117⟩ .x .x) .x))) (.n ⟨2531919847,6,[],0⟩ (.n ⟨2529902611,1,[],65521⟩ (.n ⟨2523963391,16,[],434600856405⟩ (.n ⟨2523655291,8,[323027877247],191957876991⟩ .x .x) (.n ⟨2525087743,10,[],0⟩ .x .x)) (.n ⟨2531847593,6,[],8308053⟩ (.n ⟨2530206649,1,[],60257⟩ .x .x) .x)) (.n ⟨2538073367,3,[],355⟩ (.n ⟨2532830497,4,[20262643975],0⟩ (.n ⟨2532355171,3,[],323⟩ .x .x) (.n ⟨2533354633,4,[],0⟩ .x .x)) (.n ⟨2540708953,1,[],0⟩ (.n ⟨2538078161,1,[],0⟩ .x .x) .x))))
theorem t606ok : t606.valid = true := by decide +kernel
def t604 : RowTree := .n ⟨2502758647,3,[],0⟩ t605 t606
theorem t604ok : t604.valid = true := by
  change (_ && t605.valid && t606.valid) = true
  rw [t605ok,t606ok]
  decide +kernel
def t608 : RowTree := (.n ⟨2562406873,9,[1311952318975],0⟩ (.n ⟨2545792033,2,[],0⟩ (.n ⟨2542695181,3,[20341561444],0⟩ (.n ⟨2541925147,8,[325366418814],2627⟩ (.n ⟨2541603769,3,[20332830151],341829⟩ .x .x) (.n ⟨2542518169,5,[],0⟩ .x .x)) (.n ⟨2543531209,11,[20348249668,5209151916028],3917⟩ (.n ⟨2543525143,11,[],679200207⟩ .x .x) (.n ⟨2545328923,4,[81450525534],0⟩ .x .x))) (.n ⟨2558882299,1,[],0⟩ (.n ⟨2545937671,9,[],0⟩ (.n ⟨2545922497,8,[20367379975],627⟩ .x .x) (.n ⟨2549823103,7,[],78177⟩ .x .x)) (.n ⟨2561179601,8,[],455⟩ (.n ⟨2560858813,7,[],0⟩ .x .x) .x))) (.n ⟨2583263461,13,[],11719768501741⟩ (.n ⟨2570059733,10,[164483822910,657935291647,2631741166590],131940943⟩ (.n ⟨2562719743,9,[1312112508415],1097⟩ (.n ⟨2562699581,5,[41003193295],0⟩ .x .x) (.n ⟨2565372961,4,[82091934751],0⟩ .x .x)) (.n ⟨2581943281,10,[],5347⟩ (.n ⟨2579025223,6,[],0⟩ .x .x) .x)) (.n ⟨2583589273,2,[],0⟩ (.n ⟨2583432961,12,[],3889501⟩ (.n ⟨2583266803,9,[],0⟩ .x .x) (.n ⟨2583446143,11,[],235⟩ .x .x)) (.n ⟨2587075699,4,[],95065⟩ (.n ⟨2585329561,8,[20682636487,82730545948],0⟩ .x .x) .x))))
theorem t608ok : t608.valid = true := by decide +kernel
def t609 : RowTree := (.n ⟨2614290127,6,[],721⟩ (.n ⟨2603594153,9,[166630025791],341⟩ (.n ⟨2599196713,1,[],0⟩ (.n ⟨2594243459,2,[],0⟩ (.n ⟨2589984209,6,[],29693⟩ .x .x) (.n ⟨2596924321,1,[],0⟩ .x .x)) (.n ⟨2603293901,1,[],0⟩ (.n ⟨2603024341,7,[333187115644],2529⟩ .x .x) .x)) (.n ⟨2611775447,1,[],0⟩ (.n ⟨2604795337,9,[],0⟩ (.n ⟨2603606759,9,[166630832575],1026509⟩ .x .x) (.n ⟨2611465159,4,[83566885084],0⟩ .x .x)) (.n ⟨2611971013,4,[],0⟩ (.n ⟨2611791491,1,[],0⟩ .x .x) .x))) (.n ⟨2624434633,7,[],0⟩ (.n ⟨2616818047,10,[],45369545⟩ (.n ⟨2614619269,6,[83667816607],0⟩ (.n ⟨2614362103,14,[],3999447421⟩ .x .x) (.n ⟨2615849659,10,[334828756351],92383⟩ .x .x)) (.n ⟨2624262841,16,[21497961193468],0⟩ (.n ⟨2623040647,6,[],0⟩ .x .x) .x)) (.n ⟨2630070607,2,[],5241⟩ (.n ⟨2625448393,13,[1344229577214,21507673235455],0⟩ (.n ⟨2624578219,17,[1376034865283068],473711041⟩ .x .x) (.n ⟨2630070559,4,[],0⟩ .x .x)) (.n ⟨2634017731,8,[],74995959⟩ (.n ⟨2630835719,8,[],1507⟩ .x .x) .x))))
theorem t609ok : t609.valid = true := by decide +kernel
def t607 : RowTree := .n ⟨2588404919,3,[],0⟩ t608 t609
theorem t607ok : t607.valid = true := by
  change (_ && t608.valid && t609.valid) = true
  rw [t608ok,t609ok]
  decide +kernel
def t603 : RowTree := .n ⟨2541463007,2,[],25811⟩ t604 t607
theorem t603ok : t603.valid = true := by
  change (_ && t604.valid && t607.valid) = true
  rw [t604ok,t607ok]
  decide +kernel
def t595 : RowTree := .n ⟨2449024951,2,[19592199604],0⟩ t596 t603
theorem t595ok : t595.valid = true := by
  change (_ && t596.valid && t603.valid) = true
  rw [t596ok,t603ok]
  decide +kernel
def t579 : RowTree := .n ⟨2133327859,18,[17066622868,17476221820924],133448913⟩ t580 t595
theorem t579ok : t579.valid = true := by
  change (_ && t580.valid && t595.valid) = true
  rw [t580ok,t595ok]
  decide +kernel
def t614 : RowTree := (.n ⟨2680679431,7,[85781741790],1865498853⟩ (.n ⟨2650779193,14,[],231⟩ (.n ⟨2644417123,1,[],0⟩ (.n ⟨2638900351,8,[1351116979710],1659⟩ (.n ⟨2635615891,10,[],8143792976207⟩ .x .x) (.n ⟨2638972709,9,[],0⟩ .x .x)) (.n ⟨2650204321,3,[],0⟩ (.n ⟨2646585001,12,[338762880127],41897591⟩ .x .x) (.n ⟨2650314673,8,[],743⟩ .x .x))) (.n ⟨2658980197,11,[21271841574],206659⟩ (.n ⟨2656196213,7,[42499139404,169996557630],0⟩ (.n ⟨2650799071,11,[21715345989628],109267⟩ .x .x) (.n ⟨2658661081,2,[],231⟩ .x .x)) (.n ⟨2661281137,3,[],0⟩ (.n ⟨2659753981,8,[],5423611⟩ .x .x) .x))) (.n ⟨2728429411,3,[],0⟩ (.n ⟨2726672269,9,[21813378151],13911373⟩ (.n ⟨2722836967,3,[],0⟩ (.n ⟨2705381977,7,[346288893054],0⟩ .x .x) (.n ⟨2723331271,5,[87146600668],845⟩ .x .x)) (.n ⟨2727354337,6,[349101355135],63173⟩ (.n ⟨2727349003,1,[],0⟩ .x .x) .x)) (.n ⟨2748824191,18,[351849496444],224753336551⟩ (.n ⟨2748324769,8,[],14437843⟩ (.n ⟨2744757811,9,[],3161872047455208195955⟩ .x .x) (.n ⟨2748824149,10,[21990593188,351849491070],0⟩ .x .x)) (.n ⟨2749763803,7,[1407879067135],383⟩ (.n ⟨2749579453,6,[],341⟩ .x .x) .x))))
theorem t614ok : t614.valid = true := by decide +kernel
def t615 : RowTree := (.n ⟨2808429173,8,[44934866764],0⟩ (.n ⟨2772611041,1,[],0⟩ (.n ⟨2750409301,4,[],763⟩ (.n ⟨2750262793,1,[],0⟩ (.n ⟨2750076481,7,[22000611847],20431213⟩ .x .x) (.n ⟨2750406979,5,[22003255830,352052093308],0⟩ .x .x)) (.n ⟨2768012497,5,[],0⟩ (.n ⟨2768012371,1,[],0⟩ .x .x) (.n ⟨2770361311,2,[],0⟩ .x .x))) (.n ⟨2792684149,7,[],331682104842011769⟩ (.n ⟨2789807863,9,[],0⟩ (.n ⟨2773390567,1,[],737⟩ .x .x) (.n ⟨2792336473,1,[],0⟩ .x .x)) (.n ⟨2795484961,2,[22363879687],0⟩ (.n ⟨2795142433,9,[],0⟩ .x .x) .x))) (.n ⟨2814612449,3,[],0⟩ (.n ⟨2814369871,7,[360239343487],67836633187⟩ (.n ⟨2813363281,3,[22506906244],0⟩ (.n ⟨2808605459,3,[],0⟩ .x .x) (.n ⟨2813960713,1,[],0⟩ .x .x)) (.n ⟨2814411091,8,[90061154908],0⟩ (.n ⟨2814377621,6,[],0⟩ .x .x) .x)) (.n ⟨2840582113,1,[],0⟩ (.n ⟨2839408723,3,[],0⟩ (.n ⟨2816627641,2,[22533021124],0⟩ .x .x) (.n ⟨2839413553,3,[],2919⟩ .x .x)) (.n ⟨2842513873,4,[],420675⟩ (.n ⟨2842263331,1,[],0⟩ .x .x) .x))))
theorem t615ok : t615.valid = true := by decide +kernel
def t613 : RowTree := .n ⟨2749909633,11,[87997108254],3067⟩ t614 t615
theorem t613ok : t613.valid = true := by
  change (_ && t614.valid && t615.valid) = true
  rw [t614ok,t615ok]
  decide +kernel
def t617 : RowTree := (.n ⟨2862407167,8,[366388117374],0⟩ (.n ⟨2848514029,2,[],0⟩ (.n ⟨2844263239,1,[],0⟩ (.n ⟨2844259483,2,[],0⟩ (.n ⟨2844223801,2,[],0⟩ .x .x) (.n ⟨2844261901,2,[],613⟩ .x .x)) (.n ⟨2844778537,4,[22758228295],0⟩ (.n ⟨2844759487,3,[],0⟩ .x .x) (.n ⟨2848077781,8,[],2053139031⟩ .x .x))) (.n ⟨2860507051,7,[],57721⟩ (.n ⟨2860162021,3,[22881296164],0⟩ (.n ⟨2860157953,1,[],0⟩ .x .x) (.n ⟨2860503701,3,[45768059215],0⟩ .x .x)) (.n ⟨2861251201,9,[366240153727],3657⟩ (.n ⟨2860515317,3,[],0⟩ .x .x) .x))) (.n ⟨2864883319,2,[],0⟩ (.n ⟨2862825937,2,[],0⟩ (.n ⟨2862770881,8,[366434672767],222325⟩ (.n ⟨2862612469,7,[91603599007],373⟩ .x .x) (.n ⟨2862807331,3,[],0⟩ .x .x)) (.n ⟨2863132543,14,[1465923862015],0⟩ (.n ⟨2863131307,6,[],16044643⟩ .x .x) .x)) (.n ⟨2866632691,5,[],355⟩ (.n ⟨2864986363,7,[],0⟩ (.n ⟨2864894089,4,[],0⟩ .x .x) (.n ⟨2865610207,4,[],0⟩ .x .x)) (.n ⟨2866880641,1,[22935045127],0⟩ (.n ⟨2866659199,11,[91733094367],8077187075791⟩ .x .x) .x))))
theorem t617ok : t617.valid = true := by decide +kernel
def t618 : RowTree := (.n ⟨3028618657,2,[],80127⟩ (.n ⟨2929346821,1,[],0⟩ (.n ⟨2891799847,3,[],3327⟩ (.n ⟨2885156863,19,[1477200313854],2529⟩ (.n ⟨2885151361,20,[],572377464248642559138579165⟩ .x .x) (.n ⟨2885659093,12,[],3449⟩ .x .x)) (.n ⟨2929180831,4,[23433446644],0⟩ (.n ⟨2891800447,9,[],371⟩ .x .x) .x)) (.n ⟨2978719087,5,[],0⟩ (.n ⟨2929720831,14,[1500017065468],265494779026458715⟩ (.n ⟨2929359521,4,[],0⟩ .x .x) (.n ⟨2952249343,7,[1511551663614],0⟩ .x .x)) (.n ⟨3006261329,1,[],0⟩ (.n ⟨3000033961,3,[],27731⟩ .x .x) .x))) (.n ⟨3033284083,1,[],0⟩ (.n ⟨3032892629,2,[],0⟩ (.n ⟨3030106081,1,[],24945⟩ (.n ⟨3029911771,3,[],241⟩ .x .x) (.n ⟨3030530641,10,[],3451⟩ .x .x)) (.n ⟨3033064387,2,[24264515094],0⟩ (.n ⟨3033064213,8,[],0⟩ .x .x) .x)) (.n ⟨3053767813,6,[],0⟩ (.n ⟨3052468721,10,[],7117⟩ (.n ⟨3052207729,6,[],0⟩ .x .x) (.n ⟨3053753761,7,[24430030084,97720120351],0⟩ .x .x)) (.n ⟨3054022541,6,[],237⟩ (.n ⟨3053855261,11,[],60485⟩ .x .x) .x))))
theorem t618ok : t618.valid = true := by decide +kernel
def t616 : RowTree := .n ⟨2884788163,16,[],30952697⟩ t617 t618
theorem t616ok : t616.valid = true := by
  change (_ && t617.valid && t618.valid) = true
  rw [t617ok,t618ok]
  decide +kernel
def t612 : RowTree := .n ⟨2844130421,8,[],0⟩ t613 t616
theorem t612ok : t612.valid = true := by
  change (_ && t613.valid && t616.valid) = true
  rw [t613ok,t616ok]
  decide +kernel
def t621 : RowTree := (.n ⟨3107448851,1,[],0⟩ (.n ⟨3084964427,7,[],389191⟩ (.n ⟨3058456969,1,[],601⟩ (.n ⟨3055396081,2,[24443168647],0⟩ (.n ⟨3055020349,10,[],60995⟩ .x .x) (.n ⟨3058456003,2,[],0⟩ .x .x)) (.n ⟨3068156257,6,[24545250054],238327⟩ (.n ⟨3063260341,1,[24506082727],0⟩ .x .x) (.n ⟨3084588319,7,[],5699⟩ .x .x))) (.n ⟨3106111469,1,[],0⟩ (.n ⟨3085600153,7,[],2015⟩ (.n ⟨3085029851,1,[],0⟩ .x .x) (.n ⟨3106111431,4,[],485⟩ .x .x)) (.n ⟨3107401333,3,[],0⟩ (.n ⟨3106273651,3,[],0⟩ .x .x) .x))) (.n ⟨3108880351,8,[1591746739708],8145151⟩ (.n ⟨3108454159,5,[24867633271],0⟩ (.n ⟨3108448297,1,[],91485⟩ (.n ⟨3107449843,1,[],0⟩ .x .x) (.n ⟨3108454147,7,[],1271⟩ .x .x)) (.n ⟨3108862021,3,[],0⟩ (.n ⟨3108836431,6,[],6070390109⟩ .x .x) .x)) (.n ⟨3128902001,6,[],2919⟩ (.n ⟨3109115833,6,[],0⟩ (.n ⟨3108905983,11,[25468157812735],0⟩ .x .x) (.n ⟨3110291617,8,[],229⟩ .x .x)) (.n ⟨3129469103,4,[],1477⟩ (.n ⟨3129075149,7,[],0⟩ .x .x) .x))))
theorem t621ok : t621.valid = true := by decide +kernel
def t622 : RowTree := (.n ⟨3154110403,9,[1614904526334],32601⟩ (.n ⟨3149392009,5,[25195136068],0⟩ (.n ⟨3132087551,7,[50113400814],583⟩ (.n ⟨3131523007,6,[],6515⟩ (.n ⟨3131364143,1,[],0⟩ .x .x) (.n ⟨3131904229,4,[],1405⟩ .x .x)) (.n ⟨3148995547,4,[],0⟩ (.n ⟨3133321243,3,[100266279775],0⟩ .x .x) .x)) (.n ⟨3153731551,15,[100919409630,6458842216447,103341475463164],186380329992995311⟩ (.n ⟨3153539071,9,[100913250268],1013149901⟩ (.n ⟨3149897521,2,[],4813⟩ .x .x) (.n ⟨3153719551,13,[],2133312679494375⟩ .x .x)) (.n ⟨3154092541,15,[100930961310,6459581523967],574828400595583740460375⟩ (.n ⟨3154092497,10,[3229790716927],0⟩ .x .x) .x))) (.n ⟨3181648867,7,[],27773⟩ (.n ⟨3179017201,2,[],255⟩ (.n ⟨3158995031,1,[],0⟩ (.n ⟨3158443249,1,[],0⟩ .x .x) (.n ⟨3163269631,7,[404898512767],175171⟩ .x .x)) (.n ⟨3179401207,20,[104182618750975],20202203⟩ (.n ⟨3179389247,6,[50870227948],2139⟩ .x .x) .x)) (.n ⟨3185590657,10,[],110715⟩ (.n ⟨3184091167,9,[],1025619967⟩ (.n ⟨3182692039,1,[],0⟩ .x .x) (.n ⟨3184226677,4,[],763⟩ .x .x)) (.n ⟨3188008603,3,[102016275295],0⟩ (.n ⟨3187736449,7,[],4161091⟩ .x .x) .x))))
theorem t622ok : t622.valid = true := by decide +kernel
def t620 : RowTree := .n ⟨3130428079,9,[],118612976072907899⟩ t621 t622
theorem t620ok : t620.valid = true := by
  change (_ && t621.valid && t622.valid) = true
  rw [t621ok,t622ok]
  decide +kernel
def t624 : RowTree := (.n ⟨3220289603,2,[],0⟩ (.n ⟨3209166847,21,[25673334775,410773356414],95299879509⟩ (.n ⟨3208504801,9,[],26065⟩ (.n ⟨3204439087,16,[],122675567620940761⟩ (.n ⟨3188970991,4,[25511767927],0⟩ .x .x) (.n ⟨3204441953,10,[13125394239487],365⟩ .x .x)) (.n ⟨3208756741,15,[105144540889087],77055⟩ (.n ⟨3208749151,7,[25669993207],1619⟩ .x .x) (.n ⟨3209160727,11,[],591⟩ .x .x))) (.n ⟨3210343183,12,[1643695709694],0⟩ (.n ⟨3209681953,15,[102709822495],43467⟩ (.n ⟨3209296267,17,[],1239⟩ .x .x) (.n ⟨3210135427,12,[],0⟩ .x .x)) (.n ⟨3212444671,11,[1644771671548],3575⟩ (.n ⟨3210739711,14,[102743670750,410974683007],5391593⟩ .x .x) .x))) (.n ⟨3287101567,8,[420749000575],255⟩ (.n ⟨3265588903,10,[],0⟩ (.n ⟨3221200127,4,[],467⟩ (.n ⟨3220545541,5,[412229829247],0⟩ .x .x) (.n ⟨3265169623,6,[],28507⟩ .x .x)) (.n ⟨3268139899,2,[],0⟩ (.n ⟨3266444191,3,[],648923⟩ .x .x) .x)) (.n ⟨3292151041,10,[],0⟩ (.n ⟨3288417481,2,[],0⟩ (.n ⟨3288416353,4,[],467⟩ .x .x) (.n ⟨3291283447,8,[],0⟩ .x .x)) (.n ⟨3293331361,12,[421546414207,1686185656830],0⟩ (.n ⟨3292413127,6,[],733⟩ .x .x) .x))))
theorem t624ok : t624.valid = true := by decide +kernel
def t625 : RowTree := (.n ⟨3324379123,7,[106380131935],0⟩ (.n ⟨3319260997,4,[],0⟩ (.n ⟨3318797773,1,[],0⟩ (.n ⟨3300097921,9,[],0⟩ (.n ⟨3296423257,1,[],0⟩ .x .x) (.n ⟨3308130653,3,[],0⟩ .x .x)) (.n ⟨3318843151,16,[],49463745⟩ (.n ⟨3318797791,4,[26550382324],0⟩ .x .x) .x)) (.n ⟨3321933031,3,[106301856991],0⟩ (.n ⟨3320447623,1,[],0⟩ (.n ⟨3319948993,2,[],0⟩ .x .x) (.n ⟨3321540601,1,[],145407⟩ .x .x)) (.n ⟨3324084163,7,[],2539⟩ (.n ⟨3321946009,13,[],5588697⟩ .x .x) .x))) (.n ⟨3343170847,8,[],455⟩ (.n ⟨3326076337,8,[26608610695,425737771134],0⟩ (.n ⟨3326056903,15,[],0⟩ (.n ⟨3325673881,9,[26605391047,425686256767],30545⟩ .x .x) (.n ⟨3326057683,2,[],0⟩ .x .x)) (.n ⟨3332249209,6,[26657993668],146169⟩ (.n ⟨3326082643,2,[],0⟩ .x .x) .x)) (.n ⟨3348096751,3,[],43263⟩ (.n ⟨3348089881,8,[107138876188],43213⟩ (.n ⟨3347691271,11,[26781530164],469469⟩ .x .x) (.n ⟨3348096679,6,[],0⟩ .x .x)) (.n ⟨3351911323,4,[],229209⟩ (.n ⟨3350815117,7,[],329⟩ .x .x) .x))))
theorem t625ok : t625.valid = true := by decide +kernel
def t623 : RowTree := .n ⟨3294101443,9,[],341⟩ t624 t625
theorem t623ok : t623.valid = true := by
  change (_ && t624.valid && t625.valid) = true
  rw [t624ok,t625ok]
  decide +kernel
def t619 : RowTree := .n ⟨3188209369,3,[],6629⟩ t620 t623
theorem t619ok : t619.valid = true := by
  change (_ && t620.valid && t623.valid) = true
  rw [t620ok,t623ok]
  decide +kernel
def t611 : RowTree := .n ⟨3054239171,9,[],0⟩ t612 t619
theorem t611ok : t611.valid = true := by
  change (_ && t612.valid && t619.valid) = true
  rw [t612ok,t619ok]
  decide +kernel
def t629 : RowTree := (.n ⟨3394317697,3,[],0⟩ (.n ⟨3380609011,2,[],0⟩ (.n ⟨3376776013,2,[],0⟩ (.n ⟨3362200867,2,[],0⟩ (.n ⟨3362008991,8,[860674301695],0⟩ .x .x) (.n ⟨3366501757,1,[],1259⟩ .x .x)) (.n ⟨3380595283,4,[],28867⟩ (.n ⟨3379331071,12,[108138594268,432554377087],0⟩ .x .x) (.n ⟨3380608993,8,[],0⟩ .x .x))) (.n ⟨3388481287,8,[],5091⟩ (.n ⟨3388067903,1,[],0⟩ (.n ⟨3387818683,1,[],0⟩ .x .x) (.n ⟨3388468193,2,[],45139⟩ .x .x)) (.n ⟨3393086497,6,[],6442336599⟩ (.n ⟨3393079819,3,[],0⟩ .x .x) .x))) (.n ⟨3415713901,7,[],0⟩ (.n ⟨3414491491,3,[],633⟩ (.n ⟨3410526377,2,[],0⟩ (.n ⟨3405182083,6,[],0⟩ .x .x) (.n ⟨3414461761,14,[],24943⟩ .x .x)) (.n ⟨3415709977,10,[],8304214365⟩ (.n ⟨3414695747,8,[54635131948],241⟩ .x .x) .x)) (.n ⟨3416745643,1,[],0⟩ (.n ⟨3416126051,3,[],0⟩ (.n ⟨3416124359,3,[],0⟩ .x .x) (.n ⟨3416127871,9,[],89538891⟩ .x .x)) (.n ⟨3416749453,7,[1749375719934],0⟩ (.n ⟨3416746169,3,[],0⟩ .x .x) .x))))
theorem t629ok : t629.valid = true := by decide +kernel
def t630 : RowTree := (.n ⟨3451979203,1,[],0⟩ (.n ⟨3439792429,1,[],0⟩ (.n ⟨3428948431,2,[],222933⟩ (.n ⟨3428673991,3,[],0⟩ (.n ⟨3426719407,7,[438620084095],0⟩ .x .x) (.n ⟨3428908927,7,[438900342655],6225⟩ .x .x)) (.n ⟨3429105661,10,[7022808393727],3240029⟩ (.n ⟨3429079399,8,[],0⟩ .x .x) .x)) (.n ⟨3443023489,4,[110176751644],1901⟩ (.n ⟨3441583489,1,[27532667908],0⟩ (.n ⟨3439834453,8,[],3667⟩ .x .x) (.n ⟨3441585011,6,[],505104487⟩ .x .x)) (.n ⟨3451885033,15,[452445475045375],383⟩ (.n ⟨3443566549,2,[],0⟩ .x .x) .x))) (.n ⟨3464131273,4,[],0⟩ (.n ⟨3456079201,11,[],7422529⟩ (.n ⟨3455457283,8,[],0⟩ (.n ⟨3455409313,13,[28306713092094],637⟩ .x .x) (.n ⟨3455473561,8,[442300615804],387563⟩ .x .x)) (.n ⟨3461339473,8,[110762863135],0⟩ (.n ⟨3461191897,1,[],0⟩ .x .x) .x)) (.n ⟨3472990921,2,[27783927364],0⟩ (.n ⟨3469437889,2,[],349⟩ (.n ⟨3469330561,7,[444074311807],125771⟩ .x .x) (.n ⟨3470449301,6,[],715156831⟩ .x .x)) (.n ⟨3482006053,4,[],0⟩ (.n ⟨3478175053,7,[],0⟩ .x .x) .x))))
theorem t630ok : t630.valid = true := by decide +kernel
def t628 : RowTree := .n ⟨3424818881,1,[],0⟩ t629 t630
theorem t628ok : t628.valid = true := by
  change (_ && t629.valid && t630.valid) = true
  rw [t629ok,t630ok]
  decide +kernel
def t632 : RowTree := (.n ⟨3503753821,6,[],404702691⟩ (.n ⟨3499894921,6,[447986549884],0⟩ (.n ⟨3489634303,17,[],502246080349⟩ (.n ⟨3487133059,6,[],359⟩ (.n ⟨3485621449,1,[],349⟩ .x .x) (.n ⟨3489633463,12,[],0⟩ .x .x)) (.n ⟨3497347073,2,[55957553167],0⟩ (.n ⟨3489654271,17,[446675746687,28587247788028,1829583858434044],62633746142117178327⟩ .x .x) (.n ⟨3497964641,7,[],1901⟩ .x .x))) (.n ⟨3500631751,3,[],603⟩ (.n ⟨3500544559,2,[],0⟩ (.n ⟨3500223617,5,[],0⟩ .x .x) (.n ⟨3500544601,7,[],0⟩ .x .x)) (.n ⟨3500664299,5,[],78319⟩ (.n ⟨3500632063,12,[],0⟩ .x .x) .x))) (.n ⟨3526787029,11,[],129024879⟩ (.n ⟨3524148007,8,[],0⟩ (.n ⟨3505355041,3,[28042840327],634475⟩ (.n ⟨3503753863,8,[],0⟩ .x .x) (.n ⟨3506009503,8,[],0⟩ .x .x)) (.n ⟨3526782967,7,[],26865⟩ (.n ⟨3526588927,16,[],0⟩ .x .x) .x)) (.n ⟨3528856417,3,[],41051⟩ (.n ⟨3527946871,8,[],2127⟩ (.n ⟨3527751949,8,[],582385⟩ .x .x) (.n ⟨3528630103,3,[],0⟩ .x .x)) (.n ⟨3533539729,6,[452293085310],1139⟩ (.n ⟨3530609143,6,[],341⟩ .x .x) .x))))
theorem t632ok : t632.valid = true := by decide +kernel
def t633 : RowTree := (.n ⟨3579915859,1,[28639326868],0⟩ (.n ⟨3558407431,9,[455476151167],3198249173⟩ (.n ⟨3556376533,11,[113804049055],2403⟩ (.n ⟨3552293809,2,[],1381⟩ (.n ⟨3550762981,8,[28406103844],3388665⟩ .x .x) (.n ⟨3554811053,1,[],0⟩ .x .x)) (.n ⟨3556412809,8,[],453⟩ (.n ⟨3556399009,11,[],6320505061⟩ .x .x) .x)) (.n ⟨3562002481,7,[28496019847],1773⟩ (.n ⟨3560930767,1,[28487446135],0⟩ (.n ⟨3558637567,8,[28469100534],0⟩ .x .x) (.n ⟨3561481591,2,[],0⟩ .x .x)) (.n ⟨3572564141,3,[],0⟩ (.n ⟨3562011253,3,[],3963⟩ .x .x) .x))) (.n ⟨3613546897,1,[],79101⟩ (.n ⟨3601510279,6,[115248328927],778152001⟩ (.n ⟨3595907977,1,[],0⟩ (.n ⟨3584945923,3,[],42091⟩ .x .x) (.n ⟨3596552209,2,[],0⟩ .x .x)) (.n ⟨3613497331,1,[],0⟩ (.n ⟨3602169469,6,[],0⟩ .x .x) .x)) (.n ⟨3624402913,2,[],0⟩ (.n ⟨3620944193,1,[],0⟩ (.n ⟨3619385677,2,[],0⟩ .x .x) (.n ⟨3620944927,14,[118651123367934],507⟩ .x .x)) (.n ⟨3632063221,7,[],506814157⟩ (.n ⟨3626494271,1,[],0⟩ .x .x) .x))))
theorem t633ok : t633.valid = true := by decide +kernel
def t631 : RowTree := .n ⟨3544446847,6,[453689196415],0⟩ t632 t633
theorem t631ok : t631.valid = true := by
  change (_ && t632.valid && t633.valid) = true
  rw [t632ok,t633ok]
  decide +kernel
def t627 : RowTree := .n ⟨3483630473,2,[],0⟩ t628 t631
theorem t627ok : t627.valid = true := by
  change (_ && t628.valid && t631.valid) = true
  rw [t628ok,t631ok]
  decide +kernel
def t636 : RowTree := (.n ⟨3712061791,9,[118785977308],50119253⟩ (.n ⟨3697178257,1,[],44787⟩ (.n ⟨3682378093,2,[],0⟩ (.n ⟨3659755873,3,[],0⟩ (.n ⟨3633441157,5,[465080468095],721⟩ .x .x) (.n ⟨3659982943,7,[],0⟩ .x .x)) (.n ⟨3687156853,3,[],255⟩ (.n ⟨3682669213,3,[],2641⟩ .x .x) (.n ⟨3691322801,6,[944978637055],0⟩ .x .x))) (.n ⟨3704704511,4,[],0⟩ (.n ⟨3699214303,12,[1893997723135,30303963570174],0⟩ (.n ⟨3697466791,3,[],0⟩ .x .x) (.n ⟨3703631531,1,[],0⟩ .x .x)) (.n ⟨3709992961,8,[29679943687],1871⟩ (.n ⟨3709330021,3,[],0⟩ .x .x) .x))) (.n ⟨3741311809,14,[478887911550],450282049⟩ (.n ⟨3738714583,1,[],0⟩ (.n ⟨3738520963,1,[],0⟩ (.n ⟨3733454729,7,[],0⟩ .x .x) (.n ⟨3738707153,3,[59819314444],0⟩ .x .x)) (.n ⟨3739806563,1,[],0⟩ (.n ⟨3738760219,24,[478561308030,7656980928510,30627923714044,490046779424767],183654066224239⟩ .x .x) .x)) (.n ⟨3756116779,8,[120195736927],0⟩ (.n ⟨3744464887,9,[],0⟩ (.n ⟨3744454183,9,[],0⟩ .x .x) (.n ⟨3750222961,2,[30001783687],0⟩ .x .x)) (.n ⟨3768338941,8,[],4187147619⟩ (.n ⟨3756167647,5,[],0⟩ .x .x) .x))))
theorem t636ok : t636.valid = true := by decide +kernel
def t637 : RowTree := (.n ⟨3893361137,10,[],3833⟩ (.n ⟨3822635939,7,[],0⟩ (.n ⟨3776085473,10,[],1063822115159⟩ (.n ⟨3771322531,2,[],0⟩ (.n ⟨3769308157,8,[30154465255],0⟩ .x .x) (.n ⟨3773817413,2,[],0⟩ .x .x)) (.n ⟨3810418669,9,[487733589628],353261⟩ (.n ⟨3798278851,2,[],5365⟩ .x .x) .x)) (.n ⟨3854860241,7,[],0⟩ (.n ⟨3825205247,4,[],1608573289⟩ (.n ⟨3824552041,6,[],341⟩ .x .x) (.n ⟨3826176611,2,[],0⟩ .x .x)) (.n ⟨3893051431,8,[],2020656509⟩ (.n ⟨3887538097,7,[],0⟩ .x .x) .x))) (.n ⟨3954708577,4,[],0⟩ (.n ⟨3935078617,5,[31480628935,503690062975],0⟩ (.n ⟨3925991767,10,[],4041⟩ (.n ⟨3923707591,9,[],109177⟩ .x .x) (.n ⟨3928482491,10,[1005691517694],7422311⟩ .x .x)) (.n ⟨3935856493,13,[125947407775],0⟩ (.n ⟨3935123683,7,[],0⟩ .x .x) .x)) (.n ⟨3966063487,9,[507656126335],0⟩ (.n ⟨3960951217,1,[],0⟩ (.n ⟨3959392709,4,[],0⟩ .x .x) (.n ⟨3966062689,8,[],80453⟩ .x .x)) (.n ⟨4026446023,6,[128846272735],0⟩ (.n ⟨4003731223,1,[],0⟩ .x .x) .x))))
theorem t637ok : t637.valid = true := by decide +kernel
def t635 : RowTree := .n ⟨3769249711,9,[30153997684],1501⟩ t636 t637
theorem t635ok : t635.valid = true := by
  change (_ && t636.valid && t637.valid) = true
  rw [t636ok,t637ok]
  decide +kernel
def t639 : RowTree := (.n ⟨4085219953,9,[130727038494],472131⟩ (.n ⟨4061140087,7,[],0⟩ (.n ⟨4059414193,4,[],3397⟩ (.n ⟨4058101459,2,[],0⟩ (.n ⟨4027373137,13,[],355⟩ .x .x) (.n ⟨4058315119,3,[],371⟩ .x .x)) (.n ⟨4059577351,13,[],973⟩ (.n ⟨4059414823,10,[129901274335],0⟩ .x .x) (.n ⟨4060915363,4,[],0⟩ .x .x))) (.n ⟨4067118739,5,[],5850449379⟩ (.n ⟨4061658373,9,[],0⟩ (.n ⟨4061651389,9,[2079565511164],15902179864348443215⟩ .x .x) (.n ⟨4061659009,20,[],160455⟩ .x .x)) (.n ⟨4084987903,14,[33464220901375],0⟩ (.n ⟨4084475713,7,[],2119⟩ .x .x) .x))) (.n ⟨4093140991,8,[],63627512289⟩ (.n ⟨4091038243,7,[130913223774],0⟩ (.n ⟨4090773793,7,[2094476182014],0⟩ (.n ⟨4090766377,9,[523618096254],715⟩ .x .x) (.n ⟨4090777987,4,[],0⟩ .x .x)) (.n ⟨4093132801,10,[],2896295771⟩ (.n ⟨4091543551,9,[523717574524],767217⟩ .x .x) .x)) (.n ⟨4098644521,8,[131156624671],112237⟩ (.n ⟨4093609411,14,[32748875284],402605633421964162298597⟩ (.n ⟨4093478401,13,[32747827207,8383443765247],844749⟩ .x .x) (.n ⟨4095724543,9,[],0⟩ .x .x)) (.n ⟨4101754907,2,[65628078508],0⟩ (.n ⟨4101252481,2,[],0⟩ .x .x) .x))))
theorem t639ok : t639.valid = true := by decide +kernel
def t640 : RowTree := (.n ⟨4136627911,1,[33093023287],0⟩ (.n ⟨4126683103,11,[],0⟩ (.n ⟨4106010217,2,[],0⟩ (.n ⟨4104859163,1,[],0⟩ (.n ⟨4103388931,7,[],32689357⟩ .x .x) (.n ⟨4104968353,5,[],0⟩ .x .x)) (.n ⟨4126679071,9,[132053730271,528214921087],0⟩ (.n ⟨4109830063,2,[],0⟩ .x .x) .x)) (.n ⟨4128231901,9,[],7445055319669⟩ (.n ⟨4128178687,7,[],2149⟩ (.n ⟨4127735839,10,[],341⟩ .x .x) (.n ⟨4128227329,1,[],0⟩ .x .x)) (.n ⟨4136081407,5,[],107997⟩ (.n ⟨4128235711,5,[],467⟩ .x .x) .x))) (.n ⟨4159168771,18,[133093400668,2129494410751],1913⟩ (.n ⟨4156023049,10,[33248184390],12867748075⟩ (.n ⟨4143964201,1,[33151713607],0⟩ (.n ⟨4136916733,8,[],0⟩ .x .x) (.n ⟨4155499867,12,[531903982975],59115⟩ .x .x)) (.n ⟨4158645193,18,[],7584345⟩ (.n ⟨4156522561,5,[133008721948],237⟩ .x .x) .x)) (.n ⟨4160217091,5,[],6415264965⟩ (.n ⟨4159689091,9,[532440203644],9910763749⟩ (.n ⟨4159668223,10,[],0⟩ .x .x) (.n ⟨4159700983,15,[],366391439333⟩ .x .x)) (.n ⟨4160741383,10,[],0⟩ (.n ⟨4160716831,10,[],229⟩ .x .x) .x))))
theorem t640ok : t640.valid = true := by decide +kernel
def t638 : RowTree := .n ⟨4103035087,1,[],0⟩ t639 t640
theorem t638ok : t638.valid = true := by
  change (_ && t639.valid && t640.valid) = true
  rw [t639ok,t640ok]
  decide +kernel
def t634 : RowTree := .n ⟨4026974443,4,[],146887⟩ t635 t638
theorem t634ok : t634.valid = true := by
  change (_ && t635.valid && t638.valid) = true
  rw [t635ok,t638ok]
  decide +kernel
def t626 : RowTree := .n ⟨3633424147,2,[],229⟩ t627 t634
theorem t626ok : t626.valid = true := by
  change (_ && t627.valid && t634.valid) = true
  rw [t627ok,t634ok]
  decide +kernel
def t610 : RowTree := .n ⟨3352926733,10,[],0⟩ t611 t626
theorem t610ok : t610.valid = true := by
  change (_ && t611.valid && t626.valid) = true
  rw [t611ok,t626ok]
  decide +kernel
def t578 : RowTree := .n ⟨2635487329,2,[],0⟩ t579 t610
theorem t578ok : t578.valid = true := by
  change (_ && t579.valid && t610.valid) = true
  rw [t579ok,t610ok]
  decide +kernel
def t514 : RowTree := .n ⟨1741349443,5,[],0⟩ t515 t578
theorem t514ok : t514.valid = true := by
  change (_ && t515.valid && t578.valid) = true
  rw [t515ok,t578ok]
  decide +kernel
def t647 : RowTree := (.n ⟨4228877623,1,[],0⟩ (.n ⟨4205226667,7,[],229⟩ (.n ⟨4177508023,3,[],0⟩ (.n ⟨4174877023,8,[2137537035775],0⟩ (.n ⟨4174581133,1,[],0⟩ .x .x) (.n ⟨4177492211,2,[],0⟩ .x .x)) (.n ⟨4204462127,4,[269085576127],0⟩ (.n ⟨4200802687,8,[537702743935],0⟩ .x .x) (.n ⟨4204463537,5,[],1619⟩ .x .x))) (.n ⟨4223711689,2,[33789693511],0⟩ (.n ⟨4205232127,4,[],0⟩ (.n ⟨4205230087,13,[33641840695,8612311218175],0⟩ .x .x) (.n ⟨4210400857,2,[],879⟩ .x .x)) (.n ⟨4225861897,8,[],8110547⟩ (.n ⟨4225204231,9,[],66797909⟩ .x .x) .x))) (.n ⟨4232003497,8,[],0⟩ (.n ⟨4231418893,1,[],0⟩ (.n ⟨4230109363,2,[],0⟩ (.n ⟨4229086321,13,[8661168785407,34644675141631],11529039791833⟩ .x .x) (.n ⟨4231228681,7,[33849829447,2166389084668],159607⟩ .x .x)) (.n ⟨4231499401,5,[33851995207],383⟩ (.n ⟨4231482643,2,[],0⟩ .x .x) .x)) (.n ⟨4233322369,2,[],26747⟩ (.n ⟨4232782237,10,[],3265⟩ (.n ⟨4232481247,6,[],0⟩ .x .x) (.n ⟨4233194401,2,[],0⟩ .x .x)) (.n ⟨4234074463,6,[],383⟩ (.n ⟨4233322483,7,[],3059⟩ .x .x) .x))))
theorem t647ok : t647.valid = true := by decide +kernel
def t648 : RowTree := (.n ⟨4264919269,3,[],5831⟩ (.n ⟨4258853113,3,[],406493⟩ (.n ⟨4238967211,2,[],0⟩ (.n ⟨4237810601,8,[1084879513855],0⟩ (.n ⟨4237568641,10,[8678540576767],145407⟩ .x .x) (.n ⟨4237820753,7,[],36750789⟩ .x .x)) (.n ⟨4241297461,1,[],0⟩ (.n ⟨4241293397,2,[],0⟩ .x .x) (.n ⟨4241311547,2,[],0⟩ .x .x))) (.n ⟨4261412863,26,[],270401⟩ (.n ⟨4260888607,11,[],12502645⟩ (.n ⟨4260632449,9,[],15128228722202695⟩ .x .x) (.n ⟨4261379209,18,[34091033671,34909218480127],71297373777547557022771527⟩ .x .x)) (.n ⟨4264252777,4,[34114022214],0⟩ (.n ⟨4262174209,3,[],0⟩ .x .x) .x))) (.n ⟨4271544163,8,[],255⟩ (.n ⟨4266647593,3,[],0⟩ (.n ⟨4266623191,11,[546127768444,8738044295167],3197⟩ (.n ⟨4266622879,6,[],6111715⟩ .x .x) (.n ⟨4266643537,9,[],0⟩ .x .x)) (.n ⟨4266904969,2,[],7661⟩ (.n ⟨4266655717,9,[],1038148693⟩ .x .x) .x)) (.n ⟨4274710187,2,[],0⟩ (.n ⟨4272336769,1,[],4329⟩ (.n ⟨4272320341,4,[],4555⟩ .x .x) (.n ⟨4274349103,6,[],0⟩ .x .x)) (.n ⟨4278262081,3,[],229⟩ (.n ⟨4276497289,1,[34211978311],0⟩ .x .x) .x))))
theorem t648ok : t648.valid = true := by decide +kernel
def t646 : RowTree := .n ⟨4236798221,6,[1084620344575],0⟩ t647 t648
theorem t646ok : t646.valid = true := by
  change (_ && t647.valid && t648.valid) = true
  rw [t647ok,t648ok]
  decide +kernel
def t650 : RowTree := (.n ⟨4311736031,8,[],229⟩ (.n ⟨4305969131,1,[],0⟩ (.n ⟨4294434817,16,[],525486951⟩ (.n ⟨4279942651,14,[],16433789⟩ (.n ⟨4278622507,9,[],453⟩ .x .x) (.n ⟨4294148101,13,[549650956924,140710644973564],6003387139455855⟩ .x .x)) (.n ⟨4305195007,10,[],57904454469⟩ (.n ⟨4302234347,1,[],0⟩ .x .x) (.n ⟨4305427073,1,[],0⟩ .x .x))) (.n ⟨4310683603,1,[],0⟩ (.n ⟨4309629061,5,[],10085235701⟩ (.n ⟨4307516317,2,[34460130534],0⟩ .x .x) (.n ⟨4310163427,3,[],0⟩ .x .x)) (.n ⟨4311528961,5,[],239866306282069⟩ (.n ⟨4311201793,9,[],0⟩ .x .x) .x))) (.n ⟨4336897787,2,[],0⟩ (.n ⟨4313904781,1,[],0⟩ (.n ⟨4311949183,8,[],763⟩ (.n ⟨4311744511,10,[551903297404],453⟩ .x .x) (.n ⟨4311965653,4,[],322409⟩ .x .x)) (.n ⟨4336374677,2,[],341⟩ (.n ⟨4314430069,7,[],13042263647⟩ .x .x) .x)) (.n ⟨4405553923,1,[],0⟩ (.n ⟨4378130933,5,[],484846935⟩ (.n ⟨4378125229,8,[],1332953325⟩ .x .x) (.n ⟨4405553273,4,[281955409468],0⟩ .x .x)) (.n ⟨4412001337,2,[],57593⟩ (.n ⟨4411734253,8,[],1015⟩ .x .x) .x))))
theorem t650ok : t650.valid = true := by decide +kernel
def t651 : RowTree := (.n ⟨4433701051,2,[35469608407],0⟩ (.n ⟨4425414187,8,[],597⟩ (.n ⟨4425283123,1,[],0⟩ (.n ⟨4414138091,1,[],0⟩ (.n ⟨4413291641,1,[],0⟩ .x .x) (.n ⟨4418513377,1,[],0⟩ .x .x)) (.n ⟨4425357799,6,[35402862388],0⟩ (.n ⟨4425308989,3,[35402471908,141609887644],0⟩ .x .x) .x)) (.n ⟨4433695513,2,[],0⟩ (.n ⟨4426427851,6,[35411422807],0⟩ (.n ⟨4426099969,2,[],0⟩ .x .x) (.n ⟨4426427911,9,[],42910762385773⟩ .x .x)) (.n ⟨4433700937,1,[],0⟩ (.n ⟨4433695561,2,[35469564487],0⟩ .x .x) .x))) (.n ⟨4541862529,1,[],0⟩ (.n ⟨4538175667,2,[],0⟩ (.n ⟨4466020183,3,[],27111⟩ (.n ⟨4460127829,9,[],0⟩ .x .x) (.n ⟨4538099059,9,[],1907⟩ .x .x)) (.n ⟨4540143163,2,[],0⟩ (.n ⟨4540079557,3,[],0⟩ .x .x) .x)) (.n ⟨4567664347,8,[36541314774],355⟩ (.n ⟨4563992563,5,[146047762014],0⟩ (.n ⟨4561702801,2,[36493622404],0⟩ .x .x) (.n ⟨4567662823,2,[],0⟩ .x .x)) (.n ⟨4601426743,4,[147245655774],0⟩ (.n ⟨4598397211,1,[],0⟩ .x .x) .x))))
theorem t651ok : t651.valid = true := by decide +kernel
def t649 : RowTree := .n ⟨4412065757,5,[282372208444],255⟩ t650 t651
theorem t649ok : t649.valid = true := by
  change (_ && t650.valid && t651.valid) = true
  rw [t650ok,t651ok]
  decide +kernel
def t645 : RowTree := .n ⟨4278621847,8,[],0⟩ t646 t649
theorem t645ok : t645.valid = true := by
  change (_ && t646.valid && t649.valid) = true
  rw [t646ok,t649ok]
  decide +kernel
def t654 : RowTree := (.n ⟨4649801089,1,[],0⟩ (.n ⟨4642732519,1,[],0⟩ (.n ⟨4622841529,4,[],57929⟩ (.n ⟨4603641577,4,[],507⟩ (.n ⟨4603606733,2,[],0⟩ .x .x) (.n ⟨4607020153,1,[],0⟩ .x .x)) (.n ⟨4637641291,2,[],0⟩ (.n ⟨4623086617,6,[],0⟩ .x .x) (.n ⟨4638471619,5,[],879⟩ .x .x))) (.n ⟨4643299327,9,[],0⟩ (.n ⟨4643298271,8,[2377368714748],359287⟩ (.n ⟨4643223979,6,[],235⟩ .x .x) (.n ⟨4643298301,17,[9509474920447,38037899681791],782658903⟩ .x .x)) (.n ⟨4644143017,12,[],406209⟩ (.n ⟨4643568001,15,[2377506816508],113521⟩ .x .x) .x))) (.n ⟨4687799401,13,[],55790567257⟩ (.n ⟨4658871067,1,[],0⟩ (.n ⟨4651746931,8,[],3025⟩ (.n ⟨4650923989,8,[],1162106716737⟩ .x .x) (.n ⟨4651748887,8,[],601⟩ .x .x)) (.n ⟨4666608439,6,[37332867510,597325880190],0⟩ (.n ⟨4659439327,9,[],989144983509⟩ .x .x) .x)) (.n ⟨4689231871,9,[],59475⟩ (.n ⟨4689195751,6,[],237⟩ (.n ⟨4687802089,14,[37502416708],97982792159⟩ .x .x) (.n ⟨4689231829,8,[37513854631],329⟩ .x .x)) (.n ⟨4714997809,7,[],0⟩ (.n ⟨4693369237,7,[],0⟩ .x .x) .x))))
theorem t654ok : t654.valid = true := by decide +kernel
def t655 : RowTree := (.n ⟨4796306257,1,[],0⟩ (.n ⟨4779217843,10,[],601⟩ (.n ⟨4751565631,11,[],2651⟩ (.n ⟨4751561701,6,[],0⟩ (.n ⟨4746370211,6,[],1239⟩ .x .x) (.n ⟨4751561803,11,[152049977695],206423⟩ .x .x)) (.n ⟨4752132733,10,[],46719⟩ (.n ⟨4752109043,1,[],0⟩ .x .x) .x)) (.n ⟨4793754601,1,[],869⟩ (.n ⟨4788832891,1,[],0⟩ (.n ⟨4781596801,7,[],416825829⟩ .x .x) (.n ⟨4788867847,1,[],0⟩ .x .x)) (.n ⟨4795717991,1,[],0⟩ (.n ⟨4795594291,6,[],0⟩ .x .x) .x))) (.n ⟨4853202337,8,[],1357⟩ (.n ⟨4805193931,3,[],0⟩ (.n ⟨4798245881,2,[],0⟩ (.n ⟨4796893411,5,[38375147287],0⟩ .x .x) (.n ⟨4798275583,7,[],597⟩ .x .x)) (.n ⟨4850447521,2,[],231⟩ (.n ⟨4829216617,1,[38633732934],0⟩ .x .x) .x)) (.n ⟨4860411901,6,[],0⟩ (.n ⟨4860052891,4,[],209867⟩ (.n ⟨4859783959,7,[],1285629543⟩ .x .x) (.n ⟨4860062161,8,[38880497287],0⟩ .x .x)) (.n ⟨4860664777,4,[],0⟩ (.n ⟨4860608503,16,[],775309513⟩ .x .x) .x))))
theorem t655ok : t655.valid = true := by decide +kernel
def t653 : RowTree := .n ⟨4745772713,7,[],27479⟩ t654 t655
theorem t653ok : t653.valid = true := by
  change (_ && t654.valid && t655.valid) = true
  rw [t654ok,t655ok]
  decide +kernel
def t657 : RowTree := (.n ⟨4923713761,1,[],0⟩ (.n ⟨4898937727,6,[],577⟩ (.n ⟨4897796803,1,[],0⟩ (.n ⟨4884633253,9,[156308264094],0⟩ (.n ⟨4875046927,3,[],449⟩ .x .x) (.n ⟨4890193801,5,[],7291⟩ .x .x)) (.n ⟨4898413441,8,[],3163999207⟩ (.n ⟨4898342047,9,[],0⟩ .x .x) (.n ⟨4898909623,6,[],97389⟩ .x .x))) (.n ⟨4920935113,1,[],0⟩ (.n ⟨4912549333,7,[],691854157⟩ (.n ⟨4912526303,2,[],0⟩ .x .x) (.n ⟨4920927337,1,[],0⟩ .x .x)) (.n ⟨4921510477,3,[],229⟩ (.n ⟨4920936961,1,[],0⟩ .x .x) .x))) (.n ⟨4960156867,1,[],0⟩ (.n ⟨4935288019,3,[157929216604],0⟩ (.n ⟨4927244527,9,[],6414385383⟩ (.n ⟨4927089961,7,[39416719684],3937589237⟩ .x .x) (.n ⟨4928662813,8,[],2647⟩ .x .x)) (.n ⟨4959658691,8,[],867⟩ (.n ⟨4953539623,1,[],0⟩ .x .x) .x)) (.n ⟨4960331543,2,[79365304684],0⟩ (.n ⟨4960256407,7,[39682051255],225999⟩ (.n ⟨4960256197,5,[],1525⟩ .x .x) (.n ⟨4960257523,2,[],0⟩ .x .x)) (.n ⟨4963139393,8,[],613⟩ (.n ⟨4962207407,6,[],16343884789⟩ .x .x) .x))))
theorem t657ok : t657.valid = true := by decide +kernel
def t658 : RowTree := (.n ⟨5000301793,2,[],0⟩ (.n ⟨4978774777,3,[],0⟩ (.n ⟨4964029687,7,[],5501⟩ (.n ⟨4963387577,1,[],0⟩ (.n ⟨4963387013,1,[],0⟩ .x .x) (.n ⟨4963387621,6,[39707100967],0⟩ .x .x)) (.n ⟨4978206131,1,[],0⟩ (.n ⟨4966041727,8,[],237⟩ .x .x) .x)) (.n ⟨4988120419,6,[],48205⟩ (.n ⟨4987214689,5,[],0⟩ (.n ⟨4984413943,2,[],0⟩ .x .x) (.n ⟨4988113729,8,[],4165⟩ .x .x)) (.n ⟨5000283721,3,[160009079068],0⟩ (.n ⟨4994859007,7,[],0⟩ .x .x) .x))) (.n ⟨5026460707,10,[],0⟩ (.n ⟨5003350969,1,[],0⟩ (.n ⟨5003116483,13,[2561595639295,40985530228734],0⟩ (.n ⟨5002675273,1,[],0⟩ .x .x) (.n ⟨5003116543,20,[],556361⟩ .x .x)) (.n ⟨5014992167,1,[],0⟩ (.n ⟨5010710959,1,[],0⟩ .x .x) .x)) (.n ⟨5030541839,1,[],0⟩ (.n ⟨5027388043,1,[],0⟩ (.n ⟨5026755169,2,[],0⟩ .x .x) (.n ⟨5027397589,10,[],484516587⟩ .x .x)) (.n ⟨5042694583,1,[],0⟩ (.n ⟨5041160191,8,[],591⟩ .x .x) .x))))
theorem t658ok : t658.valid = true := by decide +kernel
def t656 : RowTree := .n ⟨4963384579,1,[],0⟩ t657 t658
theorem t656ok : t656.valid = true := by
  change (_ && t657.valid && t658.valid) = true
  rw [t657ok,t658ok]
  decide +kernel
def t652 : RowTree := .n ⟨4860673921,6,[],12403037⟩ t653 t656
theorem t652ok : t652.valid = true := by
  change (_ && t653.valid && t656.valid) = true
  rw [t653ok,t656ok]
  decide +kernel
def t644 : RowTree := .n ⟨4602264481,9,[589089853567],7955858525⟩ t645 t652
theorem t644ok : t644.valid = true := by
  change (_ && t645.valid && t652.valid) = true
  rw [t645ok,t652ok]
  decide +kernel
def t662 : RowTree := (.n ⟨5083850809,9,[40670806468,10411726456828],0⟩ (.n ⟨5063352397,7,[],633⟩ (.n ⟨5047943167,11,[646136725374],0⟩ (.n ⟨5045092291,9,[645771813244],258505⟩ (.n ⟨5045091721,1,[],0⟩ .x .x) (.n ⟨5047002481,1,[],0⟩ .x .x)) (.n ⟨5050165303,8,[2585684635135],0⟩ (.n ⟨5050165297,9,[],0⟩ .x .x) (.n ⟨5060427649,10,[647734739068],783213⟩ .x .x))) (.n ⟨5066679217,10,[],193529⟩ (.n ⟨5065656163,2,[],0⟩ (.n ⟨5063931679,1,[40511453428],0⟩ .x .x) (.n ⟨5065791337,1,[],1099⟩ .x .x)) (.n ⟨5083568081,8,[1301393428734],48893⟩ (.n ⟨5070156031,6,[],0⟩ .x .x) .x))) (.n ⟨5099583001,1,[],0⟩ (.n ⟨5087062417,8,[],106873063⟩ (.n ⟨5085390349,3,[],0⟩ (.n ⟨5083853311,7,[],1913⟩ .x .x) (.n ⟨5087040583,7,[],14401885⟩ .x .x)) (.n ⟨5091590143,9,[],5390937⟩ (.n ⟨5087650723,10,[],0⟩ .x .x) .x)) (.n ⟨5124943531,1,[],0⟩ (.n ⟨5124805633,2,[],0⟩ (.n ⟨5099621887,7,[],383⟩ .x .x) (.n ⟨5124808889,8,[5247804302335],0⟩ .x .x)) (.n ⟨5125432831,10,[],719368145⟩ (.n ⟨5125429711,5,[],715⟩ .x .x) .x))))
theorem t662ok : t662.valid = true := by decide +kernel
def t663 : RowTree := (.n ⟨5174154739,6,[],0⟩ (.n ⟨5163926113,9,[],129137⟩ (.n ⟨5139499627,3,[],0⟩ (.n ⟨5130745297,5,[],731⟩ (.n ⟨5126524411,1,[],24809⟩ .x .x) (.n ⟨5139492499,3,[],241⟩ .x .x)) (.n ⟨5141547883,1,[],0⟩ (.n ⟨5140119549,4,[164483825567],30927⟩ .x .x) (.n ⟨5158043041,8,[],31248859⟩ .x .x))) (.n ⟨5166533593,8,[165329074974],0⟩ (.n ⟨5164122433,2,[],0⟩ (.n ⟨5164095583,2,[],0⟩ .x .x) (.n ⟨5166526963,18,[677187022094334],5425607⟩ .x .x)) (.n ⟨5170659121,15,[661844367487],4230808805053616507350465⟩ (.n ⟨5170659019,1,[],1529⟩ .x .x) .x))) (.n ⟨5206274753,4,[],0⟩ (.n ⟨5182035511,7,[2653202181628],5853⟩ (.n ⟨5178768743,1,[],0⟩ (.n ⟨5177697713,1,[],0⟩ .x .x) (.n ⟨5179966009,9,[663035649151,2652142596607],0⟩ .x .x)) (.n ⟨5204094967,15,[666124155774,170527783878655],1511⟩ (.n ⟨5188487041,6,[41507896324],1004566741⟩ .x .x) .x)) (.n ⟨5222930239,2,[],0⟩ (.n ⟨5207902081,10,[],737⟩ (.n ⟨5206562959,7,[2665760235004],3852911⟩ .x .x) (.n ⟨5210203321,5,[],41843⟩ .x .x)) (.n ⟨5223579169,3,[],0⟩ (.n ⟨5223564601,4,[41788516807],336489⟩ .x .x) .x))))
theorem t663ok : t663.valid = true := by decide +kernel
def t661 : RowTree := .n ⟨5125439441,11,[82007031055],0⟩ t662 t663
theorem t661ok : t661.valid = true := by
  change (_ && t662.valid && t663.valid) = true
  rw [t662ok,t663ok]
  decide +kernel
def t665 : RowTree := (.n ⟨5251258591,8,[672161099647],0⟩ (.n ⟨5234113477,8,[],287969⟩ (.n ⟨5228714251,3,[],0⟩ (.n ⟨5228056033,3,[],0⟩ (.n ⟨5226758143,7,[],4271975137⟩ .x .x) (.n ⟨5228605189,6,[167315366047],0⟩ .x .x)) (.n ⟨5231704091,3,[],0⟩ (.n ⟨5229495293,1,[],0⟩ .x .x) (.n ⟨5231900993,2,[],497⟩ .x .x))) (.n ⟨5250627583,6,[],2255⟩ (.n ⟨5248523179,11,[671810966908,42995901882367],1755⟩ (.n ⟨5248248553,6,[],127083⟩ .x .x) (.n ⟨5248876543,9,[2687424790015],0⟩ .x .x)) (.n ⟨5251258279,10,[],1097⟩ (.n ⟨5251097473,3,[],1259⟩ .x .x) .x))) (.n ⟨5301559729,4,[],0⟩ (.n ⟨5267081059,2,[],763⟩ (.n ⟨5260181503,8,[],0⟩ (.n ⟨5259218257,1,[],0⟩ .x .x) (.n ⟨5266982179,10,[674173718911],470365⟩ .x .x)) (.n ⟨5301065857,6,[],0⟩ (.n ⟨5268004219,3,[],2078433907⟩ .x .x) .x)) (.n ⟨5317960393,10,[],0⟩ (.n ⟨5316233683,1,[],0⟩ (.n ⟨5301590143,8,[],27107⟩ .x .x) (.n ⟨5317304767,6,[],489⟩ .x .x)) (.n ⟨5319490171,1,[],0⟩ (.n ⟨5318533937,8,[85096542990],5449234549599347⟩ .x .x) .x))))
theorem t665ok : t665.valid = true := by decide +kernel
def t666 : RowTree := (.n ⟨5491958083,14,[],999⟩ (.n ⟨5453324129,1,[],0⟩ (.n ⟨5446669849,7,[2788694962687],47926649⟩ (.n ⟨5367771169,1,[],0⟩ (.n ⟨5361353749,7,[2745013119484],390133⟩ .x .x) (.n ⟨5410733273,1,[],0⟩ .x .x)) (.n ⟨5452132351,6,[697872940927],0⟩ (.n ⟨5451027151,3,[],47817⟩ .x .x) .x)) (.n ⟨5456862847,8,[],0⟩ (.n ⟨5453344537,7,[],0⟩ (.n ⟨5453336339,1,[],0⟩ .x .x) (.n ⟨5456862721,6,[],1210084435⟩ .x .x)) (.n ⟨5488535179,6,[],92025⟩ (.n ⟨5461404331,2,[43691234647],0⟩ .x .x) .x))) (.n ⟨5500818559,7,[176026193887],3416309197⟩ (.n ⟨5498823223,10,[],13910613⟩ (.n ⟨5497648297,8,[43981186374],0⟩ (.n ⟨5495020603,6,[],0⟩ .x .x) (.n ⟨5497989589,2,[],7255⟩ .x .x)) (.n ⟨5500152961,6,[],3023⟩ (.n ⟨5499830143,12,[],192879⟩ .x .x) .x)) (.n ⟨5544222973,10,[],637⟩ (.n ⟨5540721631,8,[177303092190],59735⟩ (.n ⟨5511779743,10,[],0⟩ .x .x) (.n ⟨5541028489,8,[44328227911],2021⟩ .x .x)) (.n ⟨5582060017,1,[],0⟩ (.n ⟨5579595713,4,[357094125630],0⟩ .x .x) .x))))
theorem t666ok : t666.valid = true := by decide +kernel
def t664 : RowTree := .n ⟨5321615617,2,[42572924935],0⟩ t665 t666
theorem t664ok : t664.valid = true := by
  change (_ && t665.valid && t666.valid) = true
  rw [t665ok,t666ok]
  decide +kernel
def t660 : RowTree := .n ⟨5226718267,2,[],373⟩ t661 t664
theorem t660ok : t660.valid = true := by
  change (_ && t661.valid && t664.valid) = true
  rw [t661ok,t664ok]
  decide +kernel
def t669 : RowTree := (.n ⟨5670612001,2,[45364896007],0⟩ (.n ⟨5628739853,4,[],0⟩ (.n ⟨5585368351,9,[],27093⟩ (.n ⟨5584781213,7,[1429703990524],5359⟩ (.n ⟨5583644041,10,[178676609311,11435302995964],737⟩ .x .x) (.n ⟨5584946827,1,[],28115⟩ .x .x)) (.n ⟨5590573321,3,[],0⟩ (.n ⟨5587872769,11,[],5481⟩ .x .x) (.n ⟨5592290761,10,[715813217404,2863252869631],0⟩ .x .x))) (.n ⟨5658708547,2,[45269668374],0⟩ (.n ⟨5628755231,1,[],0⟩ (.n ⟨5628744703,8,[],1867⟩ .x .x) (.n ⟨5657072003,1,[],0⟩ .x .x)) (.n ⟨5669897717,2,[],373⟩ (.n ⟨5668716187,4,[],0⟩ .x .x) .x))) (.n ⟨5688472621,13,[],445516628205⟩ (.n ⟨5684210377,1,[45473683015],0⟩ (.n ⟨5675922841,7,[726518123644,2906072494590],0⟩ (.n ⟨5675523583,9,[],3853637⟩ .x .x) (.n ⟨5676291797,7,[90820668748],225615⟩ .x .x)) (.n ⟨5687396677,5,[],63353⟩ (.n ⟨5686054903,8,[],274295⟩ .x .x) .x)) (.n ⟨5718079763,1,[],0⟩ (.n ⟨5696315221,1,[45570521764],0⟩ (.n ⟨5688522151,5,[],75383127⟩ .x .x) (.n ⟨5714542591,10,[],114100294608583129⟩ .x .x)) (.n ⟨5721014287,9,[45768114295],0⟩ (.n ⟨5720324011,13,[183050368348,732201473407],3183⟩ .x .x) .x))))
theorem t669ok : t669.valid = true := by decide +kernel
def t670 : RowTree := (.n ⟨5732586889,4,[45860695108],0⟩ (.n ⟨5725653691,5,[],1052655845⟩ (.n ⟨5725566337,8,[732872491135],0⟩ (.n ⟨5724534271,2,[],0⟩ (.n ⟨5723516419,9,[2930440406524,11721761626110],6666940271⟩ .x .x) (.n ⟨5725227007,14,[11725264910334],331⟩ .x .x)) (.n ⟨5725574401,7,[45804595204],195533⟩ (.n ⟨5725569067,2,[],0⟩ .x .x) .x)) (.n ⟨5729987731,7,[2933753718271],27107⟩ (.n ⟨5727582361,1,[],0⟩ (.n ⟨5726257153,6,[],0⟩ .x .x) (.n ⟨5729985241,8,[],467⟩ .x .x)) (.n ⟨5730907753,2,[],0⟩ (.n ⟨5729987743,18,[],2355130877⟩ .x .x) .x))) (.n ⟨5782883167,1,[],0⟩ (.n ⟨5769603841,18,[47264594665471],25327⟩ (.n ⟨5733314899,6,[],1217⟩ (.n ⟨5732586967,13,[],3785211⟩ .x .x) (.n ⟨5733318643,2,[],0⟩ .x .x)) (.n ⟨5770297219,17,[],1256431267905⟩ (.n ⟨5769609343,14,[],0⟩ .x .x) .x)) (.n ⟨5859425797,6,[46875406374],24901⟩ (.n ⟨5858719031,7,[],96213⟩ (.n ⟨5788270513,1,[],0⟩ .x .x) (.n ⟨5858721709,5,[],0⟩ .x .x)) (.n ⟨6009430481,5,[],0⟩ (.n ⟨5905534877,8,[],63102763373⟩ .x .x) .x))))
theorem t670ok : t670.valid = true := by decide +kernel
def t668 : RowTree := .n ⟨5721019403,1,[],0⟩ t669 t670
theorem t668ok : t668.valid = true := by
  change (_ && t669.valid && t670.valid) = true
  rw [t669ok,t670ok]
  decide +kernel
def t672 : RowTree := (.n ⟨6067563049,2,[],0⟩ (.n ⟨6060733507,9,[],691883257⟩ (.n ⟨6057263857,2,[],423251⟩ (.n ⟨6056748871,5,[],449⟩ (.n ⟨6016491017,1,[],0⟩ .x .x) (.n ⟨6057237187,8,[],25085⟩ .x .x)) (.n ⟨6057634537,1,[48461076295],0⟩ (.n ⟨6057627839,3,[],0⟩ .x .x) (.n ⟨6057844501,1,[],0⟩ .x .x))) (.n ⟨6063914009,1,[],0⟩ (.n ⟨6061059887,8,[387907832764,6206525324284],0⟩ (.n ⟨6060756931,7,[48486055447],19944005⟩ .x .x) (.n ⟨6061065809,8,[],4453⟩ .x .x)) (.n ⟨6066125297,13,[388232019007],404308209⟩ (.n ⟨6065790211,1,[48526321684],0⟩ .x .x) .x))) (.n ⟨6104931967,10,[],0⟩ (.n ⟨6104162569,8,[],869⟩ (.n ⟨6076352383,8,[],0⟩ (.n ⟨6072464989,3,[],1233⟩ .x .x) (.n ⟨6103052789,10,[6249526055935],0⟩ .x .x)) (.n ⟨6104893967,6,[],5594826973⟩ (.n ⟨6104189977,2,[],0⟩ .x .x) .x)) (.n ⟨6107672231,5,[],879⟩ (.n ⟨6105541003,7,[195377312094],255⟩ (.n ⟨6104938009,10,[],41069⟩ .x .x) (.n ⟨6107507521,10,[48860060167,3127043850748],63075⟩ .x .x)) (.n ⟨6108479297,10,[],0⟩ (.n ⟨6107698871,7,[],365⟩ .x .x) .x))))
theorem t672ok : t672.valid = true := by decide +kernel
def t673 : RowTree := (.n ⟨6212547289,5,[],63861⟩ (.n ⟨6117335137,1,[],0⟩ (.n ⟨6113433577,6,[782519497854],0⟩ (.n ⟨6110034871,2,[],0⟩ (.n ⟨6108790783,9,[],0⟩ .x .x) (.n ⟨6110084641,5,[],2641⟩ .x .x)) (.n ⟨6116354161,1,[48930833287],0⟩ (.n ⟨6113436943,7,[3130079714815],757⟩ .x .x) .x)) (.n ⟨6169180321,3,[49353442567],0⟩ (.n ⟨6120245377,5,[],14912889935⟩ (.n ⟨6117335557,5,[],0⟩ .x .x) (.n ⟨6136312513,6,[],0⟩ .x .x)) (.n ⟨6212546503,6,[198801488095],0⟩ (.n ⟨6169180513,2,[],0⟩ .x .x) .x))) (.n ⟨6258180143,8,[],32883071⟩ (.n ⟨6217736191,6,[],2255⟩ (.n ⟨6216890587,2,[],0⟩ (.n ⟨6214897903,1,[],0⟩ .x .x) (.n ⟨6216974431,5,[49735795447,795772727167],0⟩ .x .x)) (.n ⟨6249863929,9,[799982582910],349⟩ (.n ⟨6217743871,7,[],47530213⟩ .x .x) .x)) (.n ⟨6260855929,9,[12822232942588],131281667405⟩ (.n ⟨6259987177,2,[],0⟩ (.n ⟨6258932237,9,[100142915788],4165⟩ .x .x) (.n ⟨6260360929,6,[801326198908],349⟩ .x .x)) (.n ⟨6269628433,1,[],0⟩ (.n ⟨6261121597,5,[50088972774,801423564414],0⟩ .x .x) .x))))
theorem t673ok : t673.valid = true := by decide +kernel
def t671 : RowTree := .n ⟨6108782851,13,[],419234745245022308484821⟩ t672 t673
theorem t671ok : t671.valid = true := by
  change (_ && t672.valid && t673.valid) = true
  rw [t672ok,t673ok]
  decide +kernel
def t667 : RowTree := .n ⟨6012522611,1,[],0⟩ t668 t671
theorem t667ok : t667.valid = true := by
  change (_ && t668.valid && t671.valid) = true
  rw [t668ok,t671ok]
  decide +kernel
def t659 : RowTree := .n ⟨5582707103,1,[],0⟩ t660 t667
theorem t659ok : t659.valid = true := by
  change (_ && t660.valid && t667.valid) = true
  rw [t660ok,t667ok]
  decide +kernel
def t643 : RowTree := .n ⟨5045053861,7,[],90701⟩ t644 t659
theorem t643ok : t643.valid = true := by
  change (_ && t644.valid && t659.valid) = true
  rw [t644ok,t659ok]
  decide +kernel
def t678 : RowTree := (.n ⟨6367605121,6,[815053455487],0⟩ (.n ⟨6358026527,5,[],329⟩ (.n ⟨6326208577,7,[],27585⟩ (.n ⟨6299826583,8,[],112857⟩ (.n ⟨6298778011,13,[206398357864447],0⟩ .x .x) (.n ⟨6307454977,3,[50459639814],0⟩ .x .x)) (.n ⟨6326582831,1,[],0⟩ (.n ⟨6326552497,1,[],355⟩ .x .x) (.n ⟨6358026211,17,[203456838751,3255309420031],34126024724996293018960243⟩ .x .x))) (.n ⟨6364414547,8,[],1011⟩ (.n ⟨6364105273,6,[],0⟩ (.n ⟨6358778303,5,[],0⟩ .x .x) (.n ⟨6364107763,3,[],7409⟩ .x .x)) (.n ⟨6367413097,5,[50939304775],241⟩ (.n ⟨6364459327,15,[13034412701695],0⟩ .x .x) .x))) (.n ⟨6408845897,7,[],613⟩ (.n ⟨6375472771,5,[],2078323421⟩ (.n ⟨6368453227,13,[208681475342335],416894915⟩ (.n ⟨6367781279,1,[],0⟩ .x .x) (.n ⟨6375468961,8,[51003751687],2615257413⟩ .x .x)) (.n ⟨6407722817,1,[],0⟩ (.n ⟨6377559829,7,[],259021⟩ .x .x) .x)) (.n ⟨6417542017,7,[51340336135],1145⟩ (.n ⟨6416739391,6,[],49431787⟩ (.n ⟨6416617891,6,[],13910251⟩ .x .x) (.n ⟨6416989261,2,[],0⟩ .x .x)) (.n ⟨6417797167,9,[],278131⟩ (.n ⟨6417544087,12,[821445643134,13143130290174],891⟩ .x .x) .x))))
theorem t678ok : t678.valid = true := by decide +kernel
def t679 : RowTree := (.n ⟨6531178453,3,[],237⟩ (.n ⟨6425661089,1,[],0⟩ (.n ⟨6418589473,12,[],0⟩ (.n ⟨6418333183,17,[],0⟩ (.n ⟨6418315333,10,[],255⟩ .x .x) (.n ⟨6418333693,16,[3286186850815],0⟩ .x .x)) (.n ⟨6420658807,7,[],731⟩ (.n ⟨6420172567,13,[],1575006417⟩ .x .x) (.n ⟨6421299361,6,[51370394884],146267⟩ .x .x))) (.n ⟨6530336983,3,[208970783454],0⟩ (.n ⟨6440345761,10,[824364257407],3198313305⟩ (.n ⟨6440329381,2,[],26443⟩ .x .x) (.n ⟨6442450941,3,[],55623917⟩ .x .x)) (.n ⟨6530822401,4,[],49529073⟩ (.n ⟨6530381233,1,[],0⟩ .x .x) .x))) (.n ⟨6581754709,1,[],0⟩ (.n ⟨6580206793,8,[210566617374],0⟩ (.n ⟨6531487021,3,[],0⟩ (.n ⟨6531465601,1,[52251724807],0⟩ .x .x) (.n ⟨6580157413,2,[],0⟩ .x .x)) (.n ⟨6581374711,3,[],237⟩ (.n ⟨6580546213,2,[],0⟩ .x .x) .x)) (.n ⟨6583893409,8,[],1073365447⟩ (.n ⟨6582516691,2,[],0⟩ (.n ⟨6581869321,1,[],27727⟩ .x .x) (.n ⟨6582566911,9,[],0⟩ .x .x)) (.n ⟨6587960833,4,[],0⟩ (.n ⟨6587690113,9,[],0⟩ .x .x) .x))))
theorem t679ok : t679.valid = true := by decide +kernel
def t677 : RowTree := .n ⟨6417809407,12,[],5390659⟩ t678 t679
theorem t677ok : t677.valid = true := by
  change (_ && t678.valid && t679.valid) = true
  rw [t678ok,t679ok]
  decide +kernel
def t681 : RowTree := (.n ⟨6651347761,10,[13621960214527],7781⟩ (.n ⟨6638526463,13,[],0⟩ (.n ⟨6637686289,9,[212405961247],1740436972925⟩ (.n ⟨6635500891,1,[],290039⟩ (.n ⟨6600195979,7,[],1786276806495955436005⟩ .x .x) (.n ⟨6635724727,8,[],237⟩ .x .x)) (.n ⟨6638483521,2,[],0⟩ (.n ⟨6638352937,2,[],97109⟩ .x .x) (.n ⟨6638515663,7,[],383⟩ .x .x))) (.n ⟨6647496151,8,[53179969207,212719876828],42611⟩ (.n ⟨6644760673,1,[],0⟩ (.n ⟨6641784703,2,[],0⟩ .x .x) (.n ⟨6644760961,2,[],0⟩ .x .x)) (.n ⟨6651347707,9,[],0⟩ (.n ⟨6648758233,5,[],0⟩ .x .x) .x))) (.n ⟨6664498417,5,[],3919102301⟩ (.n ⟨6652165273,3,[],1145⟩ (.n ⟨6652147099,16,[3405899314684,871910224560127],534798703⟩ (.n ⟨6652115353,1,[],0⟩ .x .x) (.n ⟨6652152673,17,[212868885534],11842574471915⟩ .x .x)) (.n ⟨6664490491,4,[53315923924],0⟩ (.n ⟨6652166083,9,[212869314654],235⟩ .x .x) .x)) (.n ⟨6696179041,4,[],24901⟩ (.n ⟨6695382439,4,[],0⟩ (.n ⟨6695379349,2,[],637⟩ .x .x) (.n ⟨6695382541,10,[857008965247],41413⟩ .x .x)) (.n ⟨6704671003,7,[],2911⟩ (.n ⟨6701630107,3,[],0⟩ .x .x) .x))))
theorem t681ok : t681.valid = true := by decide +kernel
def t682 : RowTree := (.n ⟨6831044629,6,[],1513832927⟩ (.n ⟨6753539143,3,[],0⟩ (.n ⟨6722933341,1,[],0⟩ (.n ⟨6722113921,4,[],229⟩ (.n ⟨6721734157,1,[],0⟩ .x .x) (.n ⟨6722602069,1,[],0⟩ .x .x)) (.n ⟨6733156333,1,[],0⟩ (.n ⟨6731943733,8,[],60143⟩ .x .x) .x)) (.n ⟨6776961859,2,[],65485⟩ (.n ⟨6759514099,2,[],7767⟩ (.n ⟨6759462541,1,[],869⟩ .x .x) (.n ⟨6775869781,9,[],12566759⟩ .x .x)) (.n ⟨6786173269,3,[],2015⟩ (.n ⟨6776963071,5,[216862818268],0⟩ .x .x) .x))) (.n ⟨6833042323,6,[],235⟩ (.n ⟨6832253311,2,[],0⟩ (.n ⟨6831432661,1,[],0⟩ (.n ⟨6831429403,3,[],0⟩ .x .x) (.n ⟨6832242749,6,[],0⟩ .x .x)) (.n ⟨6832260643,6,[],0⟩ (.n ⟨6832255153,9,[218632164895],0⟩ .x .x) .x)) (.n ⟨6857373001,1,[],0⟩ (.n ⟨6833498893,9,[],0⟩ (.n ⟨6833491243,1,[],0⟩ .x .x) (.n ⟨6857334901,1,[],0⟩ .x .x)) (.n ⟨6858198247,5,[],0⟩ (.n ⟨6857765791,1,[],73855⟩ .x .x) .x))))
theorem t682ok : t682.valid = true := by decide +kernel
def t680 : RowTree := .n ⟨6711837409,12,[],5818471⟩ t681 t682
theorem t680ok : t680.valid = true := by
  change (_ && t681.valid && t682.valid) = true
  rw [t681ok,t682ok]
  decide +kernel
def t676 : RowTree := .n ⟨6588189721,1,[],343⟩ t677 t680
theorem t676ok : t676.valid = true := by
  change (_ && t677.valid && t680.valid) = true
  rw [t677ok,t680ok]
  decide +kernel
def t685 : RowTree := (.n ⟨6924741421,6,[],127843⟩ (.n ⟨6911359327,8,[],0⟩ (.n ⟨6886444003,2,[],0⟩ (.n ⟨6877005781,2,[],365⟩ (.n ⟨6872768239,2,[],0⟩ .x .x) (.n ⟨6877005811,3,[],0⟩ .x .x)) (.n ⟨6894439099,9,[220622051167],1405⟩ (.n ⟨6886646983,1,[],0⟩ .x .x) (.n ⟨6910805443,17,[221145774174,3538332386814],6086349⟩ .x .x))) (.n ⟨6920634367,5,[885841198974],0⟩ (.n ⟨6912160153,12,[],241⟩ (.n ⟨6911675521,9,[],866239875622009442944327⟩ .x .x) (.n ⟨6920634241,4,[],6275521⟩ .x .x)) (.n ⟨6923910967,6,[],308289⟩ (.n ⟨6921843793,1,[],0⟩ .x .x) .x))) (.n ⟨6975072673,9,[],114147⟩ (.n ⟨6945974377,1,[55567795014],0⟩ (.n ⟨6940920643,6,[222109460574],0⟩ (.n ⟨6937282441,1,[],365⟩ .x .x) (.n ⟨6941278643,8,[],35083920648045⟩ .x .x)) (.n ⟨6958034897,6,[],631⟩ (.n ⟨6956320381,1,[],0⟩ .x .x) .x)) (.n ⟨6994680803,1,[],0⟩ (.n ⟨6978463231,11,[893243293564],24461189071993⟩ (.n ⟨6975114247,6,[],173139⟩ .x .x) (.n ⟨6979268491,19,[55834147927,893346366844],9886541⟩ .x .x)) (.n ⟨6995561441,2,[],0⟩ (.n ⟨6994719619,10,[],3822238775788111⟩ .x .x) .x))))
theorem t685ok : t685.valid = true := by decide +kernel
def t686 : RowTree := (.n ⟨7055490439,9,[],1493584238760005⟩ (.n ⟨7001263189,4,[],0⟩ (.n ⟨7001242069,13,[56009936548],277222642947298636708163⟩ (.n ⟨6999818113,5,[],0⟩ (.n ⟨6997189063,8,[],0⟩ .x .x) (.n ⟨7000043587,1,[],3283⟩ .x .x)) (.n ⟨7001254111,17,[896160526204],143582509758628095⟩ (.n ⟨7001253799,3,[],0⟩ .x .x) .x)) (.n ⟨7051890889,15,[57769090162687],1492994943⟩ (.n ⟨7029620607,3,[],0⟩ (.n ⟨7001321921,2,[112021150734],0⟩ .x .x) (.n ⟨7039357987,2,[],0⟩ .x .x)) (.n ⟨7053172309,5,[902806055548],7875⟩ (.n ⟨7052704921,1,[],0⟩ .x .x) .x))) (.n ⟨7101525961,8,[908995323007],28754155⟩ (.n ⟨7085857993,9,[226747455774],0⟩ (.n ⟨7056392191,20,[],122311394809⟩ (.n ⟨7056392149,9,[225804548767],0⟩ .x .x) (.n ⟨7067074639,1,[56536597110],0⟩ .x .x)) (.n ⟨7101525859,3,[],1477⟩ (.n ⟨7096199377,5,[],2137⟩ .x .x) .x)) (.n ⟨7116818431,9,[],1222719579⟩ (.n ⟨7104331883,5,[],36782421⟩ (.n ⟨7101526157,5,[],158295⟩ .x .x) (.n ⟨7112417311,6,[56899338487],0⟩ .x .x)) (.n ⟨7117275133,10,[],0⟩ (.n ⟨7117242367,13,[],483⟩ .x .x) .x))))
theorem t686ok : t686.valid = true := by decide +kernel
def t684 : RowTree := .n ⟨6995574773,12,[1790867141887,28653874270207],418205936236938727⟩ t685 t686
theorem t684ok : t684.valid = true := by
  change (_ && t685.valid && t686.valid) = true
  rw [t685ok,t686ok]
  decide +kernel
def t688 : RowTree := (.n ⟨7310147393,4,[],1513439603⟩ (.n ⟨7194010961,1,[],0⟩ (.n ⟨7154248393,3,[],631⟩ (.n ⟨7127632513,1,[],0⟩ (.n ⟨7124004961,6,[],603⟩ .x .x) (.n ⟨7139067209,1,[],0⟩ .x .x)) (.n ⟨7169891597,1,[],0⟩ (.n ⟨7155630581,3,[],0⟩ .x .x) (.n ⟨7193884783,1,[],0⟩ .x .x))) (.n ⟨7263707977,3,[58109663815],0⟩ (.n ⟨7237605787,2,[57900846294],0⟩ (.n ⟨7194790501,1,[57558324007],0⟩ .x .x) (.n ⟨7252232803,1,[],0⟩ .x .x)) (.n ⟨7309247041,2,[],231⟩ (.n ⟨7266880783,16,[],0⟩ .x .x) .x))) (.n ⟨7420018303,12,[3799049371134],0⟩ (.n ⟨7382638223,2,[],0⟩ (.n ⟨7324497559,6,[],0⟩ (.n ⟨7319502403,1,[],0⟩ .x .x) (.n ⟨7374826111,3,[],244979⟩ .x .x)) (.n ⟨7419985921,10,[],7383⟩ (.n ⟨7407267937,6,[],66765029⟩ .x .x) .x)) (.n ⟨7465595573,2,[],0⟩ (.n ⟨7424123359,10,[],64732054371⟩ (.n ⟨7423245631,5,[],28795⟩ .x .x) (.n ⟨7464234793,1,[],0⟩ .x .x)) (.n ⟨7478385193,10,[],323813⟩ (.n ⟨7468674167,6,[1911980586748],4065⟩ .x .x) .x))))
theorem t688ok : t688.valid = true := by decide +kernel
def t689 : RowTree := (.n ⟨7649052647,8,[],42215⟩ (.n ⟨7538616313,10,[],0⟩ (.n ⟨7500440419,1,[],0⟩ (.n ⟨7487312813,8,[479188020028],4075⟩ (.n ⟨7482579241,10,[],3265⟩ .x .x) (.n ⟨7500407401,1,[],0⟩ .x .x)) (.n ⟨7512223969,2,[60097791748],0⟩ (.n ⟨7511921407,8,[961525940094],0⟩ .x .x) .x)) (.n ⟨7612368553,13,[3897532699135],979972089⟩ (.n ⟨7547635651,8,[],0⟩ (.n ⟨7547112541,1,[],0⟩ .x .x) (.n ⟨7609234849,3,[60873878791],0⟩ .x .x)) (.n ⟨7646156033,4,[],0⟩ (.n ⟨7619898907,11,[],57107603521⟩ .x .x) .x))) (.n ⟨7712800721,5,[],0⟩ (.n ⟨7709281361,10,[],5217⟩ (.n ⟨7652520401,3,[],235⟩ (.n ⟨7649104817,1,[],0⟩ .x .x) (.n ⟨7708306381,4,[],0⟩ .x .x)) (.n ⟨7712786057,5,[],0⟩ (.n ⟨7711815131,5,[],3917⟩ .x .x) .x)) (.n ⟨7771532161,1,[62172257287],0⟩ (.n ⟨7725858691,6,[],1210302317⟩ (.n ⟨7723802623,7,[],222303⟩ .x .x) (.n ⟨7725881551,6,[],0⟩ .x .x)) (.n ⟨7773652693,6,[],46057⟩ (.n ⟨7771534663,7,[],0⟩ .x .x) .x))))
theorem t689ok : t689.valid = true := by decide +kernel
def t687 : RowTree := .n ⟨7481268001,1,[],0⟩ t688 t689
theorem t687ok : t687.valid = true := by
  change (_ && t688.valid && t689.valid) = true
  rw [t688ok,t689ok]
  decide +kernel
def t683 : RowTree := .n ⟨7124004919,3,[],26969⟩ t684 t687
theorem t683ok : t683.valid = true := by
  change (_ && t684.valid && t687.valid) = true
  rw [t684ok,t687ok]
  decide +kernel
def t675 : RowTree := .n ⟨6858211201,13,[219462758430],2137⟩ t676 t683
theorem t675ok : t675.valid = true := by
  change (_ && t676.valid && t683.valid) = true
  rw [t676ok,t683ok]
  decide +kernel
def t693 : RowTree := (.n ⟨7932089629,3,[],0⟩ (.n ⟨7881715327,6,[],235⟩ (.n ⟨7860062893,1,[],0⟩ (.n ⟨7851025921,3,[],272459⟩ (.n ⟨7847525353,6,[],0⟩ .x .x) (.n ⟨7856979967,7,[],0⟩ .x .x)) (.n ⟨7870272481,9,[62962179844],0⟩ (.n ⟨7864038673,3,[],0⟩ .x .x) (.n ⟨7871763811,5,[],5441⟩ .x .x))) (.n ⟨7918830847,9,[],591⟩ (.n ⟨7910094217,1,[],0⟩ (.n ⟨7881909139,1,[],0⟩ .x .x) (.n ⟨7910094847,9,[16199874246655],57685⟩ .x .x)) (.n ⟨7923131521,1,[],0⟩ (.n ⟨7921983409,4,[],224843⟩ .x .x) .x))) (.n ⟨8112723103,3,[259607139294],0⟩ (.n ⟨8066548243,5,[],0⟩ (.n ⟨8053194841,6,[64425558727],0⟩ (.n ⟨7932126019,2,[63457008150],0⟩ .x .x) (.n ⟨8055476899,1,[],0⟩ .x .x)) (.n ⟨8106610279,10,[],20754503630147315⟩ (.n ⟨8066998531,1,[],0⟩ .x .x) .x)) (.n ⟨8116635559,7,[],27845⟩ (.n ⟨8114629087,19,[],108614391⟩ (.n ⟨8112788401,13,[1038436915327],96064285145⟩ .x .x) (.n ⟨8115610039,1,[],179701⟩ .x .x)) (.n ⟨8117762551,7,[1039073606527],3674030533⟩ (.n ⟨8117272921,3,[],2101302085⟩ .x .x) .x))))
theorem t693ok : t693.valid = true := by decide +kernel
def t694 : RowTree := (.n ⟨8181517147,14,[],0⟩ (.n ⟨8144753347,6,[1042528428414],485⟩ (.n ⟨8139969961,3,[],0⟩ (.n ⟨8123566531,1,[],113521⟩ (.n ⟨8123301889,2,[],255359⟩ .x .x) (.n ⟨8124033409,6,[259969069087],0⟩ .x .x)) (.n ⟨8143352953,2,[],0⟩ (.n ⟨8142662531,4,[],0⟩ .x .x) .x)) (.n ⟨8170488121,10,[1045822479487],26216985381203⟩ (.n ⟨8169495127,8,[],0⟩ (.n ⟨8168935843,8,[],12018821065⟩ .x .x) (.n ⟨8169964321,5,[],0⟩ .x .x)) (.n ⟨8181048163,8,[],485⟩ (.n ⟨8170488607,10,[],0⟩ .x .x) .x))) (.n ⟨8187002689,7,[65496021511],147439⟩ (.n ⟨8185765891,8,[],3367389⟩ (.n ⟨8182547209,10,[],4225805771⟩ (.n ⟨8182546303,19,[],0⟩ .x .x) (.n ⟨8183022721,5,[],87245522757703⟩ .x .x)) (.n ⟨8187001579,10,[],156532719959⟩ (.n ⟨8185988641,8,[1047806546047],6629⟩ .x .x) .x)) (.n ⟨8203509767,9,[],343⟩ (.n ⟨8187265783,11,[],9651835⟩ (.n ⟨8187218821,6,[],92822069349⟩ .x .x) (.n ⟨8202820051,10,[],121796455783⟩ .x .x)) (.n ⟨8206777801,8,[4201870234108],211037⟩ (.n ⟨8206777793,9,[],1500161389⟩ .x .x) .x))))
theorem t694ok : t694.valid = true := by decide +kernel
def t692 : RowTree := .n ⟨8118620161,25,[],336105896308402291⟩ t693 t694
theorem t692ok : t692.valid = true := by
  change (_ && t693.valid && t694.valid) = true
  rw [t693ok,t694ok]
  decide +kernel
def t696 : RowTree := (.n ⟨8312046097,10,[],160738034761⟩ (.n ⟨8254341631,7,[264138932190],26231⟩ (.n ⟨8219262719,2,[],0⟩ (.n ⟨8217855523,1,[],0⟩ (.n ⟨8209718401,1,[],0⟩ .x .x) (.n ⟨8219246527,8,[],6783⟩ .x .x)) (.n ⟨8252358781,1,[],145371⟩ (.n ⟨8248160161,9,[],0⟩ .x .x) (.n ⟨8253357127,5,[],597⟩ .x .x))) (.n ⟨8274182143,12,[67782100115455],0⟩ (.n ⟨8255471551,7,[66043772404],349⟩ (.n ⟨8255467741,6,[264174967711],0⟩ .x .x) (.n ⟨8258308123,8,[4228253758975],0⟩ .x .x)) (.n ⟨8312038171,9,[265985221471],16632263⟩ (.n ⟨8311039369,9,[],471122303⟩ .x .x) .x))) (.n ⟨8321304577,9,[],0⟩ (.n ⟨8318329609,5,[],0⟩ (.n ⟨8317330051,8,[],0⟩ (.n ⟨8317329793,11,[68135565664254],0⟩ .x .x) (.n ⟨8318158873,4,[],5569⟩ .x .x)) (.n ⟨8320475263,12,[],5362499451⟩ (.n ⟨8319926281,1,[],308443⟩ .x .x) .x)) (.n ⟨8380331137,1,[],356445⟩ (.n ⟨8346587521,4,[],25163⟩ (.n ⟨8321465311,11,[66571722484,266286889950],141021⟩ .x .x) (.n ⟨8350221227,4,[],0⟩ .x .x)) (.n ⟨8396350327,4,[],2651⟩ (.n ⟨8393599379,2,[],0⟩ .x .x) .x))))
theorem t696ok : t696.valid = true := by decide +kernel
def t697 : RowTree := (.n ⟨8476621691,6,[135625947054],0⟩ (.n ⟨8457753583,1,[],0⟩ (.n ⟨8447885209,1,[],0⟩ (.n ⟨8410460173,10,[4306155608574],0⟩ (.n ⟨8410453291,2,[],0⟩ .x .x) (.n ⟨8420807707,5,[],142941⟩ .x .x)) (.n ⟨8451567937,2,[],0⟩ (.n ⟨8451009409,13,[],109911⟩ .x .x) .x)) (.n ⟨8468204551,7,[],236013404533⟩ (.n ⟨8462997019,23,[],200251173805824792512955166180173⟩ (.n ⟨8462457361,7,[],0⟩ .x .x) (.n ⟨8466281569,6,[1083684040828],0⟩ .x .x)) (.n ⟨8475136213,8,[],4178399⟩ (.n ⟨8474113723,6,[271171639134],0⟩ .x .x) .x))) (.n ⟨8522760577,13,[],4158671⟩ (.n ⟨8518762393,3,[],0⟩ (.n ⟨8483335487,5,[],4461⟩ (.n ⟨8476677367,9,[],3450235⟩ .x .x) (.n ⟨8488293463,8,[],0⟩ .x .x)) (.n ⟨8522758417,13,[],5296629⟩ (.n ⟨8521843207,3,[],0⟩ .x .x) .x)) (.n ⟨8528116897,2,[68224935175],0⟩ (.n ⟨8524774969,2,[],0⟩ (.n ⟨8522760703,18,[],449⟩ .x .x) (.n ⟨8526621739,7,[68212973910,4365630330367],3662685⟩ .x .x)) (.n ⟨8529903499,14,[1091827647868,17469242365950,69876969463804],0⟩ (.n ⟨8528829829,11,[],201813812698979⟩ .x .x) .x))))
theorem t697ok : t697.valid = true := by decide +kernel
def t695 : RowTree := .n ⟨8410452223,8,[269134471134],0⟩ t696 t697
theorem t695ok : t695.valid = true := by
  change (_ && t696.valid && t697.valid) = true
  rw [t696ok,t697ok]
  decide +kernel
def t691 : RowTree := .n ⟨8207190709,4,[],1477⟩ t692 t695
theorem t691ok : t691.valid = true := by
  change (_ && t692.valid && t695.valid) = true
  rw [t692ok,t695ok]
  decide +kernel
def t700 : RowTree := (.n ⟨8561406169,7,[],6721504404291⟩ (.n ⟨8553486341,5,[],0⟩ (.n ⟨8534884279,6,[],955600333⟩ (.n ⟨8533311487,17,[68266491894,279619550806015],255⟩ (.n ⟨8533295173,4,[],0⟩ .x .x) (.n ⟨8534884129,5,[],627⟩ .x .x)) (.n ⟨8543121217,17,[4479055936618495],0⟩ (.n ⟨8543115041,9,[136689840654],0⟩ .x .x) (.n ⟨8544673411,2,[],191225⟩ .x .x))) (.n ⟨8557089781,11,[68456718247,273826872988,17524919871484],0⟩ (.n ⟨8555104493,1,[],0⟩ (.n ⟨8555002321,4,[273760074271],28511⟩ .x .x) (.n ⟨8556544687,6,[1095237719935],0⟩ .x .x)) (.n ⟨8557250431,15,[68458003444,280403982123004],1025115⟩ (.n ⟨8557250389,8,[4381312199164],0⟩ .x .x) .x))) (.n ⟨8619282787,2,[],0⟩ (.n ⟨8588877823,18,[],30307⟩ (.n ⟨8588345347,9,[],583⟩ (.n ⟨8561406253,8,[],0⟩ .x .x) (.n ⟨8588861443,15,[],343⟩ .x .x)) (.n ⟨8615100337,17,[],15745389⟩ (.n ⟨8615032621,1,[],0⟩ .x .x) .x)) (.n ⟨8623420919,8,[],0⟩ (.n ⟨8620318633,8,[],254317⟩ (.n ⟨8619282817,1,[68954262534],0⟩ .x .x) (.n ⟨8621909759,9,[551802224574,8828835593215],0⟩ .x .x)) (.n ⟨8624991901,7,[],24955⟩ (.n ⟨8623896949,8,[],2103517687⟩ .x .x) .x))))
theorem t700ok : t700.valid = true := by decide +kernel
def t701 : RowTree := (.n ⟨8825141501,6,[141202264014],0⟩ (.n ⟨8756261887,5,[],467⟩ (.n ⟨8664186313,5,[],0⟩ (.n ⟨8654056321,2,[],0⟩ (.n ⟨8628797143,4,[],0⟩ .x .x) (.n ⟨8654225623,6,[],0⟩ .x .x)) (.n ⟨8756250331,6,[],3017⟩ (.n ⟨8672749307,5,[],2627⟩ .x .x) .x)) (.n ⟨8824127443,8,[4517953250814],141269⟩ (.n ⟨8812163371,2,[],0⟩ (.n ⟨8811001363,2,[],0⟩ .x .x) (.n ⟨8812207301,6,[],92797⟩ .x .x)) (.n ⟨8824465397,6,[141191446350,2259063141628],0⟩ (.n ⟨8824127477,6,[],763⟩ .x .x) .x))) (.n ⟨9077566987,1,[],0⟩ (.n ⟨8850566119,4,[],3025⟩ (.n ⟨8833519627,5,[],303695⟩ (.n ⟨8829353621,6,[],0⟩ .x .x) (.n ⟨8834171909,3,[],0⟩ .x .x)) (.n ⟨8925690121,2,[],0⟩ (.n ⟨8850715597,6,[1132891596415],27231⟩ .x .x) .x)) (.n ⟨9141434357,5,[585051798847],0⟩ (.n ⟨9080278393,6,[],30923⟩ (.n ⟨9080159101,4,[],0⟩ .x .x) (.n ⟨9122898601,4,[],65247⟩ .x .x)) (.n ⟨9204536521,6,[294545168670],343⟩ (.n ⟨9202960019,4,[],365⟩ .x .x) .x))))
theorem t701ok : t701.valid = true := by decide +kernel
def t699 : RowTree := .n ⟨8627295223,8,[],0⟩ t700 t701
theorem t699ok : t699.valid = true := by
  change (_ && t700.valid && t701.valid) = true
  rw [t700ok,t701ok]
  decide +kernel
def t703 : RowTree := (.n ⟨9368343043,4,[],30545⟩ (.n ⟨9265363231,7,[1185966493564,4743865974268],241⟩ (.n ⟨9215022463,4,[],0⟩ (.n ⟨9213348223,17,[],239210840571⟩ (.n ⟨9207283123,6,[],479⟩ .x .x) (.n ⟨9214037113,1,[],0⟩ .x .x)) (.n ⟨9245682931,7,[],2627813243⟩ (.n ⟨9215677657,7,[],0⟩ .x .x) (.n ⟨9246611047,5,[73972888374],0⟩ .x .x))) (.n ⟨9288242143,16,[1217428474167294],2781⟩ (.n ⟨9284898229,4,[],2387⟩ (.n ⟨9275323009,25,[],6279643⟩ .x .x) (.n ⟨9287139097,1,[],255⟩ .x .x)) (.n ⟨9305176063,12,[4764250144254],837⟩ (.n ⟨9299602051,3,[],751⟩ .x .x) .x))) (.n ⟨9406875703,2,[],0⟩ (.n ⟨9377283019,7,[300073056607],114673⟩ (.n ⟨9375604177,11,[],9852507⟩ (.n ⟨9375590611,7,[],22821017717850695⟩ .x .x) (.n ⟨9376688269,8,[],47567⟩ .x .x)) (.n ⟨9378463657,9,[1200443348094],0⟩ (.n ⟨9378445297,8,[],0⟩ .x .x) .x)) (.n ⟨9466241023,6,[],0⟩ (.n ⟨9428888051,7,[],0⟩ (.n ⟨9418531201,9,[],1405⟩ .x .x) (.n ⟨9429991807,7,[],455⟩ .x .x)) (.n ⟨9492731369,6,[],3176261⟩ (.n ⟨9480882247,8,[],2139⟩ .x .x) .x))))
theorem t703ok : t703.valid = true := by decide +kernel
def t704 : RowTree := (.n ⟨9706404067,8,[],64249⟩ (.n ⟨9597258337,6,[],355⟩ (.n ⟨9594976387,4,[],142801⟩ (.n ⟨9575467393,2,[],0⟩ (.n ⟨9563838421,1,[],0⟩ .x .x) (.n ⟨9593768521,5,[],7422431⟩ .x .x)) (.n ⟨9596567539,1,[76772540310],0⟩ (.n ⟨9596549237,1,[],0⟩ .x .x) .x)) (.n ⟨9666399991,2,[],0⟩ (.n ⟨9610459381,4,[],0⟩ (.n ⟨9610153471,7,[307524911068],41943⟩ .x .x) (.n ⟨9653524381,5,[],880471⟩ .x .x)) (.n ⟨9705183997,5,[],0⟩ (.n ⟨9668657969,13,[],1097⟩ .x .x) .x))) (.n ⟨9776538613,1,[],0⟩ (.n ⟨9728994841,8,[311327834910],229⟩ (.n ⟨9720805267,3,[],0⟩ (.n ⟨9720307711,7,[],0⟩ .x .x) (.n ⟨9721142857,2,[],0⟩ .x .x)) (.n ⟨9769298089,6,[],1773⟩ (.n ⟨9764875693,5,[],631⟩ .x .x) .x)) (.n ⟨9796632583,9,[],3581⟩ (.n ⟨9793459693,5,[313390710174],0⟩ (.n ⟨9784676113,5,[],42477⟩ .x .x) (.n ⟨9795640321,8,[],31845818277219175⟩ .x .x)) (.n ⟨9802091521,1,[],1755⟩ (.n ⟨9796817539,5,[1253992644991],1843423831⟩ .x .x) .x))))
theorem t704ok : t704.valid = true := by decide +kernel
def t702 : RowTree := .n ⟨9504265363,5,[],0⟩ t703 t704
theorem t702ok : t702.valid = true := by
  change (_ && t703.valid && t704.valid) = true
  rw [t703ok,t704ok]
  decide +kernel
def t698 : RowTree := .n ⟨9204537301,7,[],16728665⟩ t699 t702
theorem t698ok : t698.valid = true := by
  change (_ && t699.valid && t702.valid) = true
  rw [t699ok,t702ok]
  decide +kernel
def t690 : RowTree := .n ⟨8529903511,14,[17469242390527],3681286545588721⟩ t691 t698
theorem t690ok : t690.valid = true := by
  change (_ && t691.valid && t698.valid) = true
  rw [t691ok,t698ok]
  decide +kernel
def t674 : RowTree := .n ⟨7776369187,1,[],0⟩ t675 t690
theorem t674ok : t674.valid = true := by
  change (_ && t675.valid && t690.valid) = true
  rw [t675ok,t690ok]
  decide +kernel
def t642 : RowTree := .n ⟨6298021129,2,[],1653⟩ t643 t674
theorem t642ok : t642.valid = true := by
  change (_ && t643.valid && t674.valid) = true
  rw [t643ok,t674ok]
  decide +kernel
def t710 : RowTree := (.n ⟨9856159933,2,[],0⟩ (.n ⟨9848729921,3,[],0⟩ (.n ⟨9842293693,1,[],0⟩ (.n ⟨9835606777,5,[],0⟩ (.n ⟨9825092111,1,[],0⟩ .x .x) (.n ⟨9841658707,1,[],0⟩ .x .x)) (.n ⟨9845339989,5,[78762719910],0⟩ (.n ⟨9843014623,6,[],0⟩ .x .x) (.n ⟨9846931037,1,[],0⟩ .x .x))) (.n ⟨9853300207,7,[],0⟩ (.n ⟨9849231127,2,[78793849014],0⟩ (.n ⟨9849224083,8,[],5292387⟩ .x .x) (.n ⟨9853052191,7,[],2379⟩ .x .x)) (.n ⟨9854179921,7,[78833439364],237⟩ (.n ⟨9853663579,2,[],0⟩ .x .x) .x))) (.n ⟨9920313673,2,[],0⟩ (.n ⟨9870557209,2,[],0⟩ (.n ⟨9857360803,6,[],278143⟩ (.n ⟨9857324413,5,[],0⟩ .x .x) (.n ⟨9864800521,11,[78918404167,315673616668],3753323⟩ .x .x)) (.n ⟨9876683227,1,[],0⟩ (.n ⟨9871799923,2,[],0⟩ .x .x) .x)) (.n ⟨9926775107,2,[],331⟩ (.n ⟨9920512381,7,[5079302339068],0⟩ (.n ⟨9920506693,10,[],0⟩ .x .x) (.n ⟨9920523449,8,[10158616011775],0⟩ .x .x)) (.n ⟨9956393373,2,[],0⟩ (.n ⟨9928059391,6,[1270791602044],591⟩ .x .x) .x))))
theorem t710ok : t710.valid = true := by decide +kernel
def t711 : RowTree := (.n ⟨10095853567,14,[20676308105214],0⟩ (.n ⟨10049082499,4,[],90723⟩ (.n ⟨10004812801,1,[],0⟩ (.n ⟨9974425441,5,[],371⟩ (.n ⟨9974422273,3,[],0⟩ .x .x) (.n ⟨9975024373,6,[],0⟩ .x .x)) (.n ⟨10006708633,1,[],0⟩ (.n ⟨10005458143,1,[],0⟩ .x .x) (.n ⟨10021421791,10,[5130967956988],12508867⟩ .x .x))) (.n ⟨10090182811,5,[],1913⟩ (.n ⟨10054766497,1,[],0⟩ (.n ⟨10053558283,2,[],0⟩ .x .x) (.n ⟨10083086983,5,[],603⟩ .x .x)) (.n ⟨10094653927,9,[1292115702655],0⟩ (.n ⟨10094653801,7,[],299253262279⟩ .x .x) .x))) (.n ⟨10165845979,12,[325307071327],878753204959605⟩ (.n ⟨10127389159,6,[],1653⟩ (.n ⟨10126145723,1,[],0⟩ (.n ⟨10100330623,11,[82741908463614],2037⟩ .x .x) (.n ⟨10127384251,1,[],0⟩ .x .x)) (.n ⟨10133361001,3,[],0⟩ (.n ⟨10130263753,2,[],0⟩ .x .x) .x)) (.n ⟨10169544241,9,[],185169407031230719⟩ (.n ⟨10167136183,14,[5205573725695],0⟩ (.n ⟨10165848727,4,[],343⟩ .x .x) (.n ⟨10167701617,7,[1301465806974],59873⟩ .x .x)) (.n ⟨10170716387,6,[],1605⟩ (.n ⟨10169552431,6,[],324571⟩ .x .x) .x))))
theorem t711ok : t711.valid = true := by decide +kernel
def t709 : RowTree := .n ⟨9963757411,5,[79710059287],0⟩ t710 t711
theorem t709ok : t709.valid = true := by
  change (_ && t710.valid && t711.valid) = true
  rw [t710ok,t711ok]
  decide +kernel
def t713 : RowTree := (.n ⟨10333067251,6,[330658152028],0⟩ (.n ⟨10250858813,8,[164013741007],0⟩ (.n ⟨10198507399,1,[81588059188],0⟩ (.n ⟨10183226401,3,[],0⟩ (.n ⟨10181944483,3,[],0⟩ .x .x) (.n ⟨10183750081,8,[5214080041468],60027⟩ .x .x)) (.n ⟨10200469333,2,[],0⟩ (.n ⟨10200467071,7,[],733⟩ .x .x) (.n ⟨10229846383,1,[],0⟩ .x .x))) (.n ⟨10315705033,6,[],0⟩ (.n ⟨10280158221,3,[],0⟩ (.n ⟨10272730753,6,[],0⟩ .x .x) (.n ⟨10283091977,5,[164529471630],0⟩ .x .x)) (.n ⟨10328709121,2,[],0⟩ (.n ⟨10327839043,6,[],0⟩ .x .x) .x))) (.n ⟨10376974081,6,[],12176479⟩ (.n ⟨10363976767,13,[1326589026174],12053865⟩ (.n ⟨10348302847,11,[],731⟩ (.n ⟨10333093783,10,[330659001055,5290544016894],0⟩ .x .x) (.n ⟨10352360741,1,[],0⟩ .x .x)) (.n ⟨10376973923,5,[],3809⟩ (.n ⟨10372407881,5,[],0⟩ .x .x) .x)) (.n ⟨10413378463,5,[],25209⟩ (.n ⟨10408189951,7,[],5562947323588839⟩ (.n ⟨10408189927,12,[],583⟩ .x .x) (.n ⟨10408197953,5,[],0⟩ .x .x)) (.n ⟨10414456831,6,[],3539⟩ (.n ⟨10414374893,9,[166629998287,666519993151],7633⟩ .x .x) .x))))
theorem t713ok : t713.valid = true := by decide +kernel
def t714 : RowTree := (.n ⟨10500952993,8,[5376487932415],0⟩ (.n ⟨10451864131,5,[],3963⟩ (.n ⟨10429712683,4,[333750805854],0⟩ (.n ⟨10420406329,6,[],627⟩ (.n ⟨10419174361,7,[5334617272828],0⟩ .x .x) (.n ⟨10428913651,4,[],260821⟩ .x .x)) (.n ⟨10451847907,7,[1337836532094],0⟩ (.n ⟨10441686061,7,[83533488484],0⟩ .x .x) .x)) (.n ⟨10496477083,7,[],913791⟩ (.n ⟨10462582453,5,[],0⟩ (.n ⟨10454067041,1,[],0⟩ .x .x) (.n ⟨10496463433,8,[],3067⟩ .x .x)) (.n ⟨10498260313,11,[5375109280255],96329⟩ (.n ⟨10497798601,7,[5374872883710],2911⟩ .x .x) .x))) (.n ⟨10520358943,11,[336651486175,5386423778814],0⟩ (.n ⟨10503716863,12,[],192887⟩ (.n ⟨10503636727,1,[],1145⟩ (.n ⟨10502454271,7,[5377256586750],209781⟩ .x .x) (.n ⟨10503716737,17,[],9652297⟩ .x .x)) (.n ⟨10520358817,7,[1346605928574],0⟩ (.n ⟨10520332909,1,[84162663270],0⟩ .x .x) .x)) (.n ⟨10544958871,2,[84359670967],0⟩ (.n ⟨10543259521,5,[1349537218687],94163⟩ (.n ⟨10536011107,2,[],0⟩ .x .x) (.n ⟨10544951533,6,[],0⟩ .x .x)) (.n ⟨10551526649,6,[675297705535],0⟩ (.n ⟨10547301139,6,[337513636444],0⟩ .x .x) .x))))
theorem t714ok : t714.valid = true := by decide +kernel
def t712 : RowTree := .n ⟨10416324481,19,[],3429329492515327255069001⟩ t713 t714
theorem t712ok : t712.valid = true := by
  change (_ && t713.valid && t714.valid) = true
  rw [t713ok,t714ok]
  decide +kernel
def t708 : RowTree := .n ⟨10174129687,6,[],1907⟩ t709 t712
theorem t708ok : t708.valid = true := by
  change (_ && t709.valid && t712.valid) = true
  rw [t709ok,t712ok]
  decide +kernel
def t717 : RowTree := (.n ⟨10893339211,8,[87146713687],0⟩ (.n ⟨10809767161,1,[],0⟩ (.n ⟨10635936163,7,[5445599315454],0⟩ (.n ⟨10603117087,12,[],449⟩ (.n ⟨10586402473,15,[5420238066175],24774946389375⟩ .x .x) (.n ⟨10624784851,6,[84998278804],0⟩ .x .x)) (.n ⟨10637002549,6,[85096020390],0⟩ (.n ⟨10635945041,3,[],2387⟩ .x .x) (.n ⟨10639673857,1,[],0⟩ .x .x))) (.n ⟨10890662623,2,[],0⟩ (.n ⟨10821533983,1,[],0⟩ (.n ⟨10821465149,3,[],0⟩ .x .x) (.n ⟨10837453979,3,[],0⟩ .x .x)) (.n ⟨10893324601,7,[],3144764590441417⟩ (.n ⟨10892636203,1,[],0⟩ .x .x) .x))) (.n ⟨10922789137,11,[],601⟩ (.n ⟨10909402249,3,[],0⟩ (.n ⟨10906729453,7,[],846273⟩ (.n ⟨10906674841,5,[],0⟩ .x .x) (.n ⟨10908644647,1,[87269157175],0⟩ .x .x)) (.n ⟨10921442419,2,[],1995⟩ (.n ⟨10913712031,14,[89405128957948],5562611857098903832281⟩ .x .x) .x)) (.n ⟨10978404949,22,[1405235833468],261719442005⟩ (.n ⟨10976410369,3,[],62437⟩ (.n ⟨10931110657,1,[],0⟩ .x .x) (.n ⟨10977711961,9,[],1003⟩ .x .x)) (.n ⟨10993305481,2,[],0⟩ (.n ⟨10979094067,9,[22485184649215],0⟩ .x .x) .x))))
theorem t717ok : t717.valid = true := by decide +kernel
def t718 : RowTree := (.n ⟨11180933899,10,[89447471188],483⟩ (.n ⟨11083469857,1,[],25209⟩ (.n ⟨11024989147,5,[],0⟩ (.n ⟨10999660543,13,[351989137374],0⟩ (.n ⟨10996023253,6,[351872744094],0⟩ .x .x) (.n ⟨11024903401,8,[5644750541308],0⟩ .x .x)) (.n ⟨11083465387,5,[1418683569534],0⟩ (.n ⟨11082056977,12,[],5617⟩ .x .x) .x)) (.n ⟨11170508723,7,[],357229⟩ (.n ⟨11088438013,6,[],453⟩ (.n ⟨11083470721,1,[],27861⟩ .x .x) (.n ⟨11093647231,6,[],365⟩ .x .x)) (.n ⟨11179108309,7,[1430925863548,5723703454204],0⟩ (.n ⟨11170736767,6,[],3815905⟩ .x .x) .x))) (.n ⟨11361850741,1,[],0⟩ (.n ⟨11352583583,6,[181641337324],365⟩ (.n ⟨11258448583,8,[],0⟩ (.n ⟨11233716691,9,[89869733527],174419⟩ .x .x) (.n ⟨11352582197,1,[],0⟩ .x .x)) (.n ⟨11352670207,8,[],0⟩ (.n ⟨11352670081,1,[],0⟩ .x .x) .x)) (.n ⟨11428997987,1,[],0⟩ (.n ⟨11372890513,2,[],0⟩ (.n ⟨11372157649,6,[],31815⟩ .x .x) (.n ⟨11377031671,7,[],8307285⟩ .x .x)) (.n ⟨11449060351,11,[],27887⟩ (.n ⟨11448369661,6,[91586957284],0⟩ .x .x) .x))))
theorem t718ok : t718.valid = true := by decide +kernel
def t716 : RowTree := .n ⟨10995939403,2,[],0⟩ t717 t718
theorem t716ok : t716.valid = true := by
  change (_ && t717.valid && t718.valid) = true
  rw [t717ok,t718ok]
  decide +kernel
def t720 : RowTree := (.n ⟨11539174663,10,[369253589214],0⟩ (.n ⟨11459967979,7,[],3851645⟩ (.n ⟨11451105241,6,[366435367708],0⟩ (.n ⟨11450451967,15,[],2858531153⟩ (.n ⟨11450450047,5,[],107091⟩ .x .x) (.n ⟨11450458111,12,[5862634552828],4047⟩ .x .x)) (.n ⟨11451148801,7,[],7409⟩ (.n ⟨11451132673,5,[],0⟩ .x .x) (.n ⟨11459331637,1,[],0⟩ .x .x))) (.n ⟨11466604543,7,[],453869⟩ (.n ⟨11462320393,1,[],0⟩ (.n ⟨11459975449,9,[91679803591],737⟩ .x .x) (.n ⟨11462440831,10,[],9078861643⟩ .x .x)) (.n ⟨11468674093,15,[],96271225053⟩ (.n ⟨11468294143,10,[],12309475⟩ .x .x) .x))) (.n ⟨11760997091,5,[],0⟩ (.n ⟨11576540947,1,[],2635⟩ (.n ⟨11540610727,10,[],0⟩ (.n ⟨11539202179,15,[],6276205⟩ .x .x) (.n ⟨11567164201,4,[],341⟩ .x .x)) (.n ⟨11718851467,12,[],4715⟩ (.n ⟨11717437957,5,[93739503654],603⟩ .x .x) .x)) (.n ⟨12114485423,1,[],0⟩ (.n ⟨11854247791,2,[],0⟩ (.n ⟨11811066773,6,[],0⟩ .x .x) (.n ⟨12009076771,5,[],264616604999⟩ .x .x)) (.n ⟨12121482691,7,[96971861527,387887446108],0⟩ (.n ⟨12120362983,2,[],0⟩ .x .x) .x))))
theorem t720ok : t720.valid = true := by decide +kernel
def t721 : RowTree := (.n ⟨12338368897,4,[],5861⟩ (.n ⟨12216924023,9,[],24630490358345⟩ (.n ⟨12209893313,10,[3125732688127],917237⟩ (.n ⟨12122119727,8,[],98043⟩ (.n ⟨12121513861,8,[],58603⟩ .x .x) (.n ⟨12131562997,3,[],0⟩ .x .x)) (.n ⟨12216081973,3,[],0⟩ (.n ⟨12215611417,8,[97724891334],0⟩ .x .x) .x)) (.n ⟨12233449411,6,[],235⟩ (.n ⟨12226851547,6,[],2497⟩ (.n ⟨12216934337,2,[],0⟩ .x .x) (.n ⟨12230675467,4,[],0⟩ .x .x)) (.n ⟨12234375457,3,[],0⟩ (.n ⟨12233526241,1,[],0⟩ .x .x) .x))) (.n ⟨12516354317,4,[],4211⟩ (.n ⟨12433995337,7,[],1327803339⟩ (.n ⟨12340027009,1,[],0⟩ (.n ⟨12338369023,6,[],0⟩ .x .x) (.n ⟨12424546549,6,[99396372388],0⟩ .x .x)) (.n ⟨12479004669,2,[],633⟩ (.n ⟨12436899373,1,[],0⟩ .x .x) .x)) (.n ⟨12521697247,7,[],93145⟩ (.n ⟨12516372223,6,[],483⟩ (.n ⟨12516372097,6,[100130976775],0⟩ .x .x) (.n ⟨12517884031,9,[6409156623868,25636626495487],341⟩ .x .x)) (.n ⟨12535527497,5,[],0⟩ (.n ⟨12528350203,5,[],0⟩ .x .x) .x))))
theorem t721ok : t721.valid = true := by decide +kernel
def t719 : RowTree := .n ⟨12121513793,1,[],0⟩ t720 t721
theorem t719ok : t719.valid = true := by
  change (_ && t720.valid && t721.valid) = true
  rw [t720ok,t721ok]
  decide +kernel
def t715 : RowTree := .n ⟨11450433667,7,[],365⟩ t716 t719
theorem t715ok : t715.valid = true := by
  change (_ && t716.valid && t719.valid) = true
  rw [t716ok,t719ok]
  decide +kernel
def t707 : RowTree := .n ⟨10561996561,4,[],229⟩ t708 t715
theorem t707ok : t707.valid = true := by
  change (_ && t708.valid && t715.valid) = true
  rw [t708ok,t715ok]
  decide +kernel
def t725 : RowTree := (.n ⟨12717653887,13,[101741231094],0⟩ (.n ⟨12634498993,1,[],0⟩ (.n ⟨12614139907,6,[],341⟩ (.n ⟨12598139143,8,[],0⟩ (.n ⟨12598133143,8,[],0⟩ .x .x) (.n ⟨12599664433,4,[],0⟩ .x .x)) (.n ⟨12628743829,1,[],371⟩ (.n ⟨12614156287,15,[1614612004734],4178149⟩ .x .x) (.n ⟨12629473979,8,[],323⟩ .x .x))) (.n ⟨12717604831,15,[],1072456315257835⟩ (.n ⟨12715276201,7,[],62063⟩ (.n ⟨12650764097,5,[],0⟩ .x .x) (.n ⟨12716028797,9,[],0⟩ .x .x)) (.n ⟨12717629759,9,[],1759⟩ (.n ⟨12717621247,13,[101740969975],0⟩ .x .x) .x))) (.n ⟨12750848639,4,[],0⟩ (.n ⟨12735570583,2,[],0⟩ (.n ⟨12734818003,4,[407514176095],0⟩ (.n ⟨12728215513,5,[],0⟩ .x .x) (.n ⟨12735340417,12,[],0⟩ .x .x)) (.n ⟨12742619041,19,[101940952327],11319602346329⟩ (.n ⟨12735582163,4,[],0⟩ .x .x) .x)) (.n ⟨12833454301,7,[],3456727⟩ (.n ⟨12817695041,10,[],2397⟩ (.n ⟨12750937921,8,[6528480215548],237⟩ .x .x) (.n ⟨12833219401,2,[],190589⟩ .x .x)) (.n ⟨12834300547,1,[],507⟩ (.n ⟨12834039727,8,[],743⟩ .x .x) .x))))
theorem t725ok : t725.valid = true := by decide +kernel
def t726 : RowTree := (.n ⟨13057591741,7,[],15651715860991⟩ (.n ⟨12842598721,6,[],6111561⟩ (.n ⟨12835582093,7,[],0⟩ (.n ⟨12835082053,9,[410722625694,6571562011135],0⟩ (.n ⟨12835070047,8,[],0⟩ .x .x) (.n ⟨12835389817,6,[],0⟩ .x .x)) (.n ⟨12838666591,10,[],2001581796114673⟩ (.n ⟨12838663531,8,[],988726444048613⟩ .x .x) (.n ⟨12841080001,1,[102728640004],0⟩ .x .x))) (.n ⟨12879905251,2,[],0⟩ (.n ⟨12851118337,5,[],0⟩ (.n ⟨12848993921,4,[],0⟩ .x .x) (.n ⟨12851245961,9,[],0⟩ .x .x)) (.n ⟨12882796543,7,[],0⟩ (.n ⟨12882255877,6,[],1145⟩ .x .x) .x))) (.n ⟨13162736869,7,[105301894948,6739321276927],0⟩ (.n ⟨13063061377,2,[],383⟩ (.n ⟨13059965203,1,[],0⟩ (.n ⟨13059940351,9,[6686689459708],30950127⟩ .x .x) (.n ⟨13062356863,9,[417995419614],0⟩ .x .x)) (.n ⟨13160407423,6,[],1133⟩ (.n ⟨13072713763,6,[],0⟩ .x .x) .x)) (.n ⟨13165370857,7,[],229⟩ (.n ⟨13163713531,10,[],1125553716697⟩ (.n ⟨13163476531,5,[],255⟩ .x .x) (.n ⟨13165133791,8,[],1495⟩ .x .x)) (.n ⟨13172935681,5,[105383485447],3451⟩ (.n ⟨13165688737,11,[],965077⟩ .x .x) .x))))
theorem t726ok : t726.valid = true := by decide +kernel
def t724 : RowTree := .n ⟨12834316927,7,[],5818749⟩ t725 t726
theorem t724ok : t724.valid = true := by
  change (_ && t725.valid && t726.valid) = true
  rw [t725ok,t726ok]
  decide +kernel
def t728 : RowTree := (.n ⟨13304330533,5,[],0⟩ (.n ⟨13294992301,7,[],1139⟩ (.n ⟨13275383047,18,[106203064375,1699249030014],6275709⟩ (.n ⟨13226550961,1,[105812407684],0⟩ (.n ⟨13185699169,1,[],46705⟩ .x .x) (.n ⟨13268209303,8,[],42075⟩ .x .x)) (.n ⟨13276574803,5,[],0⟩ (.n ⟨13276209151,9,[106209673204],5393731⟩ .x .x) (.n ⟨13288509421,5,[1700929205887],0⟩ .x .x))) (.n ⟨13297513087,7,[106380104694],0⟩ (.n ⟨13296335233,2,[],0⟩ (.n ⟨13295081683,2,[],0⟩ .x .x) (.n ⟨13297491181,2,[],343⟩ .x .x)) (.n ⟨13304306119,13,[6811804732927],3883349⟩ (.n ⟨13302632083,6,[],583⟩ .x .x) .x))) (.n ⟨13411706857,4,[],451151⟩ (.n ⟨13360982281,6,[],11121667102491121⟩ (.n ⟨13330665977,7,[853162622527],55471942487⟩ (.n ⟨13304330623,6,[425738579934],0⟩ .x .x) (.n ⟨13339615123,6,[],0⟩ .x .x)) (.n ⟨13401630931,8,[],6337⟩ (.n ⟨13372682569,1,[],887⟩ .x .x) .x)) (.n ⟨13508765959,1,[],1605⟩ (.n ⟨13448035969,4,[],467⟩ (.n ⟨13445866639,1,[],0⟩ .x .x) (.n ⟨13448803399,1,[],6977⟩ .x .x)) (.n ⟨13550690749,1,[108405525988],0⟩ (.n ⟨13517221159,2,[108137769270],0⟩ .x .x) .x))))
theorem t728ok : t728.valid = true := by decide +kernel
def t729 : RowTree := (.n ⟨13773293923,1,[],0⟩ (.n ⟨13699671991,7,[],9553259⟩ (.n ⟨13666084603,6,[],2919⟩ (.n ⟨13658782987,6,[1748324222334],973⟩ (.n ⟨13642105649,8,[],0⟩ .x .x) (.n ⟨13658789051,5,[],0⟩ .x .x)) (.n ⟨13699384457,4,[219190151310],157143⟩ (.n ⟨13666955521,1,[],5103⟩ .x .x) .x)) (.n ⟨13750541333,4,[220008661324],0⟩ (.n ⟨13716383413,4,[],0⟩ (.n ⟨13714735207,8,[1755486106495],534089⟩ .x .x) (.n ⟨13716396367,2,[],41691⟩ .x .x)) (.n ⟨13772091857,7,[3525655515388],0⟩ (.n ⟨13766291029,1,[],235⟩ .x .x) .x))) (.n ⟨13823337859,12,[28310195935231],467153⟩ (.n ⟨13816340869,6,[],31323⟩ (.n ⟨13805963263,6,[],0⟩ (.n ⟨13805955073,4,[],0⟩ .x .x) (.n ⟨13807621609,10,[1767375565948],21888095549911⟩ .x .x)) (.n ⟨13822725247,7,[110581801975],0⟩ (.n ⟨13821676801,16,[110573414407,442293657631,28306794088444,452908705415164],8026007105⟩ .x .x) .x)) (.n ⟨13849591681,14,[],507179126723⟩ (.n ⟨13845288571,2,[110762308564],0⟩ (.n ⟨13842868243,5,[],0⟩ .x .x) (.n ⟨13847887849,7,[],330651641025020936557⟩ .x .x)) (.n ⟨13956919807,10,[],235⟩ (.n ⟨13956833293,8,[],0⟩ .x .x) .x))))
theorem t729ok : t729.valid = true := by decide +kernel
def t727 : RowTree := .n ⟨13551149047,1,[],0⟩ t728 t729
theorem t727ok : t727.valid = true := by
  change (_ && t728.valid && t729.valid) = true
  rw [t728ok,t729ok]
  decide +kernel
def t723 : RowTree := .n ⟨13176379339,6,[],16728293⟩ t724 t727
theorem t723ok : t723.valid = true := by
  change (_ && t724.valid && t727.valid) = true
  rw [t724ok,t727ok]
  decide +kernel
def t732 : RowTree := (.n ⟨14104548811,1,[],0⟩ (.n ⟨14002484137,9,[],65216267231⟩ (.n ⟨13993694263,3,[447798216415],0⟩ (.n ⟨13989428321,1,[],0⟩ (.n ⟨13958536981,10,[],497088241⟩ .x .x) (.n ⟨13991109539,6,[],0⟩ .x .x)) (.n ⟨13996231723,5,[],721⟩ (.n ⟨13994375623,6,[447820019934],0⟩ .x .x) (.n ⟨13999973863,6,[],0⟩ .x .x))) (.n ⟨14090407003,1,[],0⟩ (.n ⟨14002683893,7,[3584687076607],0⟩ (.n ⟨14002528213,1,[],0⟩ .x .x) (.n ⟨14025752557,1,[112206020455],0⟩ .x .x)) (.n ⟨14103875329,9,[112831002631,451324010527,28884736673790],0⟩ (.n ⟨14096143081,5,[],0⟩ .x .x) .x))) (.n ⟨14136737749,2,[],29659⟩ (.n ⟨14114348713,3,[451659158814],0⟩ (.n ⟨14112545641,1,[112900365127],0⟩ (.n ⟨14107040659,3,[],31561⟩ .x .x) (.n ⟨14112744007,7,[],0⟩ .x .x)) (.n ⟨14136732331,7,[],0⟩ (.n ⟨14134149199,1,[],231⟩ .x .x) .x)) (.n ⟨14219245361,7,[],64597837419⟩ (.n ⟨14201329043,1,[],0⟩ (.n ⟨14164738591,8,[],13170990367043⟩ .x .x) (.n ⟨14203069331,5,[],349⟩ .x .x)) (.n ⟨14226508441,1,[],0⟩ (.n ⟨14224834621,5,[1820778831487],0⟩ .x .x) .x))))
theorem t732ok : t732.valid = true := by decide +kernel
def t733 : RowTree := (.n ⟨14406061567,5,[],241⟩ (.n ⟨14311261151,3,[],0⟩ (.n ⟨14248023469,1,[],0⟩ (.n ⟨14247938587,5,[],78201⟩ (.n ⟨14245456513,9,[],0⟩ .x .x) (.n ⟨14247941941,3,[],88779045999⟩ .x .x)) (.n ⟨14306804713,3,[],1117⟩ (.n ⟨14255529889,2,[],2275⟩ .x .x) .x)) (.n ⟨14387838181,5,[115102705447],0⟩ (.n ⟨14370625183,1,[],0⟩ (.n ⟨14332263877,1,[],0⟩ .x .x) (.n ⟨14383255403,1,[],0⟩ .x .x)) (.n ⟨14390638111,7,[115125104884],35635583⟩ (.n ⟨14388021943,4,[],0⟩ .x .x) .x))) (.n ⟨14814535843,6,[],0⟩ (.n ⟨14640029623,5,[],237⟩ (.n ⟨14506008961,3,[116048071687],2409⟩ (.n ⟨14483716249,1,[],0⟩ .x .x) (.n ⟨14639051521,5,[1873798594687],0⟩ .x .x)) (.n ⟨14814483713,4,[],492855745⟩ (.n ⟨14730709603,4,[],0⟩ .x .x) .x)) (.n ⟨14848360321,7,[],5017518315⟩ (.n ⟨14846462941,9,[],837⟩ (.n ⟨14840036863,8,[],0⟩ .x .x) (.n ⟨14848332127,4,[118786657014],0⟩ .x .x)) (.n ⟨14931175807,6,[119449406454],0⟩ (.n ⟨14931163711,8,[],414303867⟩ .x .x) .x))))
theorem t733ok : t733.valid = true := by decide +kernel
def t731 : RowTree := .n ⟨14234441671,3,[455502133468],483⟩ t732 t733
theorem t731ok : t731.valid = true := by
  change (_ && t732.valid && t733.valid) = true
  rw [t732ok,t733ok]
  decide +kernel
def t735 : RowTree := (.n ⟨15204070723,8,[486530263134],59111⟩ (.n ⟨15000913633,6,[480029236254],0⟩ (.n ⟨14956845271,8,[1914476194687],0⟩ (.n ⟨14954828533,2,[],0⟩ (.n ⟨14937348287,5,[],307783⟩ .x .x) (.n ⟨14956622881,1,[],0⟩ .x .x)) (.n ⟨14973634861,4,[],54678405349⟩ (.n ⟨14965162273,4,[],0⟩ .x .x) (.n ⟨14977741741,7,[],4552018679⟩ .x .x))) (.n ⟨15095184869,4,[],451167⟩ (.n ⟨15094482661,1,[],0⟩ (.n ⟨15021843521,2,[],0⟩ .x .x) (.n ⟨15095181329,12,[],255⟩ .x .x)) (.n ⟨15192956227,1,[],0⟩ (.n ⟨15095298149,1,[],0⟩ .x .x) .x))) (.n ⟨15425572067,4,[246809153071],0⟩ (.n ⟨15298206767,1,[],0⟩ (.n ⟨15216904981,2,[],359⟩ (.n ⟨15205933891,10,[121647471127],763⟩ .x .x) (.n ⟨15241674733,4,[],0⟩ .x .x)) (.n ⟨15419323511,1,[],0⟩ (.n ⟨15418651081,4,[],0⟩ .x .x) .x)) (.n ⟨15569137403,3,[249106198444],0⟩ (.n ⟨15543049303,9,[7958041243134],241⟩ (.n ⟨15451777199,8,[],12403071⟩ .x .x) (.n ⟨15543061819,5,[],5424615⟩ .x .x)) (.n ⟨15665495873,9,[],117424995⟩ (.n ⟨15573308071,7,[498345858268],455⟩ .x .x) .x))))
theorem t735ok : t735.valid = true := by decide +kernel
def t736 : RowTree := (.n ⟨16213220071,1,[],123615⟩ (.n ⟨15841065859,7,[],63094310641⟩ (.n ⟨15763760863,7,[504440347614],0⟩ (.n ⟨15692915743,4,[],0⟩ (.n ⟨15682026793,4,[501824857374],0⟩ .x .x) (.n ⟨15740314873,4,[],0⟩ .x .x)) (.n ⟨15827619721,11,[2025935324287,129659860754428],0⟩ (.n ⟨15820842781,1,[],767⟩ .x .x) .x)) (.n ⟨15866175049,6,[],0⟩ (.n ⟨15845255191,5,[],31703⟩ (.n ⟨15843903697,2,[],0⟩ .x .x) (.n ⟨15845915353,2,[],0⟩ .x .x)) (.n ⟨16106389681,5,[],577⟩ (.n ⟨16099719007,7,[],0⟩ .x .x) .x))) (.n ⟨16337949601,7,[8365030195710],891⟩ (.n ⟨16246603651,2,[],3183⟩ (.n ⟨16236175303,1,[],0⟩ (.n ⟨16234545619,7,[2078021839230],0⟩ .x .x) (.n ⟨16240786543,6,[],0⟩ .x .x)) (.n ⟨16260128767,8,[],0⟩ (.n ⟨16247444803,4,[],0⟩ .x .x) .x)) (.n ⟨16340879329,9,[],5887555⟩ (.n ⟨16338015769,20,[33460256294911,8565825611497471],21096557724497⟩ (.n ⟨16337956993,5,[],0⟩ .x .x) (.n ⟨16339913059,7,[],365⟩ .x .x)) (.n ⟨16365078811,5,[],731⟩ (.n ⟨16340961631,10,[],0⟩ .x .x) .x))))
theorem t736ok : t736.valid = true := by decide +kernel
def t734 : RowTree := .n ⟨15671754751,6,[501496152028],0⟩ t735 t736
theorem t734ok : t734.valid = true := by
  change (_ && t735.valid && t736.valid) = true
  rw [t735ok,t736ok]
  decide +kernel
def t730 : RowTree := .n ⟨14936176873,3,[],0⟩ t731 t734
theorem t730ok : t730.valid = true := by
  change (_ && t731.valid && t734.valid) = true
  rw [t731ok,t734ok]
  decide +kernel
def t722 : RowTree := .n ⟨13958533459,19,[446673070684],169386557805⟩ t723 t730
theorem t722ok : t722.valid = true := by
  change (_ && t723.valid && t730.valid) = true
  rw [t723ok,t730ok]
  decide +kernel
def t706 : RowTree := .n ⟨12546086089,6,[401474754847,1605899019388],497⟩ t707 t722
theorem t706ok : t706.valid = true := by
  change (_ && t707.valid && t722.valid) = true
  rw [t707ok,t722ok]
  decide +kernel
def t741 : RowTree := (.n ⟨16437356443,4,[],163427⟩ (.n ⟨16382897689,1,[],0⟩ (.n ⟨16374007297,6,[],0⟩ (.n ⟨16371946051,4,[130975568407],4181⟩ (.n ⟨16368666751,8,[],2281⟩ .x .x) (.n ⟨16372540543,8,[],24671⟩ .x .x)) (.n ⟨16374560767,15,[33535100450815],1510796359488213⟩ (.n ⟨16374529663,15,[],789114321497⟩ .x .x) (.n ⟨16375879669,1,[],0⟩ .x .x))) (.n ⟨16408128469,3,[],2789⟩ (.n ⟨16406973521,8,[262511576335],0⟩ (.n ⟨16405619161,5,[131244953284],239455⟩ .x .x) (.n ⟨16407001267,8,[],29763⟩ .x .x)) (.n ⟨16417709821,5,[],0⟩ (.n ⟨16417367299,1,[],0⟩ .x .x) .x))) (.n ⟨16510935451,4,[],4506872663⟩ (.n ⟨16496202847,8,[],497⟩ (.n ⟨16461707263,6,[],0⟩ (.n ⟨16453530913,1,[],0⟩ .x .x) (.n ⟨16491227749,6,[2110877151870],0⟩ .x .x)) (.n ⟨16503710071,3,[],323⟩ (.n ⟨16496328703,7,[],0⟩ .x .x) .x)) (.n ⟨16520497771,1,[],0⟩ (.n ⟨16512844927,5,[],2781⟩ (.n ⟨16510943101,7,[132087544807],0⟩ .x .x) (.n ⟨16516615933,1,[],0⟩ .x .x)) (.n ⟨16624123903,14,[],455⟩ (.n ⟨16622070811,7,[],12503917⟩ .x .x) .x))))
theorem t741ok : t741.valid = true := by decide +kernel
def t742 : RowTree := (.n ⟨16904339191,8,[8655021665790],3416303691⟩ (.n ⟨16788340651,7,[2148907603324],355⟩ (.n ⟨16638673057,7,[],43487⟩ (.n ⟨16634350393,6,[],235⟩ (.n ⟨16626188353,7,[532038027295,8512608436735],0⟩ .x .x) (.n ⟨16634652169,1,[],1889⟩ .x .x)) (.n ⟨16642930621,7,[],3951073⟩ (.n ⟨16642871017,10,[],95555185997897⟩ .x .x) (.n ⟨16710008617,4,[],0⟩ .x .x))) (.n ⟨16817854289,4,[1076342674495],0⟩ (.n ⟨16798535473,1,[],0⟩ (.n ⟨16798318531,4,[],0⟩ .x .x) (.n ⟨16803604969,7,[],211657⟩ .x .x)) (.n ⟨16893645343,7,[],0⟩ (.n ⟨16820906539,5,[],2175⟩ .x .x) .x))) (.n ⟨16977607741,2,[],0⟩ (.n ⟨16943970811,5,[],9683393⟩ (.n ⟨16916352793,5,[541323289375],0⟩ (.n ⟨16910661553,6,[],0⟩ .x .x) (.n ⟨16926002953,5,[541632094495],0⟩ .x .x)) (.n ⟨16973397029,3,[],0⟩ (.n ⟨16967304607,4,[],32377⟩ .x .x) .x)) (.n ⟨17053243477,7,[2182815165054],0⟩ (.n ⟨17043546271,12,[],463259373⟩ (.n ⟨17042530303,13,[],0⟩ .x .x) (.n ⟨17043685591,5,[],1659⟩ .x .x)) (.n ⟨17057704711,12,[136461637684,139736716992508],383⟩ (.n ⟨17057627119,9,[],0⟩ .x .x) .x))))
theorem t742ok : t742.valid = true := by decide +kernel
def t740 : RowTree := .n ⟨16624183297,1,[],0⟩ t741 t742
theorem t740ok : t740.valid = true := by
  change (_ && t741.valid && t742.valid) = true
  rw [t741ok,t742ok]
  decide +kernel
def t744 : RowTree := (.n ⟨17114176501,5,[],0⟩ (.n ⟨17086242307,9,[],89802861⟩ (.n ⟨17064441979,8,[],1783⟩ (.n ⟨17063215993,2,[],0⟩ (.n ⟨17059774693,9,[8734604642815],0⟩ .x .x) (.n ⟨17063428429,6,[],5423559⟩ .x .x)) (.n ⟨17086193161,5,[],4289⟩ (.n ⟨17066590333,4,[546130890655],0⟩ .x .x) (.n ⟨17086224161,2,[],0⟩ .x .x))) (.n ⟨17103897403,1,[],0⟩ (.n ⟨17098842101,5,[],0⟩ (.n ⟨17089281493,1,[],0⟩ .x .x) (.n ⟨17099316979,2,[],0⟩ .x .x)) (.n ⟨17111384041,2,[],0⟩ (.n ⟨17109999139,5,[],6083915351⟩ .x .x) .x))) (.n ⟨17238508297,4,[],0⟩ (.n ⟨17122894507,1,[],7673⟩ (.n ⟨17114500861,10,[136916006887,2190656110207],2342550361⟩ (.n ⟨17114179561,6,[547653745948],0⟩ .x .x) (.n ⟨17114511829,1,[],3545⟩ .x .x)) (.n ⟨17221740953,2,[275547855247],0⟩ (.n ⟨17176674313,15,[140711315972095],0⟩ .x .x) .x)) (.n ⟨17249270431,12,[2207906615164,141306023370751],0⟩ (.n ⟨17246846207,8,[4415192628988],22725973⟩ (.n ⟨17245880131,2,[],0⟩ .x .x) (.n ⟨17249249791,7,[551975993308],0⟩ .x .x)) (.n ⟨17251958233,2,[],0⟩ (.n ⟨17249983501,9,[35327966210047],11373805633391⟩ .x .x) .x))))
theorem t744ok : t744.valid = true := by decide +kernel
def t745 : RowTree := (.n ⟨17705711587,7,[],0⟩ (.n ⟨17668428461,1,[],0⟩ (.n ⟨17512522379,1,[],0⟩ (.n ⟨17347504339,2,[],0⟩ (.n ⟨17255553463,2,[],0⟩ .x .x) (.n ⟨17510376587,1,[],0⟩ .x .x)) (.n ⟨17655818563,2,[],0⟩ (.n ⟨17650395127,7,[],2033⟩ .x .x) .x)) (.n ⟨17701673131,7,[9063256643070],715153515⟩ (.n ⟨17674100329,3,[565571210524],0⟩ (.n ⟨17670551813,1,[],0⟩ .x .x) (.n ⟨17674115113,1,[],0⟩ .x .x)) (.n ⟨17702011879,3,[141616095031],0⟩ (.n ⟨17701678579,4,[],0⟩ .x .x) .x))) (.n ⟨18409072219,8,[],25063⟩ (.n ⟨18248119849,2,[],0⟩ (.n ⟨17874417091,6,[],2615862873⟩ (.n ⟨17713113077,2,[],0⟩ .x .x) (.n ⟨17874447967,6,[142995583735,2287929339774],0⟩ .x .x)) (.n ⟨18409047529,5,[147272380228],308863⟩ (.n ⟨18406572721,1,[],32487⟩ .x .x) .x)) (.n ⟨18428090017,5,[],60621⟩ (.n ⟨18426683263,4,[],0⟩ (.n ⟨18412316813,9,[],41894373⟩ .x .x) (.n ⟨18426690943,3,[],0⟩ .x .x)) (.n ⟨18530725321,2,[],0⟩ (.n ⟨18493096183,8,[],3634531⟩ .x .x) .x))))
theorem t745ok : t745.valid = true := by decide +kernel
def t743 : RowTree := .n ⟨17254584961,10,[],65187296259433⟩ t744 t745
theorem t743ok : t743.valid = true := by
  change (_ && t744.valid && t745.valid) = true
  rw [t744ok,t745ok]
  decide +kernel
def t739 : RowTree := .n ⟨17057724619,5,[],2552886261⟩ t740 t743
theorem t739ok : t739.valid = true := by
  change (_ && t740.valid && t743.valid) = true
  rw [t740ok,t743ok]
  decide +kernel
def t748 : RowTree := (.n ⟨18756779353,5,[600216939295],0⟩ (.n ⟨18635772031,7,[149086176244],849885⟩ (.n ⟨18604610953,6,[],467⟩ (.n ⟨18573193207,9,[148585545654],0⟩ (.n ⟨18553992643,13,[],13844803⟩ .x .x) (.n ⟨18593742721,1,[148749941764],0⟩ .x .x)) (.n ⟨18610388611,4,[],189305⟩ (.n ⟨18607007731,16,[2438857717317631],893773⟩ .x .x) (.n ⟨18635762689,1,[],0⟩ .x .x))) (.n ⟨18751222177,6,[],0⟩ (.n ⟨18750036601,4,[150000292804],0⟩ (.n ⟨18740113411,1,[149920907287],0⟩ .x .x) (.n ⟨18751158829,10,[],479⟩ .x .x)) (.n ⟨18753492979,1,[],0⟩ (.n ⟨18753486847,11,[38407141062655],0⟩ .x .x) .x))) (.n ⟨18860080009,4,[],0⟩ (.n ⟨18784636201,24,[],10243386258528868516199⟩ (.n ⟨18756873781,5,[600219960991],0⟩ (.n ⟨18756779869,2,[],721⟩ .x .x) (.n ⟨18782380741,1,[],0⟩ .x .x)) (.n ⟨18860016001,2,[],0⟩ (.n ⟨18784673731,4,[],6369⟩ .x .x) .x)) (.n ⟨18983172329,4,[],106731⟩ (.n ⟨18978180103,4,[],0⟩ (.n ⟨18958402921,2,[],0⟩ .x .x) (.n ⟨18983090029,13,[],552313⟩ .x .x)) (.n ⟨19006237843,2,[],0⟩ (.n ⟨18983419831,2,[],0⟩ .x .x) .x))))
theorem t748ok : t748.valid = true := by decide +kernel
def t749 : RowTree := (.n ⟨19668630391,6,[2517584690044],0⟩ (.n ⟨19220922307,4,[153767378455],0⟩ (.n ⟨19182627047,2,[306922032750],0⟩ (.n ⟨19124201209,4,[152993609671],0⟩ (.n ⟨19008548339,6,[],0⟩ .x .x) (.n ⟨19126449493,1,[],0⟩ .x .x)) (.n ⟨19220885707,1,[],0⟩ (.n ⟨19192574209,12,[],1377⟩ .x .x) .x)) (.n ⟨19586909677,4,[],0⟩ (.n ⟨19336290257,1,[],0⟩ (.n ⟨19302970657,1,[154423765254],0⟩ .x .x) (.n ⟨19440295003,1,[],0⟩ .x .x)) (.n ⟨19595507713,5,[],4577⟩ (.n ⟨19591271299,10,[10030730905084],54947544651⟩ .x .x) .x))) (.n ⟨19708359841,7,[157666878724],0⟩ (.n ⟨19698449173,3,[],0⟩ (.n ⟨19691321623,4,[],0⟩ (.n ⟨19686048499,10,[40317027325950],110838337⟩ .x .x) (.n ⟨19692443647,7,[],0⟩ .x .x)) (.n ⟨19706600377,5,[],0⟩ (.n ⟨19705991611,4,[630591731550],0⟩ .x .x) .x)) (.n ⟨19714801633,12,[630873652255],329⟩ (.n ⟨19712282263,1,[],0⟩ (.n ⟨19708472617,8,[],975⟩ .x .x) (.n ⟨19714764061,8,[157718112487],231⟩ .x .x)) (.n ⟨19838987017,1,[],584057⟩ (.n ⟨19729601041,8,[],24819⟩ .x .x) .x))))
theorem t749ok : t749.valid = true := by decide +kernel
def t747 : RowTree := .n ⟨19008531343,4,[608273002975],0⟩ t748 t749
theorem t747ok : t747.valid = true := by
  change (_ && t748.valid && t749.valid) = true
  rw [t748ok,t749ok]
  decide +kernel
def t751 : RowTree := (.n ⟨20095788259,2,[160766306068],0⟩ (.n ⟨20008882759,7,[],975⟩ (.n ⟨19912786709,5,[],0⟩ (.n ⟨19850085331,4,[],70735199⟩ (.n ⟨19841050099,1,[],226153⟩ .x .x) (.n ⟨19857049567,4,[158856396535],0⟩ .x .x)) (.n ⟨19948837633,8,[],0⟩ (.n ⟨19941298441,4,[159530387527],0⟩ .x .x) (.n ⟨19979283601,3,[],178917⟩ .x .x))) (.n ⟨20019921793,5,[],0⟩ (.n ⟨20012452609,12,[],0⟩ (.n ⟨20012313493,2,[],0⟩ .x .x) (.n ⟨20012463673,4,[640398837535],0⟩ .x .x)) (.n ⟨20067871543,5,[],0⟩ (.n ⟨20042883841,7,[],130043⟩ .x .x) .x))) (.n ⟨20191705087,8,[],733⟩ (.n ⟨20166054367,1,[],0⟩ (.n ⟨20105908309,4,[],980859⟩ (.n ⟨20096594509,4,[160772756070],28511⟩ .x .x) (.n ⟨20118051601,3,[],241⟩ .x .x)) (.n ⟨20191618621,9,[],3551⟩ (.n ⟨20180330917,6,[],142707⟩ .x .x) .x)) (.n ⟨20276123323,5,[],0⟩ (.n ⟨20201996209,1,[161615969668],0⟩ (.n ⟨20197003093,6,[],0⟩ .x .x) (.n ⟨20262523201,1,[],0⟩ .x .x)) (.n ⟨20328142759,6,[162625142068],0⟩ (.n ⟨20279945447,6,[],4815⟩ .x .x) .x))))
theorem t751ok : t751.valid = true := by decide +kernel
def t752 : RowTree := (.n ⟨20501596601,4,[],0⟩ (.n ⟨20362645711,5,[162901165684],0⟩ (.n ⟨20332827649,6,[],33309651⟩ (.n ⟨20331814729,3,[],0⟩ (.n ⟨20329351423,5,[],0⟩ .x .x) (.n ⟨20331826819,6,[2602473832831],0⟩ .x .x)) (.n ⟨20350722979,5,[651223135324],1038152161⟩ (.n ⟨20341587841,2,[],485⟩ .x .x) .x)) (.n ⟨20367540223,12,[],365⟩ (.n ⟨20366433379,1,[],0⟩ (.n ⟨20366205193,7,[10427497058814],339839⟩ .x .x) (.n ⟨20367379369,7,[],603⟩ .x .x)) (.n ⟨20501596037,7,[],720912987⟩ (.n ⟨20499255283,7,[],631⟩ .x .x) .x))) (.n ⟨20632242223,7,[],0⟩ (.n ⟨20506102237,4,[164048817895],0⟩ (.n ⟨20501699249,8,[],98039⟩ (.n ⟨20501601523,7,[],0⟩ .x .x) (.n ⟨20501757763,8,[],123001⟩ .x .x)) (.n ⟨20566016399,5,[],757⟩ (.n ⟨20557998011,4,[],0⟩ .x .x) .x)) (.n ⟨20682597863,8,[5294745052927],0⟩ (.n ⟨20656480153,4,[],0⟩ (.n ⟨20643630793,6,[],0⟩ .x .x) (.n ⟨20679994229,8,[1323519630655],0⟩ .x .x)) (.n ⟨20696618881,12,[165572951044],96213⟩ (.n ⟨20682636487,6,[],500847⟩ .x .x) .x))))
theorem t752ok : t752.valid = true := by decide +kernel
def t750 : RowTree := .n ⟨20328143071,6,[],1529044303694273⟩ t751 t752
theorem t750ok : t750.valid = true := by
  change (_ && t751.valid && t752.valid) = true
  rw [t751ok,t752ok]
  decide +kernel
def t746 : RowTree := .n ⟨19841043991,2,[],4051⟩ t747 t750
theorem t746ok : t746.valid = true := by
  change (_ && t747.valid && t750.valid) = true
  rw [t747ok,t750ok]
  decide +kernel
def t738 : RowTree := .n ⟨18551656969,10,[9498448368127],92077540219⟩ t739 t746
theorem t738ok : t738.valid = true := by
  change (_ && t739.valid && t746.valid) = true
  rw [t739ok,t746ok]
  decide +kernel
def t756 : RowTree := (.n ⟨20993054281,6,[],1127212861529⟩ (.n ⟨20840972161,7,[],5819757⟩ (.n ⟨20828913473,9,[333262615564],0⟩ (.n ⟨20744815751,3,[],0⟩ (.n ⟨20719849937,2,[],343⟩ .x .x) (.n ⟨20824218403,6,[],0⟩ .x .x)) (.n ⟨20838308971,4,[],0⟩ (.n ⟨20831462401,5,[2666427187324],1641⟩ .x .x) (.n ⟨20840906623,10,[],1483883891⟩ .x .x))) (.n ⟨20925151447,5,[],45257⟩ (.n ⟨20883372121,7,[],7585727337811⟩ (.n ⟨20840972287,7,[],323⟩ .x .x) (.n ⟨20906992699,6,[669023766367],241⟩ .x .x)) (.n ⟨20991645403,13,[],42953⟩ (.n ⟨20931856723,3,[],0⟩ .x .x) .x))) (.n ⟨21004913863,13,[672157243615],5717⟩ (.n ⟨20995577179,7,[167964617430],929481⟩ (.n ⟨20994122623,16,[],0⟩ (.n ⟨20993066113,4,[],0⟩ .x .x) (.n ⟨20995345993,6,[],0⟩ .x .x)) (.n ⟨21004510081,7,[],0⟩ (.n ⟨21001865923,11,[],1310015995⟩ .x .x) .x)) (.n ⟨21068324863,5,[],0⟩ (.n ⟨21007273327,3,[],4201⟩ (.n ⟨21005034367,8,[168040274934],0⟩ .x .x) (.n ⟨21040665691,7,[168325325527],359⟩ .x .x)) (.n ⟨21094598881,3,[],321911⟩ (.n ⟨21069954403,6,[],0⟩ .x .x) .x))))
theorem t756ok : t756.valid = true := by decide +kernel
def t757 : RowTree := (.n ⟨21826752511,5,[],349⟩ (.n ⟨21445307623,2,[],0⟩ (.n ⟨21274005097,5,[],0⟩ (.n ⟨21172679377,11,[169381435014],1519⟩ (.n ⟨21168969097,11,[169351752774],1117⟩ .x .x) (.n ⟨21249569791,5,[],12304837⟩ .x .x)) (.n ⟨21290249017,6,[170321992135],0⟩ (.n ⟨21274135747,4,[],0⟩ .x .x) .x)) (.n ⟨21804536147,6,[5581961253630],0⟩ (.n ⟨21782706937,1,[],0⟩ (.n ⟨21632273851,1,[],0⟩ .x .x) (.n ⟨21786678421,6,[],4175057⟩ .x .x)) (.n ⟨21820228267,4,[],359⟩ (.n ⟨21814855927,5,[],485⟩ .x .x) .x))) (.n ⟨21992046463,7,[],4955⟩ (.n ⟨21988045441,3,[],0⟩ (.n ⟨21958167193,8,[],0⟩ (.n ⟨21955423879,7,[],48193⟩ .x .x) (.n ⟨21976225361,2,[],1239⟩ .x .x)) (.n ⟨21992041087,10,[175936328695],1117⟩ (.n ⟨21988050943,8,[],113491⟩ .x .x) .x)) (.n ⟨22166930647,4,[],2007⟩ (.n ⟨22003255789,3,[704104185244],0⟩ (.n ⟨21999277063,11,[],66308689⟩ .x .x) (.n ⟨22164145621,4,[709252659870],0⟩ .x .x)) (.n ⟨22194201133,1,[],0⟩ (.n ⟨22176868093,3,[],143971⟩ .x .x) .x))))
theorem t757ok : t757.valid = true := by decide +kernel
def t755 : RowTree := .n ⟨21099962857,3,[],0⟩ t756 t757
theorem t755ok : t755.valid = true := by
  change (_ && t756.valid && t757.valid) = true
  rw [t756ok,t757ok]
  decide +kernel
def t759 : RowTree := (.n ⟨22753042037,5,[],28507⟩ (.n ⟨22362054433,2,[],0⟩ (.n ⟨22341019609,3,[],0⟩ (.n ⟨22330998593,3,[],260035⟩ (.n ⟨22330697341,3,[],0⟩ .x .x) (.n ⟨22338683593,2,[],0⟩ .x .x)) (.n ⟨22358392789,9,[2861874276988],467707⟩ (.n ⟨22351160863,7,[],1529⟩ .x .x) (.n ⟨22358392831,6,[],0⟩ .x .x))) (.n ⟨22703584147,5,[],6830296426873⟩ (.n ⟨22515288727,6,[180122309814],0⟩ (.n ⟨22515023861,1,[],0⟩ .x .x) (.n ⟨22517005123,7,[],0⟩ .x .x)) (.n ⟨22736855569,6,[],453⟩ (.n ⟨22705167187,5,[181641337494],0⟩ .x .x) .x))) (.n ⟨22919950897,6,[],507⟩ (.n ⟨22898112511,1,[],235⟩ (.n ⟨22896722941,8,[2930780536447],857⟩ (.n ⟨22884122593,6,[],0⟩ .x .x) (.n ⟨22896739321,7,[183173914564],13639370605⟩ .x .x)) (.n ⟨22904913931,5,[2931828983164],0⟩ (.n ⟨22902265303,8,[],231⟩ .x .x) .x)) (.n ⟨22933273591,7,[733864754908],0⟩ (.n ⟨22928717233,5,[],0⟩ (.n ⟨22922189161,7,[733510053150],108481⟩ .x .x) (.n ⟨22930347829,3,[],733⟩ .x .x)) (.n ⟨23081073313,9,[],0⟩ (.n ⟨22933274311,3,[733864777948],76655⟩ .x .x) .x))))
theorem t759ok : t759.valid = true := by decide +kernel
def t760 : RowTree := (.n ⟨24262751449,6,[],20829415⟩ (.n ⟨23622320117,8,[],290919⟩ (.n ⟨23434875787,4,[],3799⟩ (.n ⟨23148842833,3,[740762970654],0⟩ (.n ⟨23085272701,11,[],14830584980457413179605⟩ .x .x) (.n ⟨23317117801,3,[746147769631],0⟩ .x .x)) (.n ⟨23622252533,8,[24189186593791],324929⟩ (.n ⟨23437724651,1,[],0⟩ .x .x) .x)) (.n ⟨24242965321,6,[3103099561084],41455⟩ (.n ⟨24225926609,1,[],0⟩ (.n ⟨24049337857,4,[],0⟩ .x .x) (.n ⟨24242934211,7,[193943473687],1019279226519935⟩ .x .x)) (.n ⟨24255709063,4,[],637⟩ (.n ⟨24242965381,7,[],603⟩ .x .x) .x))) (.n ⟨24430795423,7,[],5853⟩ (.n ⟨24288694501,1,[],0⟩ (.n ⟨24264467027,6,[],485⟩ (.n ⟨24263071411,2,[],0⟩ .x .x) (.n ⟨24264545021,4,[],1753⟩ .x .x)) (.n ⟨24421302593,2,[],0⟩ (.n ⟨24417509401,7,[781360300831],349⟩ .x .x) .x)) (.n ⟨24457359457,1,[],0⟩ (.n ⟨24438243281,4,[],0⟩ (.n ⟨24431222833,6,[],0⟩ .x .x) (.n ⟨24453781129,4,[],0⟩ .x .x)) (.n ⟨24473708191,10,[195789665527],260969⟩ (.n ⟨24467232193,1,[],0⟩ .x .x) .x))))
theorem t760ok : t760.valid = true := by decide +kernel
def t758 : RowTree := .n ⟨23082543103,11,[],2149⟩ t759 t760
theorem t758ok : t758.valid = true := by
  change (_ && t759.valid && t760.valid) = true
  rw [t759ok,t760ok]
  decide +kernel
def t754 : RowTree := .n ⟨22223479867,7,[2844605422974],0⟩ t755 t758
theorem t754ok : t754.valid = true := by
  change (_ && t755.valid && t758.valid) = true
  rw [t755ok,t758ok]
  decide +kernel
def t763 : RowTree := (.n ⟨25035728947,7,[],155938251089⟩ (.n ⟨24870975487,15,[],0⟩ (.n ⟨24680239057,1,[],7899⟩ (.n ⟨24678794143,8,[],41549⟩ (.n ⟨24645732649,1,[],1525⟩ .x .x) (.n ⟨24680053891,4,[],7422295⟩ .x .x)) (.n ⟨24868211831,4,[],0⟩ (.n ⟨24850188883,1,[],0⟩ .x .x) (.n ⟨24870853321,5,[3183469225087],1991⟩ .x .x))) (.n ⟨25032708587,4,[],961⟩ (.n ⟨25002316783,4,[],0⟩ (.n ⟨24874487167,5,[],479⟩ .x .x) (.n ⟨25031216257,4,[],1995⟩ .x .x)) (.n ⟨25035603599,1,[],0⟩ (.n ⟨25032744067,5,[200261952535],0⟩ .x .x) .x))) (.n ⟨25232739929,8,[25838325687295],231⟩ (.n ⟨25194985897,5,[],371⟩ (.n ⟨25055339933,7,[1603541755711],735715⟩ (.n ⟨25043424589,7,[],144545787760201⟩ .x .x) (.n ⟨25194763537,1,[],24943⟩ .x .x)) (.n ⟨25229852671,8,[201838821367],2919⟩ (.n ⟨25228312567,9,[],1374110851141⟩ .x .x) .x)) (.n ⟨25306393267,1,[],144243⟩ (.n ⟨25257455119,3,[],0⟩ (.n ⟨25232740327,9,[],5882705⟩ .x .x) (.n ⟨25262622449,3,[],0⟩ .x .x)) (.n ⟨25435242493,10,[],359287⟩ (.n ⟨25432129417,1,[],0⟩ .x .x) .x))))
theorem t763ok : t763.valid = true := by decide +kernel
def t764 : RowTree := (.n ⟨25506868753,3,[],0⟩ (.n ⟨25469640577,6,[3260113993854],28903⟩ (.n ⟨25467874087,4,[203742992695],0⟩ (.n ⟨25456996759,7,[3258495585148],64067⟩ (.n ⟨25456431103,7,[],4012307837⟩ .x .x) (.n ⟨25464776713,3,[814872854814],0⟩ .x .x)) (.n ⟨25467939103,7,[13039584820735],0⟩ (.n ⟨25467926863,6,[],0⟩ .x .x) .x)) (.n ⟨25471181089,1,[],0⟩ (.n ⟨25470664831,6,[],14599401⟩ (.n ⟨25470579361,5,[],1619⟩ .x .x) (.n ⟨25470975613,4,[],0⟩ .x .x)) (.n ⟨25503988849,5,[],244695⟩ (.n ⟨25473813289,6,[3260648100991],0⟩ .x .x) .x))) (.n ⟨25677455623,6,[],0⟩ (.n ⟨25670115613,8,[],0⟩ (.n ⟨25667031007,1,[],0⟩ (.n ⟨25666520707,1,[205332165654],0⟩ .x .x) (.n ⟨25668067213,7,[],235⟩ .x .x)) (.n ⟨25674394111,14,[205395152884,52581159139327],365⟩ (.n ⟨25673132791,15,[821540249310,52578575955967,210314303823870,3365028861181951],492862919⟩ .x .x) .x)) (.n ⟨25685590657,4,[205484725254],0⟩ (.n ⟨25685344417,9,[],3866463⟩ (.n ⟨25682774017,1,[],0⟩ .x .x) (.n ⟨25685392351,11,[210414734139391],17022714757605⟩ .x .x)) (.n ⟨25685917687,7,[],751⟩ (.n ⟨25685867173,7,[],0⟩ .x .x) .x))))
theorem t764ok : t764.valid = true := by decide +kernel
def t762 : RowTree := .n ⟨25435307773,13,[13022877579774],0⟩ t763 t764
theorem t762ok : t762.valid = true := by
  change (_ && t763.valid && t764.valid) = true
  rw [t763ok,t764ok]
  decide +kernel
def t766 : RowTree := (.n ⟨26466178087,5,[],0⟩ (.n ⟨26125082497,5,[],349⟩ (.n ⟨26119864321,1,[],235⟩ (.n ⟨25764487183,10,[],0⟩ (.n ⟨25761391237,2,[],323⟩ .x .x) (.n ⟨25765406753,2,[],0⟩ .x .x)) (.n ⟨26124697429,3,[],0⟩ (.n ⟨26121348151,3,[],373320676565⟩ .x .x) (.n ⟨26124713941,1,[],0⟩ .x .x))) (.n ⟨26322297829,1,[],0⟩ (.n ⟨26144945443,7,[],0⟩ (.n ⟨26125948129,6,[],78927⟩ .x .x) (.n ⟨26305645321,5,[],326987⟩ .x .x)) (.n ⟨26330716603,9,[],323⟩ (.n ⟨26325473737,7,[],10181265095⟩ .x .x) .x))) (.n ⟨26595026173,13,[],235⟩ (.n ⟨26553936019,3,[],653419⟩ (.n ⟨26553563689,4,[],0⟩ (.n ⟨26550009523,4,[],0⟩ .x .x) (.n ⟨26553929701,1,[212431437604],0⟩ .x .x)) (.n ⟨26589326173,4,[],0⟩ (.n ⟨26572320871,5,[],2612445513⟩ .x .x) .x)) (.n ⟨26608610911,12,[],1247⟩ (.n ⟨26608588387,3,[],0⟩ (.n ⟨26608454431,8,[],44179041787619077995⟩ .x .x) (.n ⟨26608610899,8,[212868887188],419348809⟩ .x .x)) (.n ⟨26751898111,6,[],926833⟩ (.n ⟨26608664563,9,[],0⟩ .x .x) .x))))
theorem t766ok : t766.valid = true := by decide +kernel
def t767 : RowTree := (.n ⟨27315955399,3,[],0⟩ (.n ⟨26888355817,5,[],0⟩ (.n ⟨26823413587,2,[],47203⟩ (.n ⟨26784719047,6,[],25327⟩ (.n ⟨26784716473,3,[],0⟩ .x .x) (.n ⟨26784825241,5,[3428457630847],0⟩ .x .x)) (.n ⟨26886865507,7,[],1501⟩ (.n ⟨26865482897,3,[],2045⟩ .x .x) .x)) (.n ⟨27107850271,9,[],108611685⟩ (.n ⟨27034648567,7,[],5392463⟩ (.n ⟨27017595487,5,[],10170876141⟩ .x .x) (.n ⟨27044761939,3,[865432382044],881⟩ .x .x)) (.n ⟨27144638509,2,[],373⟩ (.n ⟨27112443913,11,[867598205214],343⟩ .x .x) .x))) (.n ⟨27427766941,1,[],0⟩ (.n ⟨27399343159,5,[876778981084,3507115924350],0⟩ (.n ⟨27329042611,1,[],0⟩ (.n ⟨27317565929,4,[],124365⟩ .x .x) (.n ⟨27368305687,7,[],0⟩ .x .x)) (.n ⟨27425741821,5,[],7132168521⟩ (.n ⟨27399536767,7,[3507140706175],341⟩ .x .x) .x)) (.n ⟨27431220127,1,[],231⟩ (.n ⟨27429457333,5,[],0⟩ (.n ⟨27428421967,3,[],0⟩ .x .x) (.n ⟨27429492511,5,[],275275⟩ .x .x)) (.n ⟨27577678897,2,[],42229⟩ (.n ⟨27431268223,13,[],0⟩ .x .x) .x))))
theorem t767ok : t767.valid = true := by decide +kernel
def t765 : RowTree := .n ⟨26774670367,5,[],3302081⟩ t766 t767
theorem t765ok : t765.valid = true := by
  change (_ && t766.valid && t767.valid) = true
  rw [t766ok,t767ok]
  decide +kernel
def t761 : RowTree := .n ⟨25699532863,8,[],0⟩ t762 t765
theorem t761ok : t761.valid = true := by
  change (_ && t762.valid && t765.valid) = true
  rw [t762ok,t765ok]
  decide +kernel
def t753 : RowTree := .n ⟨24473891851,1,[],0⟩ t754 t761
theorem t753ok : t753.valid = true := by
  change (_ && t754.valid && t761.valid) = true
  rw [t754ok,t761ok]
  decide +kernel
def t737 : RowTree := .n ⟨20715069469,4,[],44501⟩ t738 t753
theorem t737ok : t737.valid = true := by
  change (_ && t738.valid && t753.valid) = true
  rw [t738ok,t753ok]
  decide +kernel
def t705 : RowTree := .n ⟨16366174207,11,[130929393655],721⟩ t706 t737
theorem t705ok : t705.valid = true := by
  change (_ && t706.valid && t737.valid) = true
  rw [t706ok,t737ok]
  decide +kernel
def t641 : RowTree := .n ⟨9806867593,9,[],6275313⟩ t642 t705
theorem t641ok : t641.valid = true := by
  change (_ && t642.valid && t705.valid) = true
  rw [t642ok,t705ok]
  decide +kernel
def t513 : RowTree := .n ⟨4173297281,1,[],0⟩ t514 t641
theorem t513ok : t513.valid = true := by
  change (_ && t514.valid && t641.valid) = true
  rw [t514ok,t641ok]
  decide +kernel
def t775 : RowTree := (.n ⟨27811063891,6,[],0⟩ (.n ⟨27689169331,4,[],0⟩ (.n ⟨27645450493,7,[884654415774],0⟩ (.n ⟨27615079441,8,[14138920673788],34718427⟩ (.n ⟨27610240201,5,[],0⟩ .x .x) (.n ⟨27643340419,10,[],0⟩ .x .x)) (.n ⟨27648641023,5,[],3321537⟩ (.n ⟨27648509953,3,[],0⟩ .x .x) (.n ⟨27685683673,7,[],2769⟩ .x .x))) (.n ⟨27763597301,4,[],5103⟩ (.n ⟨27695643859,8,[886260603484],0⟩ (.n ⟨27690715783,6,[],0⟩ .x .x) (.n ⟨27699129133,5,[],3289049⟩ .x .x)) (.n ⟨27765072829,3,[888482330524],0⟩ (.n ⟨27764950489,10,[],1853213825209665572347⟩ .x .x) .x))) (.n ⟨27913852927,9,[223310823414],26443⟩ (.n ⟨27897096193,8,[14283313250814],0⟩ (.n ⟨27848581879,1,[222788655031],0⟩ (.n ⟨27825344419,10,[],1605284564388309⟩ .x .x) (.n ⟨27869043593,7,[445904697484],470651⟩ .x .x)) (.n ⟨27913666573,5,[],1247⟩ (.n ⟨27900455329,3,[],0⟩ .x .x) .x)) (.n ⟨27987368503,1,[],0⟩ (.n ⟨27917234143,8,[],0⟩ (.n ⟨27917207539,18,[],961131830591853⟩ .x .x) (.n ⟨27917287411,18,[228698418470908],1213318111⟩ .x .x)) (.n ⟨28004352043,3,[],0⟩ (.n ⟨27999270883,6,[],1031511⟩ .x .x) .x))))
theorem t775ok : t775.valid = true := by decide +kernel
def t776 : RowTree := (.n ⟨28442371063,4,[],0⟩ (.n ⟨28222015279,8,[3612417955710,14449671822847],373729⟩ (.n ⟨28214296189,10,[],41589⟩ (.n ⟨28048054133,3,[448768866127],0⟩ (.n ⟨28005287077,4,[],2037⟩ .x .x) (.n ⟨28125682499,1,[],0⟩ .x .x)) (.n ⟨28219736191,7,[225757889527,14448504929790],365⟩ (.n ⟨28219730689,3,[],0⟩ .x .x) (.n ⟨28221852961,13,[231193419456511],359⟩ .x .x))) (.n ⟨28230850891,5,[],2376857445⟩ (.n ⟨28223589481,4,[],141537⟩ (.n ⟨28222082887,6,[],0⟩ .x .x) (.n ⟨28228739029,5,[3613278595710],0⟩ .x .x)) (.n ⟨28438625171,4,[455018002735],0⟩ (.n ⟨28246685569,6,[],28927⟩ .x .x) .x))) (.n ⟨28551214807,7,[],0⟩ (.n ⟨28465516711,2,[227724133684],0⟩ (.n ⟨28451012263,10,[],0⟩ (.n ⟨28447538953,6,[],0⟩ .x .x) (.n ⟨28463798719,3,[],0⟩ .x .x)) (.n ⟨28495882549,1,[227967060390],0⟩ (.n ⟨28495877131,2,[],0⟩ .x .x) .x)) (.n ⟨28781276221,11,[],6595035501⟩ (.n ⟨28617157321,1,[],0⟩ (.n ⟨28556074961,6,[],0⟩ .x .x) (.n ⟨28736072353,2,[],0⟩ .x .x)) (.n ⟨29136697951,5,[],42861⟩ (.n ⟨28957037701,8,[],0⟩ .x .x) .x))))
theorem t776ok : t776.valid = true := by decide +kernel
def t774 : RowTree := .n ⟨28004796289,5,[224038370311],4547⟩ t775 t776
theorem t774ok : t774.valid = true := by
  change (_ && t775.valid && t776.valid) = true
  rw [t775ok,t776ok]
  decide +kernel
def t778 : RowTree := (.n ⟨29913717289,7,[3828955812990],571717⟩ (.n ⟨29813054191,6,[],0⟩ (.n ⟨29680074751,5,[237440598004],589⟩ (.n ⟨29461461661,11,[],0⟩ (.n ⟨29240236177,1,[],0⟩ .x .x) (.n ⟨29499141283,1,[],0⟩ .x .x)) (.n ⟨29696494327,7,[],552313⟩ (.n ⟨29693067487,3,[],0⟩ .x .x) (.n ⟨29696635933,8,[950292349854],0⟩ .x .x))) (.n ⟨29862374359,6,[],68797407⟩ (.n ⟨29862327233,5,[],1133⟩ (.n ⟨29856960137,3,[],0⟩ .x .x) (.n ⟨29862362269,6,[],88320689101⟩ .x .x)) (.n ⟨29913416833,5,[],0⟩ (.n ⟨29876503231,5,[],0⟩ .x .x) .x))) (.n ⟨30145166257,5,[],1395⟩ (.n ⟨30047412257,1,[],0⟩ (.n ⟨29954736127,7,[3834206224255],0⟩ (.n ⟨29915514763,1,[],0⟩ .x .x) (.n ⟨30043629731,1,[],0⟩ .x .x)) (.n ⟨30050911411,3,[],0⟩ (.n ⟨30048934231,5,[],0⟩ .x .x) .x)) (.n ⟨30190596239,3,[],0⟩ (.n ⟨30146710897,1,[],0⟩ (.n ⟨30146708467,1,[],0⟩ .x .x) (.n ⟨30185139739,5,[3863697886588],47215⟩ .x .x)) (.n ⟨30237911293,1,[],0⟩ (.n ⟨30208378747,2,[],1871⟩ .x .x) .x))))
theorem t778ok : t778.valid = true := by decide +kernel
def t779 : RowTree := (.n ⟨31339504043,7,[501432064684],61283⟩ (.n ⟨30609413969,3,[],0⟩ (.n ⟨30584804609,2,[],0⟩ (.n ⟨30388363007,4,[],57563⟩ (.n ⟨30387619117,3,[243100952935],0⟩ .x .x) (.n ⟨30411867781,11,[3892719075964],27597⟩ .x .x)) (.n ⟨30601401197,1,[],0⟩ (.n ⟨30584847871,14,[],34345049342293⟩ .x .x) .x)) (.n ⟨31098517831,8,[15922441129468],27391⟩ (.n ⟨30838881881,6,[],0⟩ (.n ⟨30707164219,4,[],5717⟩ .x .x) (.n ⟨30851144087,3,[],0⟩ .x .x)) (.n ⟨31144391737,5,[],5366769⟩ (.n ⟨31098540353,3,[],0⟩ .x .x) .x))) (.n ⟨31486827373,5,[],0⟩ (.n ⟨31408414831,1,[],0⟩ (.n ⟨31390581961,5,[],7383⟩ (.n ⟨31373280313,6,[],0⟩ .x .x) (.n ⟨31396586929,1,[],4477⟩ .x .x)) (.n ⟨31480629643,5,[],0⟩ (.n ⟨31427672603,6,[502842761647,8045484186367],3667⟩ .x .x) .x)) (.n ⟨31675141613,9,[],12154390478685⟩ (.n ⟨31637471113,11,[],8727418353⟩ (.n ⟨31527636451,7,[],143109000294259⟩ .x .x) (.n ⟨31641684931,8,[253133479447,16200542684670],323⟩ .x .x)) (.n ⟨31687921711,3,[],3663477⟩ (.n ⟨31682115337,5,[],1345⟩ .x .x) .x))))
theorem t779ok : t779.valid = true := by decide +kernel
def t777 : RowTree := .n ⟨30378761641,2,[],0⟩ t778 t779
theorem t777ok : t777.valid = true := by
  change (_ && t778.valid && t779.valid) = true
  rw [t778ok,t779ok]
  decide +kernel
def t773 : RowTree := .n ⟨29231331301,4,[],0⟩ t774 t777
theorem t773ok : t773.valid = true := by
  change (_ && t774.valid && t777.valid) = true
  rw [t774ok,t777ok]
  decide +kernel
def t782 : RowTree := (.n ⟨32493017437,6,[],0⟩ (.n ⟨32424591361,5,[],597⟩ (.n ⟨32266192963,6,[],331⟩ (.n ⟨32212898617,3,[],0⟩ (.n ⟨32207410069,3,[1030637122204],28913⟩ .x .x) (.n ⟨32256136729,3,[258049093830],0⟩ .x .x)) (.n ⟨32420750521,1,[],0⟩ (.n ⟨32418670621,1,[],763⟩ .x .x) (.n ⟨32422544629,8,[1037521428127,16600342850047],5713⟩ .x .x))) (.n ⟨32470467817,4,[],0⟩ (.n ⟨32467009087,5,[259736072695],0⟩ (.n ⟨32426626663,4,[],424545⟩ .x .x) (.n ⟨32468599909,1,[],0⟩ .x .x)) (.n ⟨32476626817,4,[],688097⟩ (.n ⟨32470985191,4,[],0⟩ .x .x) .x))) (.n ⟨32673935743,8,[],0⟩ (.n ⟨32557663753,7,[],41845⟩ (.n ⟨32496025273,4,[],0⟩ (.n ⟨32493268897,3,[],1991⟩ .x .x) (.n ⟨32553588817,4,[260428710535],0⟩ .x .x)) (.n ⟨32673919363,5,[],0⟩ (.n ⟨32573320303,3,[],0⟩ .x .x) .x)) (.n ⟨32681766937,12,[],0⟩ (.n ⟨32679903103,10,[16732110388734],0⟩ (.n ⟨32675883619,6,[],991⟩ .x .x) (.n ⟨32681759623,9,[],0⟩ .x .x)) (.n ⟨32728344577,6,[4189228105855],1641⟩ (.n ⟨32726209051,4,[1047238689628],0⟩ .x .x) .x))))
theorem t782ok : t782.valid = true := by decide +kernel
def t783 : RowTree := (.n ⟨33021886201,9,[67628822939644],13897889143⟩ (.n ⟨32793165001,7,[],10273605⟩ (.n ⟨32748867967,12,[],1501⟩ (.n ⟨32744048257,6,[],0⟩ (.n ⟨32732284033,11,[],0⟩ .x .x) (.n ⟨32747983363,5,[],0⟩ .x .x)) (.n ⟨32749121311,10,[],8589138291⟩ (.n ⟨32748875227,4,[],338167⟩ .x .x) .x)) (.n ⟨32872429141,3,[],3797⟩ (.n ⟨32814002491,5,[1050048079711,4200192318847],0⟩ (.n ⟨32805550649,1,[],0⟩ .x .x) (.n ⟨32841433087,5,[4203703435134],352853⟩ .x .x)) (.n ⟨33013432567,7,[],0⟩ (.n ⟨32992404703,2,[],0⟩ .x .x) .x))) (.n ⟨33247986217,3,[],0⟩ (.n ⟨33092499067,4,[264739992534],0⟩ (.n ⟨33039116479,1,[],0⟩ (.n ⟨33025949569,11,[],633⟩ .x .x) (.n ⟨33077362081,3,[264618896644],0⟩ .x .x)) (.n ⟨33246352417,2,[],30963⟩ (.n ⟨33096665449,4,[],2517⟩ .x .x) .x)) (.n ⟨33273350167,9,[],603⟩ (.n ⟨33271498243,1,[],0⟩ (.n ⟨33252179497,6,[],0⟩ .x .x) (.n ⟨33273151843,6,[],0⟩ .x .x)) (.n ⟨33281218627,10,[68159935748095],1605⟩ (.n ⟨33277345663,7,[],767⟩ .x .x) .x))))
theorem t783ok : t783.valid = true := by decide +kernel
def t781 : RowTree := .n ⟨32731967617,6,[],0⟩ t782 t783
theorem t781ok : t781.valid = true := by
  change (_ && t782.valid && t783.valid) = true
  rw [t782ok,t783ok]
  decide +kernel
def t785 : RowTree := (.n ⟨33866473471,10,[1083727151070,69358537668607],7011⟩ (.n ⟨33748845769,12,[],4454247506232949⟩ (.n ⟨33635744767,6,[],0⟩ (.n ⟨33285860863,11,[1065147547615],373⟩ (.n ⟨33285733633,11,[17042295620095],5713⟩ .x .x) (.n ⟨33396645493,6,[],0⟩ .x .x)) (.n ⟨33645533953,3,[],0⟩ (.n ⟨33641600357,1,[],0⟩ .x .x) (.n ⟨33645547009,2,[],0⟩ .x .x))) (.n ⟨33854137651,1,[],241⟩ (.n ⟨33787277569,4,[],1487⟩ (.n ⟨33749718827,3,[],308711⟩ .x .x) (.n ⟨33821306881,2,[],0⟩ .x .x)) (.n ⟨33862339381,4,[1083594860188],0⟩ (.n ⟨33859849951,6,[],0⟩ .x .x) .x))) (.n ⟨34000917199,6,[],0⟩ (.n ⟨33906686843,3,[],0⟩ (.n ⟨33900334511,5,[],7503⟩ (.n ⟨33872595577,8,[270980764615],0⟩ .x .x) (.n ⟨33902484761,4,[],29385⟩ .x .x)) (.n ⟨33950907841,6,[1086429050908],616137⟩ (.n ⟨33911899393,1,[],0⟩ .x .x) .x)) (.n ⟨34087567879,6,[272700543028],0⟩ (.n ⟨34075049353,2,[],0⟩ (.n ⟨34074984991,6,[272599879924,1090399519711],287201⟩ .x .x) (.n ⟨34081391263,6,[],0⟩ .x .x)) (.n ⟨34115416933,13,[],121611005431⟩ (.n ⟨34115409421,7,[17467089623548],169846291399⟩ .x .x) .x))))
theorem t785ok : t785.valid = true := by decide +kernel
def t786 : RowTree := (.n ⟨34355273761,9,[],731⟩ (.n ⟨34200274163,3,[],0⟩ (.n ⟨34135321147,11,[],1529⟩ (.n ⟨34126449793,10,[],0⟩ (.n ⟨34119516847,9,[],8861549341987293⟩ .x .x) (.n ⟨34133245639,8,[273065965110],231355756621⟩ .x .x)) (.n ⟨34197684193,6,[],0⟩ (.n ⟨34172380819,12,[],1155618390523⟩ .x .x) .x)) (.n ⟨34229001721,7,[],44111⟩ (.n ⟨34222761961,5,[],485⟩ (.n ⟨34219972561,5,[273759780487],341⟩ .x .x) (.n ⟨34226096521,7,[4380940354684],0⟩ .x .x)) (.n ⟨34355150881,8,[],7651671⟩ (.n ⟨34238879071,6,[],0⟩ .x .x) .x))) (.n ⟨34514745973,11,[],0⟩ (.n ⟨34495637461,6,[],5588077⟩ (.n ⟨34493561857,1,[275948494855],0⟩ (.n ⟨34489320601,3,[275914564807],0⟩ .x .x) (.n ⟨34495587967,6,[],999⟩ .x .x)) (.n ⟨34499966959,5,[4415995770751],80971⟩ (.n ⟨34498280413,2,[],0⟩ .x .x) .x)) (.n ⟨35265429517,5,[],603509⟩ (.n ⟨34695282641,5,[],1351⟩ (.n ⟨34515386071,8,[276123088564],1323393611⟩ .x .x) (.n ⟨35025041431,3,[],0⟩ .x .x)) (.n ⟨35300835317,10,[564813365071,144592221458430],0⟩ (.n ⟨35296118323,4,[],0⟩ .x .x) .x))))
theorem t786ok : t786.valid = true := by decide +kernel
def t784 : RowTree := .n ⟨34119351649,6,[4367277011068],3437⟩ t785 t786
theorem t784ok : t784.valid = true := by
  change (_ && t785.valid && t786.valid) = true
  rw [t785ok,t786ok]
  decide +kernel
def t780 : RowTree := .n ⟨33285611521,5,[4260558274687],235⟩ t781 t784
theorem t780ok : t780.valid = true := by
  change (_ && t781.valid && t784.valid) = true
  rw [t781ok,t784ok]
  decide +kernel
def t772 : RowTree := .n ⟨32204934193,1,[],0⟩ t773 t780
theorem t772ok : t772.valid = true := by
  change (_ && t773.valid && t780.valid) = true
  rw [t773ok,t780ok]
  decide +kernel
def t790 : RowTree := (.n ⟨36862711009,15,[],284659250104037107128017⟩ (.n ⟨36811432873,5,[1177965851934],0⟩ (.n ⟨35748825229,7,[],757⟩ (.n ⟨35682123289,2,[],0⟩ (.n ⟨35403346219,6,[1132907079004],0⟩ .x .x) (.n ⟨35734714483,14,[],0⟩ .x .x)) (.n ⟨35748896767,5,[4575858786174],442213⟩ (.n ⟨35748895933,6,[],637⟩ .x .x) (.n ⟨36316290649,8,[],421052651⟩ .x .x))) (.n ⟨36854069761,4,[],849⟩ (.n ⟨36828988691,3,[],0⟩ (.n ⟨36818015137,1,[],0⟩ .x .x) (.n ⟨36853353343,11,[1179307306974],878661⟩ .x .x)) (.n ⟨36860089729,4,[294880717830],0⟩ (.n ⟨36856148761,6,[],341⟩ .x .x) .x))) (.n ⟨37198404739,3,[],473945⟩ (.n ⟨37107949897,5,[4749817586814],0⟩ (.n ⟨37100109961,6,[],2789⟩ (.n ⟨36862820737,4,[],0⟩ .x .x) (.n ⟨37103490883,2,[],0⟩ .x .x)) (.n ⟨37153079167,6,[],0⟩ (.n ⟨37146386413,9,[],323⟩ .x .x) .x)) (.n ⟨37269385831,1,[],0⟩ (.n ⟨37220723059,3,[1191063137887],453⟩ (.n ⟨37216021453,3,[],0⟩ .x .x) (.n ⟨37220777941,7,[],0⟩ .x .x)) (.n ⟨37442598833,3,[],0⟩ (.n ⟨37271544061,7,[],9808455153⟩ .x .x) .x))))
theorem t790ok : t790.valid = true := by decide +kernel
def t791 : RowTree := (.n ⟨38441767207,3,[],0⟩ (.n ⟨38007310867,3,[304058486935],0⟩ (.n ⟨37508536771,4,[],493006807⟩ (.n ⟨37506967693,9,[],0⟩ (.n ⟨37502436163,4,[],0⟩ .x .x) (.n ⟨37507039219,12,[76814416320508],18958642986379481⟩ .x .x)) (.n ⟨37720159891,7,[],1021⟩ (.n ⟨37513568209,5,[],2007⟩ .x .x) (.n ⟨37720162201,5,[],1495⟩ .x .x))) (.n ⟨38301158923,5,[],0⟩ (.n ⟨38016871211,7,[608269939375,9732319030015],0⟩ (.n ⟨38012494423,8,[],371⟩ .x .x) (.n ⟨38248387321,3,[],0⟩ .x .x)) (.n ⟨38369417521,3,[],0⟩ (.n ⟨38365254047,1,[],0⟩ .x .x) .x))) (.n ⟨38883294847,11,[4977061740414],0⟩ (.n ⟨38825512471,2,[],0⟩ (.n ⟨38672580467,1,[],0⟩ (.n ⟨38565666847,2,[],241139⟩ .x .x) (.n ⟨38803168801,3,[],25977⟩ .x .x)) (.n ⟨38881230721,4,[],0⟩ (.n ⟨38880589933,3,[],371⟩ .x .x) .x)) (.n ⟨39121558339,3,[],241⟩ (.n ⟨39077066023,7,[],261728088259⟩ (.n ⟨38885086441,1,[],341⟩ .x .x) (.n ⟨39116783971,5,[],1025627⟩ .x .x)) (.n ⟨39186380833,5,[],0⟩ (.n ⟨39121559167,8,[5007559573375],600959⟩ .x .x) .x))))
theorem t791ok : t791.valid = true := by decide +kernel
def t789 : RowTree := .n ⟨37502246119,6,[],273521128025⟩ t790 t791
theorem t789ok : t789.valid = true := by
  change (_ && t790.valid && t791.valid) = true
  rw [t790ok,t791ok]
  decide +kernel
def t793 : RowTree := (.n ⟨39699816577,2,[],188905⟩ (.n ⟨39417020287,8,[315336162295],229⟩ (.n ⟨39387487903,3,[],0⟩ (.n ⟨39222552151,1,[],0⟩ (.n ⟨39191276911,1,[],0⟩ .x .x) (.n ⟨39384967123,5,[],0⟩ .x .x)) (.n ⟨39416719681,10,[80725441906684],1843347711⟩ (.n ⟨39396898333,5,[],2627⟩ .x .x) (.n ⟨39416907643,24,[322903307411454,1322611947157323774],3949145⟩ .x .x))) (.n ⟨39429490519,5,[315435924151,1261743696607,5046974786428],0⟩ (.n ⟨39424781953,4,[],0⟩ (.n ⟨39424752541,4,[],597⟩ .x .x) (.n ⟨39424790113,6,[],4201⟩ .x .x)) (.n ⟨39429528121,10,[1261744899871],3273⟩ (.n ⟨39429526909,6,[],751034231419⟩ .x .x) .x))) (.n ⟨39940350847,12,[5112364908415],0⟩ (.n ⟨39830561671,7,[1274577973471],782328147⟩ (.n ⟨39714099031,3,[],955698771⟩ (.n ⟨39705109223,6,[2541126990268],3754239⟩ .x .x) (.n ⟨39825572687,4,[],0⟩ .x .x)) (.n ⟨39938340769,4,[],733⟩ (.n ⟨39882595099,10,[1276243043167],5718513⟩ .x .x) .x)) (.n ⟨40024924843,6,[],0⟩ (.n ⟨40021370953,12,[],64965⟩ (.n ⟨40019893813,15,[5245487521857534],3369307⟩ .x .x) (.n ⟨40022260951,4,[320178087604],0⟩ .x .x)) (.n ⟨40026645193,4,[],0⟩ (.n ⟨40024931803,14,[],240855⟩ .x .x) .x))))
theorem t793ok : t793.valid = true := by decide +kernel
def t794 : RowTree := (.n ⟨40677976937,1,[],0⟩ (.n ⟨40383236029,15,[330819469549567],5642772665291102997603⟩ (.n ⟨40333590529,3,[],0⟩ (.n ⟨40196560003,19,[],34809212460730728791⟩ (.n ⟨40085188249,4,[],1619⟩ .x .x) (.n ⟨40218743137,7,[],480324803⟩ .x .x)) (.n ⟨40378461661,6,[],1145⟩ (.n ⟨40337396233,13,[],230053078339⟩ .x .x) .x)) (.n ⟨40511311021,3,[1296361952670],507⟩ (.n ⟨40403992339,3,[],0⟩ (.n ⟨40401388297,4,[],0⟩ .x .x) (.n ⟨40478248717,2,[],0⟩ .x .x)) (.n ⟨40670803969,5,[],4041⟩ (.n ⟨40656285517,5,[],4453⟩ .x .x) .x))) (.n ⟨40802189293,6,[],0⟩ (.n ⟨40734769057,3,[],0⟩ (.n ⟨40694072131,5,[],0⟩ (.n ⟨40683175889,4,[],731⟩ .x .x) (.n ⟨40701204571,7,[325609636567],161870099679⟩ .x .x)) (.n ⟨40796663521,5,[],4160113⟩ (.n ⟨40735002751,9,[],245590842949961⟩ .x .x) .x)) (.n ⟨41003435251,8,[],16333299⟩ (.n ⟨40998510163,9,[],3799⟩ (.n ⟨40995226009,2,[],0⟩ .x .x) (.n ⟨41003203033,1,[],0⟩ .x .x)) (.n ⟨41120955727,7,[],1239⟩ (.n ⟨41003437649,2,[],0⟩ .x .x) .x))))
theorem t794ok : t794.valid = true := by decide +kernel
def t792 : RowTree := .n ⟨40026834943,20,[],108904791⟩ t793 t794
theorem t792ok : t792.valid = true := by
  change (_ && t793.valid && t794.valid) = true
  rw [t793ok,t794ok]
  decide +kernel
def t788 : RowTree := .n ⟨39187073953,3,[1253986366495],0⟩ t789 t792
theorem t788ok : t788.valid = true := by
  change (_ && t789.valid && t792.valid) = true
  rw [t789ok,t792ok]
  decide +kernel
def t797 : RowTree := (.n ⟨41657745389,6,[],261099⟩ (.n ⟨41536940203,5,[],0⟩ (.n ⟨41332215691,9,[],255⟩ (.n ⟨41312979361,2,[],0⟩ (.n ⟨41312973343,6,[],0⟩ .x .x) (.n ⟨41332215391,5,[],33375465⟩ .x .x)) (.n ⟨41393185171,3,[],108579177⟩ (.n ⟨41335125121,9,[330681000967,21163584061948,84654336247807],8497349191⟩ .x .x) (.n ⟨41409494017,1,[],0⟩ .x .x))) (.n ⟨41657506447,6,[],0⟩ (.n ⟨41653305301,3,[],0⟩ (.n ⟨41582099593,1,[],0⟩ .x .x) (.n ⟨41657499571,10,[],948719⟩ .x .x)) (.n ⟨41657708143,6,[],0⟩ (.n ⟨41657708131,6,[],1123⟩ .x .x) .x))) (.n ⟨41914605359,4,[],0⟩ (.n ⟨41719169011,3,[1335013408348],0⟩ (.n ⟨41681495497,3,[333451963974],0⟩ (.n ⟨41658123631,2,[],0⟩ .x .x) (.n ⟨41681825323,3,[1333818410335],0⟩ .x .x)) (.n ⟨41816266951,3,[],0⟩ (.n ⟨41791035313,2,[],0⟩ .x .x) .x)) (.n ⟨41993051263,6,[1343777640414],0⟩ (.n ⟨41986088539,6,[],0⟩ (.n ⟨41983569283,5,[],0⟩ .x .x) (.n ⟨41991154357,10,[],9565155⟩ .x .x)) (.n ⟨42003932161,6,[],849⟩ (.n ⟨41993289049,10,[335946312388],26920029⟩ .x .x) .x))))
theorem t797ok : t797.valid = true := by decide +kernel
def t798 : RowTree := (.n ⟨42412477753,5,[],2261⟩ (.n ⟨42081130849,3,[1346596187164],1879⟩ (.n ⟨42014787319,6,[336118298548],0⟩ (.n ⟨42010068733,11,[],5605⟩ (.n ⟨42008980099,6,[],849⟩ .x .x) (.n ⟨42010148863,12,[],5816561⟩ .x .x)) (.n ⟨42081120943,2,[],0⟩ (.n ⟨42075550123,4,[],5103⟩ .x .x) .x)) (.n ⟨42345358753,9,[],329⟩ (.n ⟨42169903189,5,[],0⟩ (.n ⟨42081331381,6,[],237⟩ .x .x) (.n ⟨42337938193,9,[],3167⟩ .x .x)) (.n ⟨42405019651,5,[],1227⟩ (.n ⟨42345369481,4,[],879⟩ .x .x) .x))) (.n ⟨43626958189,4,[],26617⟩ (.n ⟨43626589393,5,[],721⟩ (.n ⟨43285860469,4,[],1024617⟩ (.n ⟨42543588151,1,[],331⟩ .x .x) (.n ⟨43562603743,8,[],0⟩ .x .x)) (.n ⟨43626698357,4,[],5731⟩ (.n ⟨43626696583,7,[],0⟩ .x .x) .x)) (.n ⟨44001013813,7,[],1253⟩ (.n ⟨43910931121,7,[351287448967,22482396733951],0⟩ (.n ⟨43629696247,4,[],0⟩ .x .x) (.n ⟨43952450593,6,[],0⟩ .x .x)) (.n ⟨44325773047,6,[],0⟩ (.n ⟨44288199841,4,[],0⟩ .x .x) .x))))
theorem t798ok : t798.valid = true := by decide +kernel
def t796 : RowTree := .n ⟨42003964033,3,[],0⟩ t797 t798
theorem t796ok : t796.valid = true := by
  change (_ && t797.valid && t798.valid) = true
  rw [t797ok,t798ok]
  decide +kernel
def t800 : RowTree := (.n ⟨45349694107,4,[],0⟩ (.n ⟨44716823233,1,[],0⟩ (.n ⟨44520930511,1,[356167444084],0⟩ (.n ⟨44374673887,2,[],0⟩ (.n ⟨44353728253,5,[1419319304095],0⟩ .x .x) (.n ⟨44388002893,10,[1420416092574],501583⟩ .x .x)) (.n ⟨44702976649,11,[91551696177150],763647⟩ (.n ⟨44676992131,4,[],2303⟩ .x .x) (.n ⟨44711156491,5,[],6078793⟩ .x .x))) (.n ⟨44931506131,3,[],0⟩ (.n ⟨44723686153,6,[],721⟩ (.n ⟨44722282273,2,[],0⟩ .x .x) (.n ⟨44723930689,3,[],485⟩ .x .x)) (.n ⟨45030047683,1,[],0⟩ (.n ⟨45006979061,5,[],0⟩ .x .x) .x))) (.n ⟨45767896063,5,[],0⟩ (.n ⟨45710498537,4,[731367976591],0⟩ (.n ⟨45430561951,5,[363444495607,1453777982431],583⟩ (.n ⟨45410550911,4,[],2529⟩ .x .x) (.n ⟨45499173373,5,[1455973547934],0⟩ .x .x)) (.n ⟨45762592087,7,[366100736694],0⟩ (.n ⟨45716253539,4,[],0⟩ .x .x) .x)) (.n ⟨45796216831,4,[366369734644],0⟩ (.n ⟨45793429501,4,[],0⟩ (.n ⟨45776556919,10,[1464849821407],33638969786951⟩ .x .x) (.n ⟨45793478641,9,[366347829127],1864156269⟩ .x .x)) (.n ⟨45809837407,6,[],7651777⟩ (.n ⟨45801807871,13,[],5342642891⟩ .x .x) .x))))
theorem t800ok : t800.valid = true := by decide +kernel
def t801 : RowTree := (.n ⟨48036306943,10,[24594589154815],0⟩ (.n ⟨46208829557,3,[],0⟩ (.n ⟨45874547041,3,[],0⟩ (.n ⟨45866548309,6,[366932386468],0⟩ (.n ⟨45864013729,1,[],0⟩ .x .x) (.n ⟨45873176353,2,[],0⟩ .x .x)) (.n ⟨46170533749,11,[],448349159⟩ (.n ⟨45874696321,10,[23487844516350],1323936081⟩ .x .x) .x)) (.n ⟨46875541493,4,[],618111⟩ (.n ⟨46628609641,4,[],0⟩ (.n ⟨46297685587,4,[],1145⟩ .x .x) (.n ⟨46869811201,8,[5999335833727],8822669567⟩ .x .x)) (.n ⟨48030443137,6,[],0⟩ (.n ⟨47414594257,2,[],140383⟩ .x .x) .x))) (.n ⟨48832991399,5,[],0⟩ (.n ⟨48461216641,2,[],0⟩ (.n ⟨48452050289,3,[],0⟩ (.n ⟨48451853311,4,[],1377⟩ .x .x) (.n ⟨48457887463,2,[],0⟩ .x .x)) (.n ⟨48525487291,2,[],0⟩ (.n ⟨48485868421,7,[],613⟩ .x .x) .x)) (.n ⟨48867451421,5,[],0⟩ (.n ⟨48860293921,5,[],0⟩ (.n ⟨48842428511,2,[],0⟩ .x .x) (.n ⟨48861377801,3,[],46705⟩ .x .x)) (.n ⟨48870333839,4,[],0⟩ (.n ⟨48867829601,5,[781885273614],0⟩ .x .x) .x))))
theorem t801ok : t801.valid = true := by decide +kernel
def t799 : RowTree := .n ⟨45839819353,4,[1466874219294],0⟩ t800 t801
theorem t799ok : t799.valid = true := by
  change (_ && t800.valid && t801.valid) = true
  rw [t800ok,t801ok]
  decide +kernel
def t795 : RowTree := .n ⟨44333736961,2,[],0⟩ t796 t799
theorem t795ok : t795.valid = true := by
  change (_ && t796.valid && t799.valid) = true
  rw [t796ok,t799ok]
  decide +kernel
def t787 : RowTree := .n ⟨41262798943,5,[],471519⟩ t788 t795
theorem t787ok : t787.valid = true := by
  change (_ && t788.valid && t795.valid) = true
  rw [t788ok,t795ok]
  decide +kernel
def t771 : RowTree := .n ⟨35396226007,6,[],0⟩ t772 t787
theorem t771ok : t771.valid = true := by
  change (_ && t772.valid && t787.valid) = true
  rw [t772ok,t787ok]
  decide +kernel
def t806 : RowTree := (.n ⟨50459705311,8,[403677642487],27773⟩ (.n ⟨49748767843,3,[],331⟩ (.n ⟨49465242691,6,[],0⟩ (.n ⟨49009881733,4,[],0⟩ (.n ⟨48935545609,3,[],39276755⟩ .x .x) (.n ⟨49353472159,5,[1579311109087],58638949⟩ .x .x)) (.n ⟨49735824361,3,[],76921⟩ (.n ⟨49695485953,4,[],0⟩ .x .x) (.n ⟨49742495743,4,[],0⟩ .x .x))) (.n ⟨50456625151,6,[],88531494757⟩ (.n ⟨50113400713,1,[],0⟩ (.n ⟨50086978153,3,[1602783300895],0⟩ .x .x) (.n ⟨50392596481,2,[403140771847],0⟩ .x .x)) (.n ⟨50459704831,8,[],3885517⟩ (.n ⟨50459320367,4,[],55624559⟩ .x .x) .x))) (.n ⟨50870096881,7,[],0⟩ (.n ⟨50864115061,8,[],1227⟩ (.n ⟨50465480671,6,[1614895381468],0⟩ (.n ⟨50465467121,7,[],0⟩ .x .x) (.n ⟨50609668603,3,[],3254209⟩ .x .x)) (.n ⟨50864250643,8,[1627656020574],0⟩ (.n ⟨50864209687,9,[],0⟩ .x .x) .x)) (.n ⟨50947625689,7,[],0⟩ (.n ⟨50929954147,2,[],0⟩ (.n ⟨50917373233,4,[],3821⟩ .x .x) (.n ⟨50939304649,3,[1630057748764],0⟩ .x .x)) (.n ⟨50959742083,4,[],0⟩ (.n ⟨50953458037,4,[],25447⟩ .x .x) .x))))
theorem t806ok : t806.valid = true := by decide +kernel
def t807 : RowTree := (.n ⟨51371835391,21,[410974683124,6733409208369151],3002285129685412956145⟩ (.n ⟨51354957163,9,[],0⟩ (.n ⟨51342071311,6,[],449⟩ (.n ⟨51335389867,3,[410683118935],0⟩ (.n ⟨51334037533,3,[],128873⟩ .x .x) (.n ⟨51341853049,6,[],0⟩ .x .x)) (.n ⟨51342474751,9,[6571836768124],56575195481⟩ (.n ⟨51342344191,8,[6571820056444],1659⟩ .x .x) (.n ⟨51348788221,6,[1643161223071],760594939⟩ .x .x))) (.n ⟨51365106337,3,[],0⟩ (.n ⟨51362427397,5,[],9663333⟩ (.n ⟨51362412547,9,[],68454460237⟩ .x .x) (.n ⟨51364466977,2,[],0⟩ .x .x)) (.n ⟨51371429677,13,[],601⟩ (.n ⟨51370639843,12,[26301767599614],0⟩ .x .x) .x))) (.n ⟨52655080123,5,[],231⟩ (.n ⟨52639944193,9,[],0⟩ (.n ⟨52249124737,1,[],0⟩ (.n ⟨51398296387,3,[],0⟩ .x .x) (.n ⟨52611215689,6,[1683558902044],0⟩ .x .x)) (.n ⟨52650683863,5,[],0⟩ (.n ⟨52641654343,6,[],0⟩ .x .x) .x)) (.n ⟨52704424699,6,[],189655349079440453⟩ (.n ⟨52674614401,1,[],329⟩ (.n ⟨52660384633,2,[],0⟩ .x .x) (.n ⟨52694286133,2,[],0⟩ .x .x)) (.n ⟨52801567117,7,[6758600590975],6753⟩ (.n ⟨52794821131,1,[],0⟩ .x .x) .x))))
theorem t807ok : t807.valid = true := by decide +kernel
def t805 : RowTree := .n ⟨50969452543,7,[],7233223541⟩ t806 t807
theorem t805ok : t805.valid = true := by
  change (_ && t806.valid && t807.valid) = true
  rw [t806ok,t807ok]
  decide +kernel
def t809 : RowTree := (.n ⟨53322558973,6,[1706321887135],0⟩ (.n ⟨53151137791,8,[425209102327],48963⟩ (.n ⟨53101532191,6,[],18794605⟩ (.n ⟨53090860441,3,[1698907534108],109049⟩ (.n ⟨53085796993,10,[],58311⟩ .x .x) (.n ⟨53101490311,9,[1699247689948,108751852156927],0⟩ .x .x)) (.n ⟨53108276761,7,[],3285⟩ (.n ⟨53108178943,15,[],0⟩ .x .x) (.n ⟨53151137761,1,[],0⟩ .x .x))) (.n ⟨53217221383,7,[],0⟩ (.n ⟨53179962901,6,[],0⟩ (.n ⟨53154037637,4,[3401858408767],0⟩ .x .x) (.n ⟨53210726413,6,[],0⟩ .x .x)) (.n ⟨53217328663,8,[],355⟩ (.n ⟨53217221797,10,[],374471246273⟩ .x .x) .x))) (.n ⟨53646880339,5,[],11981137105⟩ (.n ⟨53569545319,8,[],455⟩ (.n ⟨53450675689,7,[],405595⟩ (.n ⟨53365025689,2,[],241⟩ .x .x) (.n ⟨53490733567,7,[],887⟩ .x .x)) (.n ⟨53646827923,1,[],0⟩ (.n ⟨53613068161,4,[],0⟩ .x .x) .x)) (.n ⟨53773730953,7,[],0⟩ (.n ⟨53730965783,2,[859695452527],0⟩ (.n ⟨53690774593,5,[],0⟩ .x .x) (.n ⟨53773681609,4,[],30307⟩ .x .x)) (.n ⟨53792144353,6,[],1477⟩ (.n ⟨53792140447,6,[],1655⟩ .x .x) .x))))
theorem t809ok : t809.valid = true := by decide +kernel
def t810 : RowTree := (.n ⟨55088392333,3,[],0⟩ (.n ⟨54648356989,7,[27979958778364],0⟩ (.n ⟨54069194023,15,[7086957398982654],18673877⟩ (.n ⟨54035191807,10,[],0⟩ (.n ⟨53864020489,4,[],112709⟩ .x .x) (.n ⟨54062387509,15,[110719769618431],47194941200214889888349⟩ .x .x)) (.n ⟨54215290943,3,[],0⟩ (.n ⟨54193637551,6,[6936785606527],58307⟩ .x .x) .x)) (.n ⟨54858914563,3,[],3525⟩ (.n ⟨54667991131,3,[1749375716191],0⟩ (.n ⟨54658041223,8,[],0⟩ .x .x) (.n ⟨54792103141,5,[1753347300508],0⟩ .x .x)) (.n ⟨55036680409,2,[],0⟩ (.n ⟨55005559837,3,[],0⟩ .x .x) .x))) (.n ⟨55293074593,6,[],0⟩ (.n ⟨55230172873,11,[28277848510974],0⟩ (.n ⟨55155512749,3,[],0⟩ (.n ⟨55097632897,4,[440781063175],0⟩ .x .x) (.n ⟨55155512791,6,[],0⟩ .x .x)) (.n ⟨55290480673,6,[],0⟩ (.n ⟨55286443543,6,[],237⟩ .x .x) .x)) (.n ⟨55381481083,4,[],355⟩ (.n ⟨55297597951,8,[],2342682235⟩ (.n ⟨55297281121,13,[28312207933948],145337042671395146892896728430583⟩ .x .x) (.n ⟨55378285849,1,[443026286791],0⟩ .x .x)) (.n ⟨55397929717,7,[],0⟩ (.n ⟨55391551891,3,[1772529660510],0⟩ .x .x) .x))))
theorem t810ok : t810.valid = true := by decide +kernel
def t808 : RowTree := .n ⟨53855561173,2,[],0⟩ t809 t810
theorem t808ok : t808.valid = true := by
  change (_ && t809.valid && t810.valid) = true
  rw [t809ok,t810ok]
  decide +kernel
def t804 : RowTree := .n ⟨52801568707,3,[],0⟩ t805 t808
theorem t804ok : t804.valid = true := by
  change (_ && t805.valid && t808.valid) = true
  rw [t805ok,t808ok]
  decide +kernel
def t813 : RowTree := (.n ⟨55957712071,6,[],0⟩ (.n ⟨55697051881,3,[],3204327⟩ (.n ⟨55527374837,3,[],1271⟩ (.n ⟨55435253057,3,[],0⟩ (.n ⟨55398367219,7,[1772747751007],779997⟩ .x .x) (.n ⟨55527370783,14,[454880221454334],16494587⟩ .x .x)) (.n ⟨55622092591,4,[],680739147⟩ (.n ⟨55530074119,1,[],0⟩ .x .x) (.n ⟨55664697343,5,[],349⟩ .x .x))) (.n ⟨55800860767,9,[7142510178175],0⟩ (.n ⟨55790801281,8,[],9923961⟩ (.n ⟨55790786563,1,[],0⟩ .x .x) (.n ⟨55800579721,1,[],64893⟩ .x .x)) (.n ⟨55834148863,9,[],973⟩ (.n ⟨55827705853,13,[],4183651⟩ .x .x) .x))) (.n ⟨56060061823,6,[],0⟩ (.n ⟨56007491573,4,[],341⟩ (.n ⟨55977572449,4,[],0⟩ (.n ⟨55964436943,7,[],0⟩ .x .x) (.n ⟨55987737259,1,[],5619⟩ .x .x)) (.n ⟨56010112897,3,[],0⟩ (.n ⟨56010076321,3,[],329⟩ .x .x) .x)) (.n ⟨56439472381,9,[7224252464764],8035⟩ (.n ⟨56418534979,3,[451348279828],58861⟩ (.n ⟨56415523327,8,[],0⟩ .x .x) (.n ⟨56428485523,3,[],2137⟩ .x .x)) (.n ⟨56443923469,5,[451551387751,1806205551007],0⟩ (.n ⟨56440260451,15,[7224353337727],183722848839651⟩ .x .x) .x))))
theorem t813ok : t813.valid = true := by decide +kernel
def t814 : RowTree := (.n ⟨56992090651,6,[455936725207],591⟩ (.n ⟨56805316069,2,[],0⟩ (.n ⟨56489746177,5,[],229⟩ (.n ⟨56450693389,6,[],63323⟩ (.n ⟨56450505577,4,[],0⟩ .x .x) (.n ⟨56451137191,10,[7225745560447],0⟩ .x .x)) (.n ⟨56686863943,7,[],225987⟩ (.n ⟨56546519749,2,[],0⟩ .x .x) .x)) (.n ⟨56930924821,1,[455447398567],0⟩ (.n ⟨56877250331,3,[910036005294],0⟩ (.n ⟨56812006411,2,[],0⟩ .x .x) (.n ⟨56930771311,10,[],383⟩ .x .x)) (.n ⟨56938200601,8,[],602235⟩ (.n ⟨56938092487,4,[],0⟩ .x .x) .x))) (.n ⟨57892936529,6,[],241⟩ (.n ⟨57244712143,7,[],3753175⟩ (.n ⟨57161026033,1,[],0⟩ (.n ⟨57160615679,5,[],392559⟩ .x .x) (.n ⟨57227382601,4,[],0⟩ .x .x)) (.n ⟨57624240769,1,[],0⟩ (.n ⟨57494339573,3,[],0⟩ .x .x) .x)) (.n ⟨58462624999,6,[],42105⟩ (.n ⟨58266365791,4,[],0⟩ (.n ⟨58256528749,1,[],237⟩ .x .x) (.n ⟨58273562587,3,[],0⟩ .x .x)) (.n ⟨58533733589,4,[3746158949694],0⟩ (.n ⟨58462662571,4,[467701300564],0⟩ .x .x) .x))))
theorem t814ok : t814.valid = true := by decide +kernel
def t812 : RowTree := .n ⟨56447159401,5,[],2119⟩ t813 t814
theorem t812ok : t812.valid = true := by
  change (_ && t813.valid && t814.valid) = true
  rw [t813ok,t814ok]
  decide +kernel
def t816 : RowTree := (.n ⟨60866446633,7,[],6269139⟩ (.n ⟨59827079761,20,[],9214699830342890399693⟩ (.n ⟨59749393289,2,[],0⟩ (.n ⟨59382566401,1,[],0⟩ (.n ⟨59159466853,1,[],0⟩ .x .x) (.n ⟨59706346321,4,[],0⟩ .x .x)) (.n ⟨59820192031,7,[],226863006039⟩ (.n ⟨59816595721,9,[],43663703⟩ .x .x) (.n ⟨59822420803,5,[],3207239⟩ .x .x))) (.n ⟨60348516127,7,[],2905⟩ (.n ⟨60097791529,7,[],32686529⟩ (.n ⟨59969971561,4,[],31851⟩ .x .x) (.n ⟨60348352951,1,[],255⟩ .x .x)) (.n ⟨60475707223,2,[],0⟩ (.n ⟨60381192419,6,[],0⟩ .x .x) .x))) (.n ⟨61806869401,4,[],27515⟩ (.n ⟨61674251263,8,[],538827⟩ (.n ⟨60893295049,2,[],0⟩ (.n ⟨60893258659,5,[1948584277084],75383⟩ .x .x) (.n ⟨61192826941,2,[489542615524],0⟩ .x .x)) (.n ⟨61702288127,6,[],0⟩ (.n ⟨61694521001,3,[],0⟩ .x .x) .x)) (.n ⟨62292576211,2,[498340609684],0⟩ (.n ⟨62277025763,3,[],58619⟩ (.n ⟨62276847587,2,[996429561391],0⟩ .x .x) (.n ⟨62288822599,2,[498310580788],0⟩ .x .x)) (.n ⟨62687019007,12,[8023938432895],743⟩ (.n ⟨62686839659,6,[],257279⟩ .x .x) .x))))
theorem t816ok : t816.valid = true := by decide +kernel
def t817 : RowTree := (.n ⟨64933167091,2,[],3421⟩ (.n ⟨63449263447,2,[],0⟩ (.n ⟨63287370017,3,[],0⟩ (.n ⟨63269171731,4,[],0⟩ (.n ⟨62961258691,2,[503690069524],0⟩ .x .x) (.n ⟨63283369861,14,[518417365901310],975⟩ .x .x)) (.n ⟨63375706033,3,[],721⟩ (.n ⟨63350643007,6,[],969⟩ .x .x) .x)) (.n ⟨64845398503,3,[],4106861⟩ (.n ⟨64532385931,3,[],627⟩ (.n ⟨63457006939,2,[],0⟩ .x .x) (.n ⟨64845089131,5,[8300171408767],0⟩ .x .x)) (.n ⟨64901783041,2,[],0⟩ (.n ⟨64853191477,7,[],241⟩ .x .x) .x))) (.n ⟨65141218691,4,[],0⟩ (.n ⟨65040512569,3,[],867⟩ (.n ⟨64986537667,4,[],0⟩ (.n ⟨64953253507,14,[],156510161259749⟩ .x .x) (.n ⟨64986545023,10,[],231⟩ .x .x)) (.n ⟨65102500097,2,[],26345⟩ (.n ⟨65040515059,17,[],191249867255759585⟩ .x .x) .x)) (.n ⟨65459987497,7,[],0⟩ (.n ⟨65452693507,4,[523621548055],0⟩ (.n ⟨65359324993,3,[],0⟩ .x .x) (.n ⟨65459872033,4,[],961⟩ .x .x)) (.n ⟨65474667007,12,[],159097221731⟩ (.n ⟨65464179817,10,[],733899⟩ .x .x) .x))))
theorem t817ok : t817.valid = true := by decide +kernel
def t815 : RowTree := .n ⟨62793416513,3,[],0⟩ t816 t817
theorem t815ok : t815.valid = true := by
  change (_ && t816.valid && t817.valid) = true
  rw [t816ok,t817ok]
  decide +kernel
def t811 : RowTree := .n ⟨58560118711,2,[],0⟩ t812 t815
theorem t811ok : t811.valid = true := by
  change (_ && t812.valid && t815.valid) = true
  rw [t812ok,t815ok]
  decide +kernel
def t803 : RowTree := .n ⟨55398208609,3,[443185668871],0⟩ t804 t811
theorem t803ok : t803.valid = true := by
  change (_ && t804.valid && t811.valid) = true
  rw [t804ok,t811ok]
  decide +kernel
def t821 : RowTree := (.n ⟨66042273259,3,[],359⟩ (.n ⟨65504018329,5,[],1304472609095⟩ (.n ⟨65497620481,8,[],194547700715⟩ (.n ⟨65489881087,8,[8382704779135],0⟩ (.n ⟨65489756221,2,[],627⟩ .x .x) (.n ⟨65490247681,5,[],1052563425⟩ .x .x)) (.n ⟨65503893493,3,[],2943⟩ (.n ⟨65497733923,9,[2095927485534],1247⟩ .x .x) (.n ⟨65504017219,14,[],0⟩ .x .x))) (.n ⟨65660233267,6,[8404509858175],359⟩ (.n ⟨65627894083,10,[2100092610655,33601481770494],0⟩ (.n ⟨65531592661,3,[],1003⟩ .x .x) (.n ⟨65657520169,5,[],231⟩ .x .x)) (.n ⟨65976882397,2,[527815059175],0⟩ (.n ⟨65677778897,2,[],222179⟩ .x .x) .x))) (.n ⟨66537591961,4,[],0⟩ (.n ⟨66194505121,3,[],0⟩ (.n ⟨66051769471,6,[],0⟩ (.n ⟨66043741801,3,[],20529607⟩ .x .x) (.n ⟨66066464671,1,[],0⟩ .x .x)) (.n ⟨66504375841,5,[],0⟩ (.n ⟨66496305367,7,[],0⟩ .x .x) .x)) (.n ⟨66562754689,4,[],0⟩ (.n ⟨66545588299,7,[],0⟩ (.n ⟨66538630153,3,[2129236164895],0⟩ .x .x) (.n ⟨66555084961,6,[8519050875007],0⟩ .x .x)) (.n ⟨66563350591,2,[],1641⟩ (.n ⟨66563350561,2,[],25173⟩ .x .x) .x))))
theorem t821ok : t821.valid = true := by decide +kernel
def t822 : RowTree := (.n ⟨67702727053,2,[],0⟩ (.n ⟨67271489489,1,[],0⟩ (.n ⟨66798027397,2,[534384219174],0⟩ (.n ⟨66571802593,8,[2130297682975],0⟩ (.n ⟨66571091971,5,[],0⟩ .x .x) (.n ⟨66571993057,8,[],0⟩ .x .x)) (.n ⟨67212803131,3,[],65149290225⟩ (.n ⟨66839860231,4,[],0⟩ .x .x) .x)) (.n ⟨67499437643,3,[],881⟩ (.n ⟨67283713921,2,[],0⟩ (.n ⟨67283200667,1,[],0⟩ .x .x) (.n ⟨67366461643,2,[],0⟩ .x .x)) (.n ⟨67662027001,6,[],132038887⟩ (.n ⟨67603254529,5,[],29147733⟩ .x .x) .x))) (.n ⟨68136612343,3,[],228203⟩ (.n ⟨67812989653,2,[],0⟩ (.n ⟨67801090001,2,[1084817440015],0⟩ (.n ⟨67745191153,6,[],30829⟩ .x .x) (.n ⟨67812971507,4,[1085007544108],0⟩ .x .x)) (.n ⟨67869218381,2,[1085907494095],0⟩ (.n ⟨67813419007,6,[],110461⟩ .x .x) .x)) (.n ⟨68182084489,16,[],16506720105532736633⟩ (.n ⟨68149969981,5,[545199759844],0⟩ (.n ⟨68149969879,4,[545199759031],0⟩ .x .x) (.n ⟨68175238633,3,[],0⟩ .x .x)) (.n ⟨68235819391,6,[],31815⟩ (.n ⟨68230801327,4,[545846410615],0⟩ .x .x) .x))))
theorem t822ok : t822.valid = true := by decide +kernel
def t820 : RowTree := .n ⟨66570754051,3,[],0⟩ t821 t822
theorem t820ok : t820.valid = true := by
  change (_ && t821.valid && t822.valid) = true
  rw [t821ok,t822ok]
  decide +kernel
def t824 : RowTree := (.n ⟨68991175549,2,[],192199⟩ (.n ⟨68706353251,8,[],3877851⟩ (.n ⟨68423909761,1,[],0⟩ (.n ⟨68344897217,4,[],0⟩ (.n ⟨68271767329,1,[],857⟩ .x .x) (.n ⟨68387011213,2,[],0⟩ .x .x)) (.n ⟨68458003423,14,[35050497752574],0⟩ (.n ⟨68440490627,3,[],0⟩ .x .x) (.n ⟨68458042027,5,[],0⟩ .x .x))) (.n ⟨68980203433,5,[],0⟩ (.n ⟨68718821377,12,[140736146180094],0⟩ (.n ⟨68710170691,15,[2251494873202687],29121⟩ .x .x) (.n ⟨68718952447,20,[],110659⟩ .x .x)) (.n ⟨68988401533,1,[],0⟩ (.n ⟨68983175137,1,[],4059⟩ .x .x) .x))) (.n ⟨69381995537,4,[],0⟩ (.n ⟨69222134017,2,[],0⟩ (.n ⟨69022411351,1,[],0⟩ (.n ⟨68999540683,5,[],0⟩ .x .x) (.n ⟨69030772141,8,[2208984708508],258553⟩ .x .x)) (.n ⟨69242169343,10,[],0⟩ (.n ⟨69242169301,2,[],0⟩ .x .x) .x)) (.n ⟨70480945783,1,[],0⟩ (.n ⟨69971317783,2,[],0⟩ (.n ⟨69390432977,4,[],63796498401⟩ .x .x) (.n ⟨70041506221,1,[],231⟩ .x .x)) (.n ⟨70587713347,3,[],0⟩ (.n ⟨70488002713,3,[],0⟩ .x .x) .x))))
theorem t824ok : t824.valid = true := by decide +kernel
def t825 : RowTree := (.n ⟨73494208033,1,[],0⟩ (.n ⟨71364159487,5,[],359889⟩ (.n ⟨70805312161,2,[566442497287],0⟩ (.n ⟨70601670623,7,[],44117⟩ (.n ⟨70601665013,4,[],0⟩ .x .x) (.n ⟨70804516051,3,[],95437⟩ .x .x)) (.n ⟨71349741511,2,[],237⟩ (.n ⟨70939215373,2,[],0⟩ .x .x) .x)) (.n ⟨72642345997,2,[],0⟩ (.n ⟨71497791859,4,[],3153⟩ (.n ⟨71364246091,5,[],0⟩ .x .x) (.n ⟨72074898649,1,[],0⟩ .x .x)) (.n ⟨73082810527,5,[],310853⟩ (.n ⟨72911304061,7,[],3539⟩ .x .x) .x))) (.n ⟨73965463321,6,[],973⟩ (.n ⟨73658265727,5,[9428258013055],0⟩ (.n ⟨73636038529,1,[],0⟩ (.n ⟨73574379157,6,[],6078705⟩ .x .x) (.n ⟨73658265697,7,[589266125574],0⟩ .x .x)) (.n ⟨73706780281,2,[],291455⟩ (.n ⟨73706693503,4,[],0⟩ .x .x) .x)) (.n ⟨74279169451,1,[],0⟩ (.n ⟨73969393177,2,[],338629⟩ (.n ⟨73968636289,1,[],2429⟩ .x .x) (.n ⟨74216112127,9,[],0⟩ .x .x)) (.n ⟨74300086699,2,[],0⟩ (.n ⟨74292222439,4,[],0⟩ .x .x) .x))))
theorem t825ok : t825.valid = true := by decide +kernel
def t823 : RowTree := .n ⟨70601468663,3,[1129623498604],0⟩ t824 t825
theorem t823ok : t823.valid = true := by
  change (_ && t824.valid && t825.valid) = true
  rw [t824ok,t825ok]
  decide +kernel
def t819 : RowTree := .n ⟨68257767967,7,[8736994299775],0⟩ t820 t823
theorem t819ok : t819.valid = true := by
  change (_ && t820.valid && t823.valid) = true
  rw [t820ok,t823ok]
  decide +kernel
def t828 : RowTree := (.n ⟨75027131989,2,[],0⟩ (.n ⟨74843143069,4,[],0⟩ (.n ⟨74427951091,5,[],32635⟩ (.n ⟨74402667649,2,[],2033⟩ (.n ⟨74383247713,9,[],3575⟩ .x .x) (.n ⟨74418869641,1,[],0⟩ .x .x)) (.n ⟨74546203177,7,[],507⟩ (.n ⟨74432042863,3,[],633⟩ .x .x) (.n ⟨74665236769,1,[],0⟩ .x .x))) (.n ⟨75013500649,2,[],0⟩ (.n ⟨75004921459,7,[],0⟩ (.n ⟨75004849933,15,[],18765297⟩ .x .x) (.n ⟨75013375081,3,[600107000644],0⟩ .x .x)) (.n ⟨75026446723,1,[],0⟩ (.n ⟨75013863847,8,[],5593⟩ .x .x) .x))) (.n ⟨76034342809,3,[],0⟩ (.n ⟨75434589313,1,[],0⟩ (.n ⟨75138288091,3,[],235⟩ (.n ⟨75027562333,5,[],127213⟩ .x .x) (.n ⟨75431102503,2,[],0⟩ .x .x)) (.n ⟨76034193253,3,[],0⟩ (.n ⟨75941848483,8,[],900441⟩ .x .x) .x)) (.n ⟨76726181893,2,[],0⟩ (.n ⟨76293988663,1,[],0⟩ (.n ⟨76280593057,5,[],627⟩ .x .x) (.n ⟨76621394761,5,[],0⟩ .x .x)) (.n ⟨77641760323,2,[],0⟩ (.n ⟨76730508047,3,[1227688128748],0⟩ .x .x) .x))))
theorem t828ok : t828.valid = true := by decide +kernel
def t829 : RowTree := (.n ⟨78849503869,6,[],14533191⟩ (.n ⟨78382534039,2,[],7155⟩ (.n ⟨78242557051,2,[],0⟩ (.n ⟨78065570371,1,[],0⟩ (.n ⟨77822141377,2,[],485⟩ .x .x) (.n ⟨78154124137,5,[],495⟩ .x .x)) (.n ⟨78382479361,6,[],272323⟩ (.n ⟨78372612163,4,[],0⟩ .x .x) .x)) (.n ⟨78789840103,4,[],0⟩ (.n ⟨78765511519,2,[],146687⟩ (.n ⟨78749270101,4,[],0⟩ .x .x) (.n ⟨78789536323,5,[],0⟩ .x .x)) (.n ⟨78834040573,8,[40363028773375],0⟩ (.n ⟨78824304763,27,[],11747654897⟩ .x .x) .x))) (.n ⟨79414177063,8,[],0⟩ (.n ⟨79364115571,4,[],0⟩ (.n ⟨79293136921,4,[2537380381471],0⟩ (.n ⟨78918404167,8,[],173169⟩ .x .x) (.n ⟨79363621571,3,[],0⟩ .x .x)) (.n ⟨79399909663,5,[],0⟩ (.n ⟨79364199961,10,[],1779⟩ .x .x) .x)) (.n ⟨79710059131,3,[2550721892191],441801⟩ (.n ⟨79456894939,5,[2542620638047],798571⟩ (.n ⟨79456667611,5,[],1774142191⟩ .x .x) (.n ⟨79707477121,2,[],0⟩ .x .x)) (.n ⟨79907531251,6,[2557041000028],0⟩ (.n ⟨79800194941,4,[2553606238111],91125⟩ .x .x) .x))))
theorem t829ok : t829.valid = true := by decide +kernel
def t827 : RowTree := .n ⟨77769513691,2,[],0⟩ t828 t829
theorem t827ok : t827.valid = true := by
  change (_ && t828.valid && t829.valid) = true
  rw [t828ok,t829ok]
  decide +kernel
def t831 : RowTree := (.n ⟨80680123903,11,[41308223438335],0⟩ (.n ⟨80171374201,3,[],1889⟩ (.n ⟨80043272833,2,[],0⟩ (.n ⟨80033679241,2,[640269433924],0⟩ (.n ⟨79917743641,6,[639341949124],0⟩ .x .x) (.n ⟨80039634943,5,[],0⟩ .x .x)) (.n ⟨80049864703,13,[],0⟩ (.n ⟨80049862201,12,[],1295075455⟩ .x .x) (.n ⟨80054321161,3,[],991⟩ .x .x))) (.n ⟨80667180931,3,[],1247⟩ (.n ⟨80383383043,1,[],0⟩ (.n ⟨80293210597,2,[],0⟩ .x .x) (.n ⟨80393043337,2,[],2429⟩ .x .x)) (.n ⟨80679800713,3,[],0⟩ (.n ⟨80677317817,1,[],26869⟩ .x .x) .x))) (.n ⟨81109918133,4,[],0⟩ (.n ⟨80766936637,7,[646135493095],0⟩ (.n ⟨80756769271,2,[],0⟩ (.n ⟨80711508463,4,[],0⟩ .x .x) (.n ⟨80756961121,6,[],721⟩ .x .x)) (.n ⟨81064782593,5,[],0⟩ (.n ⟨80767090561,5,[2584546897950],89063973735⟩ .x .x) .x)) (.n ⟨81402409141,8,[2604877092510],0⟩ (.n ⟨81337090001,1,[],0⟩ (.n ⟨81326767831,7,[],4707⟩ .x .x) (.n ⟨81366221311,8,[],0⟩ .x .x)) (.n ⟨81455031643,6,[],0⟩ (.n ⟨81402429763,10,[],0⟩ .x .x) .x))))
theorem t831ok : t831.valid = true := by decide +kernel
def t832 : RowTree := (.n ⟨83255103263,2,[],0⟩ (.n ⟨82264813753,1,[],0⟩ (.n ⟨82006400081,4,[],32347⟩ (.n ⟨81848747401,2,[],456787⟩ (.n ⟨81838769401,5,[10475362483327],0⟩ .x .x) (.n ⟨82003458421,2,[],0⟩ .x .x)) (.n ⟨82262798147,1,[],0⟩ (.n ⟨82022740831,2,[],0⟩ .x .x) .x)) (.n ⟨82664511487,9,[661316091895,10581057470335],255⟩ (.n ⟨82622699161,5,[],54415061⟩ (.n ⟨82513257943,2,[],0⟩ .x .x) (.n ⟨82625920921,2,[],48503⟩ .x .x)) (.n ⟨82818426337,2,[],0⟩ (.n ⟨82664750263,13,[],0⟩ .x .x) .x))) (.n ⟨83353132777,2,[],341⟩ (.n ⟨83315653891,12,[666525231124,10664403698047],0⟩ (.n ⟨83314998953,2,[1333039983247],0⟩ (.n ⟨83314996661,1,[],0⟩ .x .x) (.n ⟨83315416097,1,[],0⟩ .x .x)) (.n ⟨83330595721,11,[42665265009151],271465⟩ (.n ⟨83320106791,2,[],98163⟩ .x .x) .x)) (.n ⟨83617802161,4,[2675769669150],591⟩ (.n ⟨83576790047,1,[],0⟩ (.n ⟨83353593643,2,[],0⟩ .x .x) (.n ⟨83577042721,1,[],0⟩ .x .x)) (.n ⟨83707189009,6,[],1021⟩ (.n ⟨83632636951,8,[],973⟩ .x .x) .x))))
theorem t832ok : t832.valid = true := by decide +kernel
def t830 : RowTree := .n ⟨81465286921,4,[],0⟩ t831 t832
theorem t830ok : t830.valid = true := by
  change (_ && t831.valid && t832.valid) = true
  rw [t831ok,t832ok]
  decide +kernel
def t826 : RowTree := .n ⟨79910605729,2,[639284845831],0⟩ t827 t830
theorem t826ok : t826.valid = true := by
  change (_ && t827.valid && t830.valid) = true
  rw [t827ok,t830ok]
  decide +kernel
def t818 : RowTree := .n ⟨74305591681,10,[2377778933788],66308329⟩ t819 t826
theorem t818ok : t818.valid = true := by
  change (_ && t819.valid && t826.valid) = true
  rw [t819ok,t826ok]
  decide +kernel
def t802 : RowTree := .n ⟨65488065283,4,[],0⟩ t803 t818
theorem t802ok : t802.valid = true := by
  change (_ && t803.valid && t818.valid) = true
  rw [t803ok,t818ok]
  decide +kernel
def t770 : RowTree := .n ⟨48871468543,9,[],0⟩ t771 t802
theorem t770ok : t770.valid = true := by
  change (_ && t771.valid && t802.valid) = true
  rw [t771ok,t802ok]
  decide +kernel
def t838 : RowTree := (.n ⟨84824934097,6,[],0⟩ (.n ⟨84007824259,1,[],743⟩ (.n ⟨83981864521,5,[],60085097⟩ (.n ⟨83971362361,5,[],4319⟩ (.n ⟨83971292443,4,[],0⟩ .x .x) (.n ⟨83976170623,10,[],6112873⟩ .x .x)) (.n ⟨83986080001,12,[],13945816517⟩ (.n ⟨83981888233,2,[],0⟩ .x .x) (.n ⟨83986578097,13,[],2911⟩ .x .x))) (.n ⟨84288088699,2,[],2895⟩ (.n ⟨84161614699,3,[],1507⟩ (.n ⟨84029574637,5,[],16564453⟩ .x .x) (.n ⟨84162241759,2,[],0⟩ .x .x)) (.n ⟨84690720031,8,[],7446134701649⟩ (.n ⟨84447188933,7,[],0⟩ .x .x) .x))) (.n ⟨87821862241,8,[],92083665147⟩ (.n ⟨87253393063,8,[],0⟩ (.n ⟨85071695329,1,[],25421⟩ (.n ⟨85042403717,2,[],3533⟩ .x .x) (.n ⟨85087560281,1,[],0⟩ .x .x)) (.n ⟨87448883479,1,[],975825⟩ (.n ⟨87309805507,3,[],0⟩ .x .x) .x)) (.n ⟨87986206813,3,[],0⟩ (.n ⟨87962372767,6,[11259183714175],0⟩ (.n ⟨87832249909,4,[702657999270],1487⟩ .x .x) (.n ⟨87962374111,9,[703698992884,11259183886207],0⟩ .x .x)) (.n ⟨87997284343,8,[],27223⟩ (.n ⟨87997267843,5,[],0⟩ .x .x) .x))))
theorem t838ok : t838.valid = true := by decide +kernel
def t839 : RowTree := (.n ⟨90821345761,5,[],0⟩ (.n ⟨89439862753,2,[],0⟩ (.n ⟨88750375183,2,[],0⟩ (.n ⟨88199435869,1,[],0⟩ (.n ⟨88013275093,5,[],0⟩ .x .x) (.n ⟨88706106343,8,[],0⟩ .x .x)) (.n ⟨89323300477,6,[714586403814],3285⟩ (.n ⟨89312055991,1,[],0⟩ .x .x) (.n ⟨89428433053,4,[],0⟩ .x .x))) (.n ⟨89874240403,1,[],0⟩ (.n ⟨89455411711,7,[],1735⟩ (.n ⟨89449201663,7,[],0⟩ .x .x) (.n ⟨89469457813,3,[],0⟩ .x .x)) (.n ⟨90057017369,3,[],0⟩ (.n ⟨90013249931,2,[],0⟩ .x .x) .x))) (.n ⟨91560037801,4,[],0⟩ (.n ⟨91421433059,2,[],0⟩ (.n ⟨90963457819,4,[],358995⟩ (.n ⟨90898625113,2,[],0⟩ .x .x) (.n ⟨91004818117,2,[728038544935],0⟩ .x .x)) (.n ⟨91525184173,7,[],0⟩ (.n ⟨91432507067,5,[1462920113070],969⟩ .x .x) .x)) (.n ⟨91608668149,4,[],9552379⟩ (.n ⟨91586842621,3,[],467⟩ (.n ⟨91580257459,7,[],20064092841213⟩ .x .x) (.n ⟨91603031551,13,[750412034465791],20513508798037⟩ .x .x)) (.n ⟨91619546497,3,[],0⟩ (.n ⟨91609184257,4,[],0⟩ .x .x) .x))))
theorem t839ok : t839.valid = true := by decide +kernel
def t837 : RowTree := .n ⟨88008388681,1,[],0⟩ t838 t839
theorem t837ok : t837.valid = true := by
  change (_ && t838.valid && t839.valid) = true
  rw [t838ok,t839ok]
  decide +kernel
def t841 : RowTree := (.n ⟨93750366347,1,[],0⟩ (.n ⟨91733098483,1,[],0⟩ (.n ⟨91721375707,3,[],3391471⟩ (.n ⟨91675165339,4,[],11946674799⟩ (.n ⟨91674581557,8,[],141015⟩ .x .x) (.n ⟨91698172477,2,[],47585⟩ .x .x)) (.n ⟨91733096617,5,[11741836366975],591⟩ (.n ⟨91723510393,2,[],0⟩ .x .x) (.n ⟨91733097937,5,[],0⟩ .x .x))) (.n ⟨92341532629,8,[47278864706047],13926157383⟩ (.n ⟨92324315263,14,[2954378088414,756320790634495],4461⟩ (.n ⟨92313397303,7,[],0⟩ .x .x) (.n ⟨92324838049,14,[2954394817564],530128268233966235297361⟩ .x .x)) (.n ⟨92341796863,12,[],0⟩ (.n ⟨92341796821,12,[47278999972350],0⟩ .x .x) .x))) (.n ⟨96276825817,2,[],0⟩ (.n ⟨94477656053,4,[],3265⟩ (.n ⟨93751082881,7,[48000554435070],1139⟩ (.n ⟨93750367733,9,[1500005883727],0⟩ .x .x) (.n ⟨94477205503,6,[],0⟩ .x .x)) (.n ⟨94489008127,14,[193513488644094],0⟩ (.n ⟨94488534271,6,[3023633096671],731⟩ .x .x) .x)) (.n ⟨96915835801,4,[775326686407],0⟩ (.n ⟨96915774799,3,[],0⟩ (.n ⟨96907920103,2,[],0⟩ .x .x) (.n ⟨96915805279,1,[],0⟩ .x .x)) (.n ⟨97052503939,1,[],0⟩ (.n ⟨96972110153,4,[],0⟩ .x .x) .x))))
theorem t841ok : t841.valid = true := by decide +kernel
def t842 : RowTree := (.n ⟨98706826177,1,[],0⟩ (.n ⟨97735391993,2,[],0⟩ (.n ⟨97678911487,7,[781431291894],12299841⟩ (.n ⟨97670646841,1,[],965975⟩ (.n ⟨97667046937,1,[],0⟩ .x .x) (.n ⟨97670974591,6,[],5354743⟩ .x .x)) (.n ⟨97685601731,4,[],0⟩ (.n ⟨97679341567,8,[12502955720575],0⟩ .x .x) .x)) (.n ⟨97883069341,5,[12529032875644],0⟩ (.n ⟨97870427041,2,[],0⟩ (.n ⟨97760645341,2,[],0⟩ .x .x) (.n ⟨97870924933,3,[],0⟩ .x .x)) (.n ⟨98706826081,5,[3158618434588],1619⟩ (.n ⟨98706758263,1,[],0⟩ .x .x) .x))) (.n ⟨99471458971,3,[],359919⟩ (.n ⟨99395565953,5,[],523453911⟩ (.n ⟨98715252451,2,[],0⟩ (.n ⟨98706888703,7,[],941959493⟩ .x .x) (.n ⟨99359166217,1,[],255⟩ .x .x)) (.n ⟨99470532961,1,[],0⟩ (.n ⟨99413230393,4,[],0⟩ .x .x) .x)) (.n ⟨99483982537,2,[],0⟩ (.n ⟨99475641871,2,[],0⟩ (.n ⟨99471757921,1,[],0⟩ .x .x) (.n ⟨99482918713,1,[],0⟩ .x .x)) (.n ⟨100009318111,1,[],0⟩ (.n ⟨99484172257,7,[],0⟩ .x .x) .x))))
theorem t842ok : t842.valid = true := by decide +kernel
def t840 : RowTree := .n ⟨97058004751,4,[],0⟩ t841 t842
theorem t840ok : t840.valid = true := by
  change (_ && t841.valid && t842.valid) = true
  rw [t841ok,t842ok]
  decide +kernel
def t836 : RowTree := .n ⟨91620196363,4,[],292325⟩ t837 t840
theorem t836ok : t836.valid = true := by
  change (_ && t837.valid && t840.valid) = true
  rw [t837ok,t840ok]
  decide +kernel
def t845 : RowTree := (.n ⟨101890270057,4,[],583⟩ (.n ⟨100931600383,18,[3229811212254],1045969763821159⟩ (.n ⟨100918640687,2,[],0⟩ (.n ⟨100797496831,6,[],383⟩ (.n ⟨100368688639,5,[3211798036447],0⟩ .x .x) (.n ⟨100912480397,4,[],2261⟩ .x .x)) (.n ⟨100930830337,3,[807446642695],0⟩ (.n ⟨100919410621,9,[],0⟩ .x .x) (.n ⟨100931442641,6,[],0⟩ .x .x))) (.n ⟨101878562689,2,[],0⟩ (.n ⟨101740062691,1,[],0⟩ (.n ⟨100931731409,9,[103354092962814],0⟩ .x .x) (.n ⟨101740431647,5,[],1097⟩ .x .x)) (.n ⟨101884350961,5,[13041196923007],453⟩ (.n ⟨101882464129,2,[],0⟩ .x .x) .x))) (.n ⟨102680656423,7,[],48997⟩ (.n ⟨102529240063,11,[],0⟩ (.n ⟨101920239517,2,[],731⟩ (.n ⟨101895251251,2,[],0⟩ .x .x) (.n ⟨101938900897,5,[815511207175],29557⟩ .x .x)) (.n ⟨102679948351,5,[],454184941⟩ (.n ⟨102541560137,2,[],0⟩ .x .x) .x)) (.n ⟨102683773891,4,[],349⟩ (.n ⟨102680795137,5,[],0⟩ (.n ⟨102680748031,9,[],484507261⟩ .x .x) (.n ⟨102683608171,6,[],2037⟩ .x .x)) (.n ⟨102692424577,2,[],0⟩ (.n ⟨102691306507,3,[],228079⟩ .x .x) .x))))
theorem t845ok : t845.valid = true := by decide +kernel
def t846 : RowTree := (.n ⟨104498249347,2,[],0⟩ (.n ⟨102743670751,8,[],1026095953⟩ (.n ⟨102730016707,5,[],0⟩ (.n ⟨102709305187,4,[],0⟩ (.n ⟨102693339103,9,[],0⟩ .x .x) (.n ⟨102728884963,11,[841555025616895],201598565095⟩ .x .x)) (.n ⟨102742950529,5,[3287774416927],374089⟩ (.n ⟨102741573631,12,[],231⟩ .x .x) .x)) (.n ⟨103057432741,3,[],1217⟩ (.n ⟨102797083009,5,[],1062329294373213⟩ (.n ⟨102743670781,10,[52604759439868],206448393649737413⟩ .x .x) (.n ⟨102809436931,2,[],762437⟩ .x .x)) (.n ⟨104485504951,2,[835884039604],0⟩ (.n ⟨103058112511,11,[3297859600348,844252057690110],0⟩ .x .x) .x))) (.n ⟨105326012131,6,[],129509⟩ (.n ⟨105294968809,5,[],7117⟩ (.n ⟨104498854903,7,[],0⟩ (.n ⟨104498854861,3,[],2911⟩ .x .x) (.n ⟨104504490889,3,[],816865⟩ .x .x)) (.n ⟨105323167231,7,[],4077⟩ (.n ⟨105322339081,7,[],0⟩ .x .x) .x)) (.n ⟨105386603551,16,[3372371313631,13813232900636671],4087⟩ (.n ⟨105357045511,2,[],0⟩ (.n ⟨105349785889,3,[],0⟩ .x .x) (.n ⟨105357244513,1,[],0⟩ .x .x)) (.n ⟨105602200777,4,[],0⟩ (.n ⟨105402448573,3,[],145759⟩ .x .x) .x))))
theorem t846ok : t846.valid = true := by decide +kernel
def t844 : RowTree := .n ⟨102693137143,8,[3286180388575],0⟩ t845 t846
theorem t844ok : t844.valid = true := by
  change (_ && t845.valid && t846.valid) = true
  rw [t845ok,t846ok]
  decide +kernel
def t848 : RowTree := (.n ⟨107584280767,3,[],3503103⟩ (.n ⟨106434448891,1,[],0⟩ (.n ⟨106302275581,14,[],1054524997⟩ (.n ⟨106252356583,1,[],0⟩ (.n ⟨106216345573,1,[],0⟩ .x .x) (.n ⟨106302275491,1,[],6721⟩ .x .x)) (.n ⟨106373101939,4,[],0⟩ (.n ⟨106359663691,2,[],0⟩ .x .x) (.n ⟨106421564287,9,[851372514294],375547⟩ .x .x))) (.n ⟨107268079609,8,[],61477307383⟩ (.n ⟨106688111309,6,[],8250561⟩ (.n ⟨106645327769,3,[],0⟩ .x .x) (.n ⟨107030991829,2,[],449⟩ .x .x)) (.n ⟨107547459769,8,[860379678150],61055⟩ (.n ⟨107268642739,5,[858149141911],0⟩ .x .x) .x))) (.n ⟨109296661939,5,[],323⟩ (.n ⟨108308432137,2,[],0⟩ (.n ⟨108070435873,2,[],0⟩ (.n ⟨107602398811,2,[],0⟩ .x .x) (.n ⟨108125290663,4,[3460009301215],0⟩ .x .x)) (.n ⟨109213831483,3,[],0⟩ (.n ⟨108576309229,4,[],369001⟩ .x .x) .x)) (.n ⟨109597898533,2,[],0⟩ (.n ⟨109474795609,1,[],0⟩ (.n ⟨109335982249,3,[],28111⟩ .x .x) (.n ⟨109584728887,5,[],0⟩ .x .x)) (.n ⟨109802267539,3,[],631⟩ (.n ⟨109725089791,7,[],14203601⟩ .x .x) .x))))
theorem t848ok : t848.valid = true := by decide +kernel
def t849 : RowTree := (.n ⟨111244255603,11,[911312941899775],75645⟩ (.n ⟨110745457153,2,[],0⟩ (.n ⟨110594534329,4,[],0⟩ (.n ⟨110573414407,11,[],7031⟩ (.n ⟨110182814737,3,[],0⟩ .x .x) (.n ⟨110580750403,9,[],0⟩ .x .x)) (.n ⟨110729938687,5,[],0⟩ (.n ⟨110594672641,5,[],0⟩ .x .x) .x)) (.n ⟨110897963791,1,[],3679⟩ (.n ⟨110795889139,10,[886367113108],0⟩ (.n ⟨110795859421,5,[3545467501471],0⟩ .x .x) (.n ⟨110796523009,5,[],0⟩ .x .x)) (.n ⟨111069565237,1,[],0⟩ (.n ⟨111008384551,7,[],484570711⟩ .x .x) .x))) (.n ⟨111928872673,9,[],5589102547⟩ (.n ⟨111655411699,10,[893243293591,228670283159548],1292519912791⟩ (.n ⟨111654658153,1,[],0⟩ (.n ⟨111648489511,5,[],702925⟩ .x .x) (.n ⟨111655198759,5,[],1151322994815⟩ .x .x)) (.n ⟨111668296063,6,[3573385474014],0⟩ (.n ⟨111668267671,10,[3573384565468],112186354581863⟩ .x .x) .x)) (.n ⟨112843302163,2,[],0⟩ (.n ⟨112021250891,1,[],0⟩ (.n ⟨111955062553,2,[],0⟩ .x .x) (.n ⟨112831002631,8,[3610592084190],0⟩ .x .x)) (.n ⟨113624557591,1,[],0⟩ (.n ⟨113093039419,1,[],0⟩ .x .x) .x))))
theorem t849ok : t849.valid = true := by decide +kernel
def t847 : RowTree := .n ⟨110130722843,2,[],241⟩ t848 t849
theorem t847ok : t847.valid = true := by
  change (_ && t848.valid && t849.valid) = true
  rw [t848ok,t849ok]
  decide +kernel
def t843 : RowTree := .n ⟨106215827617,6,[],0⟩ t844 t847
theorem t843ok : t843.valid = true := by
  change (_ && t844.valid && t847.valid) = true
  rw [t844ok,t847ok]
  decide +kernel
def t835 : RowTree := .n ⟨100009747021,3,[3200311904668],3657⟩ t836 t843
theorem t835ok : t835.valid = true := by
  change (_ && t836.valid && t843.valid) = true
  rw [t836ok,t843ok]
  decide +kernel
def t853 : RowTree := (.n ⟨117845995843,1,[],0⟩ (.n ⟨113984181301,5,[14589975206524],0⟩ (.n ⟨113963530939,2,[],0⟩ (.n ⟨113875660687,11,[14576084567935],4047⟩ (.n ⟨113861849419,2,[],0⟩ .x .x) (.n ⟨113876401663,7,[],20300005⟩ .x .x)) (.n ⟨113967404119,7,[],0⟩ (.n ⟨113963534257,13,[233397318158334],74475⟩ .x .x) (.n ⟨113983505299,2,[],29021⟩ .x .x))) (.n ⟨115124336641,7,[3683978772510,14735915090044],991⟩ (.n ⟨114555895807,9,[916447166454],22805337⟩ (.n ⟨114490089461,4,[],0⟩ .x .x) (.n ⟨115089766669,3,[],0⟩ .x .x)) (.n ⟨116048071561,3,[],449⟩ (.n ⟨115897007971,1,[],603⟩ .x .x) .x))) (.n ⟨119721297961,5,[],3047⟩ (.n ⟨119639289283,7,[],0⟩ (.n ⟨118515750943,1,[],0⟩ (.n ⟨118318936711,1,[946551493684],0⟩ .x .x) (.n ⟨118516197341,1,[],0⟩ .x .x)) (.n ⟨119667419803,5,[],0⟩ (.n ⟨119640327007,12,[],0⟩ .x .x) .x)) (.n ⟨120617860963,4,[],0⟩ (.n ⟨119800932877,2,[],485⟩ (.n ⟨119797005007,4,[],449⟩ .x .x) (.n ⟨120614165257,5,[964913322055],0⟩ .x .x)) (.n ⟨120696955837,2,[],869⟩ (.n ⟨120625084081,3,[],0⟩ .x .x) .x))))
theorem t853ok : t853.valid = true := by decide +kernel
def t854 : RowTree := (.n ⟨125484137881,1,[],0⟩ (.n ⟨123355176293,3,[],0⟩ (.n ⟨122440552249,2,[],2033⟩ (.n ⟨122339391487,9,[15659442110334],1013018349⟩ (.n ⟨121932336667,5,[],0⟩ .x .x) (.n ⟨122425380839,3,[],0⟩ .x .x)) (.n ⟨123340353527,2,[1973445656430],0⟩ (.n ⟨122440565761,2,[],0⟩ .x .x) (.n ⟨123348438601,1,[],0⟩ .x .x))) (.n ⟨125308192103,7,[],8033155578819⟩ (.n ⟨124394072263,3,[3980610312415],0⟩ (.n ⟨123579899137,4,[],228079⟩ .x .x) (.n ⟨124587556337,4,[],329⟩ .x .x)) (.n ⟨125358016171,6,[],89064387281⟩ (.n ⟨125323966793,5,[],0⟩ .x .x) .x))) (.n ⟨126546009481,3,[4049472303388],255⟩ (.n ⟨125917410457,4,[],0⟩ (.n ⟨125540110303,7,[64276536475135],375401⟩ (.n ⟨125513688403,1,[],0⟩ .x .x) (.n ⟨125711432219,2,[],0⟩ .x .x)) (.n ⟨125947247593,1,[],0⟩ (.n ⟨125922210493,5,[],163321⟩ .x .x) .x)) (.n ⟨126751735729,2,[1014013885830],0⟩ (.n ⟨126677369009,4,[],0⟩ (.n ⟨126623545861,11,[],62522466889⟩ .x .x) (.n ⟨126701535173,7,[],719371391⟩ .x .x)) (.n ⟨129690735157,2,[],0⟩ (.n ⟨128846271913,4,[],0⟩ .x .x) .x))))
theorem t854ok : t854.valid = true := by decide +kernel
def t852 : RowTree := .n ⟨121553903551,8,[3889724913628],7403⟩ t853 t854
theorem t852ok : t852.valid = true := by
  change (_ && t853.valid && t854.valid) = true
  rw [t853ok,t854ok]
  decide +kernel
def t856 : RowTree := (.n ⟨130979749921,4,[4191351997471],0⟩ (.n ⟨129974242273,2,[],0⟩ (.n ⟨129956482657,7,[],1022474348891⟩ (.n ⟨129881920801,5,[],135809512175⟩ (.n ⟨129876364729,5,[16624174685310],0⟩ .x .x) (.n ⟨129889401937,1,[1039115215495],0⟩ .x .x)) (.n ⟨129972836701,4,[],6481⟩ (.n ⟨129956482723,4,[],331⟩ .x .x) (.n ⟨129973075207,3,[],7663⟩ .x .x))) (.n ⟨130912137667,3,[],74823⟩ (.n ⟨130309312429,3,[],849⟩ (.n ⟨130293654031,2,[],849⟩ .x .x) (.n ⟨130904261953,2,[],0⟩ .x .x)) (.n ⟨130979512381,1,[],0⟩ (.n ⟨130928619649,3,[],241⟩ .x .x) .x))) (.n ⟨130996485247,8,[1047971881975,16767550111614],0⟩ (.n ⟨130991919733,1,[],0⟩ (.n ⟨130980487171,3,[4191375589470],0⟩ (.n ⟨130979762047,10,[1047838096375],241⟩ .x .x) (.n ⟨130991277601,5,[],357713⟩ .x .x)) (.n ⟨130996127683,9,[],0⟩ (.n ⟨130992044569,8,[1047936356548,67067926819327],8028135⟩ .x .x) .x)) (.n ⟨131221952021,2,[],341⟩ (.n ⟨131007662047,1,[],0⟩ (.n ⟨130996502467,9,[],961⟩ .x .x) (.n ⟨131007785773,1,[],0⟩ .x .x)) (.n ⟨131304299353,1,[],0⟩ (.n ⟨131231657929,4,[],568901⟩ .x .x) .x))))
theorem t856ok : t856.valid = true := by decide +kernel
def t857 : RowTree := (.n ⟨133093392739,9,[],3581⟩ (.n ⟨132388751053,4,[],231⟩ (.n ⟨132087546817,2,[],0⟩ (.n ⟨132029680441,2,[],0⟩ (.n ⟨131952976759,4,[],0⟩ .x .x) (.n ⟨132053729791,6,[],0⟩ .x .x)) (.n ⟨132155997727,7,[],1227⟩ (.n ⟨132103798753,9,[],1003⟩ .x .x) .x)) (.n ⟨133069136923,4,[],0⟩ (.n ⟨132975995743,10,[],5890253⟩ (.n ⟨132526380787,2,[],0⟩ .x .x) (.n ⟨132992729641,7,[],46799⟩ .x .x)) (.n ⟨133093007521,5,[1064744060164,17035904962684],0⟩ (.n ⟨133092508033,4,[],5871⟩ .x .x) .x))) (.n ⟨133143444991,10,[],43837765⟩ (.n ⟨133126447171,3,[],24825⟩ (.n ⟨133109380489,4,[],0⟩ (.n ⟨133109002339,3,[1064872018711],0⟩ .x .x) (.n ⟨133125445891,5,[],60350972253⟩ .x .x)) (.n ⟨133143207937,1,[],0⟩ (.n ⟨133127184451,4,[],129658121839⟩ .x .x) .x)) (.n ⟨134567253217,2,[],0⟩ (.n ⟨134297589577,4,[],0⟩ (.n ⟨133679720311,5,[],0⟩ .x .x) (.n ⟨134566401301,1,[],0⟩ .x .x)) (.n ⟨134731697971,10,[],24694911⟩ (.n ⟨134654359061,1,[],0⟩ .x .x) .x))))
theorem t857ok : t857.valid = true := by decide +kernel
def t855 : RowTree := .n ⟨131392324993,1,[],0⟩ t856 t857
theorem t855ok : t855.valid = true := by
  change (_ && t856.valid && t857.valid) = true
  rw [t856ok,t857ok]
  decide +kernel
def t851 : RowTree := .n ⟨129803172769,3,[4153701528607],0⟩ t852 t855
theorem t851ok : t851.valid = true := by
  change (_ && t852.valid && t855.valid) = true
  rw [t852ok,t855ok]
  decide +kernel
def t860 : RowTree := (.n ⟨136264906213,3,[],0⟩ (.n ⟨135602372561,4,[2169637960974],0⟩ (.n ⟨135489462049,2,[],0⟩ (.n ⟨135324063913,3,[],329⟩ (.n ⟨135227580073,5,[],3450215⟩ .x .x) (.n ⟨135483895969,2,[],323⟩ .x .x)) (.n ⟨135585043661,5,[],0⟩ (.n ⟨135490382689,5,[],240077⟩ .x .x) (.n ⟨135602113967,6,[],778068975⟩ .x .x))) (.n ⟨135722059253,1,[],0⟩ (.n ⟨135625979263,10,[],0⟩ (.n ⟨135609940693,2,[],0⟩ .x .x) (.n ⟨135626747329,2,[],0⟩ .x .x)) (.n ⟨136020535657,9,[],17085610073⟩ (.n ⟨135734685953,2,[],0⟩ .x .x) .x))) (.n ⟨136532592871,3,[1092260742964],3520249⟩ (.n ⟨136477384069,8,[69876420643324],205295⟩ (.n ⟨136347525247,4,[1090780201975],0⟩ (.n ⟨136283366749,4,[1090266933990],3035⟩ .x .x) (.n ⟨136364134561,15,[279273747580924],585305⟩ .x .x)) (.n ⟨136531942111,8,[],869⟩ (.n ⟨136504810447,1,[],0⟩ .x .x) .x)) (.n ⟨136882591553,1,[],0⟩ (.n ⟨136847949697,2,[],0⟩ (.n ⟨136713737621,1,[],0⟩ .x .x) (.n ⟨136878541447,1,[],0⟩ .x .x)) (.n ⟨136916076613,4,[],0⟩ (.n ⟨136915920181,3,[],2769⟩ .x .x) .x))))
theorem t860ok : t860.valid = true := by decide +kernel
def t861 : RowTree := (.n ⟨137999739481,2,[1103997915844],0⟩ (.n ⟨137437511683,10,[4398000373855],0⟩ (.n ⟨137421389857,10,[1099371118854],0⟩ (.n ⟨137412739231,7,[1099301913847,17588830621567],476684665299⟩ (.n ⟨136982304769,2,[1095858438148],0⟩ .x .x) (.n ⟨137420996737,12,[],25435⟩ .x .x)) (.n ⟨137422045183,16,[4397505445854],268123237239⟩ (.n ⟨137421905953,9,[],0⟩ .x .x) .x)) (.n ⟨137965706443,3,[],323⟩ (.n ⟨137773927433,1,[],0⟩ (.n ⟨137437872127,15,[4503564193857534],0⟩ .x .x) (.n ⟨137924705377,1,[],0⟩ .x .x)) (.n ⟨137975824351,6,[1103806594804],0⟩ (.n ⟨137975036929,4,[],162263⟩ .x .x) .x))) (.n ⟨140082999391,1,[1120663995127],0⟩ (.n ⟨138044756869,5,[],748210657⟩ (.n ⟨138016323979,7,[],0⟩ (.n ⟨137999868043,4,[],0⟩ .x .x) (.n ⟨138033900673,2,[],0⟩ .x .x)) (.n ⟨139960378321,2,[1119683026564],0⟩ (.n ⟨138061807573,1,[],0⟩ .x .x) .x)) (.n ⟨140995723073,1,[],0⟩ (.n ⟨140467553671,2,[],0⟩ (.n ⟨140100190081,4,[4483206082591],0⟩ .x .x) (.n ⟨140975615017,1,[],0⟩ .x .x)) (.n ⟨141203341267,11,[289184442914814],0⟩ (.n ⟨141184042297,10,[],2529⟩ .x .x) .x))))
theorem t861ok : t861.valid = true := by decide +kernel
def t859 : RowTree := .n ⟨136958163301,1,[],0⟩ t860 t861
theorem t859ok : t859.valid = true := by
  change (_ && t860.valid && t861.valid) = true
  rw [t860ok,t861ok]
  decide +kernel
def t863 : RowTree := (.n ⟨147298534561,2,[],349⟩ (.n ⟨141710761973,4,[],0⟩ (.n ⟨141613248523,3,[],0⟩ (.n ⟨141392412457,2,[],1015⟩ (.n ⟨141363705571,5,[],334746628177⟩ .x .x) (.n ⟨141612527137,4,[],0⟩ .x .x)) (.n ⟨141616094929,3,[],1735⟩ (.n ⟨141616063801,7,[72507424666111],3984146939⟩ .x .x) (.n ⟨141645691171,4,[],0⟩ .x .x))) (.n ⟨142995587059,9,[18303435143551,292854962296831],0⟩ (.n ⟨142717270273,1,[],0⟩ (.n ⟨142710255493,3,[],0⟩ .x .x) (.n ⟨142995581569,2,[],241⟩ .x .x)) (.n ⟨146970805091,2,[],455⟩ (.n ⟨144149797171,1,[],0⟩ .x .x) .x))) (.n ⟨148593609121,5,[],237⟩ (.n ⟨148245811639,4,[],22856187⟩ (.n ⟨147929278753,1,[],0⟩ (.n ⟨147316531393,12,[75426064073215],0⟩ .x .x) (.n ⟨147938785867,6,[],26865⟩ .x .x)) (.n ⟨148584874111,8,[1188678992884],0⟩ (.n ⟨148431056419,10,[303986803546108],27205⟩ .x .x) .x)) (.n ⟨150009008521,6,[],0⟩ (.n ⟨148855875571,3,[],0⟩ (.n ⟨148837597339,3,[],763⟩ .x .x) (.n ⟨149095743001,5,[],2781⟩ .x .x)) (.n ⟨150009572641,4,[],7899⟩ (.n ⟨150009270619,5,[4800296659807],359⟩ .x .x) .x))))
theorem t863ok : t863.valid = true := by decide +kernel
def t864 : RowTree := (.n ⟨155539472383,10,[],323⟩ (.n ⟨152050114561,4,[],0⟩ (.n ⟨150862204903,1,[],0⟩ (.n ⟨150509005687,1,[],0⟩ (.n ⟨150054275029,3,[],0⟩ .x .x) (.n ⟨150527991577,3,[],887⟩ .x .x)) (.n ⟨152049977717,2,[2432799643471],0⟩ (.n ⟨152048756323,4,[],455⟩ .x .x) .x)) (.n ⟨153766571521,1,[],4041087⟩ (.n ⟨153198109723,4,[],0⟩ (.n ⟨152067484843,5,[],0⟩ .x .x) (.n ⟨153476798737,1,[],0⟩ .x .x)) (.n ⟨155523736831,1,[],0⟩ (.n ⟨155520263131,7,[],239582038249⟩ .x .x) .x))) (.n ⟨156765857719,1,[],32333⟩ (.n ⟨156745971841,5,[20063484395644],0⟩ (.n ⟨156140633471,1,[],0⟩ (.n ⟨155541263593,3,[],0⟩ .x .x) (.n ⟨156486238177,4,[],0⟩ .x .x)) (.n ⟨156764809219,4,[],0⟩ (.n ⟨156749220769,7,[],0⟩ .x .x) .x)) (.n ⟨157558220893,1,[],0⟩ (.n ⟨157487557897,2,[],0⟩ (.n ⟨156766306231,9,[1254130449844],261732024817⟩ .x .x) (.n ⟨157498540141,2,[],0⟩ .x .x)) (.n ⟨157579680193,4,[],1233⟩ (.n ⟨157558824769,2,[],0⟩ .x .x) .x))))
theorem t864ok : t864.valid = true := by decide +kernel
def t862 : RowTree := .n ⟨150009628327,3,[],325455⟩ t863 t864
theorem t862ok : t862.valid = true := by
  change (_ && t863.valid && t864.valid) = true
  rw [t863ok,t864ok]
  decide +kernel
def t858 : RowTree := .n ⟨141345367381,1,[],0⟩ t859 t862
theorem t858ok : t858.valid = true := by
  change (_ && t859.valid && t862.valid) = true
  rw [t859ok,t862ok]
  decide +kernel
def t850 : RowTree := .n ⟨135166162489,2,[],0⟩ t851 t858
theorem t850ok : t850.valid = true := by
  change (_ && t851.valid && t858.valid) = true
  rw [t851ok,t858ok]
  decide +kernel
def t834 : RowTree := .n ⟨113861325421,10,[],6718610992213⟩ t835 t850
theorem t834ok : t834.valid = true := by
  change (_ && t835.valid && t850.valid) = true
  rw [t835ok,t850ok]
  decide +kernel
def t869 : RowTree := (.n ⟨160099271359,8,[20492706733951],131273247591⟩ (.n ⟨159590857729,2,[],0⟩ (.n ⟨158736820681,5,[],0⟩ (.n ⟨157718413063,8,[],8087761⟩ (.n ⟨157672275931,1,[],58619⟩ .x .x) (.n ⟨157909748011,2,[],0⟩ .x .x)) (.n ⟨159206824333,4,[],0⟩ (.n ⟨158800486681,4,[],0⟩ .x .x) (.n ⟨159527487781,1,[],0⟩ .x .x))) (.n ⟨159835487281,6,[],373⟩ (.n ⟨159815062189,1,[],453⟩ (.n ⟨159618657013,1,[],0⟩ .x .x) (.n ⟨159835030963,2,[],0⟩ .x .x)) (.n ⟨160080033301,8,[5122561065628],0⟩ (.n ⟨160077605761,4,[],507⟩ .x .x) .x))) (.n ⟨160772569351,3,[5144722219230],3390165⟩ (.n ⟨160538553347,1,[],0⟩ (.n ⟨160154535553,7,[],455⟩ (.n ⟨160099406521,5,[],0⟩ .x .x) (.n ⟨160479702767,3,[2567675244270],0⟩ .x .x)) (.n ⟨160766689417,18,[],30485017305807⟩ (.n ⟨160756624129,3,[5144211972127],0⟩ .x .x) .x)) (.n ⟨161441685061,3,[],1867⟩ (.n ⟨160876407787,3,[],0⟩ (.n ⟨160875893089,4,[],2045⟩ .x .x) (.n ⟨161360246881,1,[],60747⟩ .x .x)) (.n ⟨161514308797,1,[],0⟩ (.n ⟨161513014321,2,[1292104114567],0⟩ .x .x) .x))))
theorem t869ok : t869.valid = true := by decide +kernel
def t870 : RowTree := (.n ⟨163738386403,1,[],0⟩ (.n ⟨162436024321,5,[],0⟩ (.n ⟨161604382663,2,[],0⟩ (.n ⟨161533719223,6,[],757⟩ (.n ⟨161533348987,1,[],257749⟩ .x .x) (.n ⟨161533873273,7,[5169083944734],0⟩ .x .x)) (.n ⟨161933684767,5,[20727511650175],128085⟩ (.n ⟨161605289983,9,[],6007⟩ .x .x) (.n ⟨162133734793,4,[],8252257⟩ .x .x))) (.n ⟨162901165561,1,[],3525⟩ (.n ⟨162712838899,2,[],0⟩ (.n ⟨162653502409,2,[],5375⟩ .x .x) (.n ⟨162732492403,1,[],0⟩ .x .x)) (.n ⟨163188678637,4,[],0⟩ (.n ⟨162930418459,9,[],1975369961911417⟩ .x .x) .x))) (.n ⟨164013750737,1,[],0⟩ (.n ⟨163993154593,2,[],0⟩ (.n ⟨163895253773,1,[],0⟩ (.n ⟨163781792329,6,[],0⟩ .x .x) (.n ⟨163961229871,1,[1311689838967],0⟩ .x .x)) (.n ⟨164012812241,2,[],0⟩ (.n ⟨164012772761,3,[],0⟩ .x .x) .x)) (.n ⟨165051292873,5,[],8088009⟩ (.n ⟨164529627193,4,[],0⟩ (.n ⟨164525596247,2,[],80489⟩ .x .x) (.n ⟨165027812683,4,[5280890005855],0⟩ .x .x)) (.n ⟨165298778221,4,[],0⟩ (.n ⟨165298590613,1,[],0⟩ .x .x) .x))))
theorem t870ok : t870.valid = true := by decide +kernel
def t868 : RowTree := .n ⟨161514462721,2,[],241⟩ t869 t870
theorem t868ok : t868.valid = true := by
  change (_ && t869.valid && t870.valid) = true
  rw [t869ok,t870ok]
  decide +kernel
def t872 : RowTree := (.n ⟨166660875847,6,[],0⟩ (.n ⟨166105732417,1,[],0⟩ (.n ⟨165329500531,6,[],7663⟩ (.n ⟨165328862803,10,[],231⟩ (.n ⟨165308374361,1,[],0⟩ .x .x) (.n ⟨165329076211,9,[5290530438751],3961549301⟩ .x .x)) (.n ⟨165758990363,2,[],0⟩ (.n ⟨165637853203,2,[],0⟩ .x .x) (.n ⟨165958524883,1,[],0⟩ .x .x))) (.n ⟨166630674649,1,[],721⟩ (.n ⟨166629998287,4,[],0⟩ (.n ⟨166348566367,1,[],0⟩ .x .x) (.n ⟨166630035533,3,[2666080568527],0⟩ .x .x)) (.n ⟨166639895701,6,[21329906649727],14206161⟩ (.n ⟨166631307781,19,[1333050462247,21328807395967,5460174693367804],10273399⟩ .x .x) .x))) (.n ⟨167943385801,1,[],0⟩ (.n ⟨167154532801,1,[],0⟩ (.n ⟨166726466521,1,[],0⟩ (.n ⟨166706471641,4,[],0⟩ .x .x) (.n ⟨166726936009,9,[],41921⟩ .x .x)) (.n ⟨167658421417,4,[],0⟩ (.n ⟨167401211533,1,[],0⟩ .x .x) .x)) (.n ⟨167963568859,7,[1343708550870],0⟩ (.n ⟨167952980863,14,[],0⟩ (.n ⟨167952741727,7,[],5882339⟩ .x .x) (.n ⟨167962636873,4,[],0⟩ .x .x)) (.n ⟨168035079073,4,[],0⟩ (.n ⟨167972202553,9,[86001767707134],0⟩ .x .x) .x))))
theorem t872ok : t872.valid = true := by decide +kernel
def t873 : RowTree := (.n ⟨170174159887,2,[],0⟩ (.n ⟨168679609867,2,[],0⟩ (.n ⟨168373485443,3,[],0⟩ (.n ⟨168325477039,2,[1346603816310],0⟩ (.n ⟨168039310903,7,[86036127182335],0⟩ .x .x) (.n ⟨168373483513,2,[],0⟩ .x .x)) (.n ⟨168576134851,2,[],0⟩ (.n ⟨168542580841,5,[],7141⟩ .x .x) .x)) (.n ⟨169651208113,13,[],8142601776243⟩ (.n ⟨169210318369,2,[1353682546951],0⟩ (.n ⟨168719426413,3,[],0⟩ .x .x) (.n ⟨169650722737,13,[],571001684199⟩ .x .x)) (.n ⟨170161151047,1,[],406229⟩ (.n ⟨170153501311,6,[],7654599⟩ .x .x) .x))) (.n ⟨174550670089,3,[5585621442847],733⟩ (.n ⟨173137178989,1,[],0⟩ (.n ⟨170224254917,7,[2723588078670],0⟩ (.n ⟨170223930299,3,[],0⟩ .x .x) (.n ⟨172502294723,1,[],0⟩ .x .x)) (.n ⟨174466904177,3,[2791470466830],0⟩ (.n ⟨174282251041,3,[],0⟩ .x .x) .x)) (.n ⟨174764618683,6,[],0⟩ (.n ⟨174613801471,3,[],0⟩ (.n ⟨174561826093,4,[],0⟩ .x .x) (.n ⟨174614019961,1,[1396912159687],0⟩ .x .x)) (.n ⟨175972077943,1,[],0⟩ (.n ⟨175654479829,1,[],0⟩ .x .x) .x))))
theorem t873ok : t873.valid = true := by decide +kernel
def t871 : RowTree := .n ⟨168039310591,4,[],0⟩ t872 t873
theorem t871ok : t871.valid = true := by
  change (_ && t872.valid && t873.valid) = true
  rw [t872ok,t873ok]
  decide +kernel
def t867 : RowTree := .n ⟨165299090443,4,[],0⟩ t868 t871
theorem t867ok : t867.valid = true := by
  change (_ && t868.valid && t871.valid) = true
  rw [t868ok,t871ok]
  decide +kernel
def t876 : RowTree := (.n ⟨181642199707,1,[],0⟩ (.n ⟨178867142269,6,[],255⟩ (.n ⟨177513526657,2,[1420108213254],0⟩ (.n ⟨175994568643,13,[],14215411⟩ (.n ⟨175994563201,14,[90109216358908,360436865435647],1777⟩ .x .x) (.n ⟨176025204673,1,[],0⟩ .x .x)) (.n ⟨178728724711,5,[],11092564167273⟩ (.n ⟨178721749699,2,[1429773997591],0⟩ .x .x) (.n ⟨178866630913,3,[],141015⟩ .x .x))) (.n ⟨178953304351,6,[1431626434807],0⟩ (.n ⟨178895980321,3,[1431167842564],0⟩ (.n ⟨178879213789,3,[],5423459⟩ .x .x) (.n ⟨178898344489,3,[],0⟩ .x .x)) (.n ⟨181078779893,3,[],77819⟩ (.n ⟨180114080267,1,[],0⟩ .x .x) .x))) (.n ⟨183184397791,3,[1465475182324],0⟩ (.n ⟨182065201909,1,[],0⟩ (.n ⟨182009636191,4,[],2881⟩ (.n ⟨181996693621,1,[],0⟩ .x .x) (.n ⟨182022918529,1,[],0⟩ .x .x)) (.n ⟨183152524777,5,[23443523171454],1753⟩ (.n ⟨182865362933,3,[],0⟩ .x .x) .x)) (.n ⟨183207200641,6,[1465657605127],5519341⟩ (.n ⟨183206057599,7,[],3206009⟩ (.n ⟨183205932031,1,[],0⟩ .x .x) (.n ⟨183207184387,3,[],1227⟩ .x .x)) (.n ⟨183218114593,3,[],2497⟩ (.n ⟨183217423777,7,[1465739390215],0⟩ .x .x) .x))))
theorem t876ok : t876.valid = true := by decide +kernel
def t877 : RowTree := (.n ⟨193943335921,8,[1551546687367],9535791457⟩ (.n ⟨184660697131,2,[],0⟩ (.n ⟨183466195831,3,[],355⟩ (.n ⟨183240753109,11,[],30843191678193655⟩ (.n ⟨183239305987,3,[],4158073⟩ .x .x) (.n ⟨183240753151,7,[1465926025204],0⟩ .x .x)) (.n ⟨184648581001,13,[1477188648004,1512641175560190],61475570241⟩ (.n ⟨184616223361,6,[],53301002611⟩ .x .x) .x)) (.n ⟨193831609567,3,[],0⟩ (.n ⟨189658276573,1,[],0⟩ (.n ⟨185075228071,2,[],613⟩ .x .x) (.n ⟨192139077121,1,[],1365⟩ .x .x)) (.n ⟨193831862143,10,[],372553⟩ (.n ⟨193831796761,2,[],32459⟩ .x .x) .x))) (.n ⟨195446363681,4,[],0⟩ (.n ⟨194067468541,3,[],0⟩ (.n ⟨193953916337,3,[3103262661390],0⟩ (.n ⟨193943473627,12,[24824764624254],0⟩ .x .x) (.n ⟨193954105841,5,[3103265693454],0⟩ .x .x)) (.n ⟨195298328107,1,[],0⟩ (.n ⟨194105285491,3,[],0⟩ .x .x) .x)) (.n ⟨195505946201,2,[],0⟩ (.n ⟨195485868349,1,[],0⟩ (.n ⟨195470959133,3,[],0⟩ .x .x) (.n ⟨195505387277,3,[3128086196430],0⟩ .x .x)) (.n ⟨195767072287,7,[25058185252734],0⟩ (.n ⟨195759177667,1,[],0⟩ .x .x) .x))))
theorem t877ok : t877.valid = true := by decide +kernel
def t875 : RowTree := .n ⟨183218360323,7,[],7111⟩ t876 t877
theorem t875ok : t875.valid = true := by
  change (_ && t876.valid && t877.valid) = true
  rw [t876ok,t877ok]
  decide +kernel
def t879 : RowTree := (.n ⟨200286404561,5,[],4679⟩ (.n ⟨198968344483,6,[],0⟩ (.n ⟨198875363833,4,[],3067⟩ (.n ⟨197413904257,5,[],371⟩ (.n ⟨195790764427,1,[],27217⟩ .x .x) (.n ⟨197437726289,2,[],0⟩ .x .x)) (.n ⟨198967775323,3,[],0⟩ (.n ⟨198943866697,5,[],0⟩ .x .x) (.n ⟨198968328673,7,[],20825297⟩ .x .x))) (.n ⟨200261955457,4,[],0⟩ (.n ⟨199995363661,2,[],0⟩ (.n ⟨198969975049,6,[],24643⟩ .x .x) (.n ⟨200018445469,5,[],1013331⟩ .x .x)) (.n ⟨200284876417,3,[],329⟩ (.n ⟨200284822823,4,[],229⟩ .x .x) .x))) (.n ⟨201837789217,5,[],8822178147⟩ (.n ⟨201524560009,4,[],879591⟩ (.n ⟨200356879897,2,[],24643⟩ (.n ⟨200355891061,1,[],0⟩ .x .x) (.n ⟨200452644437,1,[],0⟩ .x .x)) (.n ⟨201824960747,3,[],0⟩ (.n ⟨201559881169,8,[1612479049350,25799664789631],6886572375⟩ .x .x) .x)) (.n ⟨203455936531,5,[],0⟩ (.n ⟨202071583537,2,[],991⟩ (.n ⟨201838436399,5,[],0⟩ .x .x) (.n ⟨202100979401,2,[],975⟩ .x .x)) (.n ⟨203481551857,8,[],601⟩ (.n ⟨203456062531,5,[26042376003964],0⟩ .x .x) .x))))
theorem t879ok : t879.valid = true := by decide +kernel
def t880 : RowTree := (.n ⟨205368985057,8,[],225883⟩ (.n ⟨204045389407,1,[],255⟩ (.n ⟨203769448489,2,[],0⟩ (.n ⟨203764634761,1,[],0⟩ (.n ⟨203655973999,3,[],0⟩ .x .x) (.n ⟨203765448577,3,[],0⟩ .x .x)) (.n ⟨203780533993,1,[],0⟩ (.n ⟨203780409043,3,[],0⟩ .x .x) .x)) (.n ⟨205349064727,2,[],0⟩ (.n ⟨205323893251,5,[],743⟩ (.n ⟨205083068513,5,[13125316384828],0⟩ .x .x) (.n ⟨205342440811,5,[],229⟩ .x .x)) (.n ⟨205361410783,13,[],329⟩ (.n ⟨205360561057,15,[],3023⟩ .x .x) .x))) (.n ⟨205481530561,6,[],231⟩ (.n ⟨205418662411,7,[],479⟩ (.n ⟨205385056207,2,[],0⟩ (.n ⟨205369497103,1,[],0⟩ .x .x) (.n ⟨205385062327,7,[],0⟩ .x .x)) (.n ⟨205461013249,1,[],235⟩ (.n ⟨205458055681,1,[],0⟩ .x .x) .x)) (.n ⟨206116487167,15,[422126565718015],8530380271⟩ (.n ⟨205487273983,20,[],1147⟩ (.n ⟨205485705091,6,[],553701⟩ .x .x) (.n ⟨206091064351,5,[],0⟩ .x .x)) (.n ⟨208969462783,5,[],999⟩ (.n ⟨208968632989,3,[6686996255644],0⟩ .x .x) .x))))
theorem t880ok : t880.valid = true := by decide +kernel
def t878 : RowTree := .n ⟨203481841663,13,[],42705⟩ t879 t880
theorem t878ok : t878.valid = true := by
  change (_ && t879.valid && t880.valid) = true
  rw [t879ok,t880ok]
  decide +kernel
def t874 : RowTree := .n ⟨195790599133,2,[],0⟩ t875 t878
theorem t874ok : t874.valid = true := by
  change (_ && t875.valid && t878.valid) = true
  rw [t875ok,t878ok]
  decide +kernel
def t866 : RowTree := .n ⟨175994233021,5,[],4679⟩ t867 t874
theorem t866ok : t866.valid = true := by
  change (_ && t867.valid && t874.valid) = true
  rw [t867ok,t874ok]
  decide +kernel
def t884 : RowTree := (.n ⟨212431452643,6,[6797806484575],0⟩ (.n ⟨210603978199,3,[],52561027797⟩ (.n ⟨209163444547,1,[],208865⟩ (.n ⟨208986587779,1,[],0⟩ (.n ⟨208986307489,2,[],0⟩ .x .x) (.n ⟨209000659849,1,[],0⟩ .x .x)) (.n ⟨210121668607,10,[],29539⟩ (.n ⟨210121564489,9,[],229⟩ .x .x) (.n ⟨210406753741,1,[],323⟩ .x .x))) (.n ⟨211179425257,3,[],130117⟩ (.n ⟨210688128289,3,[1685505026308],0⟩ (.n ⟨210616450999,3,[],4485884781⟩ .x .x) (.n ⟨210806465923,1,[],0⟩ .x .x)) (.n ⟨212431437121,1,[],0⟩ (.n ⟨212405926177,2,[],0⟩ .x .x) .x))) (.n ⟨212869309951,9,[],0⟩ (.n ⟨212745703147,2,[],235⟩ (.n ⟨212578566841,5,[27210056555644],0⟩ (.n ⟨212432501203,3,[],0⟩ .x .x) (.n ⟨212604547231,1,[],161373⟩ .x .x)) (.n ⟨212868890623,4,[],30425⟩ (.n ⟨212868885619,8,[27247217359228],74745241485683⟩ .x .x) .x)) (.n ⟨214778796601,2,[],0⟩ (.n ⟨214450637011,4,[],655309⟩ (.n ⟨213290655773,3,[],7371⟩ .x .x) (.n ⟨214452273139,3,[],1021⟩ .x .x)) (.n ⟨215204759131,1,[],0⟩ (.n ⟨215134011349,3,[],601⟩ .x .x) .x))))
theorem t884ok : t884.valid = true := by decide +kernel
def t885 : RowTree := (.n ⟨221173603489,14,[28310221246588,113240884986367],0⟩ (.n ⟨219190120081,7,[],307903298427⟩ (.n ⟨218248428463,4,[],383⟩ (.n ⟨216862817963,6,[13879220349628],0⟩ (.n ⟨216836308189,4,[6938761862044],0⟩ .x .x) (.n ⟨217157107771,1,[],228929⟩ .x .x)) (.n ⟨218949382411,5,[],7651565⟩ (.n ⟨218593427483,2,[],0⟩ .x .x) .x)) (.n ⟨220426368937,1,[],0⟩ (.n ⟨219462330823,4,[],0⟩ (.n ⟨219444442111,13,[449422217443324,1797688869773311],2342941161⟩ .x .x) (.n ⟨220385023981,3,[],0⟩ .x .x)) (.n ⟨221162555521,2,[],0⟩ (.n ⟨220920563713,7,[113111328621055],0⟩ .x .x) .x))) (.n ⟨221593032937,4,[],7143⟩ (.n ⟨221565150871,6,[],10274001⟩ (.n ⟨221190182809,3,[],3793⟩ (.n ⟨221189134339,7,[],17415813523435⟩ .x .x) (.n ⟨221190815641,7,[7078106100510],961270686445⟩ .x .x)) (.n ⟨221591771647,10,[],0⟩ (.n ⟨221591761921,1,[],2651⟩ .x .x) .x)) (.n ⟨222108755957,4,[],0⟩ (.n ⟨222037986433,4,[7105215565855],0⟩ (.n ⟨221795850763,3,[],0⟩ .x .x) (.n ⟨222107804831,5,[],0⟩ .x .x)) (.n ⟨222121149991,5,[1776969199927],0⟩ (.n ⟨222119600851,1,[],79317⟩ .x .x) .x))))
theorem t885ok : t885.valid = true := by decide +kernel
def t883 : RowTree := .n ⟨216225484801,1,[],0⟩ t884 t885
theorem t883ok : t883.valid = true := by
  change (_ && t884.valid && t885.valid) = true
  rw [t884ok,t885ok]
  decide +kernel
def t887 : RowTree := (.n ⟨225662087809,7,[],365⟩ (.n ⟨223336591711,15,[],5045646785706959⟩ (.n ⟨223037356553,1,[],0⟩ (.n ⟨222602754529,1,[],31353⟩ (.n ⟨222488511193,2,[],0⟩ .x .x) (.n ⟨222829187209,5,[1782633497670],438227⟩ .x .x)) (.n ⟨223310823391,8,[],975⟩ (.n ⟨223079399917,1,[],568421⟩ .x .x) (.n ⟨223310823397,5,[],0⟩ .x .x))) (.n ⟨224040131551,5,[7169284209630],306271799291⟩ (.n ⟨223897550263,2,[],0⟩ (.n ⟨223830742753,9,[],359⟩ .x .x) (.n ⟨223910047513,3,[7165121520415],0⟩ .x .x)) (.n ⟨224240247283,2,[],0⟩ (.n ⟨224040305791,9,[],276469⟩ .x .x) .x))) (.n ⟨225804105997,4,[],28885⟩ (.n ⟨225701691349,3,[1805613530791],0⟩ (.n ⟨225685956049,2,[],0⟩ (.n ⟨225685696441,4,[],0⟩ .x .x) (.n ⟨225686496697,1,[],0⟩ .x .x)) (.n ⟨225802696321,1,[],0⟩ (.n ⟨225776121919,3,[1806208975348],0⟩ .x .x) .x)) (.n ⟨227267313409,2,[],0⟩ (.n ⟨227221281683,1,[],0⟩ (.n ⟨226187804629,2,[],0⟩ .x .x) (.n ⟨227248053889,2,[],0⟩ .x .x)) (.n ⟨227508576493,3,[],42477⟩ (.n ⟨227479936519,4,[],87900875⟩ .x .x) .x))))
theorem t887ok : t887.valid = true := by decide +kernel
def t888 : RowTree := (.n ⟨238137939331,2,[],0⟩ (.n ⟨231751573493,2,[],0⟩ (.n ⟨229088086681,2,[],27515⟩ (.n ⟨228448599641,3,[],1605⟩ (.n ⟨227724676693,2,[],0⟩ .x .x) (.n ⟨228449806237,4,[],0⟩ .x .x)) (.n ⟨231696959191,5,[7414302694110,29657210776444],0⟩ (.n ⟨231640683553,1,[],0⟩ .x .x) .x)) (.n ⟨236989505923,2,[],0⟩ (.n ⟨234269173783,9,[119945816976894],0⟩ (.n ⟨233093583571,3,[],0⟩ .x .x) (.n ⟨235723664329,2,[],627⟩ .x .x)) (.n ⟨237573087463,5,[],0⟩ (.n ⟨237411387127,2,[],3019⟩ .x .x) .x))) (.n ⟨243461387401,2,[],81517⟩ (.n ⟨239442535489,5,[30648644542590],93995243⟩ (.n ⟨238941105617,1,[],0⟩ (.n ⟨238898986939,1,[],0⟩ .x .x) (.n ⟨239308475779,6,[1914467806228],207713⟩ .x .x)) (.n ⟨243265149763,2,[],0⟩ (.n ⟨239637431951,3,[],349⟩ .x .x) .x)) (.n ⟨246697197521,3,[],2151⟩ (.n ⟨245657632721,2,[],3017⟩ (.n ⟨244678782847,8,[],0⟩ .x .x) (.n ⟨246680589413,1,[],0⟩ .x .x)) (.n ⟨248688786361,7,[],1537239887⟩ (.n ⟨246809153777,1,[],0⟩ .x .x) .x))))
theorem t888ok : t888.valid = true := by decide +kernel
def t886 : RowTree := .n ⟨227624142847,6,[],45465837⟩ t887 t888
theorem t886ok : t886.valid = true := by
  change (_ && t887.valid && t888.valid) = true
  rw [t887ok,t888ok]
  decide +kernel
def t882 : RowTree := .n ⟨222148268761,3,[],55790743005⟩ t883 t886
theorem t882ok : t882.valid = true := by
  change (_ && t883.valid && t886.valid) = true
  rw [t883ok,t886ok]
  decide +kernel
def t891 : RowTree := (.n ⟨259380357031,6,[8300171424990],4955⟩ (.n ⟨253133478817,4,[],751⟩ (.n ⟨251377314491,1,[],0⟩ (.n ⟨251058025483,7,[],5406069⟩ (.n ⟨250615906133,3,[],887⟩ .x .x) (.n ⟨251267317771,14,[],480518211⟩ .x .x)) (.n ⟨251607370759,1,[2012858966071],0⟩ (.n ⟨251423358917,6,[],497⟩ .x .x) (.n ⟨251649215551,1,[2013193724407],0⟩ .x .x))) (.n ⟨253858663339,2,[],0⟩ (.n ⟨253241925631,6,[2025935405044],0⟩ (.n ⟨253164385291,1,[],627⟩ .x .x) (.n ⟨253797048949,3,[],1405⟩ .x .x)) (.n ⟨257703427129,8,[32986038672508],272069⟩ (.n ⟨257623217689,2,[],2881⟩ .x .x) .x))) (.n ⟨260162060287,7,[],5583⟩ (.n ⟨259946184643,4,[],881⟩ (.n ⟨259794230263,3,[],0⟩ (.n ⟨259411467079,1,[],0⟩ .x .x) (.n ⟨259946184577,3,[],359⟩ .x .x)) (.n ⟨260115475867,1,[],0⟩ (.n ⟨259968229273,1,[],0⟩ .x .x) .x)) (.n ⟨261438842689,6,[],637⟩ (.n ⟨260632101277,4,[2085056810215],0⟩ (.n ⟨260461199041,2,[2083689592327],0⟩ .x .x) (.n ⟨261437231233,1,[],0⟩ .x .x)) (.n ⟨261455386111,12,[535460630755327],77949⟩ (.n ⟨261454135009,14,[],231⟩ .x .x) .x))))
theorem t891ok : t891.valid = true := by decide +kernel
def t892 : RowTree := (.n ⟨262616895427,1,[],0⟩ (.n ⟨261959000131,2,[],0⟩ (.n ⟨261841495081,9,[],6160826863⟩ (.n ⟨261808024483,6,[],0⟩ (.n ⟨261456134143,12,[133865540681215],0⟩ .x .x) (.n ⟨261840986401,8,[],2122148050759⟩ .x .x)) (.n ⟨261898512649,2,[],0⟩ (.n ⟨261858787327,8,[],1605⟩ .x .x) .x)) (.n ⟨261992970751,12,[],0⟩ (.n ⟨261961015297,4,[],0⟩ (.n ⟨261959524093,9,[],0⟩ .x .x) (.n ⟨261991981057,8,[],74097⟩ .x .x)) (.n ⟨262512312497,3,[],340933⟩ (.n ⟨262464379843,3,[],0⟩ .x .x) .x))) (.n ⟨264205581793,8,[135273257878014],769131⟩ (.n ⟨264105697789,6,[],241⟩ (.n ⟨263874744919,1,[],179653⟩ (.n ⟨262630020143,3,[],0⟩ .x .x) (.n ⟨263905945591,4,[],3271⟩ .x .x)) (.n ⟨264205577887,3,[],0⟩ (.n ⟨264175337473,1,[],0⟩ .x .x) .x)) (.n ⟨264585589951,1,[],0⟩ (.n ⟨264279592663,1,[],0⟩ (.n ⟨264265855867,2,[],371⟩ .x .x) (.n ⟨264312930841,3,[],0⟩ .x .x)) (.n ⟨264771745417,1,[],0⟩ (.n ⟨264714191611,3,[],2598403065⟩ .x .x) .x))))
theorem t892ok : t892.valid = true := by decide +kernel
def t890 : RowTree := .n ⟨261455619871,6,[],3388722649⟩ t891 t892
theorem t890ok : t890.valid = true := by
  change (_ && t891.valid && t892.valid) = true
  rw [t891ok,t892ok]
  decide +kernel
def t894 : RowTree := (.n ⟨266287972351,12,[],1261918501191⟩ (.n ⟨266218828417,3,[],0⟩ (.n ⟨266153537953,1,[],0⟩ (.n ⟨265985982463,9,[8511551438815],0⟩ (.n ⟨265983881809,3,[8511484217887],489⟩ .x .x) (.n ⟨266017376257,1,[],0⟩ .x .x)) (.n ⟨266185206811,5,[],96377⟩ (.n ⟨266181020473,5,[],0⟩ .x .x) (.n ⟨266218701313,1,[],0⟩ .x .x))) (.n ⟨266255212513,3,[],733⟩ (.n ⟨266254409857,6,[],0⟩ (.n ⟨266252370121,1,[2130018960967],0⟩ .x .x) (.n ⟨266254704733,3,[],0⟩ .x .x)) (.n ⟨266285936767,6,[34084599906174],0⟩ (.n ⟨266281682977,1,[],46587⟩ .x .x) .x))) (.n ⟨271171380527,3,[],0⟩ (.n ⟨270727040569,2,[],991⟩ (.n ⟨267394052587,1,[],0⟩ (.n ⟨267358213187,1,[],0⟩ .x .x) (.n ⟨270298325503,9,[8649546416095],0⟩ .x .x)) (.n ⟨270932638093,2,[],0⟩ (.n ⟨270847454473,1,[],0⟩ .x .x) .x)) (.n ⟨272026968811,2,[],0⟩ (.n ⟨271251827713,4,[],715⟩ (.n ⟨271171639121,2,[4338746225935],0⟩ .x .x) (.n ⟨271626631169,4,[],0⟩ .x .x)) (.n ⟨272678404477,2,[],0⟩ (.n ⟨272041071233,1,[],0⟩ .x .x) .x))))
theorem t894ok : t894.valid = true := by decide +kernel
def t895 : RowTree := (.n ⟨273084986719,1,[],0⟩ (.n ⟨272899739713,1,[],0⟩ (.n ⟨272729642881,5,[],8153967⟩ (.n ⟨272698981801,2,[],0⟩ (.n ⟨272695050367,2,[],5319415⟩ .x .x) (.n ⟨272700542209,2,[],0⟩ .x .x)) (.n ⟨272730423169,19,[],1780579287⟩ (.n ⟨272729643007,8,[],329⟩ .x .x) .x)) (.n ⟨272956913209,4,[],0⟩ (.n ⟨272923594099,3,[],62157517509⟩ (.n ⟨272901344953,2,[],0⟩ .x .x) (.n ⟨272956911967,7,[2183655295734],497⟩ .x .x)) (.n ⟨273063880219,4,[],0⟩ (.n ⟨272956915711,11,[],455⟩ .x .x) .x))) (.n ⟨273756984967,4,[],0⟩ (.n ⟨273619358377,1,[],4072161⟩ (.n ⟨273379882817,1,[],0⟩ (.n ⟨273115762057,8,[34958817543295],0⟩ .x .x) (.n ⟨273579386531,1,[],0⟩ .x .x)) (.n ⟨273661445437,3,[],0⟩ (.n ⟨273619358837,1,[],0⟩ .x .x) .x)) (.n ⟨273809784973,3,[],1145⟩ (.n ⟨273798613087,3,[],0⟩ (.n ⟨273763315561,2,[],0⟩ .x .x) (.n ⟨273809417743,2,[],0⟩ .x .x)) (.n ⟨273843488761,1,[],0⟩ (.n ⟨273826869931,3,[2190614959447],161873⟩ .x .x) .x))))
theorem t895ok : t895.valid = true := by decide +kernel
def t893 : RowTree := .n ⟨272695042303,12,[8726241353695],805002983⟩ t894 t895
theorem t893ok : t893.valid = true := by
  change (_ && t894.valid && t895.valid) = true
  rw [t894ok,t895ok]
  decide +kernel
def t889 : RowTree := .n ⟨264775931797,3,[2118207454374],0⟩ t890 t893
theorem t889ok : t889.valid = true := by
  change (_ && t890.valid && t893.valid) = true
  rw [t890ok,t893ok]
  decide +kernel
def t881 : RowTree := .n ⟨248689747513,2,[],0⟩ t882 t889
theorem t881ok : t881.valid = true := by
  change (_ && t882.valid && t889.valid) = true
  rw [t882ok,t889ok]
  decide +kernel
def t865 : RowTree := .n ⟨208970710237,1,[],0⟩ t866 t881
theorem t865ok : t865.valid = true := by
  change (_ && t866.valid && t881.valid) = true
  rw [t866ok,t881ok]
  decide +kernel
def t833 : RowTree := .n ⟨157587556451,4,[],5714899⟩ t834 t865
theorem t833ok : t833.valid = true := by
  change (_ && t834.valid && t865.valid) = true
  rw [t834ok,t865ok]
  decide +kernel
def t769 : RowTree := .n ⟨83707189087,5,[],0⟩ t770 t833
theorem t769ok : t769.valid = true := by
  change (_ && t770.valid && t833.valid) = true
  rw [t770ok,t833ok]
  decide +kernel
def t902 : RowTree := (.n ⟨281950967923,3,[],3935⟩ (.n ⟨274842779713,7,[],0⟩ (.n ⟨274842181897,7,[35179799282815],2261⟩ (.n ⟨274827034723,9,[],0⟩ (.n ⟨274825478461,8,[],0⟩ .x .x) (.n ⟨274841862403,7,[],235⟩ .x .x)) (.n ⟨274842517603,10,[],1537309929⟩ (.n ⟨274842255427,14,[562876939114494,9006031025831934],2923⟩ .x .x) (.n ⟨274842779647,20,[],29177677⟩ .x .x))) (.n ⟨275988326869,8,[141306023356924],2633⟩ (.n ⟨275951648701,7,[],241⟩ (.n ⟨275949469151,1,[],0⟩ .x .x) (.n ⟨275987559319,3,[2207900474550],0⟩ .x .x)) (.n ⟨276934867723,2,[],0⟩ (.n ⟨275999347339,1,[],0⟩ .x .x) .x))) (.n ⟨290677329211,2,[],163777⟩ (.n ⟨285420510427,3,[],0⟩ (.n ⟨283169807929,2,[],0⟩ (.n ⟨281989591171,1,[2255916729364],0⟩ .x .x) (.n ⟨283248187141,2,[],4171239⟩ .x .x)) (.n ⟨285990601819,3,[],277953⟩ (.n ⟨285456637909,8,[9134612413087],577408070765⟩ .x .x) .x)) (.n ⟨294849442177,2,[],0⟩ (.n ⟨294297540409,4,[2354380323268],1659⟩ (.n ⟨292295529581,2,[],4076233⟩ .x .x) (.n ⟨294826826743,10,[150951335292415],0⟩ .x .x)) (.n ⟨296864448511,8,[37998649409407],0⟩ (.n ⟨296862550603,4,[],3406429⟩ .x .x) .x))))
theorem t902ok : t902.valid = true := by decide +kernel
def t903 : RowTree := (.n ⟨301761245593,3,[],64097⟩ (.n ⟨300017444731,1,[],0⟩ (.n ⟨298166727049,1,[],0⟩ (.n ⟨298155086161,2,[2385240689287],0⟩ (.n ⟨297224067457,9,[],3025⟩ .x .x) (.n ⟨298163361121,3,[],1003⟩ .x .x)) (.n ⟨298204116919,8,[9542531741407],1233⟩ (.n ⟨298202122369,2,[],0⟩ .x .x) (.n ⟨299928124939,3,[9597699998047],484547⟩ .x .x))) (.n ⟨300055217257,4,[],26841⟩ (.n ⟨300053893537,2,[],7291⟩ (.n ⟨300017754931,1,[],355⟩ .x .x) (.n ⟨300053953069,5,[],702299⟩ .x .x)) (.n ⟨301724417621,2,[],0⟩ (.n ⟨300541128577,3,[],0⟩ .x .x) .x))) (.n ⟨311043978241,1,[],0⟩ (.n ⟨304135051253,2,[],1641⟩ (.n ⟨303426355201,1,[],0⟩ (.n ⟨301761282049,5,[],7652065⟩ .x .x) (.n ⟨304098795697,4,[],0⟩ .x .x)) (.n ⟨310604099161,1,[],229⟩ (.n ⟨306959124229,2,[],0⟩ .x .x) .x)) (.n ⟨312934267831,1,[],0⟩ (.n ⟨311083138999,3,[],0⟩ (.n ⟨311076497257,6,[],4443⟩ .x .x) (.n ⟨312475873669,5,[],0⟩ .x .x)) (.n ⟨313491794179,3,[],0⟩ (.n ⟨312934271737,4,[],329⟩ .x .x) .x))))
theorem t903ok : t903.valid = true := by decide +kernel
def t901 : RowTree := .n ⟨297223749631,9,[],3759573⟩ t902 t903
theorem t901ok : t901.valid = true := by
  change (_ && t902.valid && t903.valid) = true
  rw [t902ok,t903ok]
  decide +kernel
def t905 : RowTree := (.n ⟨321750907363,2,[],0⟩ (.n ⟨319060760791,10,[40839777381247],1529⟩ (.n ⟨315436825411,8,[],5764699⟩ (.n ⟨315158144743,2,[],0⟩ (.n ⟨315118391479,2,[],0⟩ .x .x) (.n ⟨315308507299,6,[2522468058388],0⟩ .x .x)) (.n ⟨317531777341,2,[2540254218727],0⟩ (.n ⟨315858354157,3,[],0⟩ .x .x) (.n ⟨318839104417,2,[],0⟩ .x .x))) (.n ⟨320198810539,8,[163941790995967],383⟩ (.n ⟨320099103421,1,[],241⟩ (.n ⟨319181748001,4,[],867⟩ .x .x) (.n ⟨320158888393,2,[],0⟩ .x .x)) (.n ⟨321152989181,1,[],0⟩ (.n ⟨321077106769,2,[2568616854151],0⟩ .x .x) .x))) (.n ⟨323028463543,4,[],3533125⟩ (.n ⟨322816451941,1,[],0⟩ (.n ⟨322714044337,1,[2581712354695],0⟩ (.n ⟨321751479331,4,[],0⟩ .x .x) (.n ⟨322720495771,4,[],617321⟩ .x .x)) (.n ⟨323027693161,1,[],455⟩ (.n ⟨322885868251,1,[],1995⟩ .x .x) .x)) (.n ⟨324430570157,1,[],0⟩ (.n ⟨324269102953,3,[],0⟩ (.n ⟨323208749719,2,[],7891⟩ .x .x) (.n ⟨324270030697,4,[],0⟩ .x .x)) (.n ⟨325366608001,1,[],0⟩ (.n ⟨325309348099,12,[2602474784790],11903695⟩ .x .x) .x))))
theorem t905ok : t905.valid = true := by decide +kernel
def t906 : RowTree := (.n ⟨333264980857,6,[],4955⟩ (.n ⟨330659001049,8,[10581088033567],60040790357⟩ (.n ⟨330544185241,4,[],0⟩ (.n ⟨327988084723,2,[],0⟩ (.n ⟨327987771857,4,[],0⟩ .x .x) (.n ⟨328727378593,6,[],0⟩ .x .x)) (.n ⟨330658152409,3,[],0⟩ (.n ⟨330643948981,2,[],0⟩ .x .x) .x)) (.n ⟨333260051393,2,[5332160822287],0⟩ (.n ⟨333020150941,8,[2664161207524],457075⟩ (.n ⟨331438871783,2,[],373⟩ .x .x) (.n ⟨333259944961,5,[],751⟩ .x .x)) (.n ⟨333262615561,9,[42657614791804],0⟩ (.n ⟨333261962921,1,[],0⟩ .x .x) .x))) (.n ⟨336078536359,7,[],7813941649993683⟩ (.n ⟨335886611419,1,[],649855⟩ (.n ⟨333453554011,2,[],0⟩ (.n ⟨333413485129,1,[],0⟩ .x .x) (.n ⟨334267065799,1,[2674136526391],0⟩ .x .x)) (.n ⟨335929535209,2,[],29037⟩ (.n ⟨335927137717,16,[],52408264573169⟩ .x .x) .x)) (.n ⟨336651482017,1,[],0⟩ (.n ⟨336644773273,1,[],0⟩ (.n ⟨336116295127,2,[],0⟩ .x .x) (.n ⟨336648957511,1,[],0⟩ .x .x)) (.n ⟨336746964523,5,[],42973⟩ (.n ⟨336651616177,4,[2693212929415],0⟩ .x .x) .x))))
theorem t906ok : t906.valid = true := by decide +kernel
def t904 : RowTree := .n ⟨325821525019,1,[],0⟩ t905 t906
theorem t904ok : t904.valid = true := by
  change (_ && t905.valid && t906.valid) = true
  rw [t905ok,t906ok]
  decide +kernel
def t900 : RowTree := .n ⟨314953395037,1,[],0⟩ t901 t904
theorem t900ok : t900.valid = true := by
  change (_ && t901.valid && t904.valid) = true
  rw [t901ok,t904ok]
  decide +kernel
def t909 : RowTree := (.n ⟨351308958367,7,[],32622847⟩ (.n ⟨349013572561,2,[],1365⟩ (.n ⟨338762955217,8,[2710103641735],0⟩ (.n ⟨337534500859,1,[],0⟩ (.n ⟨337154932579,1,[],0⟩ .x .x) (.n ⟨337788755587,1,[],0⟩ .x .x)) (.n ⟨346286926073,1,[],0⟩ (.n ⟨340345662697,4,[],341⟩ .x .x) (.n ⟨348849901243,7,[],79937⟩ .x .x))) (.n ⟨349238847427,2,[2793910779414],0⟩ (.n ⟨349100172961,2,[],0⟩ (.n ⟨349015329037,1,[],0⟩ .x .x) (.n ⟨349100856361,1,[],2645⟩ .x .x)) (.n ⟨351287448481,3,[],2149⟩ (.n ⟨349529252323,3,[],1377⟩ .x .x) .x))) (.n ⟨352050409303,1,[],0⟩ (.n ⟨351945834301,7,[45049066790527],383⟩ (.n ⟨351785564929,20,[],365⟩ (.n ⟨351330989203,4,[],0⟩ .x .x) (.n ⟨351849491029,4,[],0⟩ .x .x)) (.n ⟨351988427521,4,[],0⟩ (.n ⟨351988130359,2,[],0⟩ .x .x) .x)) (.n ⟨357580554109,3,[],3327⟩ (.n ⟨354830008483,8,[],3277⟩ (.n ⟨354305598601,2,[],0⟩ .x .x) (.n ⟨355575678427,2,[],0⟩ .x .x)) (.n ⟨357788082721,5,[],0⟩ (.n ⟨357642962377,1,[],627⟩ .x .x) .x))))
theorem t909ok : t909.valid = true := by decide +kernel
def t910 : RowTree := (.n ⟨366414352393,3,[],0⟩ (.n ⟨364015358911,5,[],92743⟩ (.n ⟨360272078329,4,[11528706506527],0⟩ (.n ⟨357880558603,5,[],0⟩ (.n ⟨357792874273,2,[],0⟩ .x .x) (.n ⟨359502183961,2,[],0⟩ .x .x)) (.n ⟨363908871817,18,[46580335592575],0⟩ (.n ⟨363378902527,2,[],0⟩ .x .x) .x)) (.n ⟨366369923041,8,[46895350149247],237⟩ (.n ⟨366212455351,8,[46875194284924],126841⟩ (.n ⟨364050107467,1,[],0⟩ .x .x) (.n ⟨366368096701,9,[187580465510911],577⟩ .x .x)) (.n ⟨366414222847,13,[],423381⟩ (.n ⟨366411732991,5,[],0⟩ .x .x) .x))) (.n ⟨366884088493,9,[],867⟩ (.n ⟨366478611931,4,[],47821⟩ (.n ⟨366434148547,4,[],0⟩ (.n ⟨366414921601,9,[2931319372804,46901109964927],0⟩ .x .x) (.n ⟨366434847553,8,[],30882673⟩ .x .x)) (.n ⟨366481506301,7,[2931852050407],577⟩ (.n ⟨366480283009,2,[],75727⟩ .x .x) .x)) (.n ⟨366985410601,4,[],4141263⟩ (.n ⟨366918035713,4,[11741377142815],0⟩ (.n ⟨366886198627,2,[],0⟩ .x .x) (.n ⟨366932393941,4,[],0⟩ .x .x)) (.n ⟨369297255553,14,[],0⟩ (.n ⟨369297162001,7,[],148332468453735⟩ .x .x) .x))))
theorem t910ok : t910.valid = true := by decide +kernel
def t908 : RowTree := .n ⟨357791445289,2,[],467⟩ t909 t910
theorem t908ok : t908.valid = true := by
  change (_ && t909.valid && t910.valid) = true
  rw [t909ok,t910ok]
  decide +kernel
def t912 : RowTree := (.n ⟨390668189209,1,[],0⟩ (.n ⟨387663527567,3,[6202616441070],0⟩ (.n ⟨375001470931,7,[192000753116671],12427975⟩ (.n ⟨369366460927,7,[],320741⟩ (.n ⟨369321746389,3,[],27731⟩ .x .x) (.n ⟨370449314491,1,[],0⟩ .x .x)) (.n ⟨377909895301,4,[],0⟩ (.n ⟨375004266367,11,[],188007635404253⟩ .x .x) (.n ⟨384004341001,1,[],0⟩ .x .x))) (.n ⟨388232720233,3,[],0⟩ (.n ⟨388210254029,2,[],0⟩ (.n ⟨388138626943,2,[],0⟩ .x .x) (.n ⟨388232018947,4,[3105856151575],0⟩ .x .x)) (.n ⟨390665740051,2,[],0⟩ (.n ⟨388936803719,4,[],0⟩ .x .x) .x))) (.n ⟨390942687041,3,[],0⟩ (.n ⟨390882278533,10,[],0⟩ (.n ⟨390714925297,2,[],0⟩ (.n ⟨390683149849,1,[],229⟩ .x .x) (.n ⟨390874481953,2,[],0⟩ .x .x)) (.n ⟨390914500271,3,[],489849⟩ (.n ⟨390899564857,1,[],0⟩ .x .x) .x)) (.n ⟨391533957853,1,[],0⟩ (.n ⟨391476483337,7,[],0⟩ (.n ⟨391040361277,2,[],0⟩ .x .x) (.n ⟨391518355273,3,[],303445⟩ .x .x)) (.n ⟨391582318591,11,[],9683701⟩ (.n ⟨391581525793,6,[],0⟩ .x .x) .x))))
theorem t912ok : t912.valid = true := by decide +kernel
def t913 : RowTree := (.n ⟨403677257681,4,[],601⟩ (.n ⟨400569645599,3,[],0⟩ (.n ⟨397936689151,6,[50935896211324],0⟩ (.n ⟨397887842593,5,[],0⟩ (.n ⟨397564366033,1,[],0⟩ .x .x) (.n ⟨397934357287,1,[],0⟩ .x .x)) (.n ⟨399990726571,2,[],0⟩ (.n ⟨397939704361,4,[12734070539550],1525⟩ .x .x) .x)) (.n ⟨403652231309,2,[],0⟩ (.n ⟨400569753041,4,[6409116048655],0⟩ (.n ⟨400569752707,5,[],0⟩ .x .x) (.n ⟨403119762337,12,[],60225⟩ .x .x)) (.n ⟨403676487821,1,[],0⟩ (.n ⟨403674808387,12,[51670375473535,826726007576575],0⟩ .x .x) .x))) (.n ⟨406964128031,3,[],0⟩ (.n ⟨406960643977,6,[52090962429055],0⟩ (.n ⟨404280731803,2,[],0⟩ (.n ⟨403725631489,10,[],210372508461813⟩ .x .x) (.n ⟨406912921313,4,[],235⟩ .x .x)) (.n ⟨406963879423,7,[],11188131477857⟩ (.n ⟨406962579427,3,[],6058069⟩ .x .x) .x)) (.n ⟨407564189569,3,[],290149⟩ (.n ⟨407480109727,1,[],306417⟩ (.n ⟨407434506013,2,[],0⟩ .x .x) (.n ⟨407486807569,2,[],0⟩ .x .x)) (.n ⟨407761860607,14,[],2119⟩ (.n ⟨407677936621,3,[],0⟩ .x .x) .x))))
theorem t913ok : t913.valid = true := by decide +kernel
def t911 : RowTree := .n ⟨397563887137,3,[],0⟩ t912 t913
theorem t911ok : t911.valid = true := by
  change (_ && t912.valid && t913.valid) = true
  rw [t912ok,t913ok]
  decide +kernel
def t907 : RowTree := .n ⟨369300078463,14,[],0⟩ t908 t911
theorem t907ok : t907.valid = true := by
  change (_ && t908.valid && t911.valid) = true
  rw [t908ok,t911ok]
  decide +kernel
def t899 : RowTree := .n ⟨337085247073,1,[],0⟩ t900 t907
theorem t899ok : t899.valid = true := by
  change (_ && t900.valid && t907.valid) = true
  rw [t900ok,t907ok]
  decide +kernel
def t917 : RowTree := (.n ⟨420917540443,5,[],0⟩ (.n ⟨410732376217,3,[],0⟩ (.n ⟨410687834017,2,[3285502672135],0⟩ (.n ⟨410169376577,4,[],0⟩ (.n ⟨410168594431,4,[],0⟩ .x .x) (.n ⟨410664581167,3,[3285316649334],0⟩ .x .x)) (.n ⟨410720338627,5,[],633⟩ (.n ⟨410688222817,1,[],371⟩ .x .x) (.n ⟨410722217023,5,[],0⟩ .x .x))) (.n ⟨411239870369,2,[],0⟩ (.n ⟨410772048769,2,[],0⟩ (.n ⟨410770216471,4,[13144646927068],3584767⟩ .x .x) (.n ⟨410891027971,2,[],0⟩ .x .x)) (.n ⟨412231663777,8,[],0⟩ (.n ⟨412179769891,7,[],0⟩ .x .x) .x))) (.n ⟨424785212041,1,[],0⟩ (.n ⟨421612206781,2,[],0⟩ (.n ⟨421428985753,2,[],0⟩ (.n ⟨421263031639,2,[3370104253110],0⟩ .x .x) (.n ⟨421546950169,5,[],0⟩ .x .x)) (.n ⟨423249628789,1,[],355⟩ (.n ⟨421612997761,2,[],0⟩ .x .x) .x)) (.n ⟨424811922487,7,[],1629⟩ (.n ⟨424811399107,3,[],0⟩ (.n ⟨424798817803,3,[],255⟩ .x .x) (.n ⟨424811649763,4,[],190291⟩ .x .x)) (.n ⟨424812257503,14,[],14383051⟩ (.n ⟨424811947363,5,[],813537⟩ .x .x) .x))))
theorem t917ok : t917.valid = true := by decide +kernel
def t918 : RowTree := (.n ⟨430189849087,8,[],229⟩ (.n ⟨428070374047,1,[],3728743⟩ (.n ⟨425686257091,2,[],0⟩ (.n ⟨425156791417,3,[],0⟩ (.n ⟨424862970181,8,[13595615045788],361051726827⟩ .x .x) (.n ⟨425490882007,1,[],0⟩ .x .x)) (.n ⟨426582032383,1,[],0⟩ (.n ⟨425735283571,5,[],28755427⟩ .x .x) (.n ⟨428016486301,1,[],0⟩ .x .x))) (.n ⟨429074778241,2,[],0⟩ (.n ⟨428504482657,1,[],0⟩ (.n ⟨428122951681,4,[],0⟩ .x .x) (.n ⟨428556362449,3,[],0⟩ .x .x)) (.n ⟨430130510239,3,[],0⟩ (.n ⟨429175046017,2,[],0⟩ .x .x) .x))) (.n ⟨436547380721,3,[],0⟩ (.n ⟨433636643647,7,[],24556913⟩ (.n ⟨432345514369,2,[],0⟩ (.n ⟨430337123449,1,[],229⟩ .x .x) (.n ⟨432553552171,2,[],179701⟩ .x .x)) (.n ⟨434314215463,1,[],0⟩ (.n ⟨434235307999,1,[],0⟩ .x .x) .x)) (.n ⟨438871526521,4,[],0⟩ (.n ⟨438338705683,1,[],0⟩ (.n ⟨437186855869,4,[3497494846948],0⟩ .x .x) (.n ⟨438620084053,2,[],0⟩ .x .x)) (.n ⟨438925524889,6,[],483⟩ (.n ⟨438892101631,7,[],0⟩ .x .x) .x))))
theorem t918ok : t918.valid = true := by decide +kernel
def t916 : RowTree := .n ⟨424852300441,3,[],0⟩ t917 t918
theorem t916ok : t916.valid = true := by
  change (_ && t917.valid && t918.valid) = true
  rw [t917ok,t918ok]
  decide +kernel
def t920 : RowTree := (.n ⟨446675320831,9,[3573402566647],1017310329⟩ (.n ⟨443593067023,3,[],0⟩ (.n ⟨442327621633,11,[226471742276094],0⟩ (.n ⟨442267067521,7,[],25401998535540388059⟩ (.n ⟨441841382161,5,[],0⟩ .x .x) (.n ⟨442326786151,2,[3538614289204],0⟩ .x .x)) (.n ⟨443186092417,2,[3545488739335],0⟩ (.n ⟨442344583561,3,[],1003⟩ .x .x) (.n ⟨443591621017,3,[],0⟩ .x .x))) (.n ⟨446353661953,1,[],0⟩ (.n ⟨444977022421,4,[3559816179367],0⟩ (.n ⟨444240950647,4,[],0⟩ .x .x) (.n ⟨445657017109,4,[],355⟩ .x .x)) (.n ⟨446620696681,7,[],1952790389365⟩ (.n ⟨446616961453,1,[],0⟩ .x .x) .x))) (.n ⟨451076577841,1,[],0⟩ (.n ⟨448085002957,2,[],0⟩ (.n ⟨448024497523,1,[],0⟩ (.n ⟨447716785471,5,[],0⟩ .x .x) (.n ⟨448080263167,13,[],266086138091⟩ .x .x)) (.n ⟨450946898587,1,[3607575188694],0⟩ (.n ⟨448085884321,2,[3584687074567],0⟩ .x .x) .x)) (.n ⟨451551987361,1,[],0⟩ (.n ⟨451346726911,8,[14443095261148],128234791490627529⟩ (.n ⟨451346721409,13,[57772380340351,14789729367130111],677421159⟩ .x .x) (.n ⟨451347927619,1,[],0⟩ .x .x)) (.n ⟨451605261571,2,[],0⟩ (.n ⟨451601329441,3,[],577⟩ .x .x) .x))))
theorem t920ok : t920.valid = true := by decide +kernel
def t921 : RowTree := (.n ⟨475086813889,4,[],1991⟩ (.n ⟨455472904639,1,[],0⟩ (.n ⟨455133489793,10,[],0⟩ (.n ⟨454442706773,1,[],0⟩ (.n ⟨453891020629,1,[],0⟩ .x .x) (.n ⟨455130022903,6,[14564160732895],0⟩ .x .x)) (.n ⟨455249412127,3,[],307711⟩ (.n ⟨455220837769,17,[14916676412014590],440506335821⟩ .x .x) .x)) (.n ⟨471383950621,3,[3771071604964],0⟩ (.n ⟨458223583231,4,[3665788665844],0⟩ (.n ⟨455934034741,1,[],961⟩ .x .x) (.n ⟨466130926291,3,[3729047410327,14916189641311],0⟩ .x .x)) (.n ⟨474794226307,1,[3798353810455],0⟩ (.n ⟨473499430783,5,[],0⟩ .x .x) .x))) (.n ⟨478797513373,2,[],0⟩ (.n ⟨478530666883,2,[],0⟩ (.n ⟨477026830933,1,[],0⟩ (.n ⟨475146599743,1,[],0⟩ .x .x) (.n ⟨477794761013,1,[],0⟩ .x .x)) (.n ⟨478616951557,6,[3828935612454],767⟩ (.n ⟨478559211139,3,[3828473689111],113497⟩ .x .x) .x)) (.n ⟨482960187569,2,[],0⟩ (.n ⟨478888853281,7,[],92068821⟩ (.n ⟨478887483169,4,[],0⟩ .x .x) (.n ⟨482347381387,2,[],0⟩ .x .x)) (.n ⟨489297829921,5,[15657530557471],731⟩ (.n ⟨483048681667,2,[3864389453335],0⟩ .x .x) .x))))
theorem t921ok : t921.valid = true := by decide +kernel
def t919 : RowTree := .n ⟨451659825109,1,[],1217⟩ t920 t921
theorem t919ok : t919.valid = true := by
  change (_ && t920.valid && t921.valid) = true
  rw [t920ok,t921ok]
  decide +kernel
def t915 : RowTree := .n ⟨440785486291,2,[],0⟩ t916 t919
theorem t915ok : t915.valid = true := by
  change (_ && t916.valid && t919.valid) = true
  rw [t916ok,t919ok]
  decide +kernel
def t924 : RowTree := (.n ⟨517517448233,3,[],0⟩ (.n ⟨503117225059,1,[],0⟩ (.n ⟨497603462869,6,[],5737⟩ (.n ⟨494456870321,2,[],0⟩ (.n ⟨494456864399,2,[],0⟩ .x .x) (.n ⟨497378215993,4,[],0⟩ .x .x)) (.n ⟨502054760563,1,[],0⟩ (.n ⟨501294439829,5,[32082844149054],0⟩ .x .x) (.n ⟨502252250881,1,[],0⟩ .x .x))) (.n ⟨506483831071,8,[64829930377087],28133⟩ (.n ⟨506391111301,5,[4051128890407],0⟩ (.n ⟨506266957003,1,[],0⟩ .x .x) (.n ⟨506483830441,3,[],0⟩ .x .x)) (.n ⟨507005976193,2,[],0⟩ (.n ⟨506712375473,3,[8107398007567],0⟩ .x .x) .x))) (.n ⟨522782956321,2,[4182263650564],0⟩ (.n ⟨520258619569,5,[4162068956548],479⟩ (.n ⟨518793463681,1,[],0⟩ (.n ⟨518789750239,3,[],0⟩ .x .x) (.n ⟨519399361753,1,[],0⟩ .x .x)) (.n ⟨520324113439,8,[],359⟩ (.n ⟨520324022959,2,[4162592183671],0⟩ .x .x) .x)) (.n ⟨523679884369,3,[],0⟩ (.n ⟨522908138041,4,[16733060417310],0⟩ (.n ⟨522874584361,2,[],255⟩ .x .x) (.n ⟨523588115209,3,[16754819686687],0⟩ .x .x)) (.n ⟨523713447937,2,[],0⟩ (.n ⟨523681473379,2,[],589⟩ .x .x) .x))))
theorem t924ok : t924.valid = true := by decide +kernel
def t925 : RowTree := (.n ⟨532373602687,14,[],8795901609455⟩ (.n ⟨523985940991,7,[],0⟩ (.n ⟨523968202273,5,[],453⟩ (.n ⟨523920990337,2,[],0⟩ (.n ⟨523920548023,2,[],0⟩ .x .x) (.n ⟨523921547203,6,[],0⟩ .x .x)) (.n ⟨523983462403,19,[],16071702299103⟩ (.n ⟨523981871383,10,[],86577861114971⟩ .x .x) .x)) (.n ⟨531971835937,1,[4255774687494],0⟩ (.n ⟨528531711721,1,[],0⟩ (.n ⟨528147939511,3,[],13713643⟩ .x .x) (.n ⟨531967898377,2,[],173255⟩ .x .x)) (.n ⟨532370548483,2,[],0⟩ (.n ⟨532306060483,6,[],0⟩ .x .x) .x))) (.n ⟨541865276059,1,[4334922208470],0⟩ (.n ⟨538105836497,3,[],1907⟩ (.n ⟨532574420743,5,[],0⟩ (.n ⟨532573779967,6,[68169443835774],27515⟩ .x .x) (.n ⟨534818058109,3,[],456213727⟩ .x .x)) (.n ⟨538171531217,1,[],0⟩ (.n ⟨538171217407,3,[],0⟩ .x .x) .x)) (.n ⟨544117669601,1,[],0⟩ (.n ⟨542439500833,2,[],0⟩ (.n ⟨542343272833,3,[],255⟩ .x .x) (.n ⟨542606112067,5,[],495⟩ .x .x)) (.n ⟨545912757637,3,[4367302061095],0⟩ (.n ⟨545867987209,3,[],0⟩ .x .x) .x))))
theorem t925ok : t925.valid = true := by decide +kernel
def t923 : RowTree := .n ⟨523889066167,3,[],0⟩ t924 t925
theorem t923ok : t923.valid = true := by
  change (_ && t924.valid && t925.valid) = true
  rw [t924ok,t925ok]
  decide +kernel
def t927 : RowTree := (.n ⟨551063909951,4,[],0⟩ (.n ⟨547519744591,1,[],0⟩ (.n ⟨546759760513,2,[],0⟩ (.n ⟨546131935219,9,[279619550832124],0⟩ (.n ⟨546062026753,2,[],0⟩ .x .x) (.n ⟨546757647361,5,[4374061178884],4059⟩ .x .x)) (.n ⟨547167453173,1,[],0⟩ (.n ⟨546857713621,1,[],0⟩ .x .x) (.n ⟨547244057531,4,[],0⟩ .x .x))) (.n ⟨549686607871,10,[],21739742459865⟩ (.n ⟨549683986633,8,[],323⟩ (.n ⟨549650809627,12,[],7727993797615⟩ .x .x) (.n ⟨549684503041,8,[281438465556988],5622099⟩ .x .x)) (.n ⟨550994539133,4,[8815912626127],455⟩ (.n ⟨549687132289,2,[4397497058310],0⟩ .x .x) .x))) (.n ⟨552146713249,5,[],757⟩ (.n ⟨551903297279,3,[],0⟩ (.n ⟨551831325313,3,[],0⟩ (.n ⟨551064960833,3,[],0⟩ .x .x) (.n ⟨551901718271,3,[8830427492334],0⟩ .x .x)) (.n ⟨551976653791,6,[],1230062589⟩ (.n ⟨551908528279,2,[4415268226231],0⟩ .x .x) .x)) (.n ⟨555022729243,2,[],0⟩ (.n ⟨553937002711,1,[4431496021684],0⟩ (.n ⟨552246177127,6,[70687510672255],383⟩ .x .x) (.n ⟨555021385861,3,[],438227⟩ .x .x)) (.n ⟨565571194921,2,[],365⟩ (.n ⟨563971842331,1,[],2015⟩ .x .x) .x))))
theorem t927ok : t927.valid = true := by decide +kernel
def t928 : RowTree := (.n ⟨600112622209,4,[],0⟩ (.n ⟨595221335689,2,[],485⟩ (.n ⟨593656420309,1,[],0⟩ (.n ⟨588597886873,3,[],0⟩ (.n ⟨566582770723,7,[],0⟩ .x .x) (.n ⟨589698884227,1,[],3471339⟩ .x .x)) (.n ⟨594444733447,9,[76088925881215],3357588719⟩ (.n ⟨594376704127,9,[4755013633014],1783⟩ .x .x) .x)) (.n ⟨600038793961,1,[],0⟩ (.n ⟨597577170793,2,[],0⟩ (.n ⟨596310148723,1,[],0⟩ .x .x) (.n ⟨600036820417,3,[4800294563334],0⟩ .x .x)) (.n ⟨600109910227,1,[],0⟩ (.n ⟨600107656003,1,[],0⟩ .x .x) .x))) (.n ⟨630316289473,1,[],0⟩ (.n ⟨626950389763,1,[],0⟩ (.n ⟨607536544969,1,[],0⟩ (.n ⟨600216938737,1,[],0⟩ .x .x) (.n ⟨625235084611,1,[],0⟩ .x .x)) (.n ⟨630203582401,2,[],973⟩ (.n ⟨630082733083,2,[],0⟩ .x .x) .x)) (.n ⟨630796642303,6,[20185492553695],0⟩ (.n ⟨630318720763,3,[],6121⟩ (.n ⟨630318702911,1,[],0⟩ .x .x) (.n ⟨630611212027,1,[],2175⟩ .x .x)) (.n ⟨635236631191,1,[],0⟩ (.n ⟨632192261761,1,[],0⟩ .x .x) .x))))
theorem t928ok : t928.valid = true := by decide +kernel
def t926 : RowTree := .n ⟨565794703549,2,[],0⟩ t927 t928
theorem t926ok : t926.valid = true := by
  change (_ && t927.valid && t928.valid) = true
  rw [t927ok,t928ok]
  decide +kernel
def t922 : RowTree := .n ⟨545913823933,8,[],0⟩ t923 t926
theorem t922ok : t922.valid = true := by
  change (_ && t923.valid && t926.valid) = true
  rw [t923ok,t926ok]
  decide +kernel
def t914 : RowTree := .n ⟨493333781351,3,[],0⟩ t915 t922
theorem t914ok : t914.valid = true := by
  change (_ && t915.valid && t922.valid) = true
  rw [t915ok,t922ok]
  decide +kernel
def t898 : RowTree := .n ⟨410168203073,2,[6562691249164],0⟩ t899 t914
theorem t898ok : t898.valid = true := by
  change (_ && t899.valid && t914.valid) = true
  rw [t899ok,t914ok]
  decide +kernel
def t933 : RowTree := (.n ⟨650850728903,1,[],0⟩ (.n ⟨643389980449,3,[],0⟩ (.n ⟨640398835033,2,[],0⟩ (.n ⟨638478557089,1,[],6751⟩ (.n ⟨635395800961,11,[5083166407687],10542827504190319⟩ .x .x) (.n ⟨639260249521,1,[],31577⟩ .x .x)) (.n ⟨641370993481,1,[],0⟩ (.n ⟨640398909823,9,[],857⟩ .x .x) (.n ⟨643389914623,5,[],0⟩ .x .x))) (.n ⟨648979972037,1,[],0⟩ (.n ⟨646421157937,11,[],8483371659225⟩ (.n ⟨646131641821,3,[],0⟩ .x .x) (.n ⟨646631948161,2,[],0⟩ .x .x)) (.n ⟨650618696197,9,[],65533⟩ (.n ⟨649670954719,3,[],0⟩ .x .x) .x))) (.n ⟨655976169043,4,[20991237409374],0⟩ (.n ⟨651756139201,2,[],0⟩ (.n ⟨650930809007,1,[],0⟩ (.n ⟨650929049137,2,[],31435⟩ .x .x) (.n ⟨651219436891,2,[],255⟩ .x .x)) (.n ⟨655074781321,6,[],17981561⟩ (.n ⟨654954178441,1,[],0⟩ .x .x) .x)) (.n ⟨660977467009,2,[],0⟩ (.n ⟨656051248723,2,[],0⟩ (.n ⟨656051072573,2,[],495⟩ .x .x) (.n ⟨660596184553,5,[],0⟩ .x .x)) (.n ⟨661088317849,6,[],2021⟩ (.n ⟨661007040961,3,[],0⟩ .x .x) .x))))
theorem t933ok : t933.valid = true := by decide +kernel
def t934 : RowTree := (.n ⟨672144282529,7,[],0⟩ (.n ⟨668616268321,1,[],42215⟩ (.n ⟨666122886397,7,[],0⟩ (.n ⟨661233949723,2,[],0⟩ (.n ⟨661114715719,2,[],7125⟩ .x .x) (.n ⟨661235258359,2,[],0⟩ .x .x)) (.n ⟨666519991433,1,[],0⟩ (.n ⟨666441069601,2,[],357591⟩ .x .x) (.n ⟨666825886759,2,[],0⟩ .x .x))) (.n ⟨671775552673,3,[],0⟩ (.n ⟨669604845991,1,[],0⟩ (.n ⟨669038856931,1,[],0⟩ .x .x) (.n ⟨669657511993,3,[],0⟩ .x .x)) (.n ⟨671854391881,6,[5374835135047],0⟩ (.n ⟨671811919873,2,[],0⟩ .x .x) .x))) (.n ⟨678479282413,1,[],0⟩ (.n ⟨674802474919,1,[],0⟩ (.n ⟨672162381511,6,[5377299052087,21509196208351,86036784833407],0⟩ (.n ⟨672160458439,6,[],349⟩ .x .x) (.n ⟨673297914943,3,[],631⟩ .x .x)) (.n ⟨677525921791,12,[5550292351311868],992166173557119⟩ (.n ⟨677525739433,6,[],601⟩ .x .x) .x)) (.n ⟨697612233823,2,[],0⟩ (.n ⟨686171398153,1,[],0⟩ (.n ⟨680897019667,6,[],1377⟩ .x .x) (.n ⟨692546411311,3,[5540371290487],0⟩ .x .x)) (.n ⟨698085461617,1,[],715⟩ (.n ⟨697993396249,1,[],0⟩ .x .x) .x))))
theorem t934ok : t934.valid = true := by decide +kernel
def t932 : RowTree := .n ⟨661088370379,6,[],5882097⟩ t933 t934
theorem t932ok : t932.valid = true := by
  change (_ && t933.valid && t934.valid) = true
  rw [t933ok,t934ok]
  decide +kernel
def t936 : RowTree := (.n ⟨714588868051,2,[],0⟩ (.n ⟨703976849539,6,[],643443177307⟩ (.n ⟨702534678067,3,[],1133⟩ (.n ⟨699058502389,3,[],5588990833⟩ (.n ⟨698477569987,7,[],32123⟩ .x .x) (.n ⟨702532487329,1,[],28353⟩ .x .x)) (.n ⟨703239212833,1,[],0⟩ (.n ⟨702657811147,3,[],0⟩ .x .x) (.n ⟨703889654443,2,[],0⟩ .x .x))) (.n ⟨709660535041,3,[5677284280324],0⟩ (.n ⟨709341780577,1,[],737⟩ (.n ⟨704104775509,1,[],24819⟩ .x .x) (.n ⟨709659841663,3,[],4453⟩ .x .x)) (.n ⟨711159683161,3,[],0⟩ (.n ⟨711154429129,2,[],0⟩ .x .x) .x))) (.n ⟨732735669181,1,[],0⟩ (.n ⟨725657948437,4,[],272505⟩ (.n ⟨715491656023,6,[],507⟩ (.n ⟨714837327829,9,[],1097⟩ .x .x) (.n ⟨715590249601,4,[],343⟩ .x .x)) (.n ⟨732695117731,2,[],0⟩ (.n ⟨726886585213,2,[],0⟩ .x .x) .x)) (.n ⟨732827921407,3,[],603⟩ (.n ⟨732739687807,3,[],0⟩ (.n ⟨732736804831,6,[93790311018367],1351⟩ .x .x) (.n ⟨732823334911,2,[],30661⟩ .x .x)) (.n ⟨732871792129,1,[],0⟩ (.n ⟨732829843201,12,[],605328065481⟩ .x .x) .x))))
theorem t936ok : t936.valid = true := by decide +kernel
def t937 : RowTree := (.n ⟨775776870719,3,[],0⟩ (.n ⟨738598704391,12,[23635158540510],125377331541⟩ (.n ⟨733437147193,5,[],751⟩ (.n ⟨732962914303,7,[],0⟩ (.n ⟨732959867011,13,[5863678936087,6004407230554110],39380863⟩ .x .x) (.n ⟨732963012601,8,[],0⟩ .x .x)) (.n ⟨733864783483,3,[],0⟩ (.n ⟨733556167273,5,[],0⟩ .x .x) .x)) (.n ⟨775326359809,3,[],59235⟩ (.n ⟨755819782411,6,[],55026206451⟩ (.n ⟨755772621199,2,[],64727⟩ .x .x) (.n ⟨770397912719,1,[],0⟩ .x .x)) (.n ⟨775776749243,1,[],0⟩ (.n ⟨775773894691,7,[],5883609⟩ .x .x) .x))) (.n ⟨781879397501,3,[],3745861⟩ (.n ⟨781509245323,2,[],0⟩ (.n ⟨775815422077,2,[],0⟩ (.n ⟨775776887107,2,[],237819⟩ .x .x) (.n ⟨781333823441,6,[],796229⟩ .x .x)) (.n ⟨781829762563,2,[],0⟩ (.n ⟨781824772063,1,[],0⟩ .x .x) .x)) (.n ⟨795128702983,2,[],0⟩ (.n ⟨782519916463,2,[],0⟩ (.n ⟨781923204661,1,[],0⟩ .x .x) (.n ⟨783158662051,2,[],1619⟩ .x .x)) (.n ⟨800998924241,6,[12815982787854],0⟩ (.n ⟨795871336009,10,[407486124036607],0⟩ .x .x) .x))))
theorem t937ok : t937.valid = true := by decide +kernel
def t935 : RowTree := .n ⟨732872489653,6,[],0⟩ t936 t937
theorem t935ok : t935.valid = true := by
  change (_ && t936.valid && t937.valid) = true
  rw [t936ok,t937ok]
  decide +kernel
def t931 : RowTree := .n ⟨698149942657,4,[5585199541254],0⟩ t932 t935
theorem t931ok : t931.valid = true := by
  change (_ && t932.valid && t935.valid) = true
  rw [t932ok,t935ok]
  decide +kernel
def t940 : RowTree := (.n ⟨815126300371,3,[],8678721747701⟩ (.n ⟨813929856833,1,[],0⟩ (.n ⟨813827239123,6,[],16082021⟩ (.n ⟨807450492931,3,[6459603943447,25838415773790],0⟩ (.n ⟨807353467009,2,[6458827736070],0⟩ .x .x) (.n ⟨813826578787,7,[104169802084734],845⟩ .x .x)) (.n ⟨813924382633,7,[],62187⟩ (.n ⟨813921156883,7,[26045477020255],869⟩ .x .x) (.n ⟨813926709247,13,[],18399969⟩ .x .x))) (.n ⟨815028099049,2,[],577⟩ (.n ⟨814912540303,1,[],0⟩ (.n ⟨814603105471,2,[],9642203⟩ .x .x) (.n ⟨815023687993,4,[],306369⟩ .x .x)) (.n ⟨815126047291,1,[],0⟩ (.n ⟨815061794689,1,[6520494357511],0⟩ .x .x) .x))) (.n ⟨821473324591,1,[6571786596724],0⟩ (.n ⟨821295614047,3,[],371703⟩ (.n ⟨815128379011,3,[],0⟩ (.n ⟨815128314241,6,[],417865⟩ .x .x) (.n ⟨815361916009,1,[],0⟩ .x .x)) (.n ⟨821444594689,1,[],1259⟩ (.n ⟨821439562327,2,[],0⟩ .x .x) .x)) (.n ⟨821674661887,7,[],4955⟩ (.n ⟨821545097143,5,[],0⟩ (.n ⟨821543314051,2,[],589⟩ .x .x) (.n ⟨821546712703,10,[],129836934467⟩ .x .x)) (.n ⟨821938705057,1,[],591⟩ (.n ⟨821930972353,4,[],0⟩ .x .x) .x))))
theorem t940ok : t940.valid = true := by decide +kernel
def t941 : RowTree := (.n ⟨844821634651,1,[],0⟩ (.n ⟨842264389633,1,[],0⟩ (.n ⟨835793677153,2,[],0⟩ (.n ⟨824314959877,6,[105512314864255],0⟩ (.n ⟨822486236801,1,[],0⟩ .x .x) (.n ⟨824464900087,7,[],323⟩ .x .x)) (.n ⟨840384075961,4,[],1753⟩ (.n ⟨835996240663,1,[],0⟩ .x .x) .x)) (.n ⟨842853765121,9,[],24494309⟩ (.n ⟨842612336641,1,[],0⟩ (.n ⟨842359750399,1,[],0⟩ .x .x) (.n ⟨842738343169,11,[6741906745348,26967626981407],0⟩ .x .x)) (.n ⟨843224321281,1,[],0⟩ (.n ⟨843092860801,1,[],751⟩ .x .x) .x))) (.n ⟨850529610883,2,[],0⟩ (.n ⟨849729242371,1,[],371⟩ (.n ⟨849622273993,3,[27187912767774],0⟩ (.n ⟨844825092541,2,[],0⟩ .x .x) (.n ⟨849713987401,6,[6797711899207],0⟩ .x .x)) (.n ⟨850313582707,1,[],0⟩ (.n ⟨849730764097,1,[],0⟩ .x .x) .x)) (.n ⟨853162623079,2,[],0⟩ (.n ⟨851470540999,5,[],9636168437⟩ (.n ⟨851368454131,3,[6810947633047],111433⟩ .x .x) (.n ⟨852403350943,4,[],0⟩ .x .x)) (.n ⟨856140747991,3,[],881⟩ (.n ⟨855096849391,1,[6840774795124],0⟩ .x .x) .x))))
theorem t941ok : t941.valid = true := by decide +kernel
def t939 : RowTree := .n ⟨821943081517,1,[6575544652134],0⟩ t940 t941
theorem t939ok : t939.valid = true := by
  change (_ && t940.valid && t941.valid) = true
  rw [t940ok,t941ok]
  decide +kernel
def t943 : RowTree := (.n ⟨890628362497,3,[],0⟩ (.n ⟨884601241603,7,[],597⟩ (.n ⟨877784465407,9,[],6276477⟩ (.n ⟨874527960703,2,[],0⟩ (.n ⟨865108746499,2,[],0⟩ .x .x) (.n ⟨877672291261,8,[],3935⟩ .x .x)) (.n ⟨883687311361,8,[],388075⟩ (.n ⟨883574907703,2,[],0⟩ .x .x) (.n ⟨884583096703,7,[],4453⟩ .x .x))) (.n ⟨884689391233,4,[],0⟩ (.n ⟨884653564111,2,[],0⟩ (.n ⟨884648379193,3,[],0⟩ .x .x) (.n ⟨884654415769,4,[],9611381⟩ .x .x)) (.n ⟨888483663821,1,[],0⟩ (.n ⟨885963649033,1,[],0⟩ .x .x) .x))) (.n ⟨893344677901,3,[],845295⟩ (.n ⟨893232218983,5,[],0⟩ (.n ⟨892703672353,1,[],0⟩ (.n ⟨892652830723,1,[],0⟩ .x .x) (.n ⟨892809500041,5,[],6751⟩ .x .x)) (.n ⟨893244137473,4,[],18050903⟩ (.n ⟨893240541499,2,[],0⟩ .x .x) .x)) (.n ⟨895433571139,3,[],5961⟩ (.n ⟨893346381811,10,[7146771054487,1829573389948927],47593⟩ (.n ⟨893346141367,10,[114348306094975],329⟩ .x .x) (.n ⟨893350641661,9,[457395528530428],3285⟩ .x .x)) (.n ⟨896158984789,2,[],0⟩ (.n ⟨895590142903,2,[],0⟩ .x .x) .x))))
theorem t943ok : t943.valid = true := by decide +kernel
def t944 : RowTree := (.n ⟨910999855471,8,[116607981500284],7172881828697⟩ (.n ⟨902799877699,1,[],2261⟩ (.n ⟨902538186679,1,[],28629⟩ (.n ⟨899903965111,2,[],0⟩ (.n ⟨896161808257,4,[],325107⟩ .x .x) (.n ⟨901782594943,1,[],0⟩ .x .x)) (.n ⟨902642028289,3,[],0⟩ (.n ⟨902583256249,3,[],0⟩ .x .x) .x)) (.n ⟨903211296109,1,[],763⟩ (.n ⟨903102251971,1,[],0⟩ (.n ⟨902853858763,2,[],0⟩ .x .x) (.n ⟨903103712611,1,[7224829700887],0⟩ .x .x)) (.n ⟨910952302369,6,[],0⟩ (.n ⟨903215953537,1,[],196461⟩ .x .x) .x))) (.n ⟨937129505803,4,[],0⟩ (.n ⟨926676470341,1,[],0⟩ (.n ⟨919902283921,5,[29436873085470],2896247365⟩ (.n ⟨911706955099,18,[],51509497934761929581⟩ .x .x) (.n ⟨920528344129,2,[7364226753031],0⟩ .x .x)) (.n ⟨926794899721,1,[],1753⟩ (.n ⟨926793139927,1,[],0⟩ .x .x) .x)) (.n ⟨952555950607,2,[],371⟩ (.n ⟨942767901211,4,[],3287775⟩ (.n ⟨942766771939,2,[],0⟩ .x .x) (.n ⟨950295068449,3,[],1299196195265⟩ .x .x)) (.n ⟨957659420671,7,[],140125⟩ (.n ⟨957238097407,6,[],0⟩ .x .x) .x))))
theorem t944ok : t944.valid = true := by decide +kernel
def t942 : RowTree := .n ⟨896161802923,1,[],0⟩ t943 t944
theorem t942ok : t942.valid = true := by
  change (_ && t943.valid && t944.valid) = true
  rw [t943ok,t944ok]
  decide +kernel
def t938 : RowTree := .n ⟨860535462187,2,[6884283697494],0⟩ t939 t942
theorem t938ok : t938.valid = true := by
  change (_ && t939.valid && t942.valid) = true
  rw [t939ok,t942ok]
  decide +kernel
def t930 : RowTree := .n ⟨801828367303,5,[],0⟩ t931 t938
theorem t930ok : t930.valid = true := by
  change (_ && t931.valid && t938.valid) = true
  rw [t931ok,t938ok]
  decide +kernel
def t948 : RowTree := (.n ⟨1037525881129,1,[],0⟩ (.n ⟨994756429483,5,[],0⟩ (.n ⟨973172421883,1,[],0⟩ (.n ⟨966671246491,1,[],229⟩ (.n ⟨966099206143,8,[],0⟩ .x .x) (.n ⟨972431228407,6,[7779449827255],0⟩ .x .x)) (.n ⟨974383174783,8,[],0⟩ (.n ⟨973179768991,9,[],1411123813397347⟩ .x .x) (.n ⟨994755152953,8,[],3183166037⟩ .x .x))) (.n ⟨1005509287877,6,[],720449⟩ (.n ⟨1004469217303,1,[],0⟩ (.n ⟨995152577791,3,[],485⟩ .x .x) (.n ⟨1004469223111,13,[],603⟩ .x .x)) (.n ⟨1012655621917,1,[8101244975334],0⟩ (.n ⟨1012409421871,2,[8099275374964],0⟩ .x .x) .x))) (.n ⟨1039183380481,12,[133015472701567],1265681482217⟩ (.n ⟨1038797906263,2,[],0⟩ (.n ⟨1037652053089,1,[],10254699⟩ (.n ⟨1037651991367,2,[],0⟩ .x .x) (.n ⟨1038428512609,6,[],0⟩ .x .x)) (.n ⟨1039054969921,1,[],0⟩ (.n ⟨1038995181481,2,[],0⟩ .x .x) .x)) (.n ⟨1040648241139,7,[133202974865790],969⟩ (.n ⟨1039749200533,3,[],0⟩ (.n ⟨1039594348483,6,[],0⟩ .x .x) (.n ⟨1040648208613,4,[],479⟩ .x .x)) (.n ⟨1042346248873,3,[],857⟩ (.n ⟨1041845239609,2,[],5483⟩ .x .x) .x))))
theorem t948ok : t948.valid = true := by decide +kernel
def t949 : RowTree := (.n ⟨1056805681279,2,[],0⟩ (.n ⟨1047840497923,18,[536494334936574],0⟩ (.n ⟨1047174148483,2,[],0⟩ (.n ⟨1045821543961,8,[],16631261⟩ (.n ⟨1045754908801,3,[8366039270407],0⟩ .x .x) (.n ⟨1045824536089,8,[],33014089⟩ .x .x)) (.n ⟨1047746551297,2,[],0⟩ (.n ⟨1047435149311,6,[],231⟩ .x .x) .x)) (.n ⟨1050844463057,1,[],0⟩ (.n ⟨1047930189577,2,[],0⟩ (.n ⟨1047841972483,1,[],0⟩ .x .x) (.n ⟨1049841891071,1,[],0⟩ .x .x)) (.n ⟨1056700358401,3,[],323⟩ (.n ⟨1055629854319,1,[],114543⟩ .x .x) .x))) (.n ⟨1064746845763,2,[],0⟩ (.n ⟨1064075593729,9,[],29949⟩ (.n ⟨1063941642307,10,[],18401015⟩ (.n ⟨1063940137951,1,[],0⟩ .x .x) (.n ⟨1064069742913,1,[],0⟩ .x .x)) (.n ⟨1064739933193,6,[],0⟩ (.n ⟨1064617198081,2,[],0⟩ .x .x) .x)) (.n ⟨1084876932163,2,[],0⟩ (.n ⟨1075430132641,1,[],0⟩ (.n ⟨1065151889407,8,[136339441844094],0⟩ .x .x) (.n ⟨1084686540163,2,[],0⟩ .x .x)) (.n ⟨1085013519361,1,[8680108154887],0⟩ (.n ⟨1085007834061,2,[],0⟩ .x .x) .x))))
theorem t949ok : t949.valid = true := by decide +kernel
def t947 : RowTree := .n ⟨1045749433633,1,[],0⟩ t948 t949
theorem t947ok : t947.valid = true := by
  change (_ && t948.valid && t949.valid) = true
  rw [t948ok,t949ok]
  decide +kernel
def t951 : RowTree := (.n ⟨1094325894827,3,[17509214317228],0⟩ (.n ⟨1091825515261,2,[],2007⟩ (.n ⟨1090787483521,2,[],0⟩ (.n ⟨1090719859069,2,[8725758872548],0⟩ (.n ⟨1090318879873,11,[],97217⟩ .x .x) (.n ⟨1090785403261,1,[],237⟩ .x .x)) (.n ⟨1091819040013,8,[34938209280415,559011348486655],0⟩ (.n ⟨1091690218099,3,[],3023⟩ .x .x) (.n ⟨1091819070049,3,[],0⟩ .x .x))) (.n ⟨1093516708993,2,[],0⟩ (.n ⟨1092348271489,3,[],9904965⟩ (.n ⟨1092330276481,1,[8738642211844],0⟩ .x .x) (.n ⟨1092952698913,2,[],0⟩ .x .x)) (.n ⟨1093715427199,2,[8749723417590],0⟩ (.n ⟨1093518358337,1,[],0⟩ .x .x) .x))) (.n ⟨1099364566081,5,[],329⟩ (.n ⟨1095660897913,5,[],0⟩ (.n ⟨1095127572607,4,[8761020580854],0⟩ (.n ⟨1094780466391,1,[],0⟩ .x .x) (.n ⟨1095307488907,3,[],329⟩ .x .x)) (.n ⟨1099301897731,12,[2251370286553087],100887347435⟩ (.n ⟨1095843082723,5,[],0⟩ .x .x) .x)) (.n ⟨1099500093463,7,[],0⟩ (.n ⟨1099373740291,14,[36024278721855484],468895593⟩ (.n ⟨1099373216131,9,[8794985729044],18151895⟩ .x .x) (.n ⟨1099376361463,12,[35180043566814],0⟩ .x .x)) (.n ⟨1103397118729,1,[],0⟩ (.n ⟨1099503239167,17,[],0⟩ .x .x) .x))))
theorem t951ok : t951.valid = true := by decide +kernel
def t952 : RowTree := (.n ⟨1188376828669,4,[38028058517404],0⟩ (.n ⟨1141825759231,7,[],16409199133021⟩ (.n ⟨1130012835493,6,[36160410735774],0⟩ (.n ⟨1104358142089,1,[],0⟩ (.n ⟨1103998946773,3,[],453⟩ .x .x) (.n ⟨1104471871093,2,[],0⟩ .x .x)) (.n ⟨1141805416447,6,[],1519⟩ (.n ⟨1132903712131,4,[],3697103⟩ .x .x) .x)) (.n ⟨1179330226849,4,[],6381⟩ (.n ⟨1143964696459,3,[],32347⟩ (.n ⟨1143510863443,5,[],0⟩ .x .x) (.n ⟨1177195702609,1,[],0⟩ .x .x)) (.n ⟨1183510286449,3,[],1139⟩ (.n ⟨1179606752161,1,[],2633⟩ .x .x) .x))) (.n ⟨1200443358673,1,[],0⟩ (.n ⟨1200074929723,6,[],0⟩ (.n ⟨1191062536063,8,[],4088389⟩ (.n ⟨1189995089083,4,[],237⟩ .x .x) (.n ⟨1200074164939,4,[],0⟩ .x .x)) (.n ⟨1200222894637,1,[],0⟩ (.n ⟨1200222441889,2,[],5712127⟩ .x .x) .x)) (.n ⟨1227622447489,3,[],371⟩ (.n ⟨1207039260673,1,[],0⟩ (.n ⟨1204072037569,1,[],3277⟩ .x .x) (.n ⟨1214379696241,5,[9715037569927],0⟩ .x .x)) (.n ⟨1251880316899,4,[],633⟩ (.n ⟨1244108026723,1,[],0⟩ .x .x) .x))))
theorem t952ok : t952.valid = true := by decide +kernel
def t950 : RowTree := .n ⟨1103953307647,7,[],3933⟩ t951 t952
theorem t950ok : t950.valid = true := by
  change (_ && t951.valid && t952.valid) = true
  rw [t951ok,t952ok]
  decide +kernel
def t946 : RowTree := .n ⟨1090310574583,5,[],857⟩ t947 t950
theorem t946ok : t946.valid = true := by
  change (_ && t947.valid && t950.valid) = true
  rw [t947ok,t950ok]
  decide +kernel
def t955 : RowTree := (.n ⟨1311952330753,6,[],0⟩ (.n ⟨1286999473537,1,[],0⟩ (.n ⟨1274422385329,3,[10195379082628],9649655⟩ (.n ⟨1270563721853,2,[],0⟩ (.n ⟨1270560691201,3,[40657942118431],0⟩ .x .x) (.n ⟨1270628475139,6,[],460570967⟩ .x .x)) (.n ⟨1280797667563,5,[],0⟩ (.n ⟨1280794168369,8,[10246353346948],0⟩ .x .x) (.n ⟨1283847450481,1,[],2403⟩ .x .x))) (.n ⟨1301228277379,3,[10409826219030,41639304876127],0⟩ (.n ⟨1296920551273,1,[],0⟩ (.n ⟨1290879526543,1,[],0⟩ .x .x) (.n ⟨1301227003849,2,[],0⟩ .x .x)) (.n ⟨1303522573729,1,[],0⟩ (.n ⟨1302438545059,6,[],0⟩ .x .x) .x))) (.n ⟨1323678333983,2,[],0⟩ (.n ⟨1320458445763,1,[],0⟩ (.n ⟨1312110804979,11,[],10044279⟩ (.n ⟨1311952338073,5,[],833369⟩ .x .x) (.n ⟨1312112508317,1,[],0⟩ .x .x)) (.n ⟨1322723990689,12,[],231⟩ (.n ⟨1322632609687,6,[],0⟩ .x .x) .x)) (.n ⟨1338122287939,1,[10704978303508],0⟩ (.n ⟨1333822226119,2,[],26333⟩ (.n ⟨1326071936569,5,[],0⟩ .x .x) (.n ⟨1337232692641,1,[10697861541127],0⟩ .x .x)) (.n ⟨1343547311233,3,[],0⟩ (.n ⟨1343546037961,2,[],0⟩ .x .x) .x))))
theorem t955ok : t955.valid = true := by decide +kernel
def t956 : RowTree := (.n ⟨1361399828641,2,[],0⟩ (.n ⟨1350125729437,1,[10801005835495],0⟩ (.n ⟨1344121720993,1,[],0⟩ (.n ⟨1343777617921,1,[],0⟩ (.n ⟨1343717696641,2,[],979⟩ .x .x) (.n ⟨1344045022081,1,[],3337559⟩ .x .x)) (.n ⟨1344324763021,6,[],42731⟩ (.n ⟨1344280592521,6,[],5617⟩ .x .x) .x)) (.n ⟨1355059516543,10,[],0⟩ (.n ⟨1351846555639,3,[],785927641⟩ (.n ⟨1351690354477,1,[],343⟩ .x .x) (.n ⟨1354814046211,3,[],1222734197⟩ .x .x)) (.n ⟨1360980771947,2,[],485⟩ (.n ⟨1355062181257,7,[],715⟩ .x .x) .x))) (.n ⟨1407956368033,1,[],0⟩ (.n ⟨1405059629689,2,[],0⟩ (.n ⟨1398116976997,4,[],229⟩ (.n ⟨1395735233369,1,[],0⟩ .x .x) (.n ⟨1404980521729,4,[],241⟩ .x .x)) (.n ⟨1407945472093,2,[],0⟩ (.n ⟨1405315978291,2,[],0⟩ .x .x) .x)) (.n ⟨1431171485743,1,[],0⟩ (.n ⟨1419319677823,2,[],0⟩ (.n ⟨1419318667903,4,[],0⟩ .x .x) (.n ⟨1429005319891,1,[],0⟩ .x .x)) (.n ⟨1451200368067,6,[],4825⟩ (.n ⟨1431184496851,3,[],0⟩ .x .x) .x))))
theorem t956ok : t956.valid = true := by decide +kernel
def t954 : RowTree := .n ⟨1343548542403,3,[],255⟩ t955 t956
theorem t954ok : t954.valid = true := by
  change (_ && t955.valid && t956.valid) = true
  rw [t955ok,t956ok]
  decide +kernel
def t958 : RowTree := (.n ⟨1563529389889,2,[],591⟩ (.n ⟨1550651980201,5,[12405215841604],270415⟩ (.n ⟨1465742885251,1,[],12282729⟩ (.n ⟨1465654445053,2,[],0⟩ (.n ⟨1465473347551,3,[11723786780404],0⟩ .x .x) (.n ⟨1465655318527,1,[11725242548214],0⟩ .x .x)) (.n ⟨1467723426553,1,[],0⟩ (.n ⟨1465919734021,5,[],0⟩ .x .x) (.n ⟨1477189044223,10,[47270049415134],0⟩ .x .x))) (.n ⟨1562673998881,1,[],0⟩ (.n ⟨1551553774153,6,[],371⟩ (.n ⟨1551382649959,1,[],0⟩ .x .x) (.n ⟨1551631330649,1,[],0⟩ .x .x)) (.n ⟨1562866343873,2,[],0⟩ (.n ⟨1562861979649,10,[],193182303626805697⟩ .x .x) .x))) (.n ⟨1614895380991,8,[],0⟩ (.n ⟨1599962909161,1,[],0⟩ (.n ⟨1591724253137,2,[25467588050188],0⟩ (.n ⟨1565838166801,1,[],591⟩ .x .x) (.n ⟨1592469244417,4,[],0⟩ .x .x)) (.n ⟨1614710554111,7,[],0⟩ (.n ⟨1614697866767,1,[],0⟩ .x .x) .x)) (.n ⟨1627652381353,1,[],0⟩ (.n ⟨1616572669253,1,[],0⟩ (.n ⟨1616178397069,4,[],241⟩ .x .x) (.n ⟨1627646968027,9,[],11411419755⟩ .x .x)) (.n ⟨1629003253937,1,[],0⟩ (.n ⟨1627851890569,5,[],0⟩ .x .x) .x))))
theorem t958ok : t958.valid = true := by decide +kernel
def t959 : RowTree := (.n ⟨1685581319809,3,[],0⟩ (.n ⟨1643852195497,3,[],0⟩ (.n ⟨1643080759297,1,[],763⟩ (.n ⟨1642888405891,3,[],229⟩ (.n ⟨1630711738729,3,[],0⟩ .x .x) (.n ⟨1642953459331,1,[],0⟩ .x .x)) (.n ⟨1643597185123,3,[],763⟩ (.n ⟨1643564128417,3,[],110565⟩ .x .x) .x)) (.n ⟨1671981678421,2,[],0⟩ (.n ⟨1671371742787,1,[],0⟩ (.n ⟨1643885748133,8,[],47801459⟩ .x .x) (.n ⟨1671768074881,2,[],0⟩ .x .x)) (.n ⟨1685476686337,11,[13483813490694],0⟩ (.n ⟨1673307567007,2,[],0⟩ .x .x) .x))) (.n ⟨1714004900863,1,[],0⟩ (.n ⟨1702949659879,4,[54494389116124],0⟩ (.n ⟨1686525937153,6,[],0⟩ (.n ⟨1686237549481,1,[],0⟩ .x .x) (.n ⟨1699247169091,2,[],601⟩ .x .x)) (.n ⟨1702954532071,4,[13623636256564,54494545026268],0⟩ (.n ⟨1702951183231,8,[54494437863388],0⟩ .x .x) .x)) (.n ⟨1734902543693,5,[],158697⟩ (.n ⟨1721348494273,3,[],0⟩ (.n ⟨1714215714751,3,[],0⟩ .x .x) (.n ⟨1734897545233,2,[],0⟩ .x .x)) (.n ⟨1753567944343,1,[],0⟩ (.n ⟨1748843504257,1,[],0⟩ .x .x) .x))))
theorem t959ok : t959.valid = true := by decide +kernel
def t957 : RowTree := .n ⟨1629948101833,1,[],0⟩ t958 t959
theorem t957ok : t957.valid = true := by
  change (_ && t958.valid && t959.valid) = true
  rw [t958ok,t959ok]
  decide +kernel
def t953 : RowTree := .n ⟨1452589539127,1,[11620716313014],0⟩ t954 t957
theorem t953ok : t953.valid = true := by
  change (_ && t954.valid && t957.valid) = true
  rw [t954ok,t957ok]
  decide +kernel
def t945 : RowTree := .n ⟨1261737341701,2,[],0⟩ t946 t953
theorem t945ok : t945.valid = true := by
  change (_ && t946.valid && t953.valid) = true
  rw [t946ok,t953ok]
  decide +kernel
def t929 : RowTree := .n ⟨957660782593,1,[],0⟩ t930 t945
theorem t929ok : t929.valid = true := by
  change (_ && t930.valid && t945.valid) = true
  rw [t930ok,t945ok]
  decide +kernel
def t897 : RowTree := .n ⟨635395793341,2,[],371⟩ t898 t929
theorem t897ok : t897.valid = true := by
  change (_ && t898.valid && t929.valid) = true
  rw [t898ok,t929ok]
  decide +kernel
def t965 : RowTree := (.n ⟨1806436401109,5,[],0⟩ (.n ⟨1786687651879,1,[],0⟩ (.n ⟨1776961595587,1,[],0⟩ (.n ⟨1767373984969,7,[],485⟩ (.n ⟨1767372937219,5,[],0⟩ .x .x) (.n ⟨1767379041481,7,[],44025⟩ .x .x)) (.n ⟨1785618549409,3,[],3194339⟩ (.n ⟨1777288628033,2,[],0⟩ .x .x) (.n ⟨1786486587379,12,[],202809262547⟩ .x .x))) (.n ⟨1791946197889,1,[],0⟩ (.n ⟨1786692763621,6,[],2137⟩ (.n ⟨1786692337651,3,[],589⟩ .x .x) (.n ⟨1791179004343,1,[],0⟩ .x .x)) (.n ⟨1806421439497,5,[],1981529907327⟩ (.n ⟨1792321052671,4,[],0⟩ .x .x) .x))) (.n ⟨1870803999937,2,[14966431999494],0⟩ (.n ⟨1821905503009,3,[],9891703⟩ (.n ⟨1820301330853,1,[],0⟩ (.n ⟨1817179037239,1,[],0⟩ .x .x) (.n ⟨1820533980553,5,[],0⟩ .x .x)) (.n ⟨1853584339549,2,[],0⟩ (.n ⟨1827607164631,1,[],0⟩ .x .x) .x)) (.n ⟨1914466550569,2,[],597⟩ (.n ⟨1889955375499,1,[],177009⟩ (.n ⟨1885535951683,2,[],0⟩ .x .x) (.n ⟨1900575636769,2,[],1271⟩ .x .x)) (.n ⟨1916762112091,3,[],0⟩ (.n ⟨1915319754529,2,[],43515⟩ .x .x) .x))))
theorem t965ok : t965.valid = true := by decide +kernel
def t966 : RowTree := (.n ⟨2030624533789,5,[259919940324988],715⟩ (.n ⟨1989517975871,2,[],0⟩ (.n ⟨1932198157349,3,[],0⟩ (.n ⟨1931153604157,3,[],25713⟩ (.n ⟨1922941133119,1,[],0⟩ .x .x) (.n ⟨1932183210053,1,[],0⟩ .x .x)) (.n ⟨1973337167383,1,[],0⟩ (.n ⟨1946357209087,6,[249133722763135],0⟩ .x .x) (.n ⟨1989512871481,5,[15916102971844],0⟩ .x .x))) (.n ⟨2008718685793,1,[],0⟩ (.n ⟨2005984608223,7,[],22307659⟩ (.n ⟨2005167719783,1,[],0⟩ .x .x) (.n ⟨2008464200803,8,[],46181⟩ .x .x)) (.n ⟨2030376390379,2,[],5117⟩ (.n ⟨2008938286279,1,[],1259⟩ .x .x) .x))) (.n ⟨2081040432913,2,[],0⟩ (.n ⟨2078820677377,1,[],0⟩ (.n ⟨2075308064281,1,[],0⟩ (.n ⟨2069688716329,1,[],0⟩ .x .x) (.n ⟨2077858782919,1,[],0⟩ .x .x)) (.n ⟨2079752584003,1,[],0⟩ (.n ⟨2079745623961,2,[],4289⟩ .x .x) .x)) (.n ⟨2094478312963,3,[],0⟩ (.n ⟨2084518997921,2,[],127945⟩ (.n ⟨2081290527667,2,[],613⟩ .x .x) (.n ⟨2084626338511,2,[],26829⟩ .x .x)) (.n ⟨2095679930401,7,[],46429⟩ (.n ⟨2094715405633,5,[],0⟩ .x .x) .x))))
theorem t966ok : t966.valid = true := by decide +kernel
def t964 : RowTree := .n ⟨1919039084449,1,[],0⟩ t965 t966
theorem t964ok : t964.valid = true := by
  change (_ && t965.valid && t966.valid) = true
  rw [t965ok,t966ok]
  decide +kernel
def t968 : RowTree := (.n ⟨2156110727087,5,[],0⟩ (.n ⟨2129074937881,4,[17032599503047],1123⟩ (.n ⟨2113644619159,1,[],126705⟩ (.n ⟨2111263735681,2,[],507⟩ (.n ⟨2100482100547,3,[],0⟩ .x .x) (.n ⟨2113627455487,6,[],0⟩ .x .x)) (.n ⟨2128149157891,1,[],6369⟩ (.n ⟨2114236733377,2,[],0⟩ .x .x) (.n ⟨2128156294177,6,[272404005654654],0⟩ .x .x))) (.n ⟨2129750623369,1,[],0⟩ (.n ⟨2129448100321,2,[17035584802564],0⟩ (.n ⟨2129228041513,1,[],0⟩ .x .x) (.n ⟨2129745941569,1,[],0⟩ .x .x)) (.n ⟨2130253400329,3,[],631⟩ (.n ⟨2130043723777,5,[],383⟩ .x .x) .x))) (.n ⟨2187030605953,10,[],0⟩ (.n ⟨2167450168117,1,[],633⟩ (.n ⟨2166318644113,2,[],0⟩ (.n ⟨2162386604023,7,[],845⟩ .x .x) (.n ⟨2166591386011,2,[],0⟩ .x .x)) (.n ⟨2184511041739,1,[],0⟩ (.n ⟨2183655299071,5,[17469242392564,279507878281087],0⟩ .x .x) .x)) (.n ⟨2190747904627,2,[],25447⟩ (.n ⟨2187036325697,3,[],0⟩ (.n ⟨2187033412483,4,[],0⟩ .x .x) (.n ⟨2188669812353,1,[],0⟩ .x .x)) (.n ⟨2198724937891,8,[],229⟩ (.n ⟨2191321790323,5,[],0⟩ .x .x) .x))))
theorem t968ok : t968.valid = true := by decide +kernel
def t969 : RowTree := (.n ⟨2340144316801,5,[299538472550524],0⟩ (.n ⟨2208988921813,15,[],235⟩ (.n ⟨2199006445567,12,[],25285⟩ (.n ⟨2199001759777,9,[4503555604023295],0⟩ (.n ⟨2198746432261,6,[281439543329404],681967⟩ .x .x) (.n ⟨2199002152993,11,[],467⟩ .x .x)) (.n ⟨2208971476111,2,[],7929685⟩ (.n ⟨2207720800213,1,[],0⟩ .x .x) .x)) (.n ⟨2287929387649,1,[],16738025⟩ (.n ⟨2283364083373,1,[],0⟩ (.n ⟨2264758510879,1,[],0⟩ .x .x) (.n ⟨2287929321613,3,[],0⟩ .x .x)) (.n ⟨2338364235251,2,[],0⟩ (.n ⟨2287929392359,6,[],0⟩ .x .x) .x))) (.n ⟨2400427430281,1,[],4077⟩ (.n ⟨2381820655003,3,[],0⟩ (.n ⟨2377188933631,14,[1217120734019071],16039781⟩ (.n ⟨2374906929151,13,[],229⟩ .x .x) (.n ⟨2381678748787,3,[],329⟩ .x .x)) (.n ⟨2400154149409,4,[76804932781087],0⟩ (.n ⟨2400153285121,8,[],0⟩ .x .x) .x)) (.n ⟨2400834203017,1,[],113377⟩ (.n ⟨2400442594531,2,[],0⟩ (.n ⟨2400431553013,10,[],0⟩ .x .x) (.n ⟨2400443637601,1,[19203549100807],0⟩ .x .x)) (.n ⟨2448342625843,1,[],0⟩ (.n ⟨2432780887501,1,[19462247100007],0⟩ .x .x) .x))))
theorem t969ok : t969.valid = true := by decide +kernel
def t967 : RowTree := .n ⟨2198745383689,18,[72048488732721148],235⟩ t968 t969
theorem t967ok : t967.valid = true := by
  change (_ && t968.valid && t969.valid) = true
  rw [t968ok,t969ok]
  decide +kernel
def t963 : RowTree := .n ⟨2095927656451,1,[16767421251607],0⟩ t964 t967
theorem t963ok : t963.valid = true := by
  change (_ && t964.valid && t967.valid) = true
  rw [t964ok,t967ok]
  decide +kernel
def t972 : RowTree := (.n ⟨2604890211139,2,[],0⟩ (.n ⟨2561588336737,9,[20492706693894],986726885⟩ (.n ⟨2521265157151,2,[],0⟩ (.n ⟨2508239190049,3,[20065913520388],0⟩ (.n ⟨2503779786751,15,[1281935250816510],15185644049908941123⟩ .x .x) (.n ⟨2519814207859,7,[],231⟩ .x .x)) (.n ⟨2553450788641,1,[],0⟩ (.n ⟨2523474683371,1,[],0⟩ .x .x) (.n ⟨2561136992839,2,[],97123⟩ .x .x))) (.n ⟨2592611745481,1,[],0⟩ (.n ⟨2572564429723,15,[],12448219⟩ (.n ⟨2565020321173,1,[],0⟩ .x .x) (.n ⟨2580960239617,4,[],0⟩ .x .x)) (.n ⟨2603723235901,1,[],0⟩ (.n ⟨2602471269889,2,[],0⟩ .x .x) .x))) (.n ⟨2687419504489,5,[],77535705768701⟩ (.n ⟨2645272011071,1,[],0⟩ (.n ⟨2645263941619,1,[],18246857⟩ (.n ⟨2604897663811,5,[],0⟩ .x .x) (.n ⟨2645272008391,6,[84648704268510],0⟩ .x .x)) (.n ⟨2678419384903,2,[],0⟩ (.n ⟨2666092272643,2,[],0⟩ .x .x) .x)) (.n ⟨2688641835007,8,[21509134680055],0⟩ (.n ⟨2687554557529,5,[],25983⟩ (.n ⟨2687432830339,1,[21499462642708],0⟩ .x .x) (.n ⟨2688576766081,1,[],0⟩ .x .x)) (.n ⟨2688951516553,6,[],0⟩ (.n ⟨2688930280879,1,[],145897⟩ .x .x) .x))))
theorem t972ok : t972.valid = true := by decide +kernel
def t973 : RowTree := (.n ⟨2931824788897,3,[],0⟩ (.n ⟨2906261399723,2,[],126573⟩ (.n ⟨2863022649793,1,[],0⟩ (.n ⟨2815905037369,7,[360435844783228],0⟩ (.n ⟨2792108577913,3,[],0⟩ .x .x) (.n ⟨2815912730563,7,[90109207378015],53928899⟩ .x .x)) (.n ⟨2905179072751,5,[],1377⟩ (.n ⟨2882176654531,2,[],359⟩ .x .x) .x)) (.n ⟨2929921227931,5,[],15265211623⟩ (.n ⟨2929159251937,3,[],0⟩ (.n ⟨2912494108969,3,[],7413⟩ .x .x) (.n ⟨2929167695861,3,[],27243⟩ .x .x)) (.n ⟨2931310112767,2,[23450480902134],0⟩ (.n ⟨2931307841533,4,[],0⟩ .x .x) .x))) (.n ⟨3127304791753,1,[],0⟩ (.n ⟨3023281586881,2,[],0⟩ (.n ⟨3000026071691,1,[],0⟩ (.n ⟨2954378038921,11,[],20307387988447⟩ .x .x) (.n ⟨3000034654859,1,[],0⟩ .x .x)) (.n ⟨3126687713563,3,[],0⟩ (.n ⟨3103091875603,1,[],0⟩ .x .x) .x)) (.n ⟨3160056233881,4,[],0⟩ (.n ⟨3132258215851,3,[100232262907228],0⟩ (.n ⟨3131805671713,1,[],0⟩ .x .x) (.n ⟨3133580592673,3,[],0⟩ .x .x)) (.n ⟨3183513655151,1,[],0⟩ (.n ⟨3183487251433,2,[],0⟩ .x .x) .x))))
theorem t973ok : t973.valid = true := by decide +kernel
def t971 : RowTree := .n ⟨2710124331007,16,[88805354078437375],0⟩ t972 t973
theorem t971ok : t971.valid = true := by
  change (_ && t972.valid && t973.valid) = true
  rw [t972ok,t973ok]
  decide +kernel
def t975 : RowTree := (.n ⟨3286697762923,3,[],0⟩ (.n ⟨3261497577451,3,[],449⟩ (.n ⟨3255719394943,7,[],5301119⟩ (.n ⟨3255681229891,1,[],751⟩ (.n ⟨3232954222693,3,[],10302955⟩ .x .x) (.n ⟨3255711014911,6,[26045688119287,104182752477150],718667⟩ .x .x)) (.n ⟨3259914386563,2,[],0⟩ (.n ⟨3258603175423,8,[],0⟩ .x .x) (.n ⟨3260292383599,4,[],235⟩ .x .x))) (.n ⟨3285899042329,2,[],0⟩ (.n ⟨3285772908577,3,[],27769⟩ (.n ⟨3262038740959,1,[],449⟩ .x .x) (.n ⟨3285858911809,1,[],0⟩ .x .x)) (.n ⟨3286297439221,4,[],12173913⟩ (.n ⟨3286161725647,3,[],0⟩ .x .x) .x))) (.n ⟨3343174736641,1,[],3273⟩ (.n ⟨3287797463557,7,[],323⟩ (.n ⟨3287787010051,2,[],0⟩ (.n ⟨3287705223841,5,[105206567162910,420826268651647],0⟩ .x .x) (.n ⟨3287788057093,6,[],0⟩ .x .x)) (.n ⟨3340818922249,4,[106906205511964],0⟩ (.n ⟨3297833653441,5,[],1068516969⟩ .x .x) .x)) (.n ⟨3369824784289,1,[],4937⟩ (.n ⟨3346608041857,2,[],2303⟩ (.n ⟨3344685962281,3,[],7422189⟩ .x .x) (.n ⟨3365774707969,3,[],0⟩ .x .x)) (.n ⟨3370953372673,14,[],0⟩ (.n ⟨3369835876387,1,[],25943⟩ .x .x) .x))))
theorem t975ok : t975.valid = true := by decide +kernel
def t976 : RowTree := (.n ⟨3571254040579,2,[],371⟩ (.n ⟨3506500593667,4,[],6635⟩ (.n ⟨3442144179769,3,[],7385⟩ (.n ⟨3398929743859,1,[],0⟩ (.n ⟨3398918970883,1,[],0⟩ .x .x) (.n ⟨3433374071257,2,[],0⟩ .x .x)) (.n ⟨3474231898213,2,[],0⟩ (.n ⟨3469245327829,1,[],0⟩ .x .x) .x)) (.n ⟨3545495501197,1,[],0⟩ (.n ⟨3537394397497,2,[],14542017⟩ (.n ⟨3511126767613,3,[112356056563614],0⟩ .x .x) (.n ⟨3539029313569,5,[28312234508550],0⟩ .x .x)) (.n ⟨3554103486559,1,[],1147⟩ (.n ⟨3553921395403,2,[],0⟩ .x .x) .x))) (.n ⟨3584021236909,4,[28672169895268],0⟩ (.n ⟨3572956135411,3,[],15823876951⟩ (.n ⟨3572944211239,1,[],0⟩ (.n ⟨3571265304961,2,[],0⟩ .x .x) (.n ⟨3572949320551,9,[114334378257631],0⟩ .x .x)) (.n ⟨3573412757503,9,[],1365⟩ (.n ⟨3573405974527,9,[],37535357⟩ .x .x) .x)) (.n ⟨3640620023671,1,[],0⟩ (.n ⟨3610773815287,7,[28886190522294],0⟩ (.n ⟨3610773765769,2,[],979⟩ .x .x) (.n ⟨3612177700867,6,[],0⟩ .x .x)) (.n ⟨3646936219951,2,[],29385⟩ (.n ⟨3644021141983,7,[],5081⟩ .x .x) .x))))
theorem t976ok : t976.valid = true := by decide +kernel
def t974 : RowTree := .n ⟨3398495316793,3,[],0⟩ t975 t976
theorem t974ok : t974.valid = true := by
  change (_ && t975.valid && t976.valid) = true
  rw [t975ok,t976ok]
  decide +kernel
def t970 : RowTree := .n ⟨3229790765009,4,[],0⟩ t971 t974
theorem t970ok : t970.valid = true := by
  change (_ && t971.valid && t974.valid) = true
  rw [t971ok,t974ok]
  decide +kernel
def t962 : RowTree := .n ⟨2488524575491,13,[318531145662847,5096498330605567],1676383281511⟩ t963 t970
theorem t962ok : t962.valid = true := by
  change (_ && t963.valid && t970.valid) = true
  rw [t963ok,t970ok]
  decide +kernel
def t980 : RowTree := (.n ⟨4155722694169,2,[],0⟩ (.n ⟨3846315671509,2,[],0⟩ (.n ⟨3828917223553,5,[],0⟩ (.n ⟨3748489436533,3,[],0⟩ (.n ⟨3707179630369,4,[],47987⟩ .x .x) (.n ⟨3800484257569,4,[],733⟩ .x .x)) (.n ⟨3828952387849,3,[],0⟩ (.n ⟨3828939035809,1,[30631512286470],0⟩ .x .x) (.n ⟨3828963342601,4,[],0⟩ .x .x))) (.n ⟨4016415123943,1,[],0⟩ (.n ⟨3897532543753,2,[],0⟩ (.n ⟨3846516657547,2,[],0⟩ .x .x) (.n ⟨4015492410529,1,[],0⟩ .x .x)) (.n ⟨4155194893711,3,[],3155929⟩ (.n ⟨4018493986237,1,[],2671⟩ .x .x) .x))) (.n ⟨4191359598691,5,[],744896855⟩ (.n ⟨4182511006339,1,[],0⟩ (.n ⟨4167380959897,6,[],1097⟩ (.n ⟨4159106231809,1,[],0⟩ .x .x) (.n ⟨4182261662083,2,[],0⟩ .x .x)) (.n ⟨4189229129731,3,[],6225⟩ (.n ⟨4188973416451,9,[2144754389222910],101035592957253⟩ .x .x) .x)) (.n ⟨4206036916561,4,[],0⟩ (.n ⟨4191375827011,3,[33531006616084],3172569⟩ (.n ⟨4191364375993,3,[],0⟩ .x .x) (.n ⟨4191879624703,9,[],81919⟩ .x .x)) (.n ⟨4229021525287,8,[],1003⟩ (.n ⟨4209509921803,3,[],5965⟩ .x .x) .x))))
theorem t980ok : t980.valid = true := by decide +kernel
def t981 : RowTree := (.n ⟨4397484213313,5,[],404433⟩ (.n ⟨4369055455231,6,[],1538178037⟩ (.n ⟨4260083400673,2,[],0⟩ (.n ⟨4258984102921,7,[2180599860695550],6629⟩ (.n ⟨4258964379931,9,[],241⟩ .x .x) (.n ⟨4259005662979,3,[],239857⟩ .x .x)) (.n ⟨4369022075053,1,[],0⟩ (.n ⟨4366772403769,3,[],3569⟩ .x .x) (.n ⟨4369031402731,6,[139809004887388],0⟩ .x .x))) (.n ⟨4397207525377,1,[],331⟩ (.n ⟨4377303579277,4,[35018428634214],0⟩ (.n ⟨4374066852481,3,[],0⟩ .x .x) (.n ⟨4377710538799,1,[],0⟩ .x .x)) (.n ⟨4397476016137,4,[],0⟩ (.n ⟨4397470847137,8,[],0⟩ .x .x) .x))) (.n ⟨4708301498881,2,[],2157⟩ (.n ⟨4431498837973,4,[],0⟩ (.n ⟨4414627457563,4,[],0⟩ (.n ⟨4397999325283,7,[],0⟩ .x .x) (.n ⟨4417084816033,1,[],0⟩ .x .x)) (.n ⟨4575858785887,5,[],451943⟩ (.n ⟨4575295845913,1,[],0⟩ .x .x) .x)) (.n ⟨4764236514139,6,[],0⟩ (.n ⟨4733992715041,1,[],31453⟩ (.n ⟨4717591074451,2,[37740728595604],0⟩ .x .x) (.n ⟨4763393976961,3,[152428607262748],0⟩ .x .x)) (.n ⟨4770757624609,2,[],0⟩ (.n ⟨4770481181593,6,[],0⟩ .x .x) .x))))
theorem t981ok : t981.valid = true := by decide +kernel
def t979 : RowTree := .n ⟨4258959241633,1,[],0⟩ t980 t981
theorem t979ok : t979.valid = true := by
  change (_ && t980.valid && t981.valid) = true
  rw [t980ok,t981ok]
  decide +kernel
def t983 : RowTree := (.n ⟨5169093802819,4,[],1609647213⟩ (.n ⟨5122546408003,4,[],0⟩ (.n ⟨5039623486489,1,[],0⟩ (.n ⟨4949457209887,1,[39595657679094],0⟩ (.n ⟨4800901020019,11,[39328981155995647],19839673203016193943635⟩ .x .x) (.n ⟨4950080351989,1,[],0⟩ .x .x)) (.n ⟨5082254887351,4,[],869⟩ (.n ⟨5042549766043,7,[],25085⟩ .x .x) (.n ⟨5083408037761,13,[650676228833404],748064461667⟩ .x .x))) (.n ⟨5144534061301,1,[],0⟩ (.n ⟨5123181006169,3,[],0⟩ (.n ⟨5123146838473,2,[],0⟩ .x .x) (.n ⟨5123191338553,1,[],0⟩ .x .x)) (.n ⟨5163186717193,5,[],0⟩ (.n ⟨5162537319757,3,[],0⟩ .x .x) .x))) (.n ⟨5290231658203,3,[],43562741⟩ (.n ⟨5247772509031,6,[41982180072247],449⟩ (.n ⟨5213443343551,3,[],975⟩ (.n ⟨5209159360513,1,[],0⟩ .x .x) (.n ⟨5213747130961,2,[],0⟩ .x .x)) (.n ⟨5249535737203,8,[],244349⟩ (.n ⟨5248433209357,6,[],975⟩ .x .x) .x)) (.n ⟨5373865256521,2,[],3679⟩ (.n ⟨5331541269763,1,[],0⟩ (.n ⟨5290488371701,3,[],881⟩ .x .x) (.n ⟨5332476659929,1,[],6215⟩ .x .x)) (.n ⟨5374495350793,6,[],0⟩ (.n ⟨5374490298367,6,[],324593⟩ .x .x) .x))))
theorem t983ok : t983.valid = true := by decide +kernel
def t984 : RowTree := (.n ⟨5724041895289,1,[],0⟩ (.n ⟨5592468038131,2,[],0⟩ (.n ⟨5399021644903,3,[],0⟩ (.n ⟨5376918150511,2,[],0⟩ (.n ⟨5375151568441,4,[],0⟩ .x .x) (.n ⟨5377299021823,8,[],2275⟩ .x .x)) (.n ⟨5576013263521,1,[],0⟩ (.n ⟨5447165444891,1,[],0⟩ .x .x) .x)) (.n ⟨5632129768021,1,[],28239⟩ (.n ⟨5625913702441,1,[],0⟩ (.n ⟨5620277424049,1,[],0⟩ .x .x) (.n ⟨5628941039713,3,[],3828841⟩ .x .x)) (.n ⟨5719319190649,6,[45754553525191],597⟩ (.n ⟨5637276367411,3,[],0⟩ .x .x) .x))) (.n ⟨5908754586529,8,[],64148707⟩ (.n ⟨5863657786123,1,[],0⟩ (.n ⟨5858226166027,5,[],0⟩ (.n ⟨5812117459033,1,[],0⟩ .x .x) (.n ⟨5862588427231,1,[],0⟩ .x .x)) (.n ⟨5870894298721,1,[],0⟩ (.n ⟨5867507449843,4,[],241⟩ .x .x) .x)) (.n ⟨6252029421973,1,[],0⟩ (.n ⟨5909828501461,4,[],369804919665⟩ (.n ⟨5908789635127,13,[193619218763841534],0⟩ .x .x) (.n ⟨6250679084701,2,[],0⟩ .x .x)) (.n ⟨6265317094411,1,[],0⟩ (.n ⟨6264979319119,4,[],2403⟩ .x .x) .x))))
theorem t984ok : t984.valid = true := by decide +kernel
def t982 : RowTree := .n ⟨5375136190009,4,[172004358080287],0⟩ t983 t984
theorem t982ok : t982.valid = true := by
  change (_ && t983.valid && t984.valid) = true
  rw [t983ok,t984ok]
  decide +kernel
def t978 : RowTree := .n ⟨4771548285481,1,[],4547⟩ t979 t982
theorem t978ok : t978.valid = true := by
  change (_ && t979.valid && t982.valid) = true
  rw [t979ok,t982ok]
  decide +kernel
def t987 : RowTree := (.n ⟨6739314270211,2,[],0⟩ (.n ⟨6511400303929,6,[208364809725727],140495⟩ (.n ⟨6411133178473,2,[],0⟩ (.n ⟨6366932737897,7,[],0⟩ (.n ⟨6366203734273,1,[],0⟩ .x .x) (.n ⟨6408382574497,1,[],0⟩ .x .x)) (.n ⟨6465908442883,1,[],0⟩ (.n ⟨6451039797247,21,[825733094047614],782377057⟩ .x .x) (.n ⟨6510221398531,3,[],0⟩ .x .x))) (.n ⟨6573428636683,4,[],0⟩ (.n ⟨6572360644609,2,[],0⟩ (.n ⟨6511422029821,8,[],74219⟩ .x .x) (.n ⟨6572594875381,3,[],0⟩ .x .x)) (.n ⟨6575441899903,6,[],0⟩ (.n ⟨6573447443467,6,[],140495⟩ .x .x) .x))) (.n ⟨6866800730371,2,[],1347⟩ (.n ⟨6811764327931,3,[],2053519957⟩ (.n ⟨6745807291843,2,[],0⟩ (.n ⟨6741906745351,7,[],0⟩ .x .x) (.n ⟨6796995089473,1,[],0⟩ .x .x)) (.n ⟨6856915284871,1,[],383⟩ (.n ⟨6811764327979,4,[],0⟩ .x .x) .x)) (.n ⟨7021406369533,2,[],0⟩ (.n ⟨6938753025343,3,[],0⟩ (.n ⟨6920856834931,2,[],0⟩ .x .x) (.n ⟨7014232058569,1,[56113856468550],0⟩ .x .x)) (.n ⟨7076698522111,4,[],867⟩ (.n ⟨7069456353313,5,[],0⟩ .x .x) .x))))
theorem t987ok : t987.valid = true := by decide +kernel
def t988 : RowTree := (.n ⟨7224817491547,2,[],235⟩ (.n ⟨7145946349567,5,[],1257⟩ (.n ⟨7078051983487,7,[56624415867894],0⟩ (.n ⟨7077555311647,15,[],204883⟩ (.n ⟨7077515116681,2,[],260959⟩ .x .x) (.n ⟨7078016649481,4,[],0⟩ .x .x)) (.n ⟨7123271259301,3,[],0⟩ (.n ⟨7107827224171,1,[],3630277⟩ .x .x) .x)) (.n ⟨7221533856583,3,[],231⟩ (.n ⟨7163468054527,7,[],0⟩ (.n ⟨7146811947007,8,[],209023⟩ .x .x) (.n ⟨7164721448233,3,[],0⟩ .x .x)) (.n ⟨7221547630573,8,[],0⟩ (.n ⟨7221547628089,8,[231089524098847,924358096395388],0⟩ .x .x) .x))) (.n ⟨7958041221121,6,[63664329768967],365⟩ (.n ⟨7657832655241,1,[61262661241927],0⟩ (.n ⟨7571475922651,2,[],0⟩ (.n ⟨7400544342601,9,[],4000237893325078757⟩ .x .x) (.n ⟨7656490704001,1,[61251925632007],0⟩ .x .x)) (.n ⟨7897875953179,2,[],4319⟩ (.n ⟨7785438150979,7,[3986144333301247],41837155⟩ .x .x) .x)) (.n ⟨8319010186813,3,[],0⟩ (.n ⟨8116744267777,2,[64933954142214],0⟩ (.n ⟨8036987972347,7,[],7413⟩ .x .x) (.n ⟨8312938868623,5,[266014043795935],0⟩ .x .x)) (.n ⟨8382680800957,2,[],0⟩ (.n ⟨8378863489153,8,[],1295726461407⟩ .x .x) .x))))
theorem t988ok : t988.valid = true := by decide +kernel
def t986 : RowTree := .n ⟨7077220780459,5,[],0⟩ t987 t988
theorem t986ok : t986.valid = true := by
  change (_ && t987.valid && t988.valid) = true
  rw [t987ok,t988ok]
  decide +kernel
def t990 : RowTree := (.n ⟨8794937500003,4,[],0⟩ (.n ⟨8721478061431,4,[69771824491444],0⟩ (.n ⟨8446055856673,4,[],0⟩ (.n ⟨8383758598147,4,[],255⟩ (.n ⟨8383710199747,6,[1073114905567614],0⟩ .x .x) (.n ⟨8383775112703,9,[],1477⟩ .x .x)) (.n ⟨8511484209961,1,[],0⟩ (.n ⟨8453546311393,2,[],0⟩ .x .x) (.n ⟨8665556332681,2,[],0⟩ .x .x))) (.n ⟨8734552320103,5,[],0⟩ (.n ⟨8727306960769,2,[],0⟩ (.n ⟨8726191677757,3,[69809533422054],0⟩ .x .x) (.n ⟨8734107094453,1,[],0⟩ .x .x)) (.n ⟨8794916266537,4,[],8027857⟩ (.n ⟨8754581065639,2,[],767⟩ .x .x) .x))) (.n ⟨9035227273027,4,[],0⟩ (.n ⟨8826116239873,2,[],0⟩ (.n ⟨8795010891703,13,[4503045576551934],0⟩ (.n ⟨8794951649443,6,[],0⟩ .x .x) (.n ⟨8796067856383,9,[],4707⟩ .x .x)) (.n ⟨8965310319379,2,[],449⟩ (.n ⟨8829301287553,15,[72329636147634175],0⟩ .x .x) .x)) (.n ⟨9600618672769,2,[],0⟩ (.n ⟨9511132776577,1,[],0⟩ (.n ⟨9508683188479,3,[],0⟩ .x .x) (.n ⟨9528517885951,5,[],86066907733⟩ .x .x)) (.n ⟨9732367837081,2,[],341879⟩ (.n ⟨9601766379913,8,[],0⟩ .x .x) .x))))
theorem t990ok : t990.valid = true := by decide +kernel
def t991 : RowTree := (.n ⟨10577413927609,1,[],0⟩ (.n ⟨10270700976097,3,[],241⟩ (.n ⟨10085060630983,2,[],0⟩ (.n ⟨10022637173953,2,[],0⟩ (.n ⟨9999324273451,1,[],737⟩ .x .x) (.n ⟨10031780331553,2,[],0⟩ .x .x)) (.n ⟨10246304355733,2,[],0⟩ (.n ⟨10164509774633,1,[],0⟩ .x .x) .x)) (.n ⟨10427496903433,2,[],0⟩ (.n ⟨10383679549937,1,[],0⟩ (.n ⟨10338108579901,3,[],7123⟩ .x .x) (.n ⟨10408563674149,3,[],0⟩ .x .x)) (.n ⟨10577393125729,1,[],0⟩ (.n ⟨10495545018061,5,[],2255⟩ .x .x) .x))) (.n ⟨11263629675169,1,[],0⟩ (.n ⟨10750220992513,6,[],0⟩ (.n ⟨10581047220211,9,[21669984706992124],14929248847⟩ (.n ⟨10577800228843,1,[],0⟩ .x .x) (.n ⟨10581088044157,2,[],0⟩ .x .x)) (.n ⟨10891061175073,1,[],0⟩ (.n ⟨10840414617601,7,[],5620685⟩ .x .x) .x)) (.n ⟨11523461681929,1,[],0⟩ (.n ⟨11354568640771,7,[90836549126167,1453384786018687],0⟩ (.n ⟨11264259535999,1,[90114076287988],0⟩ .x .x) (.n ⟨11438638381297,5,[],867⟩ .x .x)) (.n ⟨11725254432223,6,[],343⟩ (.n ⟨11723779088929,9,[],89506123⟩ .x .x) .x))))
theorem t991ok : t991.valid = true := by decide +kernel
def t989 : RowTree := .n ⟨9952887946249,16,[],1851377263928967512447⟩ t990 t991
theorem t989ok : t989.valid = true := by
  change (_ && t990.valid && t991.valid) = true
  rw [t990ok,t991ok]
  decide +kernel
def t985 : RowTree := .n ⟨8382744756163,2,[],0⟩ t986 t989
theorem t985ok : t985.valid = true := by
  change (_ && t986.valid && t989.valid) = true
  rw [t986ok,t989ok]
  decide +kernel
def t977 : RowTree := .n ⟨6271176800461,1,[],0⟩ t978 t985
theorem t977ok : t977.valid = true := by
  change (_ && t978.valid && t985.valid) = true
  rw [t978ok,t985ok]
  decide +kernel
def t961 : RowTree := .n ⟨3665781673919,1,[],0⟩ t962 t977
theorem t961ok : t961.valid = true := by
  change (_ && t962.valid && t977.valid) = true
  rw [t962ok,t977ok]
  decide +kernel
def t996 : RowTree := (.n ⟨12919219437601,1,[],0⟩ (.n ⟨11818239524821,3,[],77521⟩ (.n ⟨11816148666367,4,[],0⟩ (.n ⟨11733568628767,2,[],96857⟩ (.n ⟨11727384260611,5,[],1007248148088921⟩ .x .x) (.n ⟨11740609320961,1,[],0⟩ .x .x)) (.n ⟨11817602509441,14,[],130468135611353⟩ (.n ⟨11817568699009,4,[],0⟩ .x .x) (.n ⟨11818216983361,1,[],343419⟩ .x .x))) (.n ⟨12816765148867,2,[],65247⟩ (.n ⟨12403724865793,1,[],0⟩ (.n ⟨11829451665553,1,[],0⟩ .x .x) (.n ⟨12527478389893,5,[],0⟩ .x .x)) (.n ⟨12899934267529,2,[],0⟩ (.n ⟨12899897360521,2,[],0⟩ .x .x) .x))) (.n ⟨13144704777121,2,[105157638216964],0⟩ (.n ⟨13048179851137,1,[],0⟩ (.n ⟨13022737502377,2,[],93671⟩ (.n ⟨12931816988389,4,[],716663⟩ .x .x) (.n ⟨13044184773643,1,[],0⟩ .x .x)) (.n ⟨13144643988991,7,[],0⟩ (.n ⟨13141233049057,2,[105129864392454],0⟩ .x .x) .x)) (.n ⟨13151085199393,9,[],0⟩ (.n ⟨13145264974837,5,[],0⟩ (.n ⟨13144747403287,3,[105157979226295],0⟩ .x .x) (.n ⟨13149240313411,2,[],0⟩ .x .x)) (.n ⟨13191354314797,2,[105530834518375],0⟩ (.n ⟨13158097551427,1,[],0⟩ .x .x) .x))))
theorem t996ok : t996.valid = true := by decide +kernel
def t997 : RowTree := (.n ⟨14441318414023,4,[],26231⟩ (.n ⟨14213961651061,2,[],0⟩ (.n ⟨13832982718477,5,[],2151⟩ (.n ⟨13712156270623,1,[],0⟩ (.n ⟨13595718969157,4,[],0⟩ .x .x) (.n ⟨13831241349991,5,[110649930799927],1365⟩ .x .x)) (.n ⟨14155026660769,2,[],0⟩ (.n ⟨14154470653849,2,[],0⟩ .x .x) (.n ⟨14156036884993,3,[],1629⟩ .x .x))) (.n ⟨14291892699019,5,[],237⟩ (.n ⟨14215721775037,1,[],25191⟩ (.n ⟨14214966829471,2,[],0⟩ .x .x) (.n ⟨14291858623783,2,[],0⟩ .x .x)) (.n ⟨14325173552257,1,[],0⟩ (.n ⟨14293541978113,1,[],0⟩ .x .x) .x))) (.n ⟨15324326395681,2,[],0⟩ (.n ⟨15313939952869,2,[],0⟩ (.n ⟨14451440426011,2,[],0⟩ (.n ⟨14443053939157,1,[],0⟩ .x .x) (.n ⟨15144703086697,1,[],0⟩ .x .x)) (.n ⟨15315756531841,5,[],127550461⟩ (.n ⟨15314539554463,1,[],0⟩ .x .x) .x)) (.n ⟨16634429779969,3,[],78461⟩ (.n ⟨15923230612351,1,[],359⟩ (.n ⟨15916082442241,7,[],603⟩ .x .x) (.n ⟨16487919356959,2,[],0⟩ .x .x)) (.n ⟨16650371858371,1,[],0⟩ (.n ⟨16650324188797,4,[],0⟩ .x .x) .x))))
theorem t997ok : t997.valid = true := by decide +kernel
def t995 : RowTree := .n ⟨13595680071493,4,[],141039⟩ t996 t997
theorem t995ok : t995.valid = true := by
  change (_ && t996.valid && t997.valid) = true
  rw [t996ok,t997ok]
  decide +kernel
def t999 : RowTree := (.n ⟨17588930746369,2,[],0⟩ (.n ⟨17354984725153,2,[],0⟩ (.n ⟨16767519817729,8,[8584970146677247],0⟩ (.n ⟨16765409034307,3,[],349⟩ (.n ⟨16765393573783,1,[],0⟩ .x .x) (.n ⟨16767390449923,1,[],0⟩ .x .x)) (.n ⟨17224606117891,6,[],0⟩ (.n ⟨17035987771651,7,[],7360611⟩ .x .x) (.n ⟨17309130248713,1,[],0⟩ .x .x))) (.n ⟨17454609760129,6,[2234190049296510],88325385081⟩ (.n ⟨17452599738241,2,[139620797905927],0⟩ (.n ⟨17446342674433,4,[],0⟩ .x .x) (.n ⟨17454563983741,1,[139636511869924],0⟩ .x .x)) (.n ⟨17588825891683,3,[],0⟩ (.n ⟨17520763503619,2,[],0⟩ .x .x) .x))) (.n ⟨17725961542411,1,[],0⟩ (.n ⟨17589988227073,5,[],0⟩ (.n ⟨17589836988961,3,[],1259⟩ (.n ⟨17589798978907,2,[],652525⟩ .x .x) (.n ⟨17589987184801,4,[],0⟩ .x .x)) (.n ⟨17592013553929,10,[36028443758446590],7356745⟩ (.n ⟨17590038552577,6,[],60155⟩ .x .x) .x)) (.n ⟨20066048409601,3,[160528387276807],0⟩ (.n ⟨19574496024067,11,[2505535491080574],0⟩ (.n ⟨19203418869937,2,[],341⟩ .x .x) (.n ⟨20063522390083,2,[],0⟩ .x .x)) (.n ⟨20181514452991,6,[],170639243513⟩ (.n ⟨20170199063989,2,[],7977951⟩ .x .x) .x))))
theorem t999ok : t999.valid = true := by decide +kernel
def t1000 : RowTree := (.n ⟨21678265335841,4,[173426122686724],0⟩ (.n ⟨21163530262129,2,[],13761369⟩ (.n ⟨20523871827841,1,[],0⟩ (.n ⟨20329019549221,1,[],0⟩ (.n ⟨20317205735437,4,[],0⟩ .x .x) (.n ⟨20458942496281,4,[],1753⟩ .x .x)) (.n ⟨21162176088187,8,[],3291⟩ (.n ⟨21159410584351,5,[],166352451671⟩ .x .x) .x)) (.n ⟨21497961190969,1,[],0⟩ (.n ⟨21496784541763,8,[],0⟩ (.n ⟨21360051443713,1,[],0⟩ .x .x) (.n ⟨21497899417633,3,[687932781364255],0⟩ .x .x)) (.n ⟨21509031985153,1,[],0⟩ (.n ⟨21499491010561,9,[44030957589628927],371⟩ .x .x) .x))) (.n ⟨22887905746813,1,[],0⟩ (.n ⟨22527304089727,13,[],3551⟩ (.n ⟨22351309526527,7,[],0⟩ (.n ⟨21788704629317,2,[348619274069070],0⟩ .x .x) (.n ⟨22507776104207,1,[],0⟩ .x .x)) (.n ⟨22709137281541,10,[],229⟩ (.n ⟨22527304786243,5,[],0⟩ .x .x) .x)) (.n ⟨25068940683811,3,[200551525470484,802206101881948],0⟩ (.n ⟨23636524138453,2,[],0⟩ (.n ⟨23450554985089,13,[],7551973376837⟩ .x .x) (.n ⟨24186094363279,3,[],25559⟩ .x .x)) (.n ⟨25863643095247,2,[],349⟩ (.n ⟨25656508386889,2,[],0⟩ .x .x) .x))))
theorem t1000ok : t1000.valid = true := by decide +kernel
def t998 : RowTree := .n ⟨20316782974711,3,[650137055190748],733⟩ t999 t1000
theorem t998ok : t998.valid = true := by
  change (_ && t999.valid && t1000.valid) = true
  rw [t999ok,t1000ok]
  decide +kernel
def t994 : RowTree := .n ⟨16757756284201,3,[134062050273607],0⟩ t995 t998
theorem t994ok : t994.valid = true := by
  change (_ && t995.valid && t998.valid) = true
  rw [t995ok,t998ok]
  decide +kernel
def t1003 : RowTree := (.n ⟨28089047643103,6,[],0⟩ (.n ⟨27317021213593,2,[],0⟩ (.n ⟨26096883795841,13,[],471785310795821766274343618789611⟩ (.n ⟨26045489214961,1,[],0⟩ (.n ⟨26045449062907,2,[],0⟩ .x .x) (.n ⟨26045654687743,6,[833460950007775],0⟩ .x .x)) (.n ⟨26969301314689,1,[],359031⟩ (.n ⟨26747928592009,2,[],229⟩ .x .x) (.n ⟨27190693174129,1,[],2033⟩ .x .x))) (.n ⟨27666031824301,2,[],0⟩ (.n ⟨27532150339129,2,[],0⟩ (.n ⟨27427661152153,4,[],0⟩ .x .x) (.n ⟨27532150341571,2,[],0⟩ .x .x)) (.n ⟨28085513307169,6,[],1601⟩ (.n ⟨27679942404607,6,[],617443⟩ .x .x) .x))) (.n ⟨28431397877389,6,[909804732076444],829775⟩ (.n ⟨28312369889281,5,[],0⟩ (.n ⟨28310221246591,8,[],613⟩ (.n ⟨28310195922049,1,[],365⟩ .x .x) (.n ⟨28310276918401,6,[226482215347204],1529⟩ .x .x)) (.n ⟨28431309199723,4,[],0⟩ (.n ⟨28312423890943,5,[],0⟩ .x .x) .x)) (.n ⟨28583594564407,9,[],0⟩ (.n ⟨28583424192583,2,[],0⟩ (.n ⟨28532614279993,3,[],0⟩ .x .x) (.n ⟨28583553363121,1,[],0⟩ .x .x)) (.n ⟨28587083792371,3,[228696670338967],0⟩ (.n ⟨28587076523743,6,[],47563⟩ .x .x) .x))))
theorem t1003ok : t1003.valid = true := by decide +kernel
def t1004 : RowTree := (.n ⟨33530977976449,5,[],231⟩ (.n ⟨32242695882913,2,[],0⟩ (.n ⟨31832164891993,3,[1018629276543774],0⟩ (.n ⟨30222245330749,2,[],455⟩ (.n ⟨28886289901057,3,[],0⟩ .x .x) (.n ⟨31577396643841,8,[1010476692602908],24895662620533⟩ .x .x)) (.n ⟨31846461224623,5,[],61183⟩ (.n ⟨31832205595633,1,[],0⟩ .x .x) .x)) (.n ⟨33300648377581,6,[],0⟩ (.n ⟨33253868175391,7,[],0⟩ (.n ⟨33204929036161,1,[],6629⟩ .x .x) (.n ⟨33268859559811,1,[],365⟩ .x .x)) (.n ⟨33515777278729,1,[],0⟩ (.n ⟨33515645735041,1,[],331⟩ .x .x) .x))) (.n ⟨34905232760833,4,[],0⟩ (.n ⟨33535104647167,6,[],0⟩ (.n ⟨33534781186561,1,[],0⟩ (.n ⟨33533766035233,2,[],0⟩ .x .x) (.n ⟨33535007653891,4,[],48377⟩ .x .x)) (.n ⟨34905033015169,12,[71485507615066111],27261⟩ (.n ⟨34904966439229,2,[],0⟩ .x .x) .x)) (.n ⟨35177929621507,4,[],0⟩ (.n ⟨34958886289513,1,[],0⟩ (.n ⟨34938209247877,2,[],5961⟩ .x .x) (.n ⟨35177827944451,1,[],0⟩ .x .x)) (.n ⟨35179765728649,6,[],189291803318573661143⟩ (.n ⟨35179606869571,2,[],0⟩ .x .x) .x))))
theorem t1004ok : t1004.valid = true := by decide +kernel
def t1002 : RowTree := .n ⟨28660481273401,1,[],329⟩ t1003 t1004
theorem t1002ok : t1002.valid = true := by
  change (_ && t1003.valid && t1004.valid) = true
  rw [t1003ok,t1004ok]
  decide +kernel
def t1006 : RowTree := (.n ⟨42324243125233,1,[],0⟩ (.n ⟨38035022924929,2,[],0⟩ (.n ⟨35451990703741,2,[],81345⟩ (.n ⟨35184036020737,1,[],0⟩ (.n ⟨35183993553691,2,[281471948429527],0⟩ .x .x) (.n ⟨35184094183423,7,[],0⟩ .x .x)) (.n ⟨36606765485797,3,[],0⟩ (.n ⟨36537701458243,1,[],0⟩ .x .x) (.n ⟨36606796159519,2,[292854369276148],0⟩ .x .x))) (.n ⟨41673194939881,5,[],540375⟩ (.n ⟨40652752076617,1,[],2403⟩ (.n ⟨40060476827197,1,[],125783⟩ .x .x) (.n ⟨40985448210433,1,[],0⟩ .x .x)) (.n ⟨42309600938881,1,[338476807511047],0⟩ (.n ⟨42278036590789,1,[],583⟩ .x .x) .x))) (.n ⟨44654803865761,7,[],944986139177419⟩ (.n ⟨42995716816963,2,[],0⟩ (.n ⟨42324352176247,2,[],0⟩ (.n ⟨42324352134259,2,[],42949⟩ .x .x) (.n ⟨42854676413431,4,[],8051⟩ .x .x)) (.n ⟨43356447965251,2,[],55619271⟩ (.n ⟨43001130024961,9,[],1632076570381677⟩ .x .x) .x)) (.n ⟨45054479637379,1,[],0⟩ (.n ⟨45028643160841,2,[],0⟩ (.n ⟨44676766745983,12,[],0⟩ .x .x) (.n ⟨45049065742081,3,[1441570103746590],0⟩ .x .x)) (.n ⟨46901109964801,7,[],331⟩ (.n ⟨45397868136451,5,[1452731780366430],631⟩ .x .x) .x))))
theorem t1006ok : t1006.valid = true := by decide +kernel
def t1007 : RowTree := (.n ⟨56986305369289,1,[],0⟩ (.n ⟨52193119821811,1,[],0⟩ (.n ⟨50959015757857,2,[],0⟩ (.n ⟨47273070832513,9,[],0⟩ (.n ⟨47261754572803,1,[],0⟩ .x .x) (.n ⟨50122435298443,3,[1603917929550174],0⟩ .x .x)) (.n ⟨52091257393321,4,[],1597899424501⟩ (.n ⟨51667189914121,1,[],0⟩ .x .x) .x)) (.n ⟨54175952478661,2,[],0⟩ (.n ⟨52572567101953,4,[],222567⟩ (.n ⟨52193518026751,7,[417548144214007,6680770307424127],24701⟩ .x .x) (.n ⟨52574006334979,1,[],0⟩ .x .x)) (.n ⟨55366536939103,5,[],0⟩ (.n ⟨54494114623387,4,[],7798727⟩ .x .x) .x))) (.n ⟨67023172849921,4,[],869⟩ (.n ⟨57801953203711,3,[],0⟩ (.n ⟨57174604617727,8,[],70266861⟩ (.n ⟨57164026613251,3,[457312212906007],1011⟩ .x .x) (.n ⟨57321033618943,6,[],0⟩ .x .x)) (.n ⟨64829932961161,1,[],0⟩ (.n ⟨58256642930953,3,[],349⟩ .x .x) .x)) (.n ⟨69440501382613,2,[],0⟩ (.n ⟨67070075076607,6,[],792707437⟩ (.n ⟨67031227543939,2,[],0⟩ .x .x) (.n ⟨69201133072969,1,[],5613⟩ .x .x)) (.n ⟨69806204108803,3,[],0⟩ (.n ⟨69771824490817,2,[],0⟩ .x .x) .x))))
theorem t1007ok : t1007.valid = true := by decide +kernel
def t1005 : RowTree := .n ⟨46909207107457,4,[],0⟩ t1006 t1007
theorem t1005ok : t1005.valid = true := by
  change (_ && t1006.valid && t1007.valid) = true
  rw [t1006ok,t1007ok]
  decide +kernel
def t1001 : RowTree := .n ⟨35179957592419,1,[281439660739351],0⟩ t1002 t1005
theorem t1001ok : t1001.valid = true := by
  change (_ && t1002.valid && t1005.valid) = true
  rw [t1002ok,t1005ok]
  decide +kernel
def t993 : RowTree := .n ⟨26042475286537,1,[],0⟩ t994 t1001
theorem t993ok : t993.valid = true := by
  change (_ && t994.valid && t1001.valid) = true
  rw [t994ok,t1001ok]
  decide +kernel
def t1011 : RowTree := (.n ⟨76813809624877,1,[],0⟩ (.n ⟨70359497903131,13,[],196284197957⟩ (.n ⟨69876770470117,1,[],0⟩ (.n ⟨69868373878771,2,[],0⟩ (.n ⟨69818436895231,12,[],128172372178617335⟩ .x .x) (.n ⟨69873479057407,7,[8943805319348094],0⟩ .x .x)) (.n ⟨69904887283699,2,[],0⟩ (.n ⟨69876970389733,1,[],0⟩ .x .x) (.n ⟨69984979384993,1,[],0⟩ .x .x))) (.n ⟨70368206127103,12,[],4716603841⟩ (.n ⟨70368004933123,3,[],0⟩ (.n ⟨70359751589887,7,[9006048203505535],0⟩ .x .x) (.n ⟨70368052118593,1,[],0⟩ .x .x)) (.n ⟨76061869468681,3,[],733⟩ (.n ⟨75997298783683,1,[],0⟩ .x .x) .x))) (.n ⟨84622401619801,1,[],0⟩ (.n ⟨81974902445641,4,[],97265⟩ (.n ⟨80725826815273,17,[41331623329419775],32123⟩ (.n ⟨77858550366241,4,[],3797⟩ .x .x) (.n ⟨80726057774377,13,[],9873908928312821⟩ .x .x)) (.n ⟨84619311408409,2,[],1629⟩ (.n ⟨82343744652451,1,[],96091903⟩ .x .x) .x)) (.n ⟨86025789505603,3,[],27391⟩ (.n ⟨85991843725441,3,[687934749803527],0⟩ (.n ⟨85429938948163,1,[],0⟩ .x .x) (.n ⟨86001767809033,2,[],0⟩ .x .x)) (.n ⟨86723297312137,1,[693786378497094],0⟩ (.n ⟨86036620247041,1,[],686969⟩ .x .x) .x))))
theorem t1011ok : t1011.valid = true := by decide +kernel
def t1012 : RowTree := (.n ⟨107006556746113,7,[],3899001⟩ (.n ⟨99298987491841,3,[],973⟩ (.n ⟨94523238744439,3,[],5827167⟩ (.n ⟨91595982502153,10,[],0⟩ (.n ⟨90106333988353,1,[],0⟩ .x .x) (.n ⟨93802035457657,4,[],0⟩ .x .x)) (.n ⟨98378160037921,5,[787025280303364,12592404484853887],0⟩ (.n ⟨94758209097001,16,[3105036995690528767],260144742773⟩ .x .x) .x)) (.n ⟨105207070349473,1,[],0⟩ (.n ⟨104169801036289,2,[833358408290311],0⟩ (.n ⟨100378729250329,6,[],33374549⟩ .x .x) (.n ⟨104387036053501,9,[213784649837570047],483⟩ .x .x)) (.n ⟨105531641429503,8,[54032200411905534],0⟩ (.n ⟨105207371350177,1,[],389835⟩ .x .x) .x))) (.n ⟨114335141592139,3,[],383⟩ (.n ⟨112355554347649,4,[],0⟩ (.n ⟨107747705804929,11,[],541060432624902641⟩ (.n ⟨107027769582463,4,[],237⟩ .x .x) (.n ⟨107870507912449,4,[862964063299591],0⟩ .x .x)) (.n ⟨114334371442759,3,[],365⟩ (.n ⟨113235765230689,1,[],6369⟩ .x .x) .x)) (.n ⟨115609909327657,4,[],237⟩ (.n ⟨114348882132979,3,[],6739⟩ (.n ⟨114348881084419,3,[],2137⟩ .x .x) (.n ⟨114615166858051,3,[916921334864407],0⟩ .x .x)) (.n ⟨126366362910721,2,[],0⟩ (.n ⟨120659489232241,3,[965275913857924],0⟩ .x .x) .x))))
theorem t1012ok : t1012.valid = true := by decide +kernel
def t1010 : RowTree := .n ⟨86723730472963,2,[],0⟩ t1011 t1012
theorem t1010ok : t1010.valid = true := by
  change (_ && t1011.valid && t1012.valid) = true
  rw [t1011ok,t1012ok]
  decide +kernel
def t1014 : RowTree := (.n ⟨148827260010409,2,[],0⟩ (.n ⟨138470497743871,4,[],0⟩ (.n ⟨134123772469633,2,[],0⟩ (.n ⟨133856627802241,7,[1070853022417924],0⟩ (.n ⟨132966236598439,6,[1063729892787510],9822683371⟩ .x .x) (.n ⟨134038290989443,2,[],0⟩ .x .x)) (.n ⟨134140137963553,1,[],0⟩ (.n ⟨134139359002657,3,[],30153⟩ .x .x) (.n ⟨136337294297089,1,[],0⟩ .x .x))) (.n ⟨140718695649577,6,[],2573296199⟩ (.n ⟨139636911374209,10,[],307669⟩ (.n ⟨139620797905801,2,[],0⟩ .x .x) (.n ⟨139736747750059,1,[1117893982000470],0⟩ .x .x)) (.n ⟨147609392330023,3,[],0⟩ (.n ⟨141375290997253,1,[],0⟩ .x .x) .x))) (.n ⟨163596516068179,7,[],45310945⟩ (.n ⟨159264618786331,12,[],984535341825597897⟩ (.n ⟨152455995387943,1,[],0⟩ (.n ⟨152436803426869,1,[1219494427414948],0⟩ .x .x) (.n ⟨153609932662771,1,[],0⟩ .x .x)) (.n ⟨162669057208351,6,[1301352457666807],0⟩ (.n ⟨160527430451233,1,[],0⟩ .x .x) .x)) (.n ⟨187603008616321,2,[],0⟩ (.n ⟨180217016233633,1,[],0⟩ (.n ⟨167985946817503,4,[],0⟩ .x .x) (.n ⟨183169340647717,1,[],0⟩ .x .x)) (.n ⟨206432682901603,2,[],0⟩ (.n ⟨187868350317433,1,[],0⟩ .x .x) .x))))
theorem t1014ok : t1014.valid = true := by decide +kernel
def t1015 : RowTree := (.n ⟨279273273430111,3,[],16117609⟩ (.n ⟨229230526858273,7,[],0⟩ (.n ⟨223919879532583,1,[],0⟩ (.n ⟨214055539164799,2,[],0⟩ (.n ⟨210348312234997,1,[1682786497879975],0⟩ .x .x) (.n ⟨221467841031463,3,[7086970913006814],0⟩ .x .x)) (.n ⟨227450785390051,2,[1819606283120407],0⟩ (.n ⟨226497609072673,2,[],0⟩ .x .x) .x)) (.n ⟨268278248992777,1,[2146225991942215],0⟩ (.n ⟨237304675192969,1,[],0⟩ (.n ⟨229416438374443,5,[7341326027982175],0⟩ .x .x) (.n ⟨267713255604481,7,[],2925634789⟩ .x .x)) (.n ⟨279244922395099,10,[8935837516643164],5649592884967446397685⟩ (.n ⟨279238133557153,2,[],0⟩ .x .x) .x))) (.n ⟨295218784660033,3,[],0⟩ (.n ⟨281472287641609,4,[],1011293⟩ (.n ⟨279493383137293,3,[],1507⟩ (.n ⟨279458199042919,3,[],0⟩ .x .x) (.n ⟨281436854432347,3,[],0⟩ .x .x)) (.n ⟨281474439839743,11,[],0⟩ (.n ⟨281472829095937,3,[],0⟩ .x .x) .x)) (.n ⟨327883585183753,1,[],0⟩ (.n ⟨323007310461763,2,[],0⟩ (.n ⟨301902994571137,2,[],0⟩ .x .x) (.n ⟨325075163310103,1,[],0⟩ .x .x)) (.n ⟨333383572382473,2,[],0⟩ (.n ⟨330779086313539,2,[],0⟩ .x .x) .x))))
theorem t1015ok : t1015.valid = true := by decide +kernel
def t1013 : RowTree := .n ⟨210315528091681,9,[6730096898933790],16614283571269⟩ t1014 t1015
theorem t1013ok : t1013.valid = true := by
  change (_ && t1014.valid && t1015.valid) = true
  rw [t1014ok,t1015ok]
  decide +kernel
def t1009 : RowTree := .n ⟨132925739074147,5,[17014494601490815],0⟩ t1010 t1013
theorem t1009ok : t1009.valid = true := by
  change (_ && t1010.valid && t1013.valid) = true
  rw [t1010ok,t1013ok]
  decide +kernel
def t1018 : RowTree := (.n ⟨536543405040829,1,[],0⟩ (.n ⟨427974181688707,7,[],601⟩ (.n ⟨416679207290497,2,[],0⟩ (.n ⟨412815557665123,3,[13210097845283935],0⟩ (.n ⟨344185790037889,9,[],5111⟩ .x .x) (.n ⟨413412674129929,2,[],0⟩ .x .x)) (.n ⟨417496775776627,1,[3339974206213014],0⟩ (.n ⟨416679544334083,1,[],0⟩ .x .x) (.n ⟨420628164016009,4,[],1887444740451⟩ .x .x))) (.n ⟨457336954472437,2,[],0⟩ (.n ⟨440514405313429,1,[],0⟩ (.n ⟨428111078329471,1,[],1003⟩ .x .x) (.n ⟨453823420202881,2,[],365⟩ .x .x)) (.n ⟨535361406714499,6,[4282891253715988],341⟩ (.n ⟨509518610472841,1,[],0⟩ .x .x) .x))) (.n ⟨693786543914377,6,[],591⟩ (.n ⟨562944433201441,3,[],0⟩ (.n ⟨562877475788833,4,[],0⟩ (.n ⟨562845750335521,1,[],1217⟩ .x .x) (.n ⟨562879086198817,4,[],329⟩ .x .x)) (.n ⟨688289017462471,4,[],5619⟩ (.n ⟨626383872770143,10,[20044283928644574],0⟩ .x .x) .x)) (.n ⟨756231350517793,1,[],0⟩ (.n ⟨750411832489183,1,[],0⟩ (.n ⟨750321861519427,1,[],1907⟩ .x .x) (.n ⟨750416327866369,1,[],879⟩ .x .x)) (.n ⟨773959465568257,1,[],0⟩ (.n ⟨756456582818947,5,[],359633⟩ .x .x) .x))))
theorem t1018ok : t1018.valid = true := by decide +kernel
def t1019 : RowTree := (.n ⟨1073121201225727,7,[137359513756893055],390621⟩ (.n ⟨970881028976701,1,[],0⟩ (.n ⟨914676770668531,2,[],0⟩ (.n ⟨898849524579169,8,[],10381021⟩ (.n ⟨881080912407841,1,[],0⟩ .x .x) (.n ⟨904890613798921,3,[],0⟩ .x .x)) (.n ⟨916972086718843,2,[],0⟩ (.n ⟨914679186278401,1,[],0⟩ .x .x) .x)) (.n ⟨1072500599595169,6,[],6111865⟩ (.n ⟨1070722813428997,6,[],32193⟩ (.n ⟨1064115663122431,1,[],0⟩ .x .x) (.n ⟨1072494526480513,2,[],0⟩ .x .x)) (.n ⟨1073121200726017,8,[],225139⟩ (.n ⟨1073118130501633,8,[],112207⟩ .x .x) .x))) (.n ⟨1130796468728449,7,[],341⟩ (.n ⟨1125761394137983,6,[],0⟩ (.n ⟨1116966383246281,5,[8935731065970244],6176577⟩ (.n ⟨1102174652479489,3,[],0⟩ .x .x) (.n ⟨1125756024913987,1,[],0⟩ .x .x)) (.n ⟨1125897758834689,4,[],589⟩ (.n ⟨1125887792669539,3,[],1117⟩ .x .x) .x)) (.n ⟨1259655753400321,8,[],743819465⟩ (.n ⟨1211835400967299,5,[],1975235292030033⟩ (.n ⟨1156579674496537,4,[],0⟩ .x .x) (.n ⟨1217118339999967,1,[],4165⟩ .x .x)) (.n ⟨1365043673341951,7,[],8643061806803⟩ (.n ⟨1321608681095167,7,[10572869448761335],273369⟩ .x .x) .x))))
theorem t1019ok : t1019.valid = true := by decide +kernel
def t1017 : RowTree := .n ⟨800690385838339,1,[],6905⟩ t1018 t1019
theorem t1017ok : t1017.valid = true := by
  change (_ && t1018.valid && t1019.valid) = true
  rw [t1018ok,t1019ok]
  decide +kernel
def t1021 : RowTree := (.n ⟨2243913518920321,1,[],0⟩ (.n ⟨1683352302092287,8,[],0⟩ (.n ⟨1670187820322911,2,[],81145⟩ (.n ⟨1512459816397441,7,[],329⟩ (.n ⟨1500835518699007,7,[],3206106491⟩ .x .x) (.n ⟨1653663339921409,2,[],0⟩ .x .x)) (.n ⟨1682525520137089,2,[],78679⟩ (.n ⟨1682520706392961,2,[],0⟩ .x .x) (.n ⟨1683348437402689,1,[13466787499221508],0⟩ .x .x))) (.n ⟨2127071578156663,5,[],0⟩ (.n ⟨1849558013575201,2,[],0⟩ (.n ⟨1819606284179377,1,[],43889⟩ .x .x) (.n ⟨1960183378938853,3,[],0⟩ .x .x)) (.n ⟨2243230090220929,2,[],229⟩ (.n ⟨2129475016851583,1,[],0⟩ .x .x) .x))) (.n ⟨3365045708259331,1,[],0⟩ (.n ⟨2704309250967553,7,[],65277⟩ (.n ⟨2643209799884803,6,[],229⟩ (.n ⟨2251793370185731,8,[],169948510931⟩ .x .x) (.n ⟨2643217362190333,8,[],4831⟩ .x .x)) (.n ⟨3025458409834633,4,[],0⟩ (.n ⟨2860967619395329,1,[22887740955162628],0⟩ .x .x) .x)) (.n ⟨4292484804902911,12,[],0⟩ (.n ⟨3728446259765137,4,[],29539⟩ (.n ⟨3619590129469441,6,[],777596129⟩ .x .x) (.n ⟨3938627247592579,4,[],857⟩ .x .x)) (.n ⟨4503030543698179,12,[9222206553493870590,36888826213975482367],64700793701⟩ (.n ⟨4437039318100453,2,[],0⟩ .x .x) .x))))
theorem t1021ok : t1021.valid = true := by decide +kernel
def t1022 : RowTree := (.n ⟨14913814193531521,4,[],125376062173⟩ (.n ⟨7182624164825089,5,[],0⟩ (.n ⟨5755834995496363,2,[],0⟩ (.n ⟨5287103135125633,3,[169187300324020255],0⟩ (.n ⟨5285781845336323,11,[],497⟩ .x .x) (.n ⟨5549651872664593,3,[],0⟩ .x .x)) (.n ⟨6848378607812233,3,[],0⟩ (.n ⟨6050566325136001,5,[774472489617408124],58727⟩ .x .x) .x)) (.n ⟨11511669990992683,2,[],0⟩ (.n ⟨8936762178142081,2,[],37534017⟩ (.n ⟨8566772861683081,2,[68534182893464644],0⟩ .x .x) (.n ⟨10590933888016219,5,[84727471104129750],583⟩ .x .x)) (.n ⟨14892997614286849,3,[],0⟩ (.n ⟨12103400913108949,3,[],0⟩ .x .x) .x))) (.n ⟨46041080977446871,1,[],0⟩ (.n ⟨23020540488723457,1,[],0⟩ (.n ⟨19697062335191173,4,[],0⟩ (.n ⟨17745999208161967,1,[],0⟩ .x .x) (.n ⟨19931907566338081,2,[],0⟩ .x .x)) (.n ⟨39389372157423493,3,[],0⟩ (.n ⟨38947786879993441,2,[],3285⟩ .x .x) .x)) (.n ⟨137280346708283521,1,[],0⟩ (.n ⟨82663483199455231,7,[],100584529⟩ (.n ⟨82653037718253199,3,[],28867⟩ .x .x) (.n ⟨102566450426712193,1,[],0⟩ .x .x)) (.n ⟨5413293667643308033,1,[],0⟩ (.n ⟨242501037018311977,5,[],235⟩ .x .x) .x))))
theorem t1022ok : t1022.valid = true := by decide +kernel
def t1020 : RowTree := .n ⟨4503043427008771,7,[],4443973593⟩ t1021 t1022
theorem t1020ok : t1020.valid = true := by
  change (_ && t1021.valid && t1022.valid) = true
  rw [t1021ok,t1022ok]
  decide +kernel
def t1016 : RowTree := .n ⟨1387580928163873,5,[],0⟩ t1017 t1020
theorem t1016ok : t1016.valid = true := by
  change (_ && t1017.valid && t1020.valid) = true
  rw [t1017ok,t1020ok]
  decide +kernel
def t1008 : RowTree := .n ⟨343965734011483,1,[],0⟩ t1009 t1016
theorem t1008ok : t1008.valid = true := by
  change (_ && t1009.valid && t1016.valid) = true
  rw [t1009ok,t1016ok]
  decide +kernel
def t992 : RowTree := .n ⟨69809932918273,1,[],0⟩ t993 t1008
theorem t992ok : t992.valid = true := by
  change (_ && t993.valid && t1008.valid) = true
  rw [t993ok,t1008ok]
  decide +kernel
def t960 : RowTree := .n ⟨11725907955913,7,[],3990981⟩ t961 t992
theorem t960ok : t960.valid = true := by
  change (_ && t961.valid && t992.valid) = true
  rw [t961ok,t992ok]
  decide +kernel
def t896 : RowTree := .n ⟨1762605567593,1,[],0⟩ t897 t960
theorem t896ok : t896.valid = true := by
  change (_ && t897.valid && t960.valid) = true
  rw [t897ok,t960ok]
  decide +kernel
def t768 : RowTree := .n ⟨273964997281,2,[],2303⟩ t769 t896
theorem t768ok : t768.valid = true := by
  change (_ && t769.valid && t896.valid) = true
  rw [t769ok,t896ok]
  decide +kernel
def t512 : RowTree := .n ⟨27610224643,8,[],0⟩ t513 t768
theorem t512ok : t512.valid = true := by
  change (_ && t513.valid && t768.valid) = true
  rw [t513ok,t768ok]
  decide +kernel
def t0 : RowTree := .n ⟨711187363,2,[],0⟩ t1 t512
theorem t0ok : t0.valid = true := by
  change (_ && t1.valid && t512.valid) = true
  rw [t1ok,t512ok]
  decide +kernel
def pool (w : ℕ) := t0.seek w
theorem pool_valid (w : ℕ) : (pool w).valid = true := t0.seek_valid w t0ok
end SeventeenClass

-- @seventeen-stage {"module":"NearResults","imports":["NearLogic","Optimal"],"header":"import NearLogic\nimport Optimal\n","sha256":"9e5e5ba28ce174fdf34bfd24cc039e386494e48827f77013aa8ab7fd010f3d07"}
/-! Characterization of the prime supports in the first nonempty reciprocal dyadic band. -/
namespace SeventeenClass
open Finset PrimePrefix
def witness : List ℕ := [5, 7, 11, 19, 31, 37, 43, 47, 61, 127, 601, 751, 8191, 37591, 307711, 499711, 524287, 1048447, 1048573, 2096893, 6152191, 196870111, 2147477503, 2520768511, 6451039797247, 4292484804902911, 82663483199455231]
def Band (U : Finset ℕ) : Prop :=
  2^56*459*(∏p∈U,p) ≤ (2^56+1)*256*(∏p∈U,(p+1))

theorem prefixes_from_root (result : Closes 5 8 [3,3,3] (some witness)) {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p))
    (near : Band U) : Starts witness U := by
  apply result U
  obtain ⟨e,he⟩ := (SeventeenCore.ledger_iff _ _).mp budget
  have he' : (∏p∈U,(p+1)) ∣ 2^e*27*(∏p∈U,p) := by simpa only [Nat.mul_assoc] using he
  refine ⟨fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,?_,?_,?_,?_,⟨e,he'⟩,short,near⟩
  · intro q h
    have e : q=3 := by simpa using h
    exact e ▸ Nat.prime_three
  · intro q h hu
    have e : q=3 := by simpa using h
    have := (pr q hu).2.1
    omega
  · intro p h hu
    change p ∈ insert 3 ({17,23,137,547}:Finset ℕ) at h
    rcases Finset.mem_insert.mp h with eq|hm
    · have := (pr p hu).2.1; omega
    · exact (pr p hu).2.2 hm
  · intro q hq
    obtain ⟨hp,hgt,_⟩ := pr q hq
    have ne : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega


theorem contains_implies_band {U : Finset ℕ} (sub : witness.toFinset ⊆ U) : Band U := by
  let W := witness.toFinset
  have subset : W ⊆ U := sub
  have w : Band W := SeventeenCore.tight_window.2.2.2
  have dd := Finset.prod_sdiff (f:=fun p : ℕ => p) subset
  have dn := Finset.prod_sdiff (f:=fun p : ℕ => p+1) subset
  have step : (∏p∈U \ W,p) ≤ ∏p∈U \ W,(p+1) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  unfold Band at w ⊢
  simpa only [←dd,←dn,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (Nat.mul_le_mul w step)

theorem classified_at_56 (result : Closes 5 8 [3,3,3] (some witness)) {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) :
    (Band U ↔ Starts witness U) ∧ (Band U ↔ witness.toFinset ⊆ U) := by
  have start := prefixes_from_root result pr budget short
  exact ⟨⟨start,fun h => contains_implies_band h.subset⟩,
    ⟨fun h => (start h).subset,contains_implies_band⟩⟩

theorem minimum_at_56 (result : Closes 5 8 [3,3,3] (some witness)) {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) (hit : Band U) :
    27 ≤ U.card ∧ (U.card = 27 ↔ U = SeventeenCore.tightExample) := by
  have h := prefixes_from_root result pr budget short hit
  constructor
  · exact h.length_le
  constructor
  · intro hc
    exact (h.eq_of_length (by simpa only [hc] using (show witness.length = 27 by decide))).symm
  · rintro rfl
    exact SeventeenCore.tight_window.1

end SeventeenClass

-- @seventeen-stage {"module":"WitnessTail","imports":["Efficient","FasterReplay","NearResults"],"header":"import Efficient\nimport FasterReplay\nimport NearResults\n","sha256":"b7a6e11619139e7da70f2dd69047f4d9e6993122c70ee3df49c8344899ab4a4b"}
/-! The 57-bit band is empty even on extensions of the unique 56-bit core. -/
namespace WitnessTail
open Finset PrimePrefix SeventeenCore
def localRows : RowTree := (.n ⟨4292484804902911,12,[],0⟩ (.n ⟨2147477503,33,[281474171273214],1022516349927⟩ (.n ⟨2096893,43,[],91999⟩ (.n ⟨1,64,[4,12,28,124,508,32764,524287,2097148,8589934588,9223372036854775807],128517769810822996713703890411234626055662855111043⟩ .x .x) .x) (.n ⟨6451039797247,21,[825733094047614],782377057⟩ (.n ⟨2520768511,32,[5286434724380668],103486208777704938737781554957299⟩ .x .x) .x)) (.n ⟨82663483199455231,7,[],100584529⟩ (.n ⟨5285781845336323,11,[],497⟩ (.n ⟨4503030543698179,12,[9222206553493870590,36888826213975482367],64700793701⟩ .x .x) .x) (.n ⟨5413293667643308033,1,[],0⟩ .x .x)))
theorem local_rows_valid : localRows.valid = true := by decide +kernel
noncomputable def look (w : ℕ) := directSeek w localRows
theorem sound (w : ℕ) : (look w).valid = true := by
  rw [look,directSeek_eq]
  exact localRows.seek_valid _ local_rows_valid

def Excludes (N t : ℕ) (O : List ℕ) (xs : List ℕ) : Prop :=
  ∀ R, Starts xs R → Feasible R O N (17*O.prod) (2^t) → False

theorem back {N t p w i : ℕ} {O F xs : List ℕ} (sp : (w,F) ∈ splits O) (eq : p+1=2^i*w)
    (next : Excludes (p+1) (t+((p+1)/w).log2) (p::F.reverse) xs) :
    Excludes N t O (p::xs) := by
  intro R pref st
  cases pref with
  | cons hp least rest => exact next (R.erase p) rest (next_dyadic st hp least sp eq)

theorem stop27 : Excludes 82663483199455232 238 [82663483199455231,6451039797247,2147477503,2096893,2520768511,4292484804902911] [] := by
  have yes : fasterOrdered look (fun _ _ _ => false) 42 82663483199455232 238 [82663483199455231,6451039797247,2147477503,2096893,2520768511,4292484804902911] = true := by decide +kernel
  rw [fasterOrdered_eq] at yes
  have dead := efficient_sound look sound (fun _ _ _ => false) (by simp) 42 _ _ _ yes
  exact fun R _ st => dead R st
theorem stop26 : Excludes 4292484804902912 197 [4292484804902911,2520768511,2096893,37591,2147477503,6451039797247] [82663483199455231] :=
  back (w:=37591) (i:=41) (F:=[4292484804902911,2520768511,2096893,2147477503,6451039797247]) (by decide +kernel) (by decide +kernel) stop27
theorem stop25 : Excludes 6451039797248 164 [6451039797247,2147477503,37591,499711,2096893,2520768511] [4292484804902911,82663483199455231] :=
  back (w:=499711) (i:=33) (F:=[6451039797247,2147477503,37591,2096893,2520768511]) (by decide +kernel) (by decide +kernel) stop26
theorem stop24 : Excludes 2520768512 149 [2520768511,196870111,2096893,499711,37591,2147477503] [6451039797247,4292484804902911,82663483199455231] :=
  back (w:=196870111) (i:=15) (F:=[2520768511,2096893,499711,37591,2147477503]) (by decide +kernel) (by decide +kernel) stop25
theorem stop23 : Excludes 2147477504 136 [2147477503,307711,37591,499711,2096893,196870111] [2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=307711) (i:=13) (F:=[2147477503,37591,499711,2096893,196870111]) (by decide +kernel) (by decide +kernel) stop24
theorem stop22 : Excludes 196870112 125 [196870111,2096893,499711,37591,307711,1048573] [2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1048573) (i:=11) (F:=[196870111,2096893,499711,37591,307711]) (by decide +kernel) (by decide +kernel) stop23
theorem stop21 : Excludes 6152192 120 [6152191,1048573,307711,37591,499711,2096893] [196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=6152191) (i:=5) (F:=[1048573,307711,37591,499711,2096893]) (by decide +kernel) (by decide +kernel) stop22
theorem stop20 : Excludes 2096894 107 [2096893,499711,37591,751,307711,1048573] [6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=751) (i:=13) (F:=[2096893,499711,37591,307711,1048573]) (by decide +kernel) (by decide +kernel) stop21
theorem stop19 : Excludes 1048574 106 [1048573,307711,751,37591,499711,1048447] [2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1048447) (i:=1) (F:=[1048573,307711,751,37591,499711]) (by decide +kernel) (by decide +kernel) stop20
theorem stop18 : Excludes 1048448 105 [1048447,499711,37591,751,307711,524287] [1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=524287) (i:=1) (F:=[1048447,499711,37591,751,307711]) (by decide +kernel) (by decide +kernel) stop19
theorem stop17 : Excludes 524288 98 [524287,307711,8191,751,37591,499711] [1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=8191) (i:=7) (F:=[524287,307711,751,37591,499711]) (by decide +kernel) (by decide +kernel) stop18
theorem stop16 : Excludes 499712 79 [499711,37591,751,8191,307711] [524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1) (i:=19) (F:=[499711,37591,751,8191,307711]) (by decide +kernel) (by decide +kernel) stop17
theorem stop15 : Excludes 307712 66 [307711,8191,61,751,37591] [499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=61) (i:=13) (F:=[307711,8191,751,37591]) (by decide +kernel) (by decide +kernel) stop16
theorem stop14 : Excludes 37592 57 [37591,751,61,601,8191] [307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=601) (i:=9) (F:=[37591,751,61,8191]) (by decide +kernel) (by decide +kernel) stop15
theorem stop13 : Excludes 8192 54 [8191,601,61,37,127,751] [37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=4699) (i:=3) (F:=[8191,601,61,751]) (by decide +kernel) (by decide +kernel) stop14
theorem stop12 : Excludes 752 41 [751,127,37,61,601] [8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1) (i:=13) (F:=[751,127,37,61,601]) (by decide +kernel) (by decide +kernel) stop13
theorem stop11 : Excludes 602 37 [601,61,37,47,127] [751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=47) (i:=4) (F:=[601,61,37,127]) (by decide +kernel) (by decide +kernel) stop12
theorem stop10 : Excludes 128 36 [127,47,37,7,43,61] [601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=301) (i:=1) (F:=[127,47,37,61]) (by decide +kernel) (by decide +kernel) stop11
theorem stop9 : Excludes 62 29 [61,43,7,37,47] [127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1) (i:=7) (F:=[61,43,7,37,47]) (by decide +kernel) (by decide +kernel) stop10
theorem stop8 : Excludes 48 28 [47,37,7,31,43] [61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=31) (i:=1) (F:=[47,37,7,43]) (by decide +kernel) (by decide +kernel) stop9
theorem stop7 : Excludes 44 24 [43,31,3,7,37] [47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=3) (i:=4) (F:=[43,31,7,37]) (by decide +kernel) (by decide +kernel) stop8
theorem stop6 : Excludes 38 22 [37,7,3,11,31] [43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=11) (i:=2) (F:=[37,7,3,31]) (by decide +kernel) (by decide +kernel) stop7
theorem stop5 : Excludes 32 21 [31,11,3,7,19] [37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=19) (i:=1) (F:=[31,11,3,7]) (by decide +kernel) (by decide +kernel) stop6
theorem stop4 : Excludes 20 16 [19,7,3,11] [31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1) (i:=5) (F:=[19,7,3,11]) (by decide +kernel) (by decide +kernel) stop5
theorem stop3 : Excludes 12 14 [11,5,3,7] [19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=5) (i:=2) (F:=[11,3,7]) (by decide +kernel) (by decide +kernel) stop4
theorem stop2 : Excludes 8 12 [7,3,3,5] [11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=3) (i:=2) (F:=[7,3,5]) (by decide +kernel) (by decide +kernel) stop3
theorem stop1 : Excludes 6 9 [5,3,3] [7,11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=1) (i:=3) (F:=[5,3,3]) (by decide +kernel) (by decide +kernel) stop2
theorem stop0 : Excludes 5 8 [3,3,3] [5,7,11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] :=
  back (w:=3) (i:=1) (F:=[3,3]) (by decide +kernel) (by decide +kernel) stop1
theorem global_clear (classified : SeventeenClass.Closes 5 8 [3,3,3] (some SeventeenClass.witness))
    {U : Finset ℕ} (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) :
    (2^57+1)*256*(∏p∈U,(p+1)) < 2^57*459*(∏p∈U,p) := by
  by_contra! near
  let a := 256*(∏p∈U,(p+1))
  let b := 459*(∏p∈U,p)
  have hi : 2^57*b ≤ (2^57+1)*a := by simpa only [a,b,Nat.mul_assoc] using near
  have sub : a < b := short
  have w : 2^56*b ≤ (2^56+1)*a := by norm_num1 at hi ⊢; omega
  have low : SeventeenClass.Band U := by simpa only [SeventeenClass.Band,a,b,Nat.mul_assoc] using w
  have pref := SeventeenClass.prefixes_from_root classified pr budget short low
  apply stop0 U pref
  obtain ⟨e,he⟩ := (ledger_iff _ _).mp budget
  have he' : (∏p∈U,(p+1)) ∣ 2^e*27*(∏p∈U,p) := by simpa only [Nat.mul_assoc] using he
  refine ⟨fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,?_,?_,?_,?_,⟨e,he'⟩,short,near⟩
  · intro q h
    have e : q=3 := by simpa using h
    exact e ▸ Nat.prime_three
  · intro q h hu
    have e : q=3 := by simpa using h
    have := (pr q hu).2.1
    omega
  · intro p h hu
    change p ∈ insert 3 ({17,23,137,547}:Finset ℕ) at h
    rcases Finset.mem_insert.mp h with eq|hm
    · have := (pr p hu).2.1; omega
    · exact (pr p hu).2.2 hm
  · intro q hq
    obtain ⟨hp,hgt,_⟩ := pr q hq
    have ne : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega

end WitnessTail

-- @seventeen-stage {"module":"MarkerBase","imports":["NearPool","NearReplay"],"header":"import NearPool\nimport NearReplay\n","sha256":"9051be72f5f58ed632a5dc682da877c4948c4bf8e0f5e4253ccc82cd69bfedb7"}
/-! A subtree certificate either reaches the complete ordered witness or rules out the 56-bit band. -/
namespace SeventeenClass
open PrimePrefix
structure MarkerSeal where
  N : ℕ
  t : ℕ
  O : List ℕ
  z : Option (List ℕ)
  proof : Closes N t O z

def markerCache (cs : List MarkerSeal) (N t : ℕ) (O : List ℕ) (z : Option (List ℕ)) : Bool :=
  (z == some []) || cs.any (fun b => b.N == N && b.t == t && b.O == O && b.z == z)

theorem markerCache_sound (cs : List MarkerSeal) (N t : ℕ) (O : List ℕ) (z : Option (List ℕ)) :
    markerCache cs N t O z = true → Closes N t O z := by
  intro ok
  simp only [markerCache,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with rfl|hp
  · exact fun R _ => Starts.nil R
  · obtain ⟨b,_,hb⟩ := List.any_eq_true.mp hp
    simp only [Bool.and_eq_true,beq_iff_eq] at hb
    obtain ⟨⟨⟨hn,ht⟩,ho⟩,hz⟩ := hb
    simpa only [←hn,←ht,←ho,←hz] using b.proof

noncomputable def replayPool (w : ℕ) := directSeek w t0
theorem replayPool_valid (w : ℕ) : (replayPool w).valid = true := by
  unfold replayPool
  rw [directSeek_eq]
  exact pool_valid w

theorem certifyMarker {N t : ℕ} {O : List ℕ} {z : Option (List ℕ)} (cs : List MarkerSeal)
    (yes : checkMarked replayPool (markerCache cs) 42 N t O z = true) : Closes N t O z := by
  rw [checkMarked_eq] at yes
  exact prefix_sound replayPool replayPool_valid (markerCache cs) (markerCache_sound cs) 42 N t O z yes

def saveMarker {N t : ℕ} {O : List ℕ} {z : Option (List ℕ)} (proof : Closes N t O z) : MarkerSeal :=
  ⟨N,t,O,z,proof⟩
end SeventeenClass

-- @seventeen-stage {"module":"Marker0","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"ea76e902abdf4db4cd4b809ac128f376d32407b36e6d2743b2947e7663d87872"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment0 : Closes 16382 67 [16381, 487, 223, 73, 43, 127, 12241] none := certifyMarker [] (by decide +kernel)
def gate0 := saveMarker segment0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment1 : Closes 131072 89 [131071, 15583, 8191, 223, 73, 43, 127, 24481] none := certifyMarker [] (by decide +kernel)
def gate1 := saveMarker segment1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment3 : Closes 131072 90 [131071, 9343, 127, 43, 223, 487, 8191, 12241] none := certifyMarker [] (by decide +kernel)
def gate3 := saveMarker segment3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment5 : Closes 131072 89 [131071, 6121, 487, 223, 73, 127, 5503, 8191] none := certifyMarker [] (by decide +kernel)
def gate5 := saveMarker segment5
end SeventeenClass

-- @seventeen-stage {"module":"Marker1","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"8989eee6aaceeb27904680bb321898177250d07573ad489c52d805647dfafb46"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment7 : Closes 18542 72 [18541, 8191, 1531, 43, 1783, 15583] none := certifyMarker [] (by decide +kernel)
def gate7 := saveMarker segment7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment9 : Closes 9344 73 [9343, 1783, 487, 43, 127, 1531, 8191] none := certifyMarker [] (by decide +kernel)
def gate9 := saveMarker segment9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment11 : Closes 8192 55 [8191, 257, 127, 73, 223, 487] none := certifyMarker [] (by decide +kernel)
def gate11 := saveMarker segment11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment12 : Closes 149504 100 [149503, 15607, 5503, 223, 127, 191, 8191, 131071] none := certifyMarker [] (by decide +kernel)
def gate12 := saveMarker segment12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment15 : Closes 8192 67 [8191, 1783, 191, 73, 61, 127, 5503] none := certifyMarker [] (by decide +kernel)
def gate15 := saveMarker segment15
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment17 : Closes 16382 73 [16381, 7933, 73, 47, 127, 1783, 5503] none := certifyMarker [] (by decide +kernel)
def gate17 := saveMarker segment17
end SeventeenClass

-- @seventeen-stage {"module":"Marker2","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"1cd703c6001eff5c8480140f7d99ae9feb5b37c5e0123c1ebd4867c178504e55"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment19 : Closes 131072 80 [131071, 127, 47, 43, 73, 223, 7927, 16381] none := certifyMarker [] (by decide +kernel)
def gate19 := saveMarker segment19
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment21 : Closes 524288 113 [524287, 131071, 5503, 223, 47, 127, 991, 8191, 149503] none := certifyMarker [] (by decide +kernel)
def gate21 := saveMarker segment21
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment23 : Closes 854 41 [853, 127, 37, 43, 751] none := certifyMarker [] (by decide +kernel)
def gate23 := saveMarker segment23
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment24 : Closes 131072 74 [131071, 8191, 601, 61, 751, 37591] none := certifyMarker [] (by decide +kernel)
def gate24 := saveMarker segment24
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment29 : Closes 16382 57 [16381, 823, 127, 47, 11, 61, 157] none := certifyMarker [] (by decide +kernel)
def gate29 := saveMarker segment29
end SeventeenClass

-- @seventeen-stage {"module":"Marker3","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"9c88f947711cc315efd70356b1c64d9d62cd6bc44373732a9e33812d55b03fc9"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment31 : Closes 752 44 [751, 127, 11, 61, 103, 157] none := certifyMarker [] (by decide +kernel)
def gate31 := saveMarker segment31
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment33 : Closes 15608 73 [15607, 8191, 1117, 127, 2503, 12241] none := certifyMarker [] (by decide +kernel)
def gate33 := saveMarker segment33
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment34 : Closes 1048574 106 [1048573, 524221, 131071, 6121, 43, 13, 127, 313, 487] none := certifyMarker [] (by decide +kernel)
def gate34 := saveMarker segment34
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment35 : Closes 4194272 117 [4194271, 524287, 487, 313, 127, 13, 43, 524221, 783487] none := certifyMarker [] (by decide +kernel)
def gate35 := saveMarker segment35
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment40 : Closes 20024 67 [20023, 487, 127, 13, 43, 1531, 8191] none := certifyMarker [] (by decide +kernel)
def gate40 := saveMarker segment40
end SeventeenClass

-- @seventeen-stage {"module":"Marker4","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"221900a944f783fd8cdcb1d1a4b6d8e989f1b5601756cbedde2a9729cda55ceb"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment42 : Closes 263072 78 [263071, 1951, 127, 1663, 8191, 20023] none := certifyMarker [] (by decide +kernel)
def gate42 := saveMarker segment42
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment44 : Closes 9932 60 [9931, 2503, 127, 61, 43, 8191] none := certifyMarker [] (by decide +kernel)
def gate44 := saveMarker segment44
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment45 : Closes 1073733344 136 [1073733343, 1048573, 2503, 61, 13, 5503, 1048447, 397425151] none := certifyMarker [] (by decide +kernel)
def gate45 := saveMarker segment45
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment48 : Closes 572312 108 [572311, 388111, 8191, 2503, 61, 131071, 524287] none := certifyMarker [] (by decide +kernel)
def gate48 := saveMarker segment48
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment50 : Closes 63963008 133 [63963007, 131071, 5503, 13, 2503, 388111, 524287, 2096893] none := certifyMarker [] (by decide +kernel)
def gate50 := saveMarker segment50
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment53 : Closes 1397762 108 [1397761, 131071, 13, 61, 191, 2503, 262111, 1048573] none := certifyMarker [] (by decide +kernel)
def gate53 := saveMarker segment53
end SeventeenClass

-- @seventeen-stage {"module":"Marker5","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"f688145fb21e1a23e70b1ce5a3c3978e24ffbaec3ccff0d910f80c5988305bbb"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment55 : Closes 16777184 117 [16777183, 2503, 191, 127, 61, 13, 5503, 524221, 4194271] none := certifyMarker [] (by decide +kernel)
def gate55 := saveMarker segment55
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment61 : Closes 524288 104 [524287, 131071, 16381, 1951, 13, 107671, 388111] none := certifyMarker [] (by decide +kernel)
def gate61 := saveMarker segment61
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment62 : Closes 1048574 115 [1048573, 131071, 313, 43, 13, 262111, 499423, 776221] none := certifyMarker [] (by decide +kernel)
def gate62 := saveMarker segment62
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment65 : Closes 107672 66 [107671, 8191, 13, 127, 191, 15607] none := certifyMarker [] (by decide +kernel)
def gate65 := saveMarker segment65
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment68 : Closes 3062 47 [3061, 823, 43, 157, 487] none := certifyMarker [] (by decide +kernel)
def gate68 := saveMarker segment68
end SeventeenClass

-- @seventeen-stage {"module":"Marker6","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"295c47dc5d83bfc143a0d3adbc811d969ffba17954721d72b66eb40e81e2e75c"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment69 : Closes 131072 92 [131071, 20023, 8191, 43, 823, 15583, 24571] none := certifyMarker [] (by decide +kernel)
def gate69 := saveMarker segment69
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment71 : Closes 13184 64 [13183, 8191, 43, 61, 313, 12241] none := certifyMarker [] (by decide +kernel)
def gate71 := saveMarker segment71
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment72 : Closes 6122 50 [6121, 61, 103, 313, 5503] none := certifyMarker [] (by decide +kernel)
def gate72 := saveMarker segment72
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment73 : Closes 8192 64 [8191, 2503, 61, 103, 1531, 5503] none := certifyMarker [] (by decide +kernel)
def gate73 := saveMarker segment73
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment74 : Closes 131072 75 [131071, 3061, 103, 61, 43, 2503, 8191] none := certifyMarker [] (by decide +kernel)
def gate74 := saveMarker segment74
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment75 : Closes 131072 90 [131071, 8191, 1951, 103, 1531, 5503, 40063] none := certifyMarker [] (by decide +kernel)
def gate75 := saveMarker segment75
end SeventeenClass

-- @seventeen-stage {"module":"Marker7","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"09541cdaa2ebef2ada5dfe9d7626aec1e5d9d1cc9e10b4d79c30d2fd5ef03027"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment77 : Closes 8192 46 [8191, 257, 103, 61, 313] none := certifyMarker [] (by decide +kernel)
def gate77 := saveMarker segment77
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment79 : Closes 524288 110 [524287, 16381, 12241, 823, 127, 79, 43, 15607, 131071] none := certifyMarker [] (by decide +kernel)
def gate79 := saveMarker segment79
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment80 : Closes 499424 96 [499423, 16381, 12241, 823, 127, 79, 43, 131071] none := certifyMarker [] (by decide +kernel)
def gate80 := saveMarker segment80
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment83 : Closes 524288 108 [524287, 131071, 12241, 5503, 823, 127, 79, 499423] none := certifyMarker [] (by decide +kernel)
def gate83 := saveMarker segment83
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment85 : Closes 1048448 125 [1048447, 131071, 13183, 5503, 61, 127, 631, 97927, 524287] none := certifyMarker [] (by decide +kernel)
def gate85 := saveMarker segment85
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment88 : Closes 131072 100 [131071, 16381, 631, 127, 103, 5503, 15607, 48991] none := certifyMarker [] (by decide +kernel)
def gate88 := saveMarker segment88
end SeventeenClass

-- @seventeen-stage {"module":"Marker8","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"c3d5ee9914c57b1b7e086dd2526ce12c98d35a99e5d0561a94bd9469cc006dd5"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment89 : Closes 524288 131 [524287, 499423, 131071, 13183, 5503, 1531, 127, 631, 524221] none := certifyMarker [] (by decide +kernel)
def gate89 := saveMarker segment89
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment90 : Closes 195968 108 [195967, 15607, 8191, 631, 127, 5503, 13183, 131071] none := certifyMarker [] (by decide +kernel)
def gate90 := saveMarker segment90
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment92 : Closes 524288 104 [524287, 8191, 1951, 631, 127, 43, 103, 3061, 131071] none := certifyMarker [] (by decide +kernel)
def gate92 := saveMarker segment92
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment93 : Closes 210944 96 [210943, 8191, 1951, 631, 127, 43, 3061, 131071] none := certifyMarker [] (by decide +kernel)
def gate93 := saveMarker segment93
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment95 : Closes 8192 69 [8191, 1531, 103, 79, 127, 487, 5503] none := certifyMarker [] (by decide +kernel)
def gate95 := saveMarker segment95
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment96 : Closes 3062 50 [3061, 487, 127, 79, 43, 103] none := certifyMarker [] (by decide +kernel)
def gate96 := saveMarker segment96
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment98 : Closes 8192 59 [8191, 823, 127, 79, 257, 1951] none := certifyMarker [] (by decide +kernel)
def gate98 := saveMarker segment98
end SeventeenClass

-- @seventeen-stage {"module":"Marker9","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"ac12428f30cd8aceb95e590f0526951b4ead9bd95dc49e6b3aeb32e306390eec"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment99 : Closes 1952 48 [1951, 127, 79, 43, 103, 191] none := certifyMarker [] (by decide +kernel)
def gate99 := saveMarker segment99
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment101 : Closes 524288 95 [524287, 16381, 5503, 127, 61, 59, 823, 131071] none := certifyMarker [] (by decide +kernel)
def gate101 := saveMarker segment101
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment102 : Closes 262112 81 [262111, 7933, 127, 47, 13, 5503, 160183] none := certifyMarker [] (by decide +kernel)
def gate102 := saveMarker segment102
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment103 : Closes 524288 114 [524287, 131071, 5503, 13, 47, 127, 7933, 20023, 262111] none := certifyMarker [] (by decide +kernel)
def gate103 := saveMarker segment103
end SeventeenClass

-- @seventeen-stage {"module":"Marker10","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"f29d0ad8c15357faea194b79b9b5b4e6330e6813a6baf676411980694e88c320"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment104 : Closes 524288 115 [524287, 20023, 7933, 127, 47, 13, 5503, 131071, 524221] none := certifyMarker [] (by decide +kernel)
def gate104 := saveMarker segment104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment106 : Closes 524288 112 [524287, 131071, 8191, 5503, 13, 47, 127, 7933, 160183] none := certifyMarker [] (by decide +kernel)
def gate106 := saveMarker segment106
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment110 : Closes 524288 108 [524287, 131071, 3967, 2503, 43, 47, 52813, 262111] none := certifyMarker [] (by decide +kernel)
def gate110 := saveMarker segment110
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment114 : Closes 40064 74 [40063, 7933, 1663, 43, 47, 127, 8191] none := certifyMarker [] (by decide +kernel)
def gate114 := saveMarker segment114
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment115 : Closes 253952 92 [253951, 8191, 1663, 43, 47, 127, 2503, 131071] none := certifyMarker [] (by decide +kernel)
def gate115 := saveMarker segment115
end SeventeenClass

-- @seventeen-stage {"module":"Marker11","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"1d0dbb2676626b18acc888b04fbe4b908967d7c5066c4628dc6d85b9fbcffffb"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment116 : Closes 131072 90 [131071, 8191, 1663, 43, 47, 127, 2503, 63487] none := certifyMarker [] (by decide +kernel)
def gate116 := saveMarker segment116
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment119 : Closes 318008 77 [318007, 8191, 47, 13, 43, 991, 131071] none := certifyMarker [] (by decide +kernel)
def gate119 := saveMarker segment119
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment120 : Closes 524288 98 [524287, 131071, 991, 43, 13, 47, 127, 313, 262111] none := certifyMarker [] (by decide +kernel)
def gate120 := saveMarker segment120
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment121 : Closes 770048 113 [770047, 524221, 131071, 991, 43, 13, 127, 313, 524287] none := certifyMarker [] (by decide +kernel)
def gate121 := saveMarker segment121
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment125 : Closes 131072 64 [131071, 43, 13, 47, 127, 313, 7927] none := certifyMarker [] (by decide +kernel)
def gate125 := saveMarker segment125
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment126 : Closes 524288 92 [524287, 131071, 127, 79, 43, 47, 991, 210943] none := certifyMarker [] (by decide +kernel)
def gate126 := saveMarker segment126
end SeventeenClass

-- @seventeen-stage {"module":"Marker12","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"37d802f620b476d79467954b0801750ebf5ca11bae8043da9aab87a49f7504b9"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment129 : Closes 752 37 [751, 103, 5, 43, 487] none := certifyMarker [] (by decide +kernel)
def gate129 := saveMarker segment129
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment130 : Closes 4194272 107 [4194271, 6007, 43, 13, 79, 16381, 499423, 1048573] none := certifyMarker [] (by decide +kernel)
def gate130 := saveMarker segment130
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment132 : Closes 8192 47 [8191, 79, 47, 13, 43, 487] none := certifyMarker [] (by decide +kernel)
def gate132 := saveMarker segment132
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment135 : Closes 8192 61 [8191, 5503, 127, 29, 103, 7933] none := certifyMarker [] (by decide +kernel)
def gate135 := saveMarker segment135
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment137 : Closes 48 23 [47, 19, 13, 43] none := certifyMarker [] (by decide +kernel)
def gate137 := saveMarker segment137
end SeventeenClass

-- @seventeen-stage {"module":"Marker13","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"6ef5c5896d3307bc5959b9616b2c01d286444ffeeddcdf1a23a30466136b23cb"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment138 : Closes 38 18 [37, 13, 3, 11] none := certifyMarker [] (by decide +kernel)
def gate138 := saveMarker segment138
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment139 : Closes 8192 55 [8191, 823, 151, 11, 191, 991] none := certifyMarker [] (by decide +kernel)
def gate139 := saveMarker segment139
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment140 : Closes 131072 86 [131071, 7927, 19, 11, 127, 823, 8191, 24481] none := certifyMarker [] (by decide +kernel)
def gate140 := saveMarker segment140
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment141 : Closes 8192 68 [8191, 1213, 103, 11, 127, 1531, 7933] none := certifyMarker [] (by decide +kernel)
def gate141 := saveMarker segment141
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment142 : Closes 131072 68 [131071, 1213, 103, 11, 31, 127, 24481] none := certifyMarker [] (by decide +kernel)
def gate142 := saveMarker segment142
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment144 : Closes 262112 67 [262111, 6121, 127, 31, 11, 103, 1213] none := certifyMarker [] (by decide +kernel)
def gate144 := saveMarker segment144
end SeventeenClass

-- @seventeen-stage {"module":"Marker14","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"fefa58c433113ac7a187e10cd02149520c701e22b280f0aa466553886256d7af"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment145 : Closes 253952 75 [253951, 6121, 127, 11, 103, 1213, 8191] none := certifyMarker [] (by decide +kernel)
def gate145 := saveMarker segment145
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment146 : Closes 210944 73 [210943, 6121, 127, 31, 11, 1213, 8191] none := certifyMarker [] (by decide +kernel)
def gate146 := saveMarker segment146
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment147 : Closes 4194272 99 [4194271, 127, 31, 11, 103, 1213, 783487, 2096893] none := certifyMarker [] (by decide +kernel)
def gate147 := saveMarker segment147
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment148 : Closes 12535808 110 [12535807, 8191, 1213, 103, 11, 31, 127, 131071, 1048573] none := certifyMarker [] (by decide +kernel)
def gate148 := saveMarker segment148
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment150 : Closes 12535808 116 [12535807, 524287, 1213, 103, 11, 31, 127, 131071, 1048447] none := certifyMarker [] (by decide +kernel)
def gate150 := saveMarker segment150
end SeventeenClass

-- @seventeen-stage {"module":"Marker15","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"7b30d2436cc822152eb4dda40fd83911a6814d689d972f89dfe7ed94714e0d63"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment155 : Closes 262112 88 [262111, 1213, 127, 11, 103, 383, 7927, 131071] none := certifyMarker [] (by decide +kernel)
def gate155 := saveMarker segment155
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment156 : Closes 210944 94 [210943, 8191, 1213, 127, 11, 383, 7927, 131071] none := certifyMarker [] (by decide +kernel)
def gate156 := saveMarker segment156
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment157 : Closes 98048 74 [98047, 7927, 103, 11, 127, 1213, 8191] none := certifyMarker [] (by decide +kernel)
def gate157 := saveMarker segment157
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment159 : Closes 48992 72 [48991, 8191, 823, 11, 31, 127, 19423] none := certifyMarker [] (by decide +kernel)
def gate159 := saveMarker segment159
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment161 : Closes 8192 60 [8191, 1051, 19, 127, 823, 3967] none := certifyMarker [] (by decide +kernel)
def gate161 := saveMarker segment161
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment163 : Closes 1532 39 [1531, 571, 61, 607] none := certifyMarker [] (by decide +kernel)
def gate163 := saveMarker segment163
end SeventeenClass

-- @seventeen-stage {"module":"Marker16","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"bb9633fd9b953659a81bfa857c1d74955f5f9ad5528687c308735a152337d920"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment164 : Closes 19424 48 [19423, 487, 11, 13, 12241] none := certifyMarker [] (by decide +kernel)
def gate164 := saveMarker segment164
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment168 : Closes 131072 77 [131071, 15607, 13, 607, 8191, 67231] none := certifyMarker [] (by decide +kernel)
def gate168 := saveMarker segment168
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment170 : Closes 262112 59 [262111, 1663, 191, 11, 61, 607] none := certifyMarker [] (by decide +kernel)
def gate170 := saveMarker segment170
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment172 : Closes 4832 36 [4831, 13, 3, 11, 1951] none := certifyMarker [] (by decide +kernel)
def gate172 := saveMarker segment172
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment173 : Closes 8192 47 [8191, 1951, 11, 13, 3623] none := certifyMarker [] (by decide +kernel)
def gate173 := saveMarker segment173
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment174 : Closes 1664 33 [1663, 61, 11, 3, 151] none := certifyMarker [] (by decide +kernel)
def gate174 := saveMarker segment174
end SeventeenClass

-- @seventeen-stage {"module":"Marker17","imports":["MarkerBase"],"header":"import MarkerBase\n","sha256":"1de72a8855b673a7ce499ec43fc0c9036fb7f51107b8536efdfa2c57c57dcaea"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment177 : Closes 19424 50 [19423, 1033, 13, 31, 8191] none := certifyMarker [] (by decide +kernel)
def gate177 := saveMarker segment177
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment178 : Closes 992 36 [991, 47, 11, 13, 607] none := certifyMarker [] (by decide +kernel)
def gate178 := saveMarker segment178
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment181 : Closes 3968 31 [3967, 13, 3, 19, 43] none := certifyMarker [] (by decide +kernel)
def gate181 := saveMarker segment181
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment182 : Closes 8192 48 [8191, 2063, 13, 19, 3967] none := certifyMarker [] (by decide +kernel)
def gate182 := saveMarker segment182
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment183 : Closes 524288 98 [524287, 131071, 5503, 13, 1823, 8191, 253951] none := certifyMarker [] (by decide +kernel)
def gate183 := saveMarker segment183
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment185 : Closes 1664 31 [1663, 31, 3, 19, 43] none := certifyMarker [] (by decide +kernel)
def gate185 := saveMarker segment185
end SeventeenClass

-- @seventeen-stage {"module":"Marker18","imports":["MarkerBase","Marker0","Marker1"],"header":"import MarkerBase\nimport Marker0\nimport Marker1\n","sha256":"c2dae88fcd153393e39d57899f61468177b0fa0ad32cde8431a7433024614668"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment2 : Closes 15584 71 [15583, 8191, 223, 73, 43, 127, 12241] none := certifyMarker [gate1] (by decide +kernel)
def gate2 := saveMarker segment2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment6 : Closes 5504 58 [5503, 127, 73, 223, 487, 3061] none := certifyMarker [gate5] (by decide +kernel)
def gate6 := saveMarker segment6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment8 : Closes 15584 71 [15583, 1783, 73, 43, 127, 1531, 8191] none := certifyMarker [gate7] (by decide +kernel)
def gate8 := saveMarker segment8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment13 : Closes 131072 89 [131071, 8191, 191, 73, 127, 223, 5503, 15607] none := certifyMarker [gate12] (by decide +kernel)
def gate13 := saveMarker segment13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment18 : Closes 3968 51 [3967, 73, 43, 47, 127, 1783] none := certifyMarker [gate17] (by decide +kernel)
def gate18 := saveMarker segment18
end SeventeenClass

-- @seventeen-stage {"module":"Marker19","imports":["MarkerBase","Marker2","Marker3","Marker4"],"header":"import MarkerBase\nimport Marker2\nimport Marker3\nimport Marker4\n","sha256":"e18d182906f0ca4a0c7c238075361ff4e83b0d3368faa11c8e6f7936327765db"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment20 : Closes 8192 62 [8191, 127, 47, 43, 73, 223, 7927] none := certifyMarker [gate19] (by decide +kernel)
def gate20 := saveMarker segment20
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment22 : Closes 8192 66 [8191, 991, 127, 47, 73, 223, 5503] none := certifyMarker [gate21] (by decide +kernel)
def gate22 := saveMarker segment22
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment25 : Closes 752 41 [751, 127, 37, 61, 601] (some [8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231]) := certifyMarker [gate24] (by decide +kernel)
def gate25 := saveMarker segment25
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment30 : Closes 8192 56 [8191, 157, 61, 11, 47, 127, 823] none := certifyMarker [gate29] (by decide +kernel)
def gate30 := saveMarker segment30
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment36 : Closes 524222 86 [524221, 131071, 6121, 43, 13, 127, 313, 487] none := certifyMarker [gate34,gate35] (by decide +kernel)
def gate36 := saveMarker segment36
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment43 : Closes 20024 73 [20023, 8191, 1663, 127, 1951, 8221] none := certifyMarker [gate42] (by decide +kernel)
def gate43 := saveMarker segment43
end SeventeenClass

-- @seventeen-stage {"module":"Marker20","imports":["MarkerBase","Marker4","Marker5","Marker6"],"header":"import MarkerBase\nimport Marker4\nimport Marker5\nimport Marker6\n","sha256":"e774f05cfca3d38e1a40888827611eca6938fa322c33336dcd5dcb587fefc608"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment46 : Closes 33554168 122 [33554167, 1048573, 776221, 2503, 61, 13, 5503, 1048447] none := certifyMarker [gate45] (by decide +kernel)
def gate46 := saveMarker segment46
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment51 : Closes 1048448 125 [1048447, 499711, 131071, 5503, 13, 2503, 388111, 524287] none := certifyMarker [gate50] (by decide +kernel)
def gate51 := saveMarker segment51
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment54 : Closes 524288 106 [524287, 131071, 5503, 13, 61, 127, 191, 2503, 262111] none := certifyMarker [gate53] (by decide +kernel)
def gate54 := saveMarker segment54
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment56 : Closes 4194272 112 [4194271, 524221, 5503, 13, 61, 127, 191, 2503, 524287] none := certifyMarker [gate55] (by decide +kernel)
def gate56 := saveMarker segment56
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment63 : Closes 388112 89 [388111, 131071, 313, 43, 13, 15607, 262111] none := certifyMarker [gate62] (by decide +kernel)
def gate63 := saveMarker segment63
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment70 : Closes 2504 41 [2503, 487, 43, 3, 823] none := certifyMarker [gate69] (by decide +kernel)
def gate70 := saveMarker segment70
end SeventeenClass

-- @seventeen-stage {"module":"Marker21","imports":["MarkerBase","Marker6","Marker7","Marker8"],"header":"import MarkerBase\nimport Marker6\nimport Marker7\nimport Marker8\n","sha256":"ae5472e93e1b837ec184af1730792bf62e4288aa4a780e26d6b7c7d5c9a552b2"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment76 : Closes 1532 41 [1531, 313, 103, 61, 43] none := certifyMarker [gate71,gate72,gate73,gate74,gate75] (by decide +kernel)
def gate76 := saveMarker segment76
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment81 : Closes 16382 74 [16381, 12241, 823, 127, 79, 43, 15607] none := certifyMarker [gate79,gate80] (by decide +kernel)
def gate81 := saveMarker segment81
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment84 : Closes 15608 67 [15607, 79, 127, 823, 5503, 12241] none := certifyMarker [gate83] (by decide +kernel)
def gate84 := saveMarker segment84
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment86 : Closes 13184 79 [13183, 8191, 5503, 61, 127, 631, 12241] none := certifyMarker [gate85] (by decide +kernel)
def gate86 := saveMarker segment86
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment91 : Closes 13184 81 [13183, 5503, 1531, 127, 631, 1951, 8191] none := certifyMarker [gate89,gate90] (by decide +kernel)
def gate91 := saveMarker segment91
end SeventeenClass

-- @seventeen-stage {"module":"Marker22","imports":["MarkerBase","Marker9","Marker10","Marker11"],"header":"import MarkerBase\nimport Marker9\nimport Marker10\nimport Marker11\n","sha256":"cd9b7599b1705537e930e04a88c3354f212b167bd3ec491d2c3a2a8e5746f6db"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment105 : Closes 262112 95 [262111, 20023, 7933, 127, 47, 13, 5503, 131071] none := certifyMarker [gate103,gate104] (by decide +kernel)
def gate105 := saveMarker segment105
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment107 : Closes 160184 93 [160183, 7933, 127, 47, 13, 5503, 8191, 131071] none := certifyMarker [gate106] (by decide +kernel)
def gate107 := saveMarker segment107
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment111 : Closes 8192 63 [8191, 3301, 47, 43, 2503, 3967] none := certifyMarker [gate110] (by decide +kernel)
def gate111 := saveMarker segment111
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment117 : Closes 8192 62 [8191, 1663, 43, 31, 47, 127, 2503] none := certifyMarker [gate115,gate116] (by decide +kernel)
def gate117 := saveMarker segment117
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment122 : Closes 524288 99 [524287, 313, 127, 47, 13, 43, 991, 131071, 524221] none := certifyMarker [gate121] (by decide +kernel)
def gate122 := saveMarker segment122
end SeventeenClass

-- @seventeen-stage {"module":"Marker23","imports":["MarkerBase","Marker11","Marker12","Marker13","Marker14"],"header":"import MarkerBase\nimport Marker11\nimport Marker12\nimport Marker13\nimport Marker14\n","sha256":"b7237dd74b4ae9a61c83de1310503fb981f829833d7d69e53415b191f79a2e74"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment127 : Closes 131072 62 [131071, 127, 79, 43, 47, 103, 991] none := certifyMarker [gate126] (by decide +kernel)
def gate127 := saveMarker segment127
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment131 : Closes 752 35 [751, 61, 43, 13, 79] none := certifyMarker [gate130] (by decide +kernel)
def gate131 := saveMarker segment131
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment136 : Closes 104 26 [103, 31, 29, 43] none := certifyMarker [gate135] (by decide +kernel)
def gate136 := saveMarker segment136
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment143 : Closes 12242 50 [12241, 1213, 103, 11, 31, 127] none := certifyMarker [gate142] (by decide +kernel)
def gate143 := saveMarker segment143
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment149 : Closes 1048574 99 [1048573, 131071, 6121, 127, 31, 11, 103, 1213, 8191] none := certifyMarker [gate148] (by decide +kernel)
def gate149 := saveMarker segment149
end SeventeenClass

-- @seventeen-stage {"module":"Marker24","imports":["MarkerBase","Marker14","Marker15","Marker16"],"header":"import MarkerBase\nimport Marker14\nimport Marker15\nimport Marker16\n","sha256":"f15b1db913c4d3012a63d127e5c405b45eb3df5cd55ea43047359934c3cae7cc"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment151 : Closes 1048448 105 [1048447, 131071, 6121, 127, 31, 11, 103, 1213, 524287] none := certifyMarker [gate150] (by decide +kernel)
def gate151 := saveMarker segment151
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment158 : Closes 1214 50 [1213, 127, 11, 103, 383, 991] none := certifyMarker [gate155,gate156,gate157] (by decide +kernel)
def gate158 := saveMarker segment158
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment165 : Closes 6122 42 [6121, 487, 11, 13, 607] none := certifyMarker [gate164] (by decide +kernel)
def gate165 := saveMarker segment165
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment169 : Closes 8192 52 [8191, 607, 11, 13, 191, 1951] none := certifyMarker [gate168] (by decide +kernel)
def gate169 := saveMarker segment169
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment171 : Closes 8192 54 [8191, 607, 61, 11, 191, 1663] none := certifyMarker [gate170] (by decide +kernel)
def gate171 := saveMarker segment171
end SeventeenClass

-- @seventeen-stage {"module":"Marker25","imports":["MarkerBase","Marker16","Marker17"],"header":"import MarkerBase\nimport Marker16\nimport Marker17\n","sha256":"caaa88a729eaa80028f0d024be16ba42f5c1623bdc758ddcdf2e40b129df1cd7"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment175 : Closes 152 26 [151, 13, 3, 11, 61] none := certifyMarker [gate172,gate173,gate174] (by decide +kernel)
def gate175 := saveMarker segment175
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment179 : Closes 608 31 [607, 31, 13, 11, 47] none := certifyMarker [gate177,gate178] (by decide +kernel)
def gate179 := saveMarker segment179
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment184 : Closes 131072 66 [131071, 5503, 13, 31, 1823, 8191] none := certifyMarker [gate183] (by decide +kernel)
def gate184 := saveMarker segment184
end SeventeenClass

-- @seventeen-stage {"module":"Marker26","imports":["MarkerBase","Marker0","Marker1","Marker2","Marker3","Marker18","Marker19"],"header":"import MarkerBase\nimport Marker0\nimport Marker1\nimport Marker2\nimport Marker3\nimport Marker18\nimport Marker19\n","sha256":"d7960b7b8d1cd905944989ee7904e189295e5a2a84b286c5badef13c42c7d8d0"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment4 : Closes 8192 65 [8191, 487, 223, 73, 43, 127, 6121] none := certifyMarker [gate0,gate2,gate3] (by decide +kernel)
def gate4 := saveMarker segment4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment10 : Closes 1784 53 [1783, 487, 73, 43, 127, 1531] none := certifyMarker [gate8,gate9] (by decide +kernel)
def gate10 := saveMarker segment10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment14 : Closes 8192 69 [8191, 1951, 191, 73, 127, 223, 5503] none := certifyMarker [gate13] (by decide +kernel)
def gate14 := saveMarker segment14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment26 : Closes 128 36 [127, 47, 37, 7, 43, 61] (some [601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231]) := certifyMarker [gate23,gate25] (by decide +kernel)
def gate26 := saveMarker segment26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment32 : Closes 158 40 [157, 103, 61, 11, 47, 127] none := certifyMarker [gate30,gate31] (by decide +kernel)
def gate32 := saveMarker segment32
end SeventeenClass

-- @seventeen-stage {"module":"Marker27","imports":["MarkerBase","Marker5","Marker7","Marker19","Marker20","Marker21"],"header":"import MarkerBase\nimport Marker5\nimport Marker7\nimport Marker19\nimport Marker20\nimport Marker21\n","sha256":"63607d9fc0471f4b422846e37edc1bea733dfffd0aa83bbb28ebc42e4cdc76af"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment37 : Closes 262112 85 [262111, 487, 313, 127, 13, 43, 6121, 131071] none := certifyMarker [gate36] (by decide +kernel)
def gate37 := saveMarker segment37
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment47 : Closes 1048574 114 [1048573, 776221, 2503, 61, 13, 5503, 131071, 1048447] none := certifyMarker [gate46] (by decide +kernel)
def gate47 := saveMarker segment47
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment52 : Closes 524288 118 [524287, 388111, 8191, 2503, 13, 5503, 131071, 499711] none := certifyMarker [gate51] (by decide +kernel)
def gate52 := saveMarker segment52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment57 : Closes 524222 88 [524221, 131071, 5503, 13, 61, 127, 191, 2503] none := certifyMarker [gate56] (by decide +kernel)
def gate57 := saveMarker segment57
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment64 : Closes 262112 85 [262111, 15607, 191, 127, 13, 43, 313, 131071] none := certifyMarker [gate63] (by decide +kernel)
def gate64 := saveMarker segment64
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment78 : Closes 158 31 [157, 43, 3, 61, 103] none := certifyMarker [gate68,gate70,gate76,gate77] (by decide +kernel)
def gate78 := saveMarker segment78
end SeventeenClass

-- @seventeen-stage {"module":"Marker28","imports":["MarkerBase","Marker7","Marker8","Marker10","Marker21","Marker22"],"header":"import MarkerBase\nimport Marker7\nimport Marker8\nimport Marker10\nimport Marker21\nimport Marker22\n","sha256":"62ecdb167140d4eff78264d4f7b7380ffe1fd84fc5bbc49def7c133dd9cdaaf1"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment82 : Closes 6122 56 [6121, 1951, 823, 127, 79, 43] none := certifyMarker [gate81] (by decide +kernel)
def gate82 := saveMarker segment82
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment87 : Closes 12242 72 [12241, 631, 127, 61, 103, 5503, 8191] none := certifyMarker [gate86] (by decide +kernel)
def gate87 := saveMarker segment87
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment94 : Closes 1952 54 [1951, 631, 127, 43, 103, 1531] none := certifyMarker [gate88,gate91,gate92,gate93] (by decide +kernel)
def gate94 := saveMarker segment94
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment108 : Closes 131072 90 [131071, 8191, 5503, 13, 47, 127, 7933, 20023] none := certifyMarker [gate105,gate107] (by decide +kernel)
def gate108 := saveMarker segment108
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment112 : Closes 3968 50 [3967, 2503, 43, 47, 3301] none := certifyMarker [gate111] (by decide +kernel)
def gate112 := saveMarker segment112
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment118 : Closes 1664 46 [1663, 43, 31, 47, 127, 313] none := certifyMarker [gate114,gate117] (by decide +kernel)
def gate118 := saveMarker segment118
end SeventeenClass

-- @seventeen-stage {"module":"Marker29","imports":["MarkerBase","Marker11","Marker22","Marker23","Marker24","Marker25"],"header":"import MarkerBase\nimport Marker11\nimport Marker22\nimport Marker23\nimport Marker24\nimport Marker25\n","sha256":"7f5f5d326e001042da17698dc3099062aa7e8a90ff61eabf4242a5ddba133189"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment123 : Closes 131072 74 [131071, 991, 43, 13, 47, 127, 313, 8191] none := certifyMarker [gate119,gate120,gate122] (by decide +kernel)
def gate123 := saveMarker segment123
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment128 : Closes 104 33 [103, 47, 31, 43, 79] none := certifyMarker [gate127] (by decide +kernel)
def gate128 := saveMarker segment128
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment152 : Closes 524288 98 [524287, 8191, 1213, 103, 11, 31, 127, 6121, 131071] none := certifyMarker [gate149,gate151] (by decide +kernel)
def gate152 := saveMarker segment152
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment166 : Closes 1532 40 [1531, 487, 11, 13, 607] none := certifyMarker [gate165] (by decide +kernel)
def gate166 := saveMarker segment166
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment180 : Closes 48 26 [47, 19, 11, 13, 31] none := certifyMarker [gate179] (by decide +kernel)
def gate180 := saveMarker segment180
end SeventeenClass

-- @seventeen-stage {"module":"Marker30","imports":["MarkerBase","Marker17","Marker25"],"header":"import MarkerBase\nimport Marker17\nimport Marker25\n","sha256":"1b7eb27783398e7ec5a4cce29576d4d7ae4908189559a8392140dbee46bccc83"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment186 : Closes 44 24 [43, 19, 3, 13, 31] none := certifyMarker [gate181,gate182,gate184,gate185] (by decide +kernel)
def gate186 := saveMarker segment186
end SeventeenClass

-- @seventeen-stage {"module":"Marker31","imports":["MarkerBase","Marker1","Marker4","Marker5","Marker18","Marker20","Marker26","Marker27"],"header":"import MarkerBase\nimport Marker1\nimport Marker4\nimport Marker5\nimport Marker18\nimport Marker20\nimport Marker26\nimport Marker27\n","sha256":"b70b21a67607417eba4598cae997525369fc2daa4a783acc0a840f61b2f06c06"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment16 : Closes 128 33 [127, 61, 7, 3, 43, 73] none := certifyMarker [gate4,gate6,gate10,gate11,gate14,gate15] (by decide +kernel)
def gate16 := saveMarker segment16
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment38 : Closes 131072 80 [131071, 6121, 43, 13, 127, 313, 487, 8191] none := certifyMarker [gate37] (by decide +kernel)
def gate38 := saveMarker segment38
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment49 : Closes 524288 105 [524287, 131071, 5503, 13, 61, 2503, 8191, 388111] none := certifyMarker [gate47,gate48] (by decide +kernel)
def gate49 := saveMarker segment49
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment58 : Closes 262112 87 [262111, 2503, 191, 127, 61, 13, 5503, 131071] none := certifyMarker [gate54,gate57] (by decide +kernel)
def gate58 := saveMarker segment58
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment66 : Closes 8192 60 [8191, 313, 43, 13, 127, 191, 1951] none := certifyMarker [gate61,gate64,gate65] (by decide +kernel)
def gate66 := saveMarker segment66
end SeventeenClass

-- @seventeen-stage {"module":"Marker32","imports":["MarkerBase","Marker8","Marker9","Marker14","Marker21","Marker28","Marker29"],"header":"import MarkerBase\nimport Marker8\nimport Marker9\nimport Marker14\nimport Marker21\nimport Marker28\nimport Marker29\n","sha256":"d3171bbc6e1abdc56553236c788e3285c717c65547ce87b8c14c54a77d4eceb7"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment97 : Closes 384 44 [383, 103, 61, 43, 79, 127] none := certifyMarker [gate82,gate84,gate87,gate94,gate95,gate96] (by decide +kernel)
def gate97 := saveMarker segment97
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment109 : Closes 8192 70 [8191, 5503, 2503, 13, 47, 127, 7933] none := certifyMarker [gate102,gate108] (by decide +kernel)
def gate109 := saveMarker segment109
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment113 : Closes 3302 43 [3301, 47, 31, 43, 2503] none := certifyMarker [gate112] (by decide +kernel)
def gate113 := saveMarker segment113
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment124 : Closes 8192 57 [8191, 313, 127, 47, 13, 43, 991] none := certifyMarker [gate123] (by decide +kernel)
def gate124 := saveMarker segment124
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment153 : Closes 131072 79 [131071, 6121, 127, 31, 11, 103, 1213, 8191] none := certifyMarker [gate147,gate152] (by decide +kernel)
def gate153 := saveMarker segment153
end SeventeenClass

-- @seventeen-stage {"module":"Marker33","imports":["MarkerBase","Marker29"],"header":"import MarkerBase\nimport Marker29\n","sha256":"7b3a69bba24acf434715cd43a4d04d29f6950ad6bf50ffdcb4b4a9a884516374"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment167 : Closes 488 33 [487, 19, 11, 13, 383] none := certifyMarker [gate166] (by decide +kernel)
def gate167 := saveMarker segment167
end SeventeenClass

-- @seventeen-stage {"module":"Marker34","imports":["MarkerBase","Marker8","Marker9","Marker11","Marker12","Marker18","Marker19","Marker23","Marker26","Marker27","Marker28","Marker29","Marker31","Marker32"],"header":"import MarkerBase\nimport Marker8\nimport Marker9\nimport Marker11\nimport Marker12\nimport Marker18\nimport Marker19\nimport Marker23\nimport Marker26\nimport Marker27\nimport Marker28\nimport Marker29\nimport Marker31\nimport Marker32\n","sha256":"8ae4abd2762600621ec9a36cda5e36b4f803ff762e74154fd45330151e12cd4d"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment27 : Closes 44 24 [43, 31, 3, 7, 37] (some [47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231]) := certifyMarker [gate16,gate18,gate20,gate22,gate26] (by decide +kernel)
def gate27 := saveMarker segment27
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment39 : Closes 6122 50 [6121, 43, 13, 127, 313, 487] none := certifyMarker [gate38] (by decide +kernel)
def gate39 := saveMarker segment39
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment59 : Closes 131072 82 [131071, 5503, 13, 61, 127, 191, 2503, 8191] none := certifyMarker [gate49,gate52,gate58] (by decide +kernel)
def gate59 := saveMarker segment59
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment100 : Closes 128 37 [127, 79, 43, 3, 61, 103] none := certifyMarker [gate97,gate98,gate99] (by decide +kernel)
def gate100 := saveMarker segment100
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment133 : Closes 48 26 [47, 31, 5, 13, 43] none := certifyMarker [gate109,gate113,gate118,gate124,gate125,gate128,gate129,gate131,gate132] (by decide +kernel)
def gate133 := saveMarker segment133
end SeventeenClass

-- @seventeen-stage {"module":"Marker35","imports":["MarkerBase","Marker13","Marker14","Marker15","Marker24","Marker25","Marker32","Marker33"],"header":"import MarkerBase\nimport Marker13\nimport Marker14\nimport Marker15\nimport Marker24\nimport Marker25\nimport Marker32\nimport Marker33\n","sha256":"a8ac53d463c2938ac5a262faca037a553e234586e28a1d01d08a2372aee534b4"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment154 : Closes 8192 62 [8191, 1213, 103, 11, 31, 127, 6121] none := certifyMarker [gate144,gate145,gate146,gate153] (by decide +kernel)
def gate154 := saveMarker segment154
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment176 : Closes 62 23 [61, 19, 11, 3, 13] none := certifyMarker [gate163,gate167,gate169,gate171,gate175] (by decide +kernel)
def gate176 := saveMarker segment176
end SeventeenClass

-- @seventeen-stage {"module":"Marker36","imports":["MarkerBase","Marker3","Marker4","Marker13","Marker15","Marker23","Marker24","Marker34","Marker35"],"header":"import MarkerBase\nimport Marker3\nimport Marker4\nimport Marker13\nimport Marker15\nimport Marker23\nimport Marker24\nimport Marker34\nimport Marker35\n","sha256":"d660b071bc3651f323204d5cf6d1add0c22329f6f1127d06c158d69a9d972e28"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment28 : Closes 38 22 [37, 7, 3, 11, 31] (some [43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231]) := certifyMarker [gate27] (by decide +kernel)
def gate28 := saveMarker segment28
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment41 : Closes 1532 48 [1531, 43, 13, 127, 313, 487] none := certifyMarker [gate39,gate40] (by decide +kernel)
def gate41 := saveMarker segment41
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment60 : Closes 2504 45 [2503, 191, 127, 61, 13, 43] none := certifyMarker [gate44,gate59] (by decide +kernel)
def gate60 := saveMarker segment60
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment160 : Closes 608 44 [607, 127, 31, 11, 103, 383] none := certifyMarker [gate141,gate143,gate154,gate158,gate159] (by decide +kernel)
def gate160 := saveMarker segment160
end SeventeenClass

-- @seventeen-stage {"module":"Marker37","imports":["MarkerBase","Marker3","Marker13","Marker15","Marker19","Marker31","Marker36"],"header":"import MarkerBase\nimport Marker3\nimport Marker13\nimport Marker15\nimport Marker19\nimport Marker31\nimport Marker36\n","sha256":"fa6a1f77b0848903f865ca07ee622d1f6b86c31e7086765ca60e5de7c9757ad3"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment67 : Closes 158 35 [157, 43, 13, 3, 61, 127] none := certifyMarker [gate33,gate41,gate43,gate60,gate66] (by decide +kernel)
def gate67 := saveMarker segment67
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment162 : Closes 128 32 [127, 31, 3, 11, 19, 103] none := certifyMarker [gate140,gate160,gate161] (by decide +kernel)
def gate162 := saveMarker segment162
end SeventeenClass

-- @seventeen-stage {"module":"Marker38","imports":["MarkerBase","Marker9","Marker13","Marker27","Marker29","Marker30","Marker34","Marker35","Marker37"],"header":"import MarkerBase\nimport Marker9\nimport Marker13\nimport Marker27\nimport Marker29\nimport Marker30\nimport Marker34\nimport Marker35\nimport Marker37\n","sha256":"fa9d957aab749a7345d38ae27f0c18e37a643f2e9dab55c4b6b8c74441f3a695"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment134 : Closes 44 22 [43, 13, 3, 5, 31] none := certifyMarker [gate67,gate78,gate100,gate101,gate133] (by decide +kernel)
def gate134 := saveMarker segment134
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment187 : Closes 32 22 [31, 13, 3, 11, 19] none := certifyMarker [gate139,gate162,gate176,gate180,gate186] (by decide +kernel)
def gate187 := saveMarker segment187
end SeventeenClass

-- @seventeen-stage {"module":"Marker39","imports":["MarkerBase","Marker12","Marker13","Marker23","Marker26","Marker38"],"header":"import MarkerBase\nimport Marker12\nimport Marker13\nimport Marker23\nimport Marker26\nimport Marker38\n","sha256":"c03b5c3d0c3bb43f02530d2a75fc488f4730202607ccac317d05ea8c019384a0"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment188 : Closes 14 15 [13, 3, 5, 11] none := certifyMarker [gate32,gate134,gate136,gate137,gate138,gate187] (by decide +kernel)
def gate188 := saveMarker segment188
end SeventeenClass

-- @seventeen-stage {"module":"Marker40","imports":["MarkerBase","Marker36","Marker39"],"header":"import MarkerBase\nimport Marker36\nimport Marker39\n","sha256":"151380bf5111267040c1eaa4c795fca1d82f22ab6d1be094b889cf35317f6135"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment189 : Closes 8 12 [7, 3, 3, 5] (some [11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231]) := certifyMarker [gate28,gate188] (by decide +kernel)
def gate189 := saveMarker segment189
end SeventeenClass

-- @seventeen-stage {"module":"Marker41","imports":["MarkerBase","Marker40"],"header":"import MarkerBase\nimport Marker40\n","sha256":"35983e1b63d55ba4c09f293f7313c5b06841ac827f8e277fc0440ca1f9e14847"}
namespace SeventeenClass
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem segment190 : Closes 5 8 [3, 3, 3] (some [5,7,11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231]) := certifyMarker [gate189] (by decide +kernel)
def gate190 := saveMarker segment190
end SeventeenClass

-- @seventeen-stage {"module":"Classified","imports":["Marker41","NearResults","WitnessTail"],"header":"import Marker41\nimport NearResults\nimport WitnessTail\n","sha256":"77433b4ad8951892de1cf1911eaf3d638d3c327295005fa465b614f93f09b3e0"}
namespace SeventeenClass
open Finset PrimePrefix
theorem all_prefixes : Closes 5 8 [3,3,3] (some witness) := segment190

theorem unique_prefix {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) :
    (Band U ↔ Starts witness U) ∧ (Band U ↔ witness.toFinset ⊆ U) :=
  classified_at_56 all_prefixes pr budget short

theorem unique_minimum {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) (hit : Band U) :
    27 ≤ U.card ∧ (U.card = 27 ↔ U = SeventeenCore.tightExample) :=
  minimum_at_56 all_prefixes pr budget short hit
theorem complete_gap {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) :
    (2^57+1)*256*(∏p∈U,(p+1)) < 2^57*459*(∏p∈U,p) :=
  WitnessTail.global_clear all_prefixes pr budget short
end SeventeenClass
#print axioms SeventeenClass.complete_gap
#print axioms SeventeenClass.unique_prefix
#print axioms SeventeenClass.unique_minimum

-- @seventeen-stage {"module":"ReviewedClass","imports":["Classified","OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1"],"header":"import Classified\nimport OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1\n","sha256":"0ca9a76d3cfbf30b8d59b54f5bd71eec4cb1c52129bd332cd2ff746c567a0392"}
/-! The unbounded separation implies the reviewed prime-17 step of Erdős 1052. -/
namespace SeventeenClass
open Finset
theorem rational_separation {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 27*17*(∏p∈U,p)) :
    ((256*(∏p∈U,(p+1)):ℕ):ℚ)/(27*17*(∏p∈U,p):ℕ) < (2:ℚ)^57/(2^57+1) := by
  have h := complete_gap pr budget short
  have hv : 0 < ∏p∈U,p := Finset.prod_pos (fun p hp => (pr p hp).1.pos)
  let A : ℕ := 256*(∏p∈U,(p+1))
  let B : ℕ := 459*(∏p∈U,p)
  change (A:ℚ)/(B:ℚ) < (2:ℚ)^57/(2^57+1)
  have posB : 0 < B := Nat.mul_pos (by decide : 0<459) hv
  apply (div_lt_div_iff₀ (by exact_mod_cast posB) (by positivity)).mpr
  have ir : A*(2^57+1) < 2^57*B := by simpa only [A,B,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h
  exact_mod_cast ir
end SeventeenClass
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H1 := by
  intro U _ pr budget below
  exact (SeventeenClass.rational_separation pr budget below).trans
    (by norm_num : (2:ℚ)^57/(2^57+1) < 1-1/(2:ℚ)^90)

example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
#print axioms SeventeenCore.tight_admissible
#print axioms SeventeenCore.tight_window
