import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1

/-! Project proof for the prime-17 forced five-prime prefix. The least-prime search, dyadic composite certificates and chain estimates build on @hkvst #87843 and #367708/#376831, @adammcarter, @nocluetoday, @alanaut24, @sobrien032 #363488/#367831 and @intellicoins1 #70284. This forest has 21645 states. The full unbounded classification is in note #401265. -/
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

end SeventeenCore
/- Unbounded separation for the seed 17 and a uniform odd-part budget. -/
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

end SeventeenCore
/- Ordered prefixes of a finite prime support, with a state for a mismatch. -/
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
/- Optional duplicate elimination. The proof uses membership coverage and tolerates any remaining duplicate. -/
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
      let X := 2^57*A*(H-1)^O.length*(H-3)
      let Y := (2^57+1)*B*(H+1)^(O.length+1)
      decide (B*(2^57+1) < A*2^57) && (decide (U ≤ L) ||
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
      exact restore hp least (prefix_sound pool valid cut closed k _ _ _ _ recur _ (next_dyadic s hp least sp eq))


end SeventeenCore
/- Primitive-recursive replay of the dyadic certificates. -/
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

end SeventeenCore
namespace SeventeenCore
open PrimePrefix
def checkMarked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Option (List ℕ) → Bool) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ) → Bool :=
  Nat.rec (fun _ _ _ _ => false) fun _ rest N t O z =>
    if cut N t O z then true else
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
    simp only [collect,directGather_eq,directEntries_eq,directSweep_eq] <;> rfl
end SeventeenCore
namespace SeventeenCore
def middle (w k c : ℕ) (h : List ℕ) (l r : RowTree) := RowTree.n ⟨w,k,h,c⟩ l r
theorem validNode {r : RowData} {l h : RowTree} (hr : r.valid = true) (hl : l.valid = true)
    (hh : h.valid = true) : (RowTree.n r l h).valid = true := by simp only [RowTree.valid,hr,hl,hh,Bool.and_self]
def bundle15 (w0 k0 c0 : ℕ) (h0 : List ℕ) (w1 k1 c1 : ℕ) (h1 : List ℕ) (w2 k2 c2 : ℕ) (h2 : List ℕ) (w3 k3 c3 : ℕ) (h3 : List ℕ) (w4 k4 c4 : ℕ) (h4 : List ℕ) (w5 k5 c5 : ℕ) (h5 : List ℕ) (w6 k6 c6 : ℕ) (h6 : List ℕ) (w7 k7 c7 : ℕ) (h7 : List ℕ) (w8 k8 c8 : ℕ) (h8 : List ℕ) (w9 k9 c9 : ℕ) (h9 : List ℕ) (w10 k10 c10 : ℕ) (h10 : List ℕ) (w11 k11 c11 : ℕ) (h11 : List ℕ) (w12 k12 c12 : ℕ) (h12 : List ℕ) (w13 k13 c13 : ℕ) (h13 : List ℕ) (w14 k14 c14 : ℕ) (h14 : List ℕ) : RowTree :=
  (.n ⟨w7,k7,h7,c7⟩ (.n ⟨w3,k3,h3,c3⟩ (.n ⟨w1,k1,h1,c1⟩ (.n ⟨w0,k0,h0,c0⟩ .x .x) (.n ⟨w2,k2,h2,c2⟩ .x .x)) (.n ⟨w5,k5,h5,c5⟩ (.n ⟨w4,k4,h4,c4⟩ .x .x) (.n ⟨w6,k6,h6,c6⟩ .x .x))) (.n ⟨w11,k11,h11,c11⟩ (.n ⟨w9,k9,h9,c9⟩ (.n ⟨w8,k8,h8,c8⟩ .x .x) (.n ⟨w10,k10,h10,c10⟩ .x .x)) (.n ⟨w13,k13,h13,c13⟩ (.n ⟨w12,k12,h12,c12⟩ .x .x) (.n ⟨w14,k14,h14,c14⟩ .x .x))))
def bundle14 (w0 k0 c0 : ℕ) (h0 : List ℕ) (w1 k1 c1 : ℕ) (h1 : List ℕ) (w2 k2 c2 : ℕ) (h2 : List ℕ) (w3 k3 c3 : ℕ) (h3 : List ℕ) (w4 k4 c4 : ℕ) (h4 : List ℕ) (w5 k5 c5 : ℕ) (h5 : List ℕ) (w6 k6 c6 : ℕ) (h6 : List ℕ) (w7 k7 c7 : ℕ) (h7 : List ℕ) (w8 k8 c8 : ℕ) (h8 : List ℕ) (w9 k9 c9 : ℕ) (h9 : List ℕ) (w10 k10 c10 : ℕ) (h10 : List ℕ) (w11 k11 c11 : ℕ) (h11 : List ℕ) (w12 k12 c12 : ℕ) (h12 : List ℕ) (w13 k13 c13 : ℕ) (h13 : List ℕ) : RowTree :=
  (.n ⟨w7,k7,h7,c7⟩ (.n ⟨w3,k3,h3,c3⟩ (.n ⟨w1,k1,h1,c1⟩ (.n ⟨w0,k0,h0,c0⟩ .x .x) (.n ⟨w2,k2,h2,c2⟩ .x .x)) (.n ⟨w5,k5,h5,c5⟩ (.n ⟨w4,k4,h4,c4⟩ .x .x) (.n ⟨w6,k6,h6,c6⟩ .x .x))) (.n ⟨w11,k11,h11,c11⟩ (.n ⟨w9,k9,h9,c9⟩ (.n ⟨w8,k8,h8,c8⟩ .x .x) (.n ⟨w10,k10,h10,c10⟩ .x .x)) (.n ⟨w13,k13,h13,c13⟩ (.n ⟨w12,k12,h12,c12⟩ .x .x) .x)))
def t5 : RowTree := (middle 741 10 323 [5925,11855,23709,379389,1517567,3035134] (middle 223 38 238137950597 [7132,467664894] (middle 83 8 387 [1324,5309,84990] (middle 37 36 47694213 [292] (bundle15 1 64 128517769810822996713703890411234626055662855111043 [4,12,28,124,508,32764,524287,2097148,8589934588,9223372036854775807] 3 34 152232263235170929964124789808235628165 [21,44,93,188,767,1533,24573,3145727,206158430207] 5 18 180611 [76,316,5116,20478,81919,327679,5242879] 7 15 82309 [53,892,14334] 9 8 116101 [68,284,4604] 11 42 42448568466815631747 [172,2952790014] 13 49 118504628969532899971 [412,6655,436207615] 15 9 7 [116,237,958,1916] 19 37 3163750062862777758603 [148,604,2428,159383550] 21 9 279941 [165,332,669,10751] 27 3 5 [212,428] 29 34 91547026051 [1854,7602175] 31 41 2564190822188675 [246,3966,15868,253948,1015804,1040187390,1065151889407,4260607557630,17042430230527] 33 22 9881733 [525,1053,8445,33791,135166,553648127] 35 5 1667 [556]) (bundle15 39 18 1939980935 [1247] 41 21 5507 [653,167934,2686975,42991614] 43 51 63087755909 [22012,369367187455] 45 4 0 [356,716,1437,2879] 47 40 1911809372880465369220483 [3004,3080188] 55 6 3 [436,1756,7036] 57 30 59781 [453,909,3645,7294,58365,233471,239075327,956301310,7650410493,15300820989] 59 40 359507479580113102530726789 [966654,15466495] 61 45 78200344755903526232475385317343 [1949,7804,124927,1998847,31981564,127926271,8187281404,134140418588671] 63 3 0 [1005,2012] 65 9 50051 [4156,16636] 71 6 899 [1133] 73 40 1252180357 [37375,598015,153092094] 77 7 3 [1228,4927] 79 44 281892551066009965 [628,2524,40445,10354687,2779565395017727])) (middle 151 35 51335 [19324] (bundle15 87 3 0 [692,1389] 93 13 5882757 [2973,5951,47615,380925] 99 2 5 [789] 103 42 6283794884940794268948283781 [3292,52735,843774,216006654] 105 3 11 [1679,3356] 111 7 6797 [1772,3549,28413,56829] 113 7 395 [] 117 4 5 [932,1869,7484] 123 2 0 [1966] 127 50 3949195 [17045651454] 129 29 3450731092459577434914443 [1029,4125,8254,16511,132092,264189,2113535,33816573,138512695294] 131 23 449 [2092,8585215] 133 5 645 [4255] 141 6 5 [1124,2253] 143 27 2352095719523509895043 [2287,9150,36604,146430,2342910,149946364,38386270207]) (bundle15 155 6 4739 [2476] 163 9 387 [5214] 165 4 903 [2637,5279] 167 8 407 [10687,42748,171007] 171 3 11 [2732,5469] 177 2 0 [1412] 183 18 116869 [11711,1499135] 191 36 13574906245 [] 195 4 19 [1556,6237,12478] 203 2 0 [3244] 205 2 0 [1636] 209 31 483 [13375,214014,54788094,224412041215] 215 11 42115 [3438,55039] 217 7 3 [1735] 219 7 19 [112127]))) (middle 427 7 0 [3412] (middle 319 6 0 [10204] (bundle15 227 11 383 [3630,14527,232447] 231 4 13 [1845,7389] 235 7 7 [7518] 237 7 11 [3790,30334] 247 25 1050930233745 [] 257 34 284023162810174000920461 [16444,65791,1052668,67371007,17246978047] 259 9 11 [33148,132604,530431] 263 24 237 [4206,67327] 279 2 0 [2228] 281 5 643 [4494] 301 8 29 [2404,38527] 305 7 677497731 [] 307 5 11 [2453] 309 7 5 [2469,19775,39550,158205] 311 13 5 []) (bundle15 329 10 5 [336895] 331 7 7 [2644,10588] 333 2 5 [] 339 1 0 [2708] 341 35 780837445135541661 [1396735,22347775,357564415] 355 1 0 [2838] 377 7 0 [] 381 8 5 [3046,6092,195070] 383 34 46533861254503218413680469315977091 [6124,392188,6275071,100401148] 385 1 0 [3076] 399 2 5 [3189] 403 24 5 [3301375] 407 14 47491 [6508] 413 1 0 [] 415 1 0 [3316])) (middle 559 32 273039178590012407 [4468,286207,18317311,293076988,18756927487] (bundle15 429 14 943 [3430,27454,878589,14057469] 433 6 0 [13855] 443 5 899 [] 451 4 401 [14428] 453 13 3850563 [7244,14494,28990,3710975] 463 6 3 [] 465 3 0 [3718,14876] 481 12 0 [15390,61564,985087] 487 45 11718260015747 [62334,1045824536574] 511 6 61 [4087] 515 6 29 [] 517 29 7869632129923 [4132,16941054,271056894] 523 8 770437 [267775] 549 2 0 [4388] 553 1 5 []) (bundle14 563 4 3 [9006,36028] 571 25 1566490853 [18268,1169407,4789895167] 589 13 1123 [301564] 601 30 7304984209341323 [4807,76924,1230847,1260388350] 607 32 0 [4855,77693,5091885055,81470160894] 611 32 290435 [156415,2502654,640679934,10250878975] 617 24 7388291 [9868,39487,631804,40435710] 627 5 5 [80253] 645 3 7 [5158,10318] 651 2 0 [5207] 657 2 37 [] 661 6 0 [5287] 669 5 0 [21407,85629] 671 25 9552101 [10732,171774,703594495])))) (middle 1661 23 102816997767 [425214] (middle 1057 2 0 [8455] (middle 899 8 0 [920575] (bundle15 743 6 0 [11887,47548] 751 31 5292278163 [24031,24608767,6299844607,6451040878590] 761 12 241 [] 777 2 0 [6213] 779 2 5 [] 791 1 3 [] 793 37 123617521 [25372,406015,103940095,1663041534] 803 9 455 [] 817 29 47767 [1673212,26771454,6853492734] 823 38 4291566187487621 [6742014] 853 20 5 [27294,111804415,1788870655] 857 5 0 [54847] 887 4 3 [14191] 889 8 0 [7108,113788] 893 11 3 [14287]) (bundle15 903 4 0 [57789] 907 26 603 [116092,1857535] 911 5 0 [14572] 913 2 0 [] 917 2 3 [] 921 2 0 [] 923 1 0 [] 927 1 0 [] 949 5 3 [30364,121468] 991 37 877573281432035 [31710,8118270] 1021 5 0 [32668] 1023 5 0 [16365] 1031 7 7 [263934] 1033 23 196123615877 [33055] 1051 30 744534915 [34439164])) (middle 1333 20 59781 [42654,10919934] (bundle15 1117 25 391 [2287615,585629695] 1133 32 80563096452985526412008309881 [72510,1160188,74252287,4752146430,4866197946367,19464791785468] 1143 1 0 [] 1147 2 0 [9174] 1159 9 0 [148351,2373628] 1201 17 837 [153724,629669887] 1209 7 0 [9671] 1213 40 648931983691 [2543845375,10419590660094] 1221 3 0 [9767,39070] 1243 3 5 [] 1247 9 0 [19948] 1271 4 13 [] 1281 3 0 [40991] 1303 17 0 [667134] 1321 8 737 [42271]) (bundle14 1337 4 3 [21391,85564] 1397 32 12270321893 [22888444,1464860668,6000069312511] 1443 3 7 [] 1457 13 0 [23310,93247,5967870] 1461 11 30861 [23372,187005,374015] 1469 3 3 [] 1481 20 371 [23694] 1487 18 4261126724174947068803 [24363004,389808127] 1517 10 0 [24271,1553407,6213631] 1523 20 30083 [24367,99811327] 1531 38 13831101503884825119355093379 [12244,195967,783871,12541950,12842958847,205487341564] 1533 3 0 [24524,49053] 1591 20 11 [12724,3336568830] 1651 35 4141549133964381485955 [13204,3462397951]))) (middle 2409 2 5 [19269] (middle 1823 28 537241174389 [116670,7467007,489357836287] (bundle15 1663 34 1499510139 [13623295,217972734] 1677 7 231 [] 1703 8 0 [435964] 1713 5 13 [109631] 1739 14 653187 [111295,1780735] 1763 15 5587267 [451324] 1767 9 975 [14134,226174] 1769 5 1411 [] 1777 30 29323 [3816078442495] 1783 45 61829 [912894] 1793 5 0 [114748] 1799 3 0 [] 1803 3 0 [28844,57695] 1811 20 3 [28974,463614,118685695] 1821 4 0 [29133]) (bundle15 1833 1 0 [] 1837 1 0 [14693] 1841 1 0 [] 1951 35 1212327121652242912993389231 [62431,998910,15982588,1022885884,16366174207,65464696828,1047435149310,4189740597247,67035849555967] 1957 19 7 [4007935,1026031615] 1963 17 0 [1005055,16080894,257294335] 2013 14 10338515 [64415,515325,16490493] 2021 29 13187537224147 [8278015,2119172094,542508056575] 2063 24 1587703683 [2112510,8450047,8652849151] 2101 26 12501351 [16807,268924,1075708,17211390,68845564,1101529084] 2111 21 2925572995 [33774] 2257 11 0 [18054,288894] 2263 22 978309 [] 2287 27 5241 [] 2379 6 9650371 [76125])) (middle 2681 3 0 [42895] (bundle15 2413 25 20032160646007 [] 2417 8 0 [154684] 2451 25 30085 [39213,1254909,10039293,1285029885,41120956413,82241912829] 2453 3 0 [39247] 2467 11 3 [19735,5052415] 2469 11 1233 [19751,79005,158015,1264127] 2483 31 26702938769521028154095 [39724,158910,10170364,41657827327,2666100948988] 2489 2 0 [] 2497 8 0 [19975,319615] 2501 15 0 [10244095] 2559 2 647 [] 2573 1 0 [] 2623 27 2640344015 [83934,1342974,5500829694] 2647 5 195 [] 2667 2 0 [21335,42669]) (bundle14 2683 16 5 [1373695] 2717 9 0 [43468] 2847 2 0 [22774] 2867 19 0 [45868,733948,187891708,3006267391] 2927 14 355 [187324] 2951 4 651 [] 2963 20 0 [189631,776732668] 2973 4 1413 [] 2987 27 92636983705503025371529557 [191164,12234750] 2993 4 0 [47887] 3061 37 11995288087171 [24484,105175159144444] 3063 2 0 [49005] 3071 1 3 [] 3139 27 3787863 [25108,100444,401791,25714687,411435007,421309448191])))))
set_option maxRecDepth 8192 in
theorem t5ok : t5.valid = true := by decide +kernel
def t6 : RowTree := (middle 8263 18 136100954755 [264415,4230655] (middle 5461 31 429673923486594435 [2796028,44736508,732963012604] (middle 4201 25 0 [137658364,8810135548] (middle 3583 10 0 [114655] (bundle15 3193 32 63623309959 [1634815,26157055] 3301 28 14018029953021558407 [105628] 3341 15 30343 [] 3343 16 0 [] 3351 3 0 [26806] 3399 3 0 [108767] 3409 6 0 [109084] 3419 9 3 [3501054] 3421 5 3 [27364,109470,437884] 3431 22 11806121837145 [54894] 3477 2 0 [55630] 3503 2 0 [56046] 3533 5 0 [226108] 3569 2 0 [] 3571 29 133939685 [1828350,29253628,1872232444,479291506684,7668664107004]) (bundle15 3619 1 0 [28951] 3623 13 0 [927484] 3629 18 3 [3716094,59457534] 3631 11 0 [464764,1859070,7436287,29745150] 3639 4 1413 [] 3683 20 126851 [58927,3771390,965476348] 3811 3 0 [30484] 3847 7 577 [] 3937 30 74089 [31492,129007615] 3967 30 18006753 [31735,507775,8124414,2079850495] 3999 8 10043629 [127967] 4061 4 0 [] 4111 21 1536394902095485 [32887,131548,34485567487] 4127 21 93571 [1056510,17309892607] 4191 4 0 [67055])) (middle 4953 2 0 [] (bundle15 4213 30 241 [134812,552206334,8835301374] 4429 22 63363 [2267647,9288286207] 4433 7 0 [] 4453 10 0 [2279935] 4513 5 0 [] 4567 29 20722287531247 [36535,149651454] 4681 4 11 [149791] 4697 1 0 [] 4699 29 15042623399811498451 [37588,150364,615907324] 4773 1 5 [] 4831 23 53693539 [38644,618367] 4841 22 0 [1239294,317259774] 4847 2 0 [77550] 4859 1 3 [] 4873 1 0 []) (bundle15 4979 6 3715 [] 4983 7 0 [159453,1275645] 4987 26 20595031 [39895,2614624254] 4989 20 6135400249802987 [319294,653918205,1307836415,2615672829] 4993 10 0 [] 4997 9 63627 [] 5053 2 5 [] 5063 1 0 [] 5093 3 3 [] 5207 8 0 [333247] 5257 4 0 [42055] 5291 9 0 [84655] 5327 1 3 [] 5349 2 0 [] 5357 27 88348377461 [342847,1371391,1404305404]))) (middle 6841 5 0 [54724,218908] (middle 6031 3 3 [192988] (bundle15 5503 45 63111053701 [11540627454] 5621 1 0 [] 5759 1 0 [] 5827 29 66372039 [782086701055] 5843 8 30339 [93487,373948,1495807] 5853 14 0 [2996735,383582207] 5871 2 0 [] 5889 6 0 [47111,188445] 5909 2 0 [] 5921 4 0 [] 5923 13 1247 [] 5927 14 9453911 [6069247,24276990] 5969 29 1950064092403 [6409164947454] 6007 33 0 [196837375,12899934273535] 6019 1 0 [48150]) (bundle15 6059 1 0 [] 6121 37 51581428328516174587 [48964,3133948,50143231,12836667388,210315958550527,841263834202111,3365055336808447] 6143 24 26691271 [98284,6290428,100646908,402587647] 6277 21 323 [50215] 6283 20 0 [201054,51470334,823525375] 6331 35 367063376408464878208700609 [202588,810367,3241468,12965887] 6343 16 5 [] 6361 18 171020271959 [50887,13027327] 6479 4 5 [] 6493 3 255 [] 6677 25 8985337621430739 [1709308,109395967] 6721 18 753504404417 [53764] 6787 3 0 [] 6799 2 0 [54391] 6823 19 3525 [218335,3493375])) (middle 7657 5 0 [61255,980095] (bundle15 6861 8 497 [54887] 6863 21 24762481 [439228,7027711,28110847] 6913 20 0 [56631294] 6937 2 0 [55494] 7009 3 235 [] 7037 4 0 [] 7067 17 2281 [463142908] 7097 1 0 [] 7181 2 0 [114895] 7217 1 0 [] 7239 2 0 [] 7243 19 804700391 [231774] 7247 8 3 [1855230] 7277 3 0 [] 7519 9 0 [962431,3849724]) (bundle14 7747 28 841622361231212893 [61974,253853695] 7869 2 0 [62950] 7873 20 77189 [251932,64495614] 7891 28 35757344076873511665189981 [252508] 7927 31 1089689864919 [66496495615,1063943929855] 7933 38 5617 [253854,4061695] 8049 9 0 [64390,8242175,16484350] 8151 1 0 [65205] 8153 13 0 [130447,521788,2087167,8348671,33394684,133578750] 8173 3 343 [] 8191 37 88419132197430492551 [65524,1048444,4193788,4503049871556604] 8213 28 62013883083 [134561788] 8251 2 0 [] 8261 15 82285 [33837054])))) (middle 13429 18 224686588139 [1718911,110010367,1760165884] (middle 10481 32 64700891371 [] (middle 9509 2 0 [] (bundle15 8287 4 0 [66295] 8371 8 359 [66967,4285950] 8443 27 813179 [] 8447 9 479 [540604] 8723 6 62615 [] 9053 26 823335305603 [579390] 9133 19 26233171 [292254,4676095] 9151 14 3949265 [73207] 9211 17 16434299 [1179007,18864124] 9253 19 3752171 [] 9271 27 39412924741763 [74167,296670,1215168508] 9331 1 0 [74644] 9343 31 4359002879836875 [1224605695] 9397 31 54217747843 [75174,19245055] 9417 1 0 []) (bundle15 9579 1 0 [76630] 9589 28 491917172691943679 [1227388] 9661 22 2599306965762379 [] 9763 12 341 [] 9803 9 5292273 [2509567] 9823 3 0 [314335] 9931 25 91636780245 [79447,5084670,20338687,1301676030,83307266047] 9937 1 0 [] 9943 2 5 [] 9973 22 237 [5106174,1307181055] 9977 9 0 [638527,2554108] 10021 1 0 [] 10187 1 0 [] 10199 1 0 [] 10439 2 0 [])) (middle 11873 7 0 [189967,759871] (bundle15 10567 8 389 [] 10621 12 0 [339868,5437948,21751804] 10663 30 3926915 [341214,5724654534655] 10849 9 3785189 [1388668] 10867 8 231 [] 10901 16 0 [] 11137 3 0 [89095] 11467 6 17 [] 11507 1 0 [] 11609 2 0 [] 11651 29 1088726000237 [] 11723 1 0 [] 11777 5 0 [753724] 11791 7 0 [94324,377308] 11811 2 13 []) (bundle14 11899 2 0 [] 11901 11 15974773 [95205,97492989] 11903 15 443728473 [12188671] 12173 3 23 [] 12191 1 0 [] 12241 28 2651 [97927,391711,1566844,6267391,401113084,6417809407,25671237628] 12553 27 5718505 [6427135] 12721 24 191249207430267221 [] 12749 2 5 [] 12883 33 149288514209107 [6596095,1688600575,110664127348734] 13081 28 87785265181027640976916963 [104644,6858211324] 13183 38 1762804295 [] 13343 29 114806165298522499 [54652927] 13373 8 6275413 [13693950]))) (middle 16071 1 0 [128565] (middle 14459 1 0 [] (bundle15 13441 18 597 [107527,110108670] 13603 3 0 [] 13657 3 0 [] 13663 5 0 [437215] 13681 4 3 [109444] 13701 2 11 [] 13721 9 0 [] 13723 26 27599690320368026231 [] 13847 1 0 [] 13943 18 973 [892350,3569407,228442110,14620295167] 14147 3 0 [] 14171 1 0 [] 14233 2 0 [] 14269 7 467 [114148,1826431] 14333 4 0 [229324]) (bundle15 14493 14 3206919557 [59363325] 14591 19 3 [233455,59764734,956235775,15299772414] 14731 20 8143231 [1885567,7542268] 15067 1 0 [120534] 15313 4 0 [490014] 15493 22 0 [7932415] 15553 2 0 [] 15583 30 331 [7978495] 15607 33 7146566658691 [1997694] 15637 19 18563401 [] 15677 17 11814117 [1027407868] 15769 7 11 [504607,2018428] 15799 2 0 [] 16027 5 0 [] 16043 3 0 [256684])) (middle 16841 20 29797130494623 [4311294] (bundle15 16097 6 0 [] 16103 13 1015 [65957887] 16211 1 0 [] 16213 2 0 [] 16279 32 13344306571 [33339391,136558149628] 16357 1 0 [130854] 16381 38 93258110895371044749540205511178238366716354249077 [134193148] 16383 3 0 [524255] 16447 23 43387 [] 16469 8 0 [1054015,16864255] 16509 8 329 [528287] 16637 11 0 [68145151] 16741 7 455 [] 16753 2 0 [] 16831 17 3450914931455910105761385 []) (bundle14 17329 5 349 [2218110] 17701 2 0 [141604] 18019 5 0 [144148] 18127 21 30341 [152060297215] 18161 10 1779 [290574,4649215] 18293 22 20723211027431 [4683007,74928124,306905612284] 18301 24 16696966300239 [585631,599687167,614079660030] 18361 2 0 [146884] 18541 22 6083 [9492988,37971967,607551484,2430205950,9720823804] 18619 1 0 [] 18631 1 0 [] 18761 15 70271205 [] 18793 9 0 [601375] 18817 14 5 [150535,2408575])))))
set_option maxRecDepth 8192 in
theorem t6ok : t6.valid = true := by decide +kernel
def t4 : RowTree := middle 3181 20 6111561 [25444,101788,26058750,1667760127] t5 t6
theorem t4ok : t4.valid = true := validNode (by decide +kernel) t5ok t6ok
def t8 : RowTree := (middle 38227 1 0 [] (middle 27089 5 0 [] (middle 22607 7 0 [] (middle 19903 7 0 [636894,10190335] (bundle15 18941 5 495 [] 18971 1 0 [] 19029 3 0 [608927] 19127 1 0 [] 19129 7 10437063 [] 19177 9 349 [] 19199 2 0 [] 19231 6 0 [153844] 19331 13 455 [309295] 19351 2 0 [] 19423 22 236993553027 [621535,2545811455] 19627 6 0 [2512254] 19673 16 3 [314767] 19781 9 495 [] 19861 16 235 [40675327]) (bundle15 19921 5 0 [159367,2549884] 19969 16 911342321899 [159748,2556030,654344191,2617376767] 20031 1 7 [] 20069 1 0 [] 20683 2 0 [] 20701 2 0 [] 20941 28 8235345560041 [] 20983 20 0 [671455] 21209 1 0 [] 21223 1 0 [] 21461 24 5622091 [343374,1406468094,360055832574] 21527 14 37273943 [88174590] 21593 7 231 [345484,1381951] 22237 25 891 [2846334,45541375] 22267 2 0 [178135])) (middle 24571 31 5510299956846473593181 [3145087,824465948668] (bundle15 22889 12 2789 [] 22971 3 343 [] 22997 1 0 [] 23281 19 93736059109 [744990,11919871,3051487228] 23311 20 131233529547 [2983807] 23363 7 241 [5980924] 23381 2 0 [374095] 23543 5 3 [1506748] 23581 10 1257 [188644,48293887] 23591 1 0 [] 23699 16 225155 [] 23799 5 0 [761567,3046270] 24163 1 0 [] 24257 28 39140172972487 [1552444,397426684] 24481 29 16803444080983 [50137087,802193407,3208773628]) (bundle15 24573 8 483 [786335] 25111 29 2021 [200887,822837247] 25327 6 0 [] 25363 21 5817035 [] 25447 15 0 [203575,52115454,833847295] 25513 8 0 [] 26101 18 3949643 [208807,835231,13363711,53454847,13684441087] 26161 24 85789606069701 [209284,53577727] 26169 3 455 [] 26273 15 341 [1681468] 26407 25 0 [211255,54081534,221517971455] 26543 18 4709991411 [1698750,6795007,27180028,434880508] 26819 17 15942513 [439402494] 26837 8 235 [429391,6870271] 26881 7 50771 []))) (middle 31991 5 0 [] (middle 28529 16 603523 [29213695] (bundle15 27137 2 0 [] 27159 1 0 [] 27313 8 0 [13984254] 27443 14 3949135 [28101630] 27453 11 365 [7027967,112447487] 27633 4 704747 [] 27683 2 0 [442924] 27787 25 47595851 [] 27823 10 231 [] 27959 2 0 [] 28117 2 0 [] 28247 2 0 [] 28253 11 0 [452047] 28321 28 81108170940601811577 [] 28423 1 0 []) (bundle15 28537 13 0 [228295,3652735] 28663 7 0 [] 28829 4 0 [] 28841 8 0 [461455] 28983 12 45477 [463727,7419647,118714365] 29023 14 174725 [14859775] 29089 14 0 [930847,3723388] 29167 11 0 [] 30451 2 0 [243604] 31231 32 51954005 [] 31561 5 45457 [4039807] 31591 1 23 [] 31597 24 3667 [] 31863 3 489 [] 31989 6 0 [255909])) (middle 34831 5 0 [278647,4458364] (bundle15 32023 16 14533105 [262332415] 32197 5 235 [] 32293 11 0 [] 32393 2 0 [] 32461 1 0 [259684] 32581 4 0 [1042591] 32611 17 1135915894882845121 [16696828,66787327] 32639 24 5 [33422334] 32703 1 0 [] 32893 2 0 [] 33023 6 3 [8453887] 33401 12 0 [] 33671 25 926155214438655 [538734] 33703 10 5 [1078495,17255935] 33791 11 0 [8650495]) (bundle14 34879 7 0 [17858047] 35123 19 0 [] 35389 32 102850380007 [1132444,4529790,296864448510,1187457794047,18999324704764] 35551 13 0 [1137631,291233790] 36607 31 841621485706495967 [] 36661 20 34870039986411 [1201307647] 36679 3 237 [1173727] 37027 23 763 [75831295] 37069 4 0 [1186207] 37591 47 9902100408877140282754461351680721363 [300727,19246590,1231781887,1261344653308,80726057811964,330653932797820924,21161851699060539388] 37603 30 867 [1203294,19252735] 37633 20 479 [] 37657 18 204931 [19743113215] 38051 4 0 [608814])))) (middle 53651 4 0 [858414] (middle 45923 4 0 [734767] (middle 41353 2 0 [] (bundle15 38399 1 0 [] 38431 25 117068274463094882533 [] 38461 23 2106963528328077 [1230750,4923007,19692028,20164640767,322634252284] 38521 2 0 [308164] 38657 2 0 [] 38681 25 2304723399 [618894] 39103 19 16263494791 [320331774] 39197 16 329 [642203644,2568814590] 39449 27 763 [40395774] 39727 17 0 [] 39793 16 0 [20374014] 39853 9 449 [1275294] 39919 14 8013767 [1277407,20438527,327016444,1308065788] 39937 5 0 [319495] 39941 7 975 [639054]) (bundle15 41683 2 0 [] 41783 3 0 [] 41983 13 627 [] 42049 2 0 [] 42593 18 34874404426621692363249 [681484,2725948,697843711] 42613 18 0 [1363615,349085694] 42943 14 0 [1374175,351789054] 43307 24 1611524943856120655659639 [2838167548,45410680830] 43453 6 5 [] 43459 12 95298339145 [1390687] 43637 9 231 [11171068] 44437 12 961 [355494] 44527 2 0 [] 45811 23 2410861261 [366487,23455230,375283711,384290521087] 45911 15 11813347 [])) (middle 49143 13 0 [1572575] (bundle15 45929 2 0 [] 46577 24 2100245102933839692907495 [2980927,3052470268] 46821 12 232740996047 [] 46831 9 485 [] 47099 9 0 [3014334] 47177 5 0 [754831] 47203 1 0 [] 47407 14 0 [6068095] 47461 6 0 [] 47491 5 0 [1519710,6078847] 47791 5 0 [382324] 48211 3 0 [] 48227 1 0 [] 48641 18 0 [] 48991 32 114537471738910979475292893 [100333567,410966294527]) (bundle14 50221 23 4493492991 [1645641724,26330267647] 50647 30 5434583 [405175] 50893 24 111181 [26057214,416915455] 51553 12 3277 [] 51571 18 302759767939 [412564,1650268,105617407,1689878524] 51689 7 0 [3308094] 51987 1 365 [] 52159 1 0 [] 52201 26 30260479181171 [106907647] 52321 27 64720126541 [6697087,26788351,107153404,27431272447,109725089790,438900359167,1755601436670] 52499 15 0 [53758974,860143614] 52813 26 28426623 [432644095,6922305534] 53141 18 867 [55722377215] 53503 9 0 [1712095,27393534]))) (middle 63127 23 32621051 [33096728575] (middle 57073 13 0 [29221374] (bundle15 54583 26 2207242134774879 [] 54613 6 743 [] 54769 3 0 [438150] 54823 19 733 [] 54879 11 331 [7024510,56196094,112392191] 54903 11 3948899 [] 55273 2 0 [] 55327 20 0 [7081855,1812955135] 56029 1 0 [] 56447 9 0 [3612607,14450431] 56513 14 0 [3616831,14467327] 56543 4 0 [] 56579 1 0 [] 56803 2 0 [] 57011 6 969 []) (bundle15 57311 23 0 [] 57337 2 0 [] 57943 21 0 [] 58159 7 1501 [1861087] 58363 13 0 [] 58367 7 975 [] 60079 1 0 [480628] 60667 1 0 [485334] 61087 5 235 [488695] 61531 12 237 [] 61849 27 88861983203 [] 62521 4 0 [2000668] 62651 8 323 [] 62803 12 0 [32155135,514482174] 62983 23 125317 [])) (middle 66047 14 196647747467655 [] (bundle15 63463 29 96903 [] 63487 32 1210330503 [] 63683 15 583 [1018924] 63941 12 857 [1023055] 63953 2 1003 [] 63977 5 0 [1023630] 64097 5 0 [4102207] 64111 3 0 [512884] 64383 5 483 [] 64779 3 0 [] 65231 5 0 [] 65659 12 0 [525271,33617407] 65749 4 1233 [525988] 65779 1 613 [] 65833 27 778747134555 [539303935,8628862974,138061807615]) (bundle14 66077 5 241 [] 66103 22 0 [2115294,33844735,138628038655] 66421 1 0 [] 67231 18 29355 [2151388,34422268,2203025404] 67331 24 91493 [4412604415] 67573 14 0 [34597374] 69641 18 5718907 [1114254,73023881215] 69773 12 601 [17861884,71447548] 70993 23 5983711 [2271775,36348415] 71509 25 255 [9153148,146450428,9372827647,2399443877884] 71539 35 581922058967962858388534609223 [2289244,9156988] 71551 26 12541050603207 [] 72187 8 0 [] 72223 11 485 [])))))
set_option maxRecDepth 8192 in
theorem t8ok : t8.valid = true := by decide +kernel
def t9 : RowTree := (middle 122173 4 0 [] (middle 94791 16 158724146813 [1516653,24266495,12424445951] (middle 82693 3 32645 [] (middle 76411 1 0 [611287] (bundle15 72517 2 0 [] 72643 5 0 [2324575] 73063 24 97928137 [598532094] 73261 1 0 [586087] 73993 3 0 [] 74167 28 1897 [2430304255,622157889535] 74777 1 0 [] 74803 3 0 [] 75181 15 0 [9623164,38492668] 75373 16 127877 [2411935,9879289855] 75391 10 49475 [] 75751 5 24593779 [] 75981 4 5423737 [] 76089 5 255 [4869694] 76327 21 125394109029 [9769854,40017330174]) (bundle15 76669 40 491520676725015405830337709249 [613350,2572584747007,164645423808510] 77089 11 341 [631513084] 77323 13 0 [39589374,633430014] 77353 11 0 [2475294,633675775] 77597 23 619907 [4966204] 78091 19 637 [2498910,39982591,639721468,10235543548] 78161 22 60258711257845 [1250575] 78389 4 887 [] 78413 17 4829790549 [5018431] 79573 21 0 [651862015] 79673 6 0 [1274767,20396284] 79717 5 0 [] 79819 5 869 [] 79823 12 32786119 [1307820030] 79859 12 406477283 [5110974])) (middle 88873 18 0 [] (bundle15 82709 2 0 [] 83519 14 583 [] 83801 15 0 [5491982335] 83893 19 11 [42953215] 84151 2 3 [] 84967 9 0 [679735] 85303 6 0 [] 85711 22 543110427641168203 [] 85843 17 0 [43951615] 86371 6 0 [690964] 86603 10 1779 [5542591,354725887] 86773 4 0 [] 86801 12 0 [] 87197 23 21552584226925 [22858170367] 87263 14 0 [1396204,5584830,89357308,5718867964]) (bundle15 89047 1 0 [712375] 90101 22 2119353087 [23065854,94477746175] 91621 13 0 [2931871] 91697 16 0 [1467151] 91853 2 0 [] 91871 1 0 [] 92537 3 0 [1480591] 92597 1 0 [] 93017 22 162801 [1488270,95249407,6095962110,1560566300671] 93391 6 0 [] 93421 2 0 [747367] 93693 6 3785461 [1499087,2998174] 94159 3 979 [753268] 94211 3 383 [] 94327 4 0 [754614]))) (middle 107419 11 0 [13749630,219994110,879976444] (middle 101981 1 0 [] (bundle15 94891 5 365 [12146044] 95119 1 601 [] 95377 23 7138099801 [763015] 95581 6 489 [764645] 96433 1 0 [] 97051 3 0 [776406] 97309 9 68239731 [] 97927 26 0 [200554495,821471215615] 98047 26 1441363096584541 [] 100447 28 38977907 [205715455] 101293 22 98199300439 [3241375] 101321 14 329 [] 101443 22 6623117787501 [51938815] 101503 20 18388806759497963 [] 101783 4 0 []) (bundle15 102073 22 1423010070178906561 [13378912254] 102773 3 0 [] 103051 16 3657 [] 103129 34 52036217137639466347083518372866688677011338150383 [13200510,13517324287,13841740070910] 103141 15 29545 [825124,844931070] 104521 25 371 [856236030,3507142787068] 104557 17 76901 [] 104637 2 597 [] 106079 1 0 [] 106271 14 0 [1700334] 106303 19 255 [] 106361 1 3 [] 106483 31 4178443914858788352623 [3407454] 107347 12 0 [] 107393 2 0 [])) (middle 112561 1 0 [] (bundle15 107489 2 0 [] 107543 9 16237287 [] 108253 1 5 [] 108331 12 343 [866647,55465471] 108601 23 35172859146037163795267839 [868807,889659391,14234550268] 108763 6 0 [] 109061 4 0 [] 109081 1 0 [] 109241 9 241 [1747855] 109759 19 164559045731 [878070,224786431,3596582910,57545326591] 109807 14 1145 [878454,3598155774] 109811 5 0 [] 109821 11 15591710810751471 [3514269,899653629] 110471 11 0 [28280574] 111763 11 3 []) (bundle14 112831 4 6111473 [] 113011 10 0 [3616351,14465407] 114133 19 743 [3652254,934977534] 114173 1 0 [] 115043 4 0 [1840687] 115189 2 0 [] 115363 21 5423341 [59065854] 115931 13 0 [29678335] 115937 22 29426760710720529757155405 [1854991,7419967,29679870,1945100091388] 116191 9 0 [929527,3718111,237959167] 116299 4 0 [930388] 116717 15 4178387 [29879548] 119743 1 0 [] 120289 3 241 [])))) (middle 159423 10 0 [2550765,10203071,40812285,81624574,163249150] (middle 139507 12 1755 [] (middle 128831 3 0 [2061294] (bundle15 124273 23 1145 [3976735] 124939 22 139994867307299305 [255875068] 125159 19 262805766399 [] 125593 12 0 [4018974,64303615] 125857 28 0 [65985314814] 126151 4 0 [4036828] 126943 25 12203043537363 [64994814,1039917055,16638672894] 127409 15 0 [] 127439 1 0 [] 127937 5 0 [] 128081 3 0 [] 128161 18 295028867579 [] 128441 2 0 [] 128771 4 0 [] 128829 5 2249 [1030630]) (bundle15 129547 1 237 [] 129701 4 0 [2075214] 129821 12 241 [2077135] 130159 21 133843919 [1041268,66641407,68240801790] 130447 8 0 [1043575] 130603 4 0 [] 131071 35 1785140107785840109 [16777087,268433407,274875809791,4398012956670] 131317 5 0 [] 131623 27 48615 [] 132571 1 0 [1060567] 133477 22 0 [1067815] 134651 10 0 [551530494] 134683 16 9783025 [68957694] 135151 7 329 [69197310] 138619 8 129666498795 [])) (middle 152527 10 0 [] (bundle15 141713 6 0 [2267407,9069628] 141943 23 22233317 [1162797055] 142423 6 0 [] 143891 18 0 [150880649214] 144847 20 343 [296646655,4746346495] 145013 20 3785571 [9280828] 146407 14 8149601 [] 147533 8 0 [2360527] 149503 27 1735 [5016488247294] 149507 4 1860219779 [] 149587 3 0 [] 149641 19 589 [1197124,306464767] 150343 16 455 [4810975] 150613 23 340187 [77113854,315858354174] 150727 14 57754599 []) (bundle14 153337 16 0 [314034174] 153373 1 0 [] 154051 29 230053042011 [1232404,20191772670] 154591 17 343 [4946908] 154659 3 0 [1237269] 154713 1 0 [] 155383 29 0 [20366360575] 155629 17 329381257734922912481 [19920510,318728191] 156959 2 0 [] 156997 2 0 [1255975] 157193 7 0 [] 157693 13 0 [1291821055] 158369 2 0 [] 159133 10 329 []))) (middle 189281 13 5501 [] (middle 171677 19 73859 [703188990] (bundle15 159587 17 1097 [2553391,163417084] 159631 7 0 [81731071] 159641 3 241 [] 159763 6 1759 [] 165373 3 0 [] 165481 1 0 [] 166783 13 1995 [] 167473 15 1016568825189 [21951021054] 167863 21 10155574735 [85945855] 168401 4 0 [] 169291 9 6081523 [1354327] 170371 25 1462771393643517599957247 [5451870,21807484,5582716924,5716702134270] 170581 23 5396505904103655 [5589598204,89433571327] 170593 23 255 [22359965694] 171413 13 407819830853 []) (bundle15 172007 14 4932512683775727 [2752111] 172741 6 365 [] 173459 3 0 [] 173527 12 3 [] 173869 7 605329965505 [] 180191 22 2139 [2883054,11808997374] 183613 4 323 [] 185039 6 0 [11842495] 185497 2 0 [] 186449 23 495 [] 186521 4 0 [] 186721 27 1038116843 [23900287,1566329274364] 186821 1 0 [] 188409 5 0 [24116349] 188689 4 2137 [])) (middle 202891 24 12062049217 [1623124,25970047,103880188,106373316607] (bundle15 189683 3 0 [3034927] 189751 26 12544190109939 [1518004,6072030,388610044,6217760764,1591746756607] 190433 2 0 [3046924] 190461 3 633 [] 190753 25 446569676129 [6400608567295] 191161 6 3 [24468604] 191479 2 241 [] 192659 3 0 [] 194437 17 5465 [398206974] 195967 26 0 [] 196583 5 0 [12581311] 202057 3 0 [1616454] 202579 11 0 [1620630,6482527,1659527167] 202591 26 130089458442420821 [] 202597 12 4179173 []) (bundle14 203611 9 2001 [1628887] 206987 5 0 [] 207119 9 0 [13255614] 208163 16 3215130698563821 [53289727] 208351 2 0 [] 208807 25 96472218616263 [] 209261 2 0 [3348175] 210943 30 349 [] 211201 24 12345380198007267 [6758428,27033724,27682537471] 212953 24 14042109 [109031934,7145516957694] 213653 14 241 [3500490750,14001963007] 214527 15 0 [13729727,439351294] 214617 2 0 [3433870] 216281 1 0 [])))))
set_option maxRecDepth 8192 in
theorem t9ok : t9.valid = true := by decide +kernel
def t7 : RowTree := middle 72343 10 0 [] t8 t9
theorem t7ok : t7.valid = true := validNode (by decide +kernel) t8ok t9ok
def t3 : RowTree := middle 18829 21 13623103805677245350861 [150629,38561788] t4 t7
theorem t3ok : t3.valid = true := validNode (by decide +kernel) t4ok t7ok
def t12 : RowTree := (middle 319449 3 0 [10222367] (middle 266953 20 31201 [] (middle 247777 20 118605802390101 [31715455] (middle 223087 18 0 [456882174,116961837054] (bundle15 216449 4 0 [13852735] 216661 9 495 [] 217201 30 1407203462553978729 [27801727,28468969470] 217853 7 1271 [] 218471 11 0 [] 218693 13 0 [3499084,13996351,223941628,3583066110] 218803 3 0 [7001694] 219517 15 44893 [28098174] 219613 9 495 [7027614] 219647 5 359 [] 220853 7 0 [3533647,56538367] 220993 18 0 [7071774,1810374654] 221003 2 0 [3536044] 221369 2 0 [] 222259 19 7107928670841 [1778068,7112287]) (bundle15 223453 3 1271 [] 223901 2 0 [] 226119 6 329 [7235807,14471614,28943229] 226157 11 0 [3618511,926339068] 226173 2 0 [] 226441 24 1201816488813 [7246110,115937788,118720299004] 228223 26 0 [116850174] 230057 14 160391 [] 231871 16 0 [1854967,118717948] 232381 18 13713639 [475916284] 232579 4 0 [] 232711 12 0 [] 237539 13 0 [15202495] 244621 10 0 [1956967,500983807] 244777 2 0 [1958214])) (middle 256421 2 1259 [] (bundle15 248539 12 0 [31812988] 248677 3 867 [] 249727 23 0 [511440895,8183054334] 250477 5 235 [2003815] 251113 12 0 [128569854] 251263 9 0 [8040414] 252451 4 0 [2019607] 252499 14 0 [129279484,517117950] 253921 27 6629579278953 [8520174927870] 253951 22 133891400968193227 [2031607,32505724,130022911,133143461887] 254689 7 0 [32600191] 254731 11 1377 [32605567,2086756348] 255763 18 323 [] 255909 3 323 [] 256153 7 1365 []) (bundle15 256667 18 416991819 [4106668,65706751,4205232127,16820928510] 257529 3 1241 [8240927] 257657 4 0 [] 258301 22 758858471 [2116001790] 258641 25 6275313 [] 259391 5 3 [4150254] 260317 18 627 [2082534] 260633 1 3 [] 260893 8 0 [] 262111 35 19606423838705448090940039493468489 [2096887,2198746431487,2251516345843710] 263167 23 12304619 [] 263203 23 845 [8831627165695] 264127 8 0 [] 264149 3 0 [] 266827 12 2645 []))) (middle 303067 10 0 [620681215] (middle 289591 1 0 [] (bundle15 268927 21 0 [2151415] 269291 17 16263477365 [] 269623 9 2781 [] 270281 13 0 [4324494,69191935] 270303 4 0 [17299391] 278077 4 0 [] 278563 14 731989067 [142624254] 278587 17 9612969207 [] 278993 11 7255 [17855548] 280643 4 323 [4490284] 283681 3 0 [9077788] 284407 25 25849 [36404095,2385778835454] 286639 4 0 [2293108,9172444] 287401 8 0 [2299204] 287771 15 3159 [4604335]) (bundle15 290047 21 3799 [2320374,594016255] 292351 8 0 [37420927] 293389 3 0 [] 294601 9 0 [] 294691 12 56510691 [9430111,37720444,2414108670] 294751 9 4461 [9432028,603650047] 295019 3 0 [] 295609 10 25315 [37837948,605407228] 296077 17 61475602773 [155229618175] 296533 2 0 [] 297259 8 0 [9512287] 298967 12 2552349045 [76535548] 299281 15 183245800572633329 [9806839807,39227359231] 300823 14 0 [9626334] 303043 1 0 [])) (middle 313819 5 0 [2510550,10042207] (bundle15 303881 11 329 [] 303893 2 0 [] 304329 7 7913845 [] 306053 6 2845897091 [] 306673 12 164558391759 [] 306847 24 627 [] 307687 7 0 [] 307711 20 1135906924327684557 [10083074047] 308101 21 106432307857117135077 [39436927,10095853564,40383414270] 309387 1 0 [] 309823 20 0 [] 311239 12 24759763 [2489908,637417471] 312643 20 224451 [10004574] 313671 2 0 [5018733] 313727 7 3 [5019631,20078524]) (bundle14 313907 1 0 [] 315209 6 0 [] 315283 23 229 [10089055,161424895,661196374015] 317119 1 0 [2536950] 317251 4 485 [] 317627 1 3 [] 317633 20 0 [5082124,325256188,83265585151,1332249362428] 318253 6 0 [] 318761 10 16370527 [] 318813 3 0 [] 318823 9 867 [] 319019 14 849 [20417214] 319253 10 0 [5108044] 319423 11 365 [])))) (middle 407221 16 180544545299743819 [3335954430] (middle 374771 4 0 [] (middle 347567 1 0 [] (bundle15 319789 4 0 [2558311] 333121 3 0 [10659870] 333391 1 383 [] 335683 27 2665 [171869695,43998642174] 340553 13 0 [5448847,1394905084,5579620350] 340861 24 145633987530854088945 [10907550,174520830] 341119 15 28795 [2728951,174652924,698611710] 342847 11 0 [] 343423 9 29385 [] 343541 20 715080913 [87946494] 343543 17 255 [] 344413 2 0 [] 345337 6 0 [2762695,44203134] 346597 2 331 [] 347167 6 0 [2777335]) (bundle15 347719 17 577 [44508028,11394056188,182304899068] 349051 13 125363241971 [178714111,2859425790] 349183 21 2923 [] 352213 22 241 [180333054] 361699 6 0 [] 366787 8 0 [46948735] 367289 6 837 [] 370877 5 0 [5934030,23736127] 370981 1 0 [] 372569 24 973 [] 372641 20 22070755 [1526337535] 372851 21 4194222317 [5965614,24435163135] 373381 20 129763034079 [3058737150,783036710908] 373787 11 1042315897 [23922367] 374723 8 721 [95929084])) (middle 388111 27 153988525380662576971 [3104887,12419548,794851324,3179405310,50870484988] (bundle15 374783 15 31095 [23986108,95944447] 376779 3 0 [] 377299 10 56509261 [3018391] 377359 2 0 [3018868] 379163 6 0 [6066604] 379171 7 0 [3033364] 379349 8 28537 [] 379471 7 0 [3035764] 379501 13 2175 [3036004,48576127,194304511] 379553 19 6827690541799 [388662268] 380829 18 91474517 [194984445] 382307 2 0 [] 382897 2 0 [] 384977 24 169436365159 [394216444,6307463167,100919410684,25835369136127] 385277 7 341 [98630910]) (bundle14 388747 21 455 [] 391711 27 14343568546744039438303380673 [3133687,3208896510,205369376767,210298241810431] 393143 10 66766843 [] 393213 13 987582058193 [1610600447] 398653 14 5587273 [] 401719 23 3752259 [13479452868607] 401749 15 3397 [3213991,51423871,822781950] 403987 8 0 [3231894] 404071 8 485 [] 405133 9 0 [] 405157 12 960350663 [] 405511 23 14669399621 [207621631,212604551164] 405781 21 1122208657162495 [3246245,3324157950] 406003 2 0 []))) (middle 439221 8 5718471 [7027535] (middle 425083 8 0 [] (bundle15 407297 16 32686309 [104268028,6673154044] 408601 4 0 [] 408673 7 0 [209240574] 408703 17 0 [3348094974] 412567 13 51658983 [52808574] 413501 5 0 [] 413633 20 636907 [6618127,26472508,423560190,27107852287,1734902546430] 413963 9 0 [423898108] 414227 4 0 [] 416299 11 24903 [3330388,13321564] 416671 1 365 [] 418303 10 451205 [] 418521 2 449 [] 424561 2 0 [] 424687 10 0 []) (bundle15 427327 15 80823797 [14002651135] 428023 12 371 [] 429727 19 485 [] 430097 3 0 [] 430133 9 0 [440456188] 432431 7 0 [6918895] 432703 4 0 [] 433939 23 470587949291 [888707071,910036041727] 435073 7 0 [] 435737 10 0 [6971788,27887164] 436817 3 489 [] 436997 11 331 [6991950,27967807,1789939710] 437369 2 0 [] 437723 13 282904441520866537 [112057084] 439121 3 0 [7025934])) (middle 457087 10 0 [] (bundle15 439283 7 0 [112456447] 441659 18 11 [452258815] 441709 3 583 [] 441823 12 0 [3619414014] 441977 2 0 [7071631] 442067 1 0 [] 444517 18 1042367841 [] 445183 8 763 [] 446833 17 5390667 [58567294974] 450683 16 21469750608103 [] 451351 20 1498678903375 [14443231,231091708,924366847,946551652348] 452181 1 0 [3617445] 452321 5 0 [] 455041 3 0 [14561310] 455857 6 973 []) (bundle14 460883 11 0 [29496511] 461137 4 0 [] 463741 16 54084073 [59358844,15195865084] 463747 14 0 [] 463773 4 601 [] 464383 8 0 [] 464579 18 1270628711 [] 465139 19 1684886483846893 [3721111,59537790,975467184124] 465271 7 0 [] 466849 2 359 [] 466887 2 495 [] 471391 10 0 [] 475049 20 0 [] 488683 5 0 [15637854])))))
set_option maxRecDepth 8192 in
theorem t12ok : t12.valid = true := by decide +kernel
def t13 : RowTree := (middle 698357 16 231 [44694847,11441881084,183070097404] (middle 579109 4 0 [4632871,18531484] (middle 522401 2 0 [] (middle 511829 9 28919 [32757055] (bundle15 489241 4 0 [] 497059 1 0 [] 499423 28 0 [255704575] 499561 7 41435519 [] 499651 22 22296050085629823762805 [16372563964,261961023484] 499711 39 16119939907788784616061 [255852028,268280300306428,4292484804902908,17169939219611647] 500993 5 0 [8015887] 503809 10 7661959104217 [64487548] 504649 13 489 [64595068,258380284] 507811 11 132040043 [64999807] 507901 22 78319 [1065145597948] 509561 12 1501 [2087161854] 509903 2 0 [] 511743 5 0 [8187887,32751549] 511779 1 0 [4094229]) (bundle15 511837 5 0 [] 512347 9 0 [4098774,65580414,1049286654] 513113 2 0 [] 513661 2 0 [4109287] 515023 10 30591 [16480734] 515031 4 627 [4120247] 515141 2 0 [8242255] 515267 1 0 [] 518089 5 3752827 [16578847] 518947 1 0 [4151574] 519283 10 0 [16617054] 520633 11 0 [266564095] 521761 3 0 [4174087] 521791 8 1879 [16697308] 522071 2 365 [])) (middle 565531 3 0 [] (bundle15 524221 33 11796392790324835240807 [1099371118591,281439006359551] 524287 35 90977 [4194294,67108734,1125897759358974] 526363 14 1759 [] 528127 20 7941841249533 [] 528383 6 0 [135266047] 528823 11 27107 [] 535051 10 3851467 [17121628,68486527,1095784444] 537847 24 11976959 [4302774] 537853 14 255 [] 538901 19 205397 [8622415,2207338495] 540573 8 1011 [17298333,276773375,553546751] 557113 12 0 [] 557117 11 0 [35655484,570487807,2281951228] 558211 4 0 [] 561937 1 0 [4495495]) (bundle15 565861 1 0 [4526884] 566809 21 1432677106860409317 [18137887,72551550,18573197310,297171156990] 566851 4 0 [18139231] 566869 19 20202061 [18139807,1160947711] 566911 28 264354384067 [1161033727] 567281 1 0 [] 567331 2 11 [] 569923 2 0 [] 572311 32 1200287883202784883421747408605 [4578484,73255804,1172092927,75013947390,19203570532348] 573217 7 5587547 [] 573241 6 0 [18343708,73374844] 575531 10 0 [] 576571 1 0 [] 577459 1 479 [] 578671 14 26231113 [4629364,296279551]))) (middle 632861 7 6517 [10125775] (middle 602983 14 29393 [308727295] (bundle15 580009 7 31146587 [] 580093 22 18761687 [1216543195135] 585727 22 1133 [19193102335] 589321 2 0 [4714567] 589991 19 14205163 [9439855] 590089 12 329 [] 590131 6 0 [18884188] 590731 2 0 [4725847] 593389 1 0 [] 597887 3 0 [9566190] 597943 10 0 [] 599549 1 0 [] 601537 11 0 [] 602113 17 0 [308281855] 602143 6 3 []) (bundle15 605501 21 479 [] 607791 1 0 [] 607829 1 0 [] 608673 3 597 [] 618721 11 421636423846609865 [4949764,79196287] 619601 15 5292881 [9913615] 622477 20 349 [4979815] 625663 20 633 [5125431294,82006900734] 626303 2 455 [] 627031 9 4178671 [5016247] 627121 1 0 [5016964] 627413 11 1365 [160617724,2569883647] 627437 2 0 [] 627637 4 0 [] 630463 25 7455471 [])) (middle 670069 19 939040674399355 [5489205247] (bundle15 633349 2 0 [] 633433 1 0 [] 634111 3 373 [5072887] 634619 2 0 [] 635213 1 0 [] 637373 8 0 [] 637691 9 0 [10203054] 637957 2 0 [] 638347 14 2651 [20917354494] 638513 4 0 [] 638859 4 0 [20443485] 639007 19 5 [81792895] 640603 1 0 [] 666199 5 0 [] 666709 11 103826123 [5333671]) (bundle14 671101 21 991 [85900924] 671743 6 0 [] 671957 2 0 [10751308] 681487 22 2261 [5451894] 682237 20 1019810660675 [87326334] 682603 20 410796267 [] 688027 13 0 [] 690833 8 69195363 [11053327] 692623 15 0 [] 692813 10 0 [44340028,177360127] 694397 17 93689955307 [177765628] 695533 3 1381 [] 695539 2 0 [] 698093 18 14205259 [])))) (middle 833311 1 0 [] (middle 770047 33 248591157107783090767 [403726401535,6459622424575] (middle 747233 1 0 [] (bundle15 698881 38 824953693949150720303548489 [5591044,5725233148,1500835519397887,96053473241464830] 699007 33 5423469 [89472894] 699997 12 0 [89599615] 704383 29 485 [5770305535] 711547 1 0 [] 711583 14 229 [] 720763 22 0 [1511549566974] 732401 13 74990165 [11718414] 733529 5 0 [] 734669 9 1629 [47018814] 744241 3 0 [5953924] 745231 21 373 [95389564,1526233087,6251450728447] 745597 21 0 [95436415,390907559935] 745951 18 488457167 [1527707647,6110830591] 746701 5 0 []) (bundle15 749181 5 0 [5993445] 749183 8 0 [767163390] 753339 3 0 [24106847] 754597 7 2243 [] 754813 1 0 [] 758341 9 54509911 [6066727,97067647,1553082367] 758669 5 0 [48554814] 758719 2 0 [] 758911 12 51758923 [1554249727] 758941 10 0 [6071524,388577791] 759001 20 45620325028623139189 [6072004,24870944764] 761701 1 0 [] 762889 15 0 [97649790,390599167,24998346750] 765113 6 1605 [12241807] 769907 23 765449177 [12318511,788384767,12614156287,50456625148,201826500604,3229224009724])) (middle 810343 22 751 [414895614] (bundle15 776221 30 158156308711 [397425150,1589700607,416730476183550] 776371 1 0 [] 777367 23 0 [6218935,1592047614] 783421 21 256149267527716337 [25069468,1642952916990] 783487 33 41140981 [26920408334729215] 786271 27 5395427 [6441132030,412232450047,105531507212287] 786333 4 0 [] 786431 12 7653961 [] 797179 14 453 [1632622590] 797263 15 1123 [25512414] 803497 21 0 [] 807847 7 0 [6462775] 807973 12 72958689 [] 808099 1 0 [] 809881 8 0 [25916191]) (bundle14 810367 22 0 [6482934,103726975,26554105854,6797851099134] 810919 6 0 [] 810991 8 47530705 [103806847] 811561 21 4523912835 [6807867097084] 815593 12 0 [417583614] 816481 20 63094506049 [1712284762111] 817099 11 591 [1673418748] 825019 16 40913123 [] 825331 10 3752527 [422569470] 825343 13 2627 [422575615] 826991 8 737 [211709695] 831233 8 0 [212795644] 832597 8 5423341 [] 833261 1 0 []))) (middle 884963 1 0 [] (middle 866521 7 0 [6932167,110914684] (bundle15 835189 9 1365 [26726047,106904188,1710467070] 836979 1 0 [] 836981 1 0 [] 843673 21 4045 [26997534] 847979 6 371 [] 850523 3 0 [] 851863 26 1455714481915769 [6978461695] 853567 2 583 [] 859001 1 0 [] 859339 7 3885127 [] 859771 8 4725 [6878167,27512668] 860147 2 3271 [] 860303 3 0 [13764847] 864973 20 25157 [] 865399 7 497 [6923188]) (bundle15 868321 22 4371750682621365879 [111145087,444580351] 871427 13 5295315 [892341247] 872297 6 1247 [223308031] 873343 12 2663 [] 874003 13 0 [7159832574] 874771 13 10480791 [] 875303 3 0 [] 875921 1 0 [] 877951 6 483 [] 878053 8 0 [449563135] 878449 8 26865 [28110367] 878567 8 365 [14057068] 883411 7 0 [113076607] 883803 1 0 [] 884073 6 0 [])) (middle 930847 8 51888363 [] (bundle15 892351 15 3888249 [456883708] 893593 1 0 [] 903151 7 3183 [] 904087 7 0 [] 904207 9 2157 [] 904627 6 1395 [] 912881 12 637 [233697534] 913063 10 0 [] 913183 9 0 [467549694] 923093 1 0 [] 927593 3 0 [] 929317 8 237 [] 929527 7 0 [] 930277 24 0 [487733067775] 930829 8 1889 [29786524]) (bundle14 942847 21 3799 [1930950654,30895210494,494323367934,7909173886975] 962359 11 9781861 [123181948] 977353 8 0 [500404735] 979507 2 0 [] 979849 10 0 [7838788,501682687] 994183 15 81733 [509021695] 998299 6 241 [] 999241 22 93791 [127902847,2046445567] 1001083 6 0 [] 1004743 12 237 [32151775] 1006729 21 85737701 [8053830,515445247,2061780988,527815933950,8445054943231] 1007491 22 130200846679 [515835391,8451447062524] 1009441 19 2692946581163488564887875 [] 1015423 25 7941655741017 [32493534])))))
set_option maxRecDepth 8192 in
theorem t13ok : t13.valid = true := by decide +kernel
def t11 : RowTree := middle 489229 2 0 [3913831] t12 t13
theorem t11ok : t11.valid = true := validNode (by decide +kernel) t12ok t13ok
def t15 : RowTree := (middle 1493341 13 583 [191147647,764590588,12233449470] (middle 1227169 17 240745 [9817350,39269404,157077631,10052968447,40211873790,643389980668] (middle 1122803 7 0 [] (middle 1051073 23 14231916660269826685 [269074684,17220780028] (bundle15 1023713 1 0 [] 1024693 10 0 [32790175,524642815] 1026667 18 373 [8213334,131413374,33641824254] 1027219 6 0 [] 1030623 3 3395 [] 1035431 6 0 [16566894,265070334] 1037597 1 0 [] 1037647 2 0 [] 1038437 6 0 [66459964] 1040257 26 64440055 [545394262014] 1043051 18 132797983827 [] 1043801 2 0 [16700815] 1044793 2 0 [] 1048447 31 54680306005 [8387574,34355511294,549688180735] 1048573 39 733 [8589910015,35184271425534]) (bundle15 1052683 13 29433 [33685855] 1056553 20 28661 [] 1057663 10 2121 [] 1073021 6 0 [17168335,274693375] 1075693 21 0 [34422175,550754815,8812077054,2255891726335] 1077197 8 0 [68940604] 1077823 16 2372949247 [] 1078517 11 3885567 [69025087,276100348,1104401407] 1081123 15 0 [] 1113769 11 688965339 [35640607] 1114223 3 0 [17827567] 1114243 13 359 [] 1115873 12 5292363 [71415868,285663487,4570615807] 1115959 13 5587581 [2285484031] 1116361 9 3885927 [571576828])) (middle 1186561 18 477557047873 [38881230847,622099693567] (bundle15 1133561 3 0 [] 1135501 11 521453799 [9084004,36336028,581376510] 1137559 19 26354714001731 [2329720828,149102133244] 1139311 14 733 [36457951,145831807] 1144621 20 7512725340881 [2400444219388] 1149731 15 341 [] 1151083 21 2627 [589354495] 1155547 18 235 [147910015,37864964094] 1157341 16 88855921613 [] 1159891 9 96384205141 [] 1169023 16 3581 [37408734,598539774] 1170751 14 0 [38363168767] 1171313 4 0 [74964028] 1180217 1 0 [] 1184257 9 0 [2425358334]) (bundle15 1195813 14 11977821 [612256254] 1196009 9 0 [1224713215] 1196977 10 731 [] 1198907 3 0 [19182511] 1200631 7 0 [9605044,38420190,614723071] 1202083 18 24703 [615466495] 1202743 9 1661 [38487774] 1205797 14 323 [9646374] 1206253 13 341 [38600094] 1209221 2 0 [] 1214879 5 0 [77752255] 1215399 2 1387 [] 1215563 1 0 [] 1217343 2 0 [] 1217803 19 8144737 []))) (middle 1356457 2 0 [] (middle 1270531 26 129090250985 [10164247,162627967,2602047484,41632759807,170527784173567] (bundle15 1230751 11 3019 [2520578047] 1236727 20 3451 [9893814] 1236841 11 4783653237 [] 1244953 13 0 [637415934] 1248913 14 0 [639443455] 1254061 7 591 [] 1254181 2 0 [] 1254893 10 603 [5140041727] 1254907 8 0 [160628092] 1254909 4 14533973 [] 1260013 2 0 [] 1260823 6 0 [] 1265591 9 3821 [] 1266571 12 4305 [162121084] 1268993 3 0 []) (bundle15 1271167 17 0 [] 1273051 8 1259 [10184407] 1275241 1 1395 [] 1275307 15 0 [163239295,2611828734] 1276543 12 715 [] 1277011 5 0 [10216087] 1277389 1 0 [] 1277743 12 355 [] 1278101 4 0 [20449615] 1280471 1 0 [] 1331087 20 6517 [21808529407,1395745882108] 1333417 8 0 [170677375] 1334527 14 0 [170819455,2733111294] 1342933 17 1586807805 [] 1354459 4 0 [])) (middle 1388197 15 4804528483 [2843027455] (bundle15 1358671 19 17429552013302245 [43477471,695639550,2782558207,712334901244] 1359241 12 5719361 [2783725567] 1359487 5 0 [10875895] 1362211 11 887 [43590748,11159232510] 1362967 13 0 [] 1362973 13 0 [] 1364983 12 0 [11181940734] 1367003 2 365 [] 1374329 14 483410269 [22517006335] 1381523 8 5393787 [] 1381801 2 0 [11054404] 1381939 2 0 [] 1384427 9 0 [88603324] 1385647 8 0 [] 1387661 1 0 []) (bundle14 1388209 15 355 [177690748,181955330047] 1396207 11 0 [] 1396373 7 3291 [357471484] 1397761 24 0 [11182084,178913404,45801832447,732829319167] 1399771 12 130201242749 [] 1423057 3 0 [11384454] 1441781 22 15877483 [1511816953854,24189071261694] 1446811 3 631 [] 1465201 5 589 [11721607,46886430] 1469137 8 0 [] 1469143 4 237 [] 1479677 17 3357214613029501 [] 1490707 13 1601 [190810494] 1491403 20 577 [47724894])))) (middle 1729723 5 485 [] (middle 1620733 24 5426027 [51863455,212432715774] (middle 1528693 3 365 [] (bundle15 1498269 5 0 [11986149] 1498831 9 6763 [191850367,767401471] 1499133 8 2925 [] 1507181 2 0 [] 1514057 3 721 [] 1516637 7 31082623 [] 1517023 11 4183533 [] 1517293 10 0 [] 1517309 11 0 [97107775] 1517311 10 3850571 [48553950,3107452927] 1517321 7 0 [] 1517881 15 2396079739 [12143047] 1518001 10 41695 [12144007,48576028] 1518007 29 973 [194304895] 1518721 2 0 []) (bundle15 1553371 1 0 [] 1554607 20 5587575 [12436855] 1554733 24 194251 [796023294] 1564481 14 42215 [] 1566847 22 0 [] 1568767 14 0 [200802175] 1572607 20 403752441 [51531186174] 1572663 4 0 [] 1572861 6 0 [12582887] 1594231 19 1579060043826009 [12753847,52239761407] 1606783 15 16564573 [822672895] 1615567 1 591 [] 1615693 8 0 [] 1616413 1 0 [] 1620631 19 234689317798104312594663 [51860190,53104836604,3398709542911])) (middle 1689607 24 3883515 [] (bundle15 1620757 1 0 [] 1621951 1 0 [] 1628041 6 1773 [13024324] 1628509 1 0 [13028068] 1628581 1 0 [13028647] 1646051 2 0 [] 1648033 3 343 [] 1650259 8 1641 [844932604] 1654531 18 52277100915 [] 1656743 18 8059 [] 1674023 1 0 [] 1674241 30 96374047205 [13393927,53575711,3511137861631] 1674271 14 743 [] 1685503 37 229 [231653768393916414] 1687243 20 15762271191269 [221150314495]) (bundle14 1694561 22 26201 [6940921855] 1695007 1 0 [] 1698751 11 0 [] 1699513 13 10436839 [] 1700501 8 359 [] 1703923 24 0 [54525534,13958537214,223336595455] 1707121 1 0 [13656967] 1709213 18 2044748485 [] 1711919 8 0 [] 1717537 8 0 [] 1717879 1 0 [] 1719541 7 235 [] 1720529 10 40911739 [] 1729123 2 0 []))) (middle 1806257 16 77138662998375 [115600447,462401790,118374858748] (middle 1756927 11 323 [] (bundle15 1730797 9 483 [13846374] 1733041 9 0 [55457308,887316991] 1733593 10 1783 [] 1734623 1 0 [] 1742821 12 0 [13942564,3569297407] 1742947 21 20957566944081 [14620899147774] 1744403 8 9848135 [27910447] 1747813 7 0 [55930015] 1747831 2 0 [] 1747841 1 0 [] 1747987 10 0 [3579877375] 1750463 6 0 [28007404] 1750879 7 589 [] 1756127 6 0 [449568508] 1756883 8 453 []) (bundle15 1756963 4 0 [56222815] 1756991 6 0 [] 1757181 2 0 [14057445] 1766777 3 0 [] 1767323 1 0 [] 1767341 1 0 [] 1767721 22 255 [56567071] 1767943 13 0 [905186815] 1769879 2 0 [] 1770463 9 0 [] 1770761 8 0 [] 1778071 8 0 [227593087,910372350] 1784513 8 6114151 [] 1787113 15 0 [57187614,14640029694] 1805269 8 0 [57768604])) (middle 1939387 6 0 [15515094] (bundle15 1808949 3 3025 [] 1808951 3 0 [] 1809253 8 96388591 [] 1811527 12 479 [231875454] 1826593 20 0 [935215614] 1831499 1 0 [] 1840427 10 64438507 [] 1854911 9 43487 [] 1854991 15 867 [59359711] 1857103 13 231 [] 1858027 4 0 [] 1860613 1 0 [] 1866751 19 418464717 [238944124,955776508] 1885567 10 0 [15084534] 1900543 12 1797018075 []) (bundle14 1959451 4 0 [] 1959679 9 0 [250838910,1003355644] 1959697 8 0 [15677575] 1974173 9 2925 [2021553151] 1979041 16 5392865 [] 1982089 20 29114599 [] 1985899 11 721 [15887191,254195068,16268484604] 1994623 22 241 [1021246975,16339951614] 2000569 2 0 [] 2002811 8 1735 [] 2009683 9 0 [64309855] 2013457 16 453 [4123559935,65976958975] 2017219 7 757 [1032816127] 2019571 16 12569923 [1034020350,16544325630,66177302524])))))
set_option maxRecDepth 8192 in
theorem t15ok : t15.valid = true := by decide +kernel
def t16 : RowTree := (middle 3035761 12 83746027 [] (middle 2406583 13 1487 [] (middle 2216779 3 231 [] (middle 2087261 18 255 [33396175] (bundle15 2023177 12 0 [16185414] 2029567 29 1285600491 [259784575] 2031103 24 637 [64995294] 2038501 9 64499 [65232030,4174850047] 2046971 3 0 [] 2049193 5 497 [] 2061251 1 0 [] 2067433 11 96503 [66157854] 2069503 24 18763745 [] 2072499 1 0 [] 2080387 21 241 [266289534,68170121214] 2082091 6 0 [66626911] 2083489 19 511627617219 [4369393123324] 2084801 1 0 [] 2087167 5 507 []) (bundle15 2088539 4 25793 [] 2088769 10 483 [4277798910] 2096893 43 91999 [] 2105087 12 8309199 [538902270] 2106613 11 4591 [] 2112511 14 757 [67600350,69222760447] 2137537 6 0 [] 2138807 5 479 [34220908] 2145911 4 1779 [] 2146303 8 365 [] 2155603 12 1345 [] 2155637 9 12403929 [] 2162289 6 34849251 [] 2162413 1 0 [] 2162623 6 0 [])) (middle 2357389 5 329 [18859110,75436444] (bundle15 2217709 12 0 [4541868030] 2228369 7 0 [] 2228501 8 0 [] 2231801 11 235 [35708815,9141456894] 2271001 11 371 [18168007,18604040188] 2279863 20 6079965 [72955614] 2288287 15 8310753 [] 2289247 28 845 [18313974] 2293051 14 0 [73377630,293510524,1174042111] 2302129 11 0 [73668127] 2320207 19 12009795 [1216456687614] 2320373 13 89309773 [37125967,148503871] 2342483 9 0 [37479727,2398702590] 2343151 3 0 [] 2356657 2 0 []) (bundle15 2357527 9 7123 [] 2358007 7 455 [18864054] 2359963 11 178041 [75518815] 2360387 13 0 [37766191,151064767,9668145150] 2366563 4 0 [75730014] 2373247 17 497 [18985975] 2378071 5 597 [] 2382647 8 2509 [] 2388931 4 0 [76445788] 2389759 2 0 [19118071] 2391283 6 237 [] 2397623 2 0 [] 2401151 2 371 [] 2401261 7 0 [19210084,1229445628] 2405791 13 867 [19246324,4927059967,78832959484]))) (middle 2729773 22 0 [357796806654] (middle 2521543 17 49629771 [80689374] (bundle15 2411593 12 0 [] 2411917 15 0 [] 2430803 1 0 [] 2442463 11 47079 [] 2454337 20 962380613 [314155135] 2466721 7 125223277 [1262961151] 2473453 11 4178251 [] 2473531 10 0 [79152991,316611964] 2478403 6 0 [] 2490349 15 3788243 [] 2498471 9 237 [] 2501143 18 0 [1280585214] 2510593 5 0 [] 2512187 2 0 [] 2517953 17 341829 [40287244]) (bundle15 2536063 9 2671 [1298464255] 2541061 9 20530935 [] 2542153 3 631 [] 2550581 8 1601 [652948734] 2550763 9 0 [1305990655] 2550767 5 0 [163249084] 2556191 6 0 [40899054] 2561023 5 331 [] 2645833 6 0 [] 2659507 16 0 [340416894,5446670334] 2664841 7 0 [85274911,341099647] 2679961 12 355 [] 2726887 14 5 [5584664575] 2728909 18 12504649 [21831271,1430734241788] 2729743 18 2627 [])) (middle 2824099 16 0 [22592791,5783754751] (bundle15 2729941 18 63086119497 [] 2729983 5 0 [87359455] 2733929 7 1495 [] 2746997 8 3067 [175807807] 2752093 7 0 [] 2762243 7 0 [] 2763331 8 0 [] 2763893 1 0 [] 2772169 8 589 [22177348] 2777489 3 0 [] 2781733 7 0 [89015454] 2793131 11 10371551 [] 2793461 14 751 [] 2795521 24 1056167409 [22364167,357826684,1431306751,22900908028] 2799319 17 6687277397 [358312830,1433251324,5733005311,366912339967]) (bundle14 2883221 19 991 [] 2956687 4 0 [23653495] 2966969 13 0 [189886015,3038176254,48610820095] 2979967 5 0 [] 2980927 16 1139 [6104938494] 2980937 14 0 [190779964,12209917948] 2982761 18 26232135 [195478224895] 2983889 17 1471373721835 [782208598015] 2986981 20 15941991 [95583388,6117337087] 2988313 1 0 [] 2997723 4 0 [191854271] 3014323 12 0 [96458334,24693334014] 3033451 7 0 [] 3035737 5 1117 [])))) (middle 3480361 18 51598419 [7127779327,114044469247] (middle 3264841 6 3427 [26118727] (middle 3145721 8 0 [805304574] (bundle15 3036001 15 1769423739 [97152028,388608127] 3036041 19 1011 [12435623935,198969982975] 3047167 12 0 [390037374] 3058687 13 0 [] 3060229 11 0 [] 3079627 16 117227775 [] 3082421 3 0 [49318735] 3104887 28 52859879653 [24839095] 3109087 17 0 [] 3109213 17 0 [] 3109289 3 0 [] 3128771 15 973 [] 3135487 23 136100627405 [401342334] 3137153 17 12338780127575 [803111167,12849778687,205596459007] 3145719 7 1991 [25165751]) (bundle15 3188461 10 2048971786093 [] 3189097 16 495 [6531270654] 3189181 10 0 [1632860670] 3231769 8 1257 [25854148] 3232783 5 0 [] 3240151 1 0 [25921204] 3241039 6 0 [103713244] 3241471 21 8111339 [] 3241601 6 1133 [] 3242261 4 0 [51876174] 3244513 12 231 [] 3246451 11 6111615 [] 3251699 1 0 [] 3256081 6 0 [26048644,416778367] 3256831 7 631 [])) (middle 3389111 16 235 [867612414,222108778495] (bundle15 3271291 4 0 [] 3292091 1 0 [] 3300973 6 0 [] 3301363 8 627 [] 3309053 10 11980153 [211779390,13553881087] 3312913 6 0 [] 3313903 6 2037 [] 3314827 3 0 [] 3324889 5 4707 [] 3324919 13 837 [26599348] 3329989 4 0 [26639910] 3330391 10 0 [26643127,426290047] 3340927 11 601 [] 3347619 3 0 [26780951,107123805] 3348481 23 162289 [6857689084,1755568406527]) (bundle14 3389977 1 0 [27119815] 3392789 2 0 [] 3400121 4 0 [] 3405823 22 4095603 [] 3407443 22 1271 [] 3432389 6 0 [219672894] 3437407 6 0 [] 3439073 10 7990070853991 [3521610750] 3459317 4 1345 [] 3461593 10 0 [] 3466927 4 0 [27735414] 3467129 6 0 [] 3468113 1 0 [] 3475009 18 1525 [1779204607,28467273724,113869094911]))) (middle 3842917 1 0 [30743335] (middle 3596339 6 0 [] (bundle15 3485641 12 59805 [7138592767,28554371070] 3485849 14 0 [] 3493963 10 0 [] 3495491 7 3787 [] 3496051 1 0 [] 3499087 10 495 [7166130174] 3501397 6 0 [] 3512253 6 0 [112392095,224784189] 3513653 7 0 [56218447,224873788,899495167] 3514267 10 3067 [28114134] 3528949 18 18007511 [] 3533507 5 613 [] 3533521 3 72401245 [] 3534523 8 0 [] 3541331 6 87609283 []) (bundle15 3610807 23 56148309 [462183294] 3616831 11 633 [1851817468] 3652963 21 430811673927 [1870317055] 3667681 14 541169837055959389 [] 3709793 8 0 [] 3710221 9 3291 [] 3712993 3 0 [118815775] 3714943 8 0 [1902050814] 3715447 10 0 [29723574] 3723373 9 1233 [1906366974] 3771133 9 28660559 [] 3800623 6 0 [] 3801059 13 0 [] 3829813 6 0 [] 3830983 2 0 [])) (middle 4076013 10 0 [4173837309] (bundle15 3873109 12 0 [30984871,123939484,7932127228] 3878773 6 0 [] 3919393 7 41447 [125420575] 3966337 18 0 [8123058174] 3971797 11 0 [] 3978689 2 0 [] 3989017 17 62667 [2091393744895] 3995647 26 436536729233241309413954775 [] 4004831 8 891 [] 4007753 7 0 [64124044] 4020223 10 0 [] 4039957 12 0 [] 4046107 9 0 [8286427134] 4046353 9 26721 [129483295] 4063201 19 365 [32505604]) (bundle14 4079647 1 0 [] 4098259 5 341 [131144284] 4099051 1 0 [] 4101211 4 0 [] 4101361 8 235 [131243551] 4111657 6 0 [526292095] 4118561 5 0 [65896974] 4120183 5 0 [] 4121953 1 0 [] 4122481 1 0 [] 4122613 7 4319 [] 4132753 13 1773 [] 4134643 10 0 [] 4141723 4 0 [])))))
set_option maxRecDepth 8192 in
theorem t16ok : t16.valid = true := by decide +kernel
def t14 : RowTree := middle 2019979 16 507 [16159830,64639327,258557311,1034229247] t15 t16
theorem t14ok : t14.valid = true := validNode (by decide +kernel) t15ok t16ok
def t10 : RowTree := middle 1023703 1 0 [] t11 t14
theorem t10ok : t10.valid = true := validNode (by decide +kernel) t11ok t14ok
def t2 : RowTree := middle 216403 12 887 [1772773374] t3 t10
theorem t2ok : t2.valid = true := validNode (by decide +kernel) t3ok t10ok
def t20 : RowTree := (middle 5766431 19 0 [92262894,377908822014,6046541152254] (middle 4825069 1 0 [] (middle 4465471 6 0 [35723767,142895068] (middle 4235263 16 0 [135528415,34695274494] (bundle15 4142269 13 270451 [33138148] 4143893 6 0 [265209150] 4144699 3 26689771 [] 4150289 2 0 [] 4169317 4 633 [] 4174181 3 0 [66786895] 4174327 10 122148405733 [] 4174511 10 6111563 [66792175] 4175083 7 0 [] 4177031 13 0 [1069319935] 4183703 8 733 [66939247] 4194271 28 467874342014262395365 [134216670,549751488510] 4209917 9 0 [] 4210861 11 0 [538990207] 4234747 7 0 [542047614]) (bundle15 4276217 1 0 [] 4280281 1 497 [] 4280407 10 45549 [34243254] 4302847 12 0 [] 4308821 14 589 [17648930815] 4324573 7 0 [] 4324583 5 5111 [] 4325343 1 0 [] 4447771 9 1301398081 [142328668,9109035004] 4456727 3 0 [] 4456843 4 0 [] 4457011 7 355 [570497407] 4460621 12 6363 [1141918974] 4463591 13 11813461 [71417454] 4463887 13 14243395 [])) (middle 4721009 4 1097 [] (bundle15 4490257 1 1227 [] 4495733 11 1477 [71931724] 4514977 6 0 [36119814,577917055] 4524187 1 0 [] 4534471 22 603 [580412284,9286596604,594342182908,38037899706364] 4550041 18 0 [145601308,9318483964,596382973948] 4578493 19 0 [9601795751934] 4579327 17 331 [] 4632799 15 143109330622327 [] 4649089 2 0 [] 4669843 11 467126999 [] 4694059 7 0 [600839550] 4714777 3 0 [] 4715881 1 0 [37727044] 4716031 11 453 [37728244,2414607871]) (bundle15 4746493 37 14091225392764299854189 [2430204415] 4765037 9 479 [76240588] 4775581 18 1495 [611274364] 4777111 3 0 [] 4779391 12 694189167 [] 4782439 4 0 [] 4802521 8 255 [38420167,2458890751] 4805809 6 0 [38446468,615143551] 4811263 9 2633 [] 4811581 11 365 [38492644,615882367] 4811647 16 12573941 [] 4811689 1 0 [] 4811971 4 3153 [] 4813183 19 0 [154021855] 4816873 12 3657 []))) (middle 5409311 5 0 [] (middle 5084671 15 30917 [162709468,10413406207] (bundle15 4843397 7 0 [77494351,1239909628] 4849627 10 349 [] 4859473 3 453 [] 4859497 13 3047 [38875975,159235997695] 4922791 17 2980152905432636637555 [10081875964] 4923007 10 3579 [39384054] 4966081 1 0 [] 4971937 17 737 [39775495,162920431615] 4980109 13 0 [39840870,637453950,2549815804,163188211710] 4980127 18 0 [] 5010023 3 507 [] 5018413 1 0 [] 5049089 10 0 [323141695,5170267135] 5069713 7 0 [2595693055] 5072107 11 3851901 [40576855]) (bundle15 5092243 12 0 [] 5093503 7 0 [162992095] 5101151 11 7946605 [] 5101217 8 255 [] 5101503 1 0 [] 5104303 11 0 [] 5109631 7 0 [2616131068] 5110369 10 11874269577457 [] 5111769 1 0 [40894150] 5116529 12 0 [83829211135] 5123971 7 43434225 [2623473150] 5124073 5 0 [163970334] 5191663 10 0 [2658131455] 5373911 2 0 [] 5375513 1 0 [])) (middle 5544337 16 0 [44354695] (bundle15 5425933 4 0 [] 5437939 6 10274427 [] 5451871 20 7806622010677967690740447233773 [697839484] 5453473 7 1661 [] 5457817 11 2645 [] 5458549 14 139153003663463 [698694268] 5459263 15 0 [] 5493653 8 682869221 [] 5495171 3 0 [87922734] 5496161 3 0 [] 5496821 17 495 [22514978815,360239661054] 5526079 4 95537507 [] 5527657 4 0 [] 5541899 1 0 [] 5543731 9 29269 []) (bundle14 5554657 3 0 [] 5554669 1 0 [] 5555251 3 0 [44442007] 5559409 4 495 [] 5586911 9 467 [] 5586943 16 869 [45768237055] 5591041 22 45277 [45801807868,183207231487,11725262815231] 5596837 7 0 [44774695] 5599753 18 10442989 [45873176574] 5636053 18 7376343779709 [] 5643499 5 241 [] 5648197 6 0 [] 5652637 1 0 [] 5722111 21 855160115974559169 [11718883324,48000546111484])))) (middle 6749383 25 32199 [215980255] (middle 6428629 17 143574218001208009 [822864510] (middle 6066623 8 3752443 [] (bundle15 5766463 23 6490876026530042463005265611 [] 5767157 18 869679744565589 [5905568764] 5863807 19 1513605223 [192145227774] 5913373 3 0 [189227934] 5915279 16 3785087 [378577855,6057245694] 5952937 14 343 [761975934] 5957683 2 0 [] 5961367 19 1867 [47690935] 5965121 14 1377 [] 5973547 19 969 [] 5977481 9 0 [1530235135] 5980591 7 0 [] 5996527 11 1777 [767555455,12280887294] 6028633 13 0 [192916255,3086660095] 6029049 1 0 [48232390]) (bundle15 6090751 10 5587175 [] 6093309 2 453 [] 6113311 16 46191 [782503804,3130015231] 6117347 10 1501124311 [6264163327] 6117473 4 0 [] 6151441 13 18793565 [196846111] 6152191 16 11815139 [196870108,787480447,50398748671] 6160337 20 1094444912428007 [6308185084] 6209773 27 450217577 [813927366655] 6221857 20 0 [203877810174,3262044962815] 6267367 21 66110401 [802222975] 6273923 9 349 [401531071] 6291437 6 0 [1610607870] 6378067 11 453 [] 6378103 17 65023 [])) (middle 6597121 4 479 [211107870] (bundle15 6428671 18 231 [] 6463411 5 43113 [] 6463537 5 237 [] 6484483 7 0 [3320055295] 6492499 16 343799757444137289 [] 6492511 17 229 [850986401788] 6496243 19 231 [851475562494] 6512161 10 7652095 [52097287] 6514303 8 0 [3335323135] 6523921 18 26066296492187273577 [835061884,855103373311] 6528859 4 0 [] 6529681 5 0 [835799167] 6539161 8 0 [3348050431] 6539233 19 206287 [] 6539263 13 0 [209256415,3348102655]) (bundle14 6601543 5 0 [] 6602713 8 633 [] 6616907 4 0 [423482044] 6618127 10 116834663 [] 6629527 19 0 [53036214] 6649837 17 87858272062297 [851179135] 6660781 6 323 [] 6681469 5 0 [855228028] 6681511 12 879 [855233404,54734938108] 6692863 10 0 [] 6694049 3 0 [] 6695299 6 0 [] 6697087 21 473939 [857227134] 6741193 21 0 [55223853054]))) (middle 7071481 2 0 [] (middle 6962521 3 1991 [] (bundle15 6758431 17 27119809 [] 6794881 1 0 [54359044] 6795007 20 1653 [222658789375] 6814873 28 591 [] 6815731 29 11045050788150827874203960198253 [3489654270,13958617084,14293623898110] 6863201 10 9559137 [] 6865651 15 1217 [54925204] 6874699 2 0 [] 6878167 5 1253 [] 6882293 6 757 [] 6882383 1 0 [] 6918503 7 0 [] 6932041 12 83247587 [] 6935093 10 4933 [] 6950431 20 3120054501 [911006892031,3644027568127]) (bundle15 6971791 6 485 [892389244] 6977611 16 31343731 [893134207,914569428991] 6986923 2 0 [] 6991937 20 0 [447483967,458223583228,1832894332924,29326309326847] 6991951 11 3183 [] 6992011 10 1487 [55936087,223744350,14319638527] 7001851 4 23021269 [] 7024543 11 733 [] 7025407 6 0 [] 7026641 15 365 [] 7027591 5 2175 [] 7027711 7 27217 [899547004] 7057147 1 2651 [] 7068151 5 0 [56545207,226180831] 7070143 7 0 [])) (middle 7430893 9 0 [] (bundle15 7072157 16 6152962681 [] 7072581 3 0 [] 7168769 2 0 [] 7201339 3 495 [57610708] 7235751 13 14238045 [115772015,926176125,1852352255,14818818047,29637636094] 7278497 7 0 [] 7303001 5 1601 [] 7305343 8 0 [] 7313407 7 0 [58507254] 7374127 9 60373 [] 7419583 10 355 [237426654] 7419967 9 0 [15196092414] 7424773 18 601 [] 7429237 12 28141 [] 7430287 8 0 []) (bundle14 7446631 6 0 [59573044,953168767] 7469887 10 0 [59759095] 7471047 6 24943 [956294014] 7601219 6 0 [] 7746217 19 4443 [] 7827469 3 0 [62619751] 7827859 1 0 [] 7838773 6 0 [] 7838779 6 0 [250840924] 7927873 5 0 [] 7928863 15 241 [] 7953247 6 0 [63625975,1018015615] 7977547 17 0 [] 7995331 22 162500335756570444255 [1023402364])))))
set_option maxRecDepth 8192 in
theorem t20ok : t20.valid = true := by decide +kernel
def t21 : RowTree := (middle 9960217 14 341 [] (middle 9070549 21 16503339809087543113 [290257567,1161030270,1188894998527] (middle 8425093 17 999 [269602974,4313647614] (middle 8182961 1 0 [] (bundle15 8009689 4 0 [] 8015641 4 0 [] 8033953 10 0 [] 8037943 18 189505 [65846829054] 8038783 5 0 [] 8059801 15 835826920262353255 [] 8062849 19 9848389 [258011164,16512714750,4227254976511] 8092201 6 758628801 [] 8117281 24 710332649 [4255793020924] 8123383 26 0 [] 8125441 19 633 [] 8126401 18 4226863792684367 [65011207] 8126431 18 193547587663 [65011447,260045790,1040183164,1065147564030,4260590256127] 8149943 4 0 [130399087] 8151403 5 0 []) (bundle15 8183921 7 0 [130942735] 8197541 7 0 [] 8197543 6 0 [] 8202379 9 341 [65619030] 8284537 10 0 [66276294,16966731774] 8300567 1 0 [] 8334847 19 365 [] 8337583 1 0 [] 8348021 6 627 [] 8348351 3 0 [] 8349011 12 77055 [133584174,2137346815] 8349043 22 1051047604082736199 [] 8355583 23 4505944447 [] 8360791 5 237 [] 8421463 18 0 [])) (middle 8910151 5 44767 [285124831] (bundle15 8426581 18 9651063 [269650590] 8454143 7 0 [135266287] 8461303 7 0 [270761695] 8470517 10 0 [135528268,542113087] 8538337 1 241 [] 8551037 15 126647050289483 [547266364,35025047548] 8560813 6 343 [] 8605543 16 349 [4406038015,1127945732094] 8605567 12 7403 [1101512574] 8608741 6 0 [] 8609791 19 4358525582528119 [18056040415231] 8617631 6 0 [137882094] 8618357 16 6399672933 [137893708,8825197564] 8648981 12 0 [2214139134] 8650741 4 751 []) (bundle15 8910217 10 0 [71281734,1140507775] 8911597 11 3143 [] 8913871 7 229 [71310964] 8914037 3 0 [] 8920109 3 0 [] 8920901 5 0 [] 8927171 6 0 [] 8927203 7 763 [] 8930827 7 0 [1143145854] 8930941 10 5203 [] 8971523 1 0 [] 8981291 16 737 [] 8991457 8 0 [1150906495] 9029467 13 0 [1155771774,18492348415] 9068641 2 0 [72549124]))) (middle 9572371 3 0 [] (middle 9369931 5 0 [] (bundle15 9081643 8 26433 [] 9084007 11 0 [72672054,18604046334] 9101023 15 2647 [] 9114487 14 0 [1166654335,18666469375] 9151489 11 0 [18742249468] 9156979 12 9557355 [1172093308] 9167749 1 0 [73341991] 9187561 3 0 [294001951] 9239899 4 0 [295676767] 9280403 10 0 [593945790,2375783164,38012530687] 9281491 19 1974551504145763 [] 9339643 8 8012141 [] 9352183 20 75317981 [19612949282814] 9353551 8 0 [] 9369919 2 2001 []) (bundle15 9370493 1 0 [] 9425281 8 169925756381 [] 9430051 6 3067 [] 9430111 6 0 [75440887] 9432061 12 0 [75456487,301825951,19316860927] 9441547 20 0 [] 9458881 7 133482955083 [] 9459001 8 0 [75672007,302688031] 9459487 8 0 [75675894] 9473449 18 7235814128203 [75787591,77606494207] 9492991 16 887 [1244265316350] 9549949 5 0 [76399588] 9551131 8 7422973 [] 9553471 11 0 [1222844287] 9568183 14 1558210299 [])) (middle 9724903 1 0 [] (bundle15 9574051 6 341 [] 9605041 10 2511 [307361310] 9611617 5 0 [76892935,1230286975] 9615451 17 15546296907 [307694431,78769774590,315079098367] 9621943 8 467 [] 9622729 9 47432277 [] 9623161 13 3951715 [307941150,4927058428,315331739644] 9623167 18 7457259 [315331936254] 9640447 4 449 [] 9650023 6 331 [] 9698107 14 5371 [77584854,1241357695] 9718993 18 68459152091 [] 9723117 1 0 [] 9724751 4 0 [] 9724803 2 0 []) (bundle14 9736963 8 373 [] 9811849 10 7663 [] 9813589 19 3883487 [] 9817351 18 705384740120546669 [5026483711] 9837391 1 0 [] 9846013 14 331 [5041158654] 9859231 19 77121 [1261981567,80766820348] 9889589 3 0 [] 9897343 9 0 [] 9914321 19 113016567294710867 [] 9935683 27 6629264807405 [317941855,5087069694] 9943267 11 0 [79546134,1272738174,20363810814] 9943873 22 113083266842865 [5091262974] 9960199 15 1587572807 [20398487551])))) (middle 11931223 21 5980737 [] (middle 11048497 2 0 [88387974] (middle 10217469 4 1995 [] (bundle15 9961453 12 0 [5100263934,81604222975] 10010611 25 61360194385 [20501731324] 10031969 14 371 [] 10034413 8 255 [] 10039277 1 0 [] 10041691 7 31225 [5141345790] 10098841 15 5295557 [] 10098943 16 763 [] 10144213 7 373 [] 10151881 7 489 [] 10168831 6 0 [] 10179223 1 0 [] 10184473 5 1879 [] 10185331 19 515720395 [325930588] 10215809 5 0 []) (bundle15 10221523 4 0 [] 10233047 10 1735975846849 [] 10386671 6 331 [] 10642727 6 0 [] 10672873 1 0 [] 10674439 2 0 [] 10726481 11 2557 [] 10736353 18 7879 [87952203775] 10750883 4 0 [172014127] 10869367 6 0 [] 10873909 7 0 [] 10897687 19 81414371 [87181494,1394903934] 10919893 2 0 [] 10987903 10 0 [5625806334] 10991651 9 343 [175866415])) (middle 11384419 2 0 [] (bundle15 11052173 7 0 [2829356284] 11074019 11 3809 [708737215] 11085007 17 0 [88680055,22702094334,363233509375] 11088673 8 969 [] 11103851 9 1015 [2842585854] 11169653 8 0 [178714447,714857790,2859431167] 11173711 10 0 [] 11184127 18 1839305111767 [89473015] 11191891 4 0 [] 11193631 3 0 [] 11193673 7 0 [] 11199283 10 0 [] 11270773 21 552035 [360664734,92330172415] 11286871 11 6869 [92462047231] 11303497 7 0 [90427975]) (bundle14 11385307 6 2931 [] 11385343 5 0 [] 11442827 11 0 [2929363708] 11532917 15 73893577507045 [184526668] 11534303 22 15495985578611 [184548844] 11635243 5 0 [] 11645519 8 3047 [] 11720857 11 6781 [1500269694] 11737169 9 0 [751178814] 11752421 4 0 [] 11753131 3 3283 [] 11754691 5 2369 [] 11922247 15 591 [] 11922733 8 3963 []))) (middle 12965863 24 33478353 [] (middle 12234899 11 349 [] (bundle15 11984993 9 3752773 [] 11986941 4 0 [191791055] 12053273 4 0 [771409470] 12055627 4 0 [] 12057257 12 26563 [] 12136237 5 0 [1553438334] 12138487 7 0 [1553726334] 12142987 2 0 [97143894] 12143041 4 0 [] 12144007 8 1145 [97152055] 12144031 17 1159380582773 [24870975484,99483901951] 12145423 5 0 [] 12225529 9 0 [] 12229057 3 8033 [] 12229501 1 0 []) (bundle15 12302131 11 96401446251 [] 12319217 17 1094425396447 [12614878207] 12358243 2 0 [] 12392689 3 0 [] 12436729 10 326765494727 [] 12437083 10 0 [] 12451969 14 3753689 [398463007,408026120190] 12534271 19 272518039537 [410722992124,6571567874044] 12535807 33 0 [25673332735] 12540421 9 111333 [401293471] 12582813 12 165284927761896920403 [6442400255,12884800511] 12756769 17 29039221784899 [1632866428] 12855967 18 513688037 [6740229226494] 12963271 4 0 [103706167,414824668] 12965047 10 89637237 [])) (middle 13389713 4 789594561 [] (bundle15 12984703 8 0 [] 12990133 5 0 [] 13026827 2 0 [] 13028863 18 1907 [106732445694] 13031881 5 0 [] 13064353 10 0 [6688948734] 13075129 5 29275 [] 13192579 5 0 [] 13200499 18 11251315789 [422415964] 13202143 14 0 [] 13222913 6 2925 [] 13321537 13 0 [] 13322389 5 0 [106579108] 13363711 5 0 [] 13383277 7 0 []) (bundle14 13390537 9 879 [] 13393927 18 92025 [1714422655] 13394431 16 0 [] 13481563 20 229 [] 13500313 16 0 [110594564094] 13603997 7 591 [] 13621633 18 0 [435892255] 13629811 27 800596476012586923644595560295 [436153948,27913852924,111655411708,28583785398270] 13631383 18 1351 [6979268095] 13631449 29 8995716864842749758167 [1744825468,1786701283324] 13658219 4 627 [] 13663231 31 14436910485253081 [28653872218111,117366260605386748] 13697023 7 0 [438304735] 13731301 10 14671051579436025721 [])))))
set_option maxRecDepth 8192 in
theorem t21ok : t21.valid = true := by decide +kernel
def t19 : RowTree := middle 7995391 25 274076353771 [63963124,1023410044,65498243068,16767550226430,67070200905727] t20 t21
theorem t19ok : t19.valid = true := validNode (by decide +kernel) t20ok t21ok
def t23 : RowTree := (middle 17256271 13 16433647 [] (middle 16159831 17 5423463 [517114590,8273833468] (middle 14839927 12 278135 [] (middle 14140337 1 0 [] (bundle15 13792327 14 5250793827 [] 13864327 7 5351 [110914615] 13866367 5 849 [] 13955033 4 0 [223280524] 13972993 3 0 [] 13975841 16 16729281 [] 13982837 3 0 [] 13984009 18 61425 [447488284] 13984021 5 0 [] 14003561 5 0 [] 14049041 3 0 [224784655] 14054599 6 455 [] 14054611 5 0 [449747551] 14055173 7 425608923 [] 14134201 1 0 []) (bundle15 14141767 16 613 [] 14144539 7 3437 [452625244] 14165897 10 0 [226654348,3626469630] 14166157 11 3271 [] 14166343 3 365 [] 14193901 4 0 [] 14296903 12 323 [457500894,117120229374] 14304133 3 32073 [] 14305591 14 962038803186035 [7324462590,468765605887] 14421809 10 0 [] 14555407 12 0 [] 14604553 22 0 [30627967533054] 14626813 10 3545 [] 14756257 2 0 [] 14839711 11 9535798621 [118717687])) (middle 15906493 6 0 [] (bundle15 14848333 14 235 [475146655] 14859967 7 0 [] 14864383 7 794676721 [] 14884447 9 3265 [] 14932193 6 689993081 [955660350] 14939773 11 0 [478072734] 14941183 8 507 [] 15202409 11 355 [15567266814] 15204323 11 2369 [] 15317893 4 1139 [] 15675361 9 304249 [125402887,8025784828] 15793427 1 0 [] 15855673 12 0 [8118104574] 15867253 14 0 [8124033534] 15895193 4 3679 [1017292350]) (bundle15 15980641 11 2901 [32728352767] 15988771 27 8953108710867681 [] 15990781 23 338349383508444115 [] 15990979 11 1381 [] 16004449 1 497 [] 16020467 13 365 [1025309887] 16029787 6 7165 [] 16031011 5 4051 [] 16075903 5 0 [514428894] 16077451 12 2931 [2057913724,131706478590] 16077463 9 0 [] 16121761 18 63094309237 [33017366527] 16121887 5 2635 [128975095] 16123903 7 76489 [] 16132489 2 0 [129059908]))) (middle 16569073 9 8994714101 [] (middle 16377733 2 0 [] (bundle15 16184389 4 0 [] 16185397 6 0 [2071730815] 16233571 14 0 [] 16248703 15 121393535 [8319335934] 16248823 16 276699 [] 16249951 7 241 [] 16250851 16 603 [] 16252801 14 61491822923 [] 16252861 17 433252809321 [] 16252897 19 323 [130023175] 16302793 3 0 [521689375] 16303933 8 0 [] 16304009 1 0 [] 16308007 9 0 [] 16375647 12 6115685 [131005174,16768662525]) (bundle15 16393513 1 0 [] 16395103 4 0 [] 16404547 15 329 [131236375] 16405397 6 0 [1049945407] 16405433 2 0 [] 16434487 6 601 [] 16437461 3 0 [262999374] 16487141 2 0 [] 16490463 3 0 [527694815] 16530193 6 0 [] 16539241 14 3660759773 [2117022847,8468091388] 16539463 16 0 [8468205054] 16554011 4 3029 [] 16566769 1 0 [] 16566911 2 0 [])) (middle 16842751 17 46037 [538968028,2207613059071] (bundle15 16575463 2 0 [] 16646017 28 0 [133168135,34091042815] 16656727 3 0 [] 16658569 12 26349 [136466997247] 16660279 11 10272999 [133282230] 16660351 22 10122482767934557 [545926381567] 16688773 18 11976933 [] 16696691 8 81249 [267147054] 16696831 6 489 [534298588] 16698011 4 0 [] 16698043 8 3067 [] 16698077 9 507 [] 16699987 14 26232829 [] 16734811 5 237 [] 16777183 32 141293 []) (bundle14 16843573 19 3933 [] 16844683 6 237 [] 16898033 8 9875516005 [] 16900087 15 33112293 [] 16908159 5 469058113 [] 16921573 4 0 [] 17102063 15 34961845076339 [1120800800764] 17121631 5 0 [] 17170301 6 1519 [] 17209291 5 0 [137674324] 17211391 10 5292633 [] 17235151 4 74899019 [] 17235317 11 757 [275765068,1103060284,17648964604] 17239423 16 6691468980965 [])))) (middle 19495943 4 455 [] (middle 18743153 7 2665 [1199561791] (middle 17982931 8 97223 [143863444] (bundle15 17256437 7 25447 [] 17297983 5 0 [553535455] 17298677 16 7946707 [283421523964] 17301471 1 365 [] 17732569 6 62146755 [] 17741641 5 1561612499 [] 17820433 5 0 [] 17826941 6 2641 [] 17827609 4 0 [] 17827741 7 0 [142621924] 17828063 6 0 [285249004,1140996028] 17853967 4 235 [] 17854363 9 0 [571339615] 17963857 1 1381 [] 17982883 6 0 []) (bundle15 18136291 14 3188045727416236818805 [] 18137887 11 0 [] 18238903 13 6367 [583644894] 18313951 17 52403847813499 [] 18333547 5 0 [] 18344407 7 0 [] 18395569 8 4815 [588658207,2354632830,9418531324] 18416651 13 12305151 [] 18416981 10 12402919 [] 18417031 7 6735 [] 18540533 17 15042629157867209295 [] 18563071 26 0 [594018268,9504292351,38929581473791] 18732031 9 0 [149856247] 18732817 4 27773 [] 18736691 1 0 [])) (middle 19127851 12 43201 [] (bundle15 18769831 15 107154133455317096135 [2402538367,38440613887] 18770371 4 46973 [] 18848611 9 2150709459501427 [] 18864121 11 1285714509 [603651868] 18879703 12 359 [9666407934] 18880793 3 975 [] 18918001 8 383 [] 18931291 10 95585 [] 18946897 10 0 [2425202814] 18957217 6 90705 [] 18957823 9 371 [] 18986881 14 14719972317 [607580190] 19060147 10 44025 [152481175] 19108267 2 25699 [] 19110697 5 0 []) (bundle14 19133887 17 5882221 [2449137535,39186200575] 19134103 17 0 [9796660735] 19211191 4 721 [] 19218643 2 0 [] 19248193 4 0 [] 19278463 16 0 [] 19293037 9 0 [] 19347049 3 0 [] 19375613 14 747913713 [] 19396177 7 343 [2482710654] 19396213 12 41843 [] 19398619 8 0 [] 19437961 4 0 [622014748] 19473799 6 41979 []))) (middle 21706291 3 0 [694601310] (middle 20183173 22 7131 [645861535,10333784575] (bundle15 19544353 19 68671162563 [160107339774,40987478982654] 19733641 17 326851655789 [] 19764883 8 1749 [632476255] 19788247 8 0 [] 19791721 8 0 [2533340287,10133361148] 19794689 4 0 [1266860094] 19870153 13 0 [] 19886533 8 0 [10181904895] 19920493 15 795263 [637455775,10199292414] 19922887 9 867 [] 20063959 8 371 [160511671] 20078589 8 5601153248379263 [10280237565] 20081401 4 0 [] 20147863 10 0 [] 20172343 7 59233 [645514974]) (bundle15 20267549 8 1643 [] 20335921 3 0 [] 20369011 10 16236773 [162952084] 20404901 8 979 [] 20416003 3 0 [653312094] 20428133 9 29007 [326850127] 20443891 13 28009 [10467272190,669905420287] 20448223 9 5619949 [] 21269071 2 7935 [] 21318727 4 0 [] 21333257 3 0 [] 21637117 4 0 [] 21669217 7 0 [] 21699907 2 0 [173599255] 21703963 7 1643 [])) (middle 22211437 4 0 [] (bundle15 21747799 5 97637 [173982391] 21795373 8 0 [697451934] 21835873 5 721 [] 21837721 8 331 [174701764] 21839743 10 26829 [] 21844889 6 3395 [] 21940853 11 0 [] 21988051 5 0 [2814470524] 22043647 4 0 [] 22106513 3 0 [] 22148027 10 3285 [354368430,5669894910,90718318590] 22150831 5 0 [177206644] 22170013 8 0 [709440415] 22189409 3 0 [] 22199113 4 0 [710371614]) (bundle14 22219769 9 159169 [] 22220449 6 0 [2844217468] 22325237 8 0 [] 22339327 8 0 [178714614] 22368223 16 69189873 [11452530175,2931847725054] 22368253 26 93759096295 [2931851657215] 22381999 11 131273048413 [716223967,11459583487] 22399681 10 1735 [179197447,2867159167] 22399831 13 628828034690990309 [] 22399903 9 0 [] 22541503 20 0 [] 22544341 30 14401324978544723932107660473451495 [] 22592191 13 0 [722950110,11567201791] 22605217 13 343 [740727750655])))))
set_option maxRecDepth 8192 in
theorem t23ok : t23.valid = true := by decide +kernel
def t24 : RowTree := (middle 29512387 11 0 [] (middle 26639509 2 0 [] (middle 24641489 18 757 [] (middle 24098377 18 891 [49353476095] (bundle15 22884257 8 25677 [] 23065723 23 7457385 [] 23065823 14 0 [369053164,5904850684,1511641776124] 23454481 14 3273 [] 23472881 1 0 [] 23501897 2 2255 [] 23695871 2 0 [] 23735521 4 0 [] 23847391 9 27893 [190779124] 23857573 10 0 [12215077374] 23858617 9 0 [190868934,3053902975] 23859103 9 0 [763491295] 23981723 4 0 [1534830268] 23986111 9 0 [767555548] 24038687 3 0 []) (bundle15 24101859 2 0 [] 24114289 4 449 [771657244] 24114583 7 849 [] 24260261 5 0 [] 24264833 3 0 [388237327] 24267763 9 0 [] 24276943 6 3159 [] 24277117 5 237 [] 24286051 4 28129 [] 24288013 9 42831 [] 24288097 21 1545626181 [3108876415,795872362495] 24358547 3 0 [] 24457627 10 30567 [3130576254] 24468109 8 597 [] 24638387 17 7060199583629671 [])) (middle 25930099 7 0 [207440791,829763164] (bundle15 24648331 1 0 [] 24818671 1 0 [] 24860369 5 28411 [] 24882853 1 0 [] 24887809 13 7272727895787 [796409884] 25034561 16 0 [] 25072651 24 5347 [200581204,802324831,210324640759804] 25079311 10 53825515 [] 25083391 21 2414560763090887767 [3210674047] 25100287 23 1145 [200802295] 25161727 10 16664908317125 [] 25858597 2 0 [] 25914529 4 0 [] 25925551 5 0 [] 25928269 1 845 []) (bundle15 25932797 4 455 [] 25970047 7 0 [207760374,3324166014] 25985023 16 106739 [] 26032193 1 0 [] 26066947 6 25441 [] 26067007 5 1147 [] 26153863 9 0 [] 26156953 13 6751 [] 26304113 2 0 [] 26404339 13 1060089508315485 [3379755391,216304345087] 26404351 7 2175 [] 26407753 3 0 [] 26463701 6 83413867 [] 26472413 5 583 [] 26518489 6 0 []))) (middle 27786271 11 0 [] (middle 27393839 7 0 [] (bundle15 26642843 4 237 [] 26726911 10 1653 [13684178428] 26766511 1 0 [] 26779289 2 0 [] 26788351 13 6781 [13715635708,54862542844] 26789761 18 712086622729278877516667 [] 26997433 13 40911177 [] 27133931 2 3179 [] 27197537 4 3703 [] 27207983 4 1871 [] 27208841 7 2007 [] 27241603 17 12501625 [] 27257983 16 5063 [223297396734,3572758347774] 27259609 21 94758978385357752424286811 [55827679231] 27348991 10 74503747 [875167711]) (bundle15 27462643 10 119259633 [] 27483181 5 0 [219865444] 27502591 8 0 [] 27512573 6 141259 [] 27527167 8 0 [3523477375] 27529169 17 114287 [] 27532411 5 0 [] 27584527 12 509461727 [] 27690991 16 64562626871909 [14177787390,226844598270,907378393087] 27728653 15 255079 [] 27733639 13 5390913 [] 27736973 11 1643 [443791567] 27737569 1 0 [221900550] 27752437 10 61681 [] 27784489 15 73499120550119 [])) (middle 28386271 6 8175 [] (bundle15 27910457 12 0 [1786269244,114321231871] 27951103 6 3791 [] 27951671 5 0 [447226734] 28014271 14 1034117803791691 [57373227007] 28066111 5 20827999 [] 28114099 2 0 [] 28226893 2 0 [] 28230841 13 8019946957431802712415 [] 28272239 6 0 [1809423294] 28276243 3 0 [] 28280407 4 0 [226243255] 28288567 4 343 [] 28327363 2 0 [] 28332049 8 0 [] 28332103 4 0 [906627294]) (bundle14 28491739 2 0 [227933908] 28555073 12 7358461 [116961579004] 28598923 20 11720857109745761 [] 28884211 5 0 [231073687,3697179007] 28900111 9 31981 [] 28943003 3 0 [] 28984321 11 97994916075 [] 28984447 17 0 [231875575,59360147455] 29109037 2 0 [] 29207323 18 131270230347 [] 29212543 24 30415 [] 29217239 7 29929 [] 29228833 18 469239 [] 29447267 10 3739254759 [1884625087])))) (middle 33106001 12 67337498719 [] (middle 32060671 5 4547 [256485367] (middle 30984769 4 1233 [] (bundle15 29671423 5 29385 [] 29676833 4 0 [474829327] 29678153 5 0 [474850447] 29679421 14 451663 [] 29679487 9 14239091 [] 29695453 13 0 [] 29725139 5 0 [1902408894] 29736613 4 1227 [] 29737537 4 0 [] 29879533 9 0 [] 30408617 14 0 [486537870,1946151487,124553695228,1992859123710] 30742729 5 0 [983767327,3935069310] 30742849 8 0 [3935084668] 30795487 9 0 [246363894] 30971959 3 0 []) (bundle15 30984871 18 1004567293 [15864253951] 31275283 6 0 [1000809055] 31350709 3 6079815 [] 31350721 8 715189057 [] 31354921 3 2078309501 [] 31715329 11 81481951 [] 31733293 8 0 [] 31734403 13 0 [] 31890961 4 0 [] 31959331 11 0 [255674647,4090794367,261810839548] 31975711 10 255 [16371564030] 31977481 24 4455454366510344070653 [4093117564,261959524350,1072986211745791] 31981507 21 25315 [4093632895] 31981567 27 483 [] 32024557 16 16635519 [])) (middle 32613943 3 26343 [] (bundle15 32142463 5 0 [1028558814] 32154889 2 0 [] 32247967 16 6275307 [] 32251777 10 751 [] 32251903 20 950036813 [] 32300449 7 349 [258403591] 32319871 7 1037976389 [] 32370823 9 731935977 [] 32374537 7 0 [] 32493697 8 341 [] 32501857 18 26236017 [260014854] 32505727 19 0 [] 32505763 21 6206933 [68169525886975] 32505793 17 3213289350938879 [] 32608101 4 0 [521729615]) (bundle14 32616281 2 0 [] 32636659 6 235 [1044373084] 32751293 3 0 [] 32787553 2 0 [] 32790197 4 881 [524643148] 32790307 10 22234057 [] 32809033 4 373 [] 32809093 8 485 [] 32810887 5 0 [] 32847407 16 1537321807 [2102234047,8408936190,134542979070] 32853329 17 237 [33641808894,8612303077375] 33056521 10 5091 [264452167] 33058603 5 0 [] 33060259 11 0 [270829641727]))) (middle 34471673 2 0 [551546767] (middle 33396451 15 947831373 [273583726590] (bundle15 33112021 17 12844515777 [4238338687,271253676028] 33133411 1 0 [265067287] 33155153 9 241 [530482447] 33157441 2 0 [265259527] 33157553 4 46831 [] 33208447 3 0 [] 33288097 18 507 [] 33292033 25 355 [1117095257440254] 33320557 13 449 [] 33339169 17 881 [1066853404,4267413630] 33367961 3 0 [] 33393107 2 3321 [] 33393371 8 0 [] 33396011 9 235 [] 33396043 8 0 []) (bundle15 33416587 2 0 [] 33422209 9 9552509 [] 33548287 29 73856673646117734317212493 [] 33554167 34 294515 [4294933374] 33683863 12 1347 [17246137855] 33685247 8 12204072005619 [] 33687103 14 0 [1077987295,17247796735] 33804929 3 0 [] 33816571 9 7456627 [] 33882067 7 0 [271056535] 33882103 16 1011 [17347636735] 34199957 8 979 [547199308] 34242121 1 0 [] 34414591 9 374471646713 [] 34418581 3 5699 [])) (middle 36119329 10 64611 [288954628] (bundle15 34473427 20 597 [275787414,70601578494] 34490357 4 0 [551845710] 34508683 7 867 [] 34602909 2 0 [] 34602931 1 0 [] 35483251 10 20825541 [] 35581681 9 470113 [18217820668] 35582167 13 63102533987 [] 35638321 5 869 [285106567,1140426271] 35655481 7 237 [] 35656181 2 0 [570498894] 35683573 5 355 [] 35705251 5 2043 [] 35965849 9 1345 [287726788,18414514687,73658058750] 35965861 15 41065 [4603630207]) (bundle14 36119689 10 22039379 [] 36230611 1 0 [] 36277537 5 0 [] 36400327 13 244943 [291202615] 36457879 10 467 [] 36457951 12 27367 [4666617727,18666470908] 36612607 8 2403 [292900854] 36833291 4 0 [] 36835969 8 1217 [1178751007,18860016124] 37125967 17 0 [19464698986494] 37337803 5 0 [] 37408297 16 752906227 [4788262014] 37412689 6 5979 [] 37412863 13 4701 [19155385855])))))
set_option maxRecDepth 8192 in
theorem t24ok : t24.valid = true := by decide +kernel
def t22 : RowTree := middle 22606993 8 743 [] t23 t24
theorem t22ok : t22.valid = true := validNode (by decide +kernel) t23ok t24ok
def t18 : RowTree := middle 13749619 4 41961 [] t19 t22
theorem t18ok : t18.valid = true := validNode (by decide +kernel) t19ok t22ok
def t27 : RowTree := (middle 48300811 4 0 [] (middle 42666503 2 0 [] (middle 39088603 6 0 [] (middle 38295337 2 0 [] (bundle15 37464053 9 0 [9590797564] 37481873 2 0 [] 37486591 10 5001396479 [299892727,1199570911] 37546969 5 355 [4806012031] 37751893 1 0 [] 37766191 9 75757 [19336289790] 37894273 8 0 [] 37897837 5 0 [] 38204521 7 0 [305636167,19560714750] 38210527 2 0 [305684214] 38220643 15 89506151 [] 38255683 12 485 [] 38268133 11 516217 [] 38272951 13 0 [4898937727,19595750908] 38273023 23 229 [80264346730494,1284229547687934]) (bundle15 38422271 2 0 [] 38424733 3 0 [1229591454] 38489509 1 0 [] 38505463 14 27893 [] 38536609 2 0 [] 38561773 6 3271 [] 38590957 7 0 [308727654,4939642495] 38748811 1 0 [] 38751073 2 0 [] 38792539 5 0 [310340311] 38797201 16 4184809803 [1241510430,19864166911] 38868577 2 0 [] 38875741 1 3271 [] 38969569 13 323 [311756551,19952419327] 39079297 5 16536076149 [])) (middle 40515413 2 0 [] (bundle15 39202951 10 0 [5017977724] 39253883 4 0 [] 39269407 22 113993 [] 39557143 7 371 [20253257214] 39559729 2 0 [316477830] 39561871 2 0 [] 39562891 3 0 [] 39570721 8 0 [20260209148] 39578761 14 989835841605 [5066081407] 39840967 6 231 [5099643774] 39845887 17 241 [20890720403454] 40127917 6 0 [] 40137709 5 0 [] 40154431 6 0 [321235447] 40319593 21 299864965355 []) (bundle15 40535069 5 43097 [] 40656991 9 24677 [] 40673753 1 0 [] 40711903 2 0 [] 40738021 7 5445 [325904167] 40809217 8 0 [] 40809823 4 0 [] 40812431 1 0 [] 40848517 1 0 [] 40854271 9 489 [326834167] 40861573 10 0 [] 40869917 3 0 [] 40985761 5 0 [327886087,1311544351] 40991833 13 1601 [] 42604199 8 9684077 []))) (middle 44772913 3 0 [1432733214] (middle 43952117 5 0 [] (bundle15 42704863 5 975 [] 43067869 3 4201 [1378171807] 43250231 2 0 [692003694] 43289347 13 0 [] 43405963 3 0 [] 43477453 3 991 [] 43495693 3 633 [] 43590593 16 7062278193383 [697449487] 43622281 4 731 [] 43655299 20 1447044017144781 [] 43663189 9 1139 [22355552764] 43663231 13 82659608053089 [357689188351] 43675441 6 765444727 [] 43689767 6 157125 [] 43879187 4 0 []) (bundle15 43966543 5 0 [1406929374] 43966603 5 0 [] 44346241 9 6939869955063 [] 44349241 2 3703 [] 44404291 3 4831 [] 44420401 6 0 [] 44422687 12 497 [] 44439527 7 0 [711032431,2844129727] 44441407 7 0 [355531254] 44678527 10 109633 [91501623295] 44678611 12 3395350237 [91501795327] 44678653 6 0 [] 44695211 15 57983211 [183071584255] 44728351 21 32335 [] 44731051 14 7524046586323 [])) (middle 47617489 2 3449 [] (bundle15 45075073 17 0 [23078437374] 45083221 16 164558950617 [] 45083263 16 231 [] 45088639 19 22626545 [] 45219319 1 0 [361754548] 45935591 2 0 [] 46131667 17 13910357 [] 46136981 15 172129 [] 46137211 20 85737727 [369097684,377956032510] 46581949 1 0 [] 47009647 5 349 [6017234815] 47018803 6 0 [] 47316263 14 226486153471 [193807413244] 47470949 4 0 [] 47471503 14 0 [24305409535]) (bundle14 47690449 7 93795 [] 47694781 16 12304975 [24419727871,390715645948] 47694991 21 39112673 [6104958847,390717366270] 47697857 10 0 [] 47699563 18 2015 [] 47717233 8 0 [] 47724881 16 6852461401 [] 47962531 7 744518725 [] 47972291 3 0 [] 48190633 2 0 [] 48196627 6 0 [] 48196723 17 0 [394827554814] 48203231 7 81021 [771251694] 48229063 7 241 [])))) (middle 52945013 13 241 [] (middle 51022123 7 479 [1632707935] (middle 49217527 13 0 [393740215] (bundle15 48548057 1 0 [] 48553273 2 0 [] 48553859 5 0 [] 48572257 2 0 [] 48576127 7 0 [6217744255] 48576223 18 191179 [] 48746109 7 5590623 [24958007805] 48746111 15 0 [779937775] 48892079 13 0 [50065488895] 48915037 5 1363 [] 48917689 14 0 [391341511,100183427071] 48930047 13 229 [3131523007,12526092030] 49203337 6 25595 [] 49209343 19 62013981919 [] 49211527 16 489 []) (bundle15 49277009 15 63507841255 [] 49282931 17 0 [] 49720547 4 28153 [] 49747297 14 25315 [1630119428095] 49748401 11 355 [] 50063201 18 3886031 [52495071051775] 50137111 13 11982683 [1604387550,410723213311,1642892853247] 50138623 21 97703936355 [] 50142241 17 1147 [6572243812348] 50145301 20 240786383291131 [1604649628,102697576444] 50200193 6 0 [803203087] 50200543 17 0 [] 50200573 13 26747 [] 50317313 11 1913 [] 51018313 14 59135 [1632586015,417942020094])) (middle 51940093 18 7455351 [] (bundle15 51027511 5 0 [408220087] 51414529 5 32635 [1645264927] 51419959 7 229 [] 51428863 8 3935 [] 51711691 1 0 [413693527] 51717067 9 710428125 [] 51717157 12 479 [105916737534] 51835009 8 495 [] 51850111 1 0 [] 51856873 2 0 [] 51860197 6 0 [6638105214] 51876341 4 0 [] 51905281 8 95581 [415242247] 51905407 14 0 [6643892095,1700836376574] 51937153 7 56054473 []) (bundle14 51943411 11 309603 [415547284,1662189148] 51955513 2 0 [] 52026577 10 6255 [416212614] 52107961 6 0 [6669819007] 52249801 17 94692736837 [107007592447] 52296961 3 0 [418375684] 52313803 7 737 [] 52314103 16 2153647221729 [] 52337683 4 0 [1674805855] 52531391 12 753052609 [] 52573301 2 0 [841172814] 52821613 7 31945 [1690291615] 52927391 2 0 [] 52944847 10 2559 []))) (middle 56028533 4 423381825 [] (middle 54781397 6 0 [] (bundle15 53320447 1 1271 [] 53532979 3 3797 [] 53541293 2 0 [] 53562379 1 0 [428499028] 53994763 17 3752319 [] 53995063 13 0 [] 54001561 17 60439203365187 [432012487,28312370413564] 54001663 24 7418309 [113249695563775] 54073681 10 47319 [1730357788] 54270529 6 331930969835 [] 54395027 1 0 [] 54493183 16 5620083 [] 54525523 21 3752909 [1744816734] 54632833 5 0 [1748250655] 54691307 2 341 []) (bundle15 54966361 4 29114981 [] 55025297 5 0 [] 55058419 3 0 [] 55331113 7 601 [] 55381783 5 0 [] 55539979 3 0 [1777279327] 55684873 4 229 [] 55689121 2 0 [] 55820657 7 0 [893130508,14290088190] 55887193 5 41961 [] 55903093 4 0 [] 55936087 7 0 [] 55984837 1 1097 [] 55985407 6 0 [447883254] 56014673 8 0 [57359025148])) (middle 57236741 8 0 [14652605695] (bundle15 56196607 6 0 [] 56203211 8 0 [] 56213431 7 0 [449707444] 56214833 8 373 [899437327] 56447779 1 0 [451582228] 56453659 2 0 [] 56460931 6 0 [] 56538241 1 0 [] 56545833 1 0 [] 56663587 10 143201 [453308695] 56664133 6 0 [] 56747791 3 1879 [] 56754001 3 0 [] 57110527 8 763 [] 57194551 10 597 []) (bundle14 57321577 11 2925 [117394589695] 57676943 5 41313 [] 57772927 9 0 [462183414] 57869281 14 479 [7407267967] 57885797 1 0 [] 57896173 5 0 [] 57968863 8 0 [] 57968893 14 0 [29680073215] 58450753 16 429513299 [] 58496551 15 677458499 [] 58686241 6 373 [7511838847] 59001533 7 1641 [] 59072653 9 355 [] 59347523 6 0 [])))))
set_option maxRecDepth 8192 in
theorem t27ok : t27.valid = true := by decide +kernel
def t28 : RowTree := (middle 76888351 9 227925 [] (middle 67374421 10 96064266483 [] (middle 64930057 12 91515 [519440455,8311047294] (middle 63426721 13 1405 [] (bundle15 59441689 3 61555 [475533511] 59453803 5 5847 [] 59574253 9 453 [] 59736031 19 25052017 [7646211964,122339391487,489357565948] 59768831 15 0 [3917010108414] 60331223 5 483 [965299564] 61575901 13 0 [492607204,1970428830,31526861311] 61590973 12 1147 [1970911134] 62031979 2 0 [496255831] 62558857 5 6391 [] 62619349 4 45435 [2003819164] 62709727 5 0 [] 63172891 1 0 [505383124] 63173461 7 467 [] 63422761 16 905220013237650265 [32472453628]) (bundle15 63465373 3 0 [2030891934] 63548767 7 25411 [] 63831577 20 7270045106909 [8170441855] 63926143 32 3454681 [32730185214] 63955267 20 0 [] 63962953 21 0 [2046814495] 63963007 16 275163 [511704054,8187264894] 63968767 13 2405192817 [] 64502791 20 34418080924013 [8454509821950] 64503427 12 331 [516027415] 64595071 4 0 [516760564] 64600897 8 0 [8268914814] 64639327 7 231 [] 64710637 5 241 [] 64741651 12 5382558661231441 [])) (middle 65786501 3 25541 [] (bundle15 64946143 19 3757851091 [8512620855295] 64979203 20 589 [8516954095614] 64983427 15 28659 [2129376935934] 65003683 13 229 [2080117854] 65003713 16 69853771678687 [33281901055] 65011447 23 0 [8321465214,133143443455] 65215391 2 329 [] 65231989 6 3785053 [] 65502209 3 0 [] 65502809 3 0 [] 65575037 1 0 [] 65582071 4 467 [] 65583103 6 0 [] 65694767 16 10277483 [1051116268] 65749741 3 497 []) (bundle15 65948503 2 0 [] 65961797 7 1117 [1055388748,16886220031] 66120391 4 0 [] 66267457 1 0 [] 66314963 6 0 [] 66572383 16 165788089631103 [] 66576067 22 373 [8521736575] 66584449 26 6111469 [2234203366227964] 66625921 4 0 [533007364,2132029471] 66786763 7 0 [] 66789113 3 0 [] 66848101 7 2417 [2139139231,8556556927] 67108351 26 1280689657 [2147467230,8796025782268] 67268671 24 1365 [538149364] 67362527 15 261729961299 []))) (middle 73499497 3 0 [] (middle 71415871 7 12031423437 [] (bundle15 67412647 14 0 [8628818814,2208977616894] 67763707 5 0 [] 67764223 10 5981175 [] 68440427 11 77253077 [17520749308] 68672951 4 0 [1098767214] 68941037 5 0 [1103056590] 68941267 8 45287 [] 68946853 15 25163 [] 69013153 3 0 [2208420894] 69025087 6 613 [] 70966657 3 4317 [] 71277169 2 0 [] 71310403 5 0 [2281932895] 71414209 2 613 [] 71415811 4 0 [571326484]) (bundle15 71417489 3 0 [] 71417621 5 0 [] 71420257 3 3809 [] 71763131 6 1511 [] 71931563 5 0 [] 71931697 6 0 [575453575] 71931893 9 744697807 [] 71984743 3 0 [2303511775] 72238657 15 0 [577909255,9246548094] 72539977 1 0 [] 72800653 14 109391 [2329620894] 72807961 13 66548956231 [] 73092599 1 0 [] 73268689 12 0 [] 73491217 7 0 [])) (middle 75412873 1 0 [] (bundle15 73667957 12 5713 [1178687310] 73671811 13 17393003066540499 [37719967228] 74153123 7 1659 [4745799871] 74161663 18 5365 [] 74243213 19 482850496355346151 [19006262527] 74675119 4 0 [] 74812027 1 2651 [] 74841541 2 0 [] 74928857 9 0 [] 74941303 1 0 [] 74963603 6 3791 [1199417644] 74973041 7 0 [19193098494] 74973181 9 0 [9596567167,153545074684] 74978881 3 444191437 [] 75397417 5 0 [9650869375]) (bundle14 75440347 3 0 [603522774] 75456487 12 0 [9658430335] 75517669 8 2015 [] 75518801 4 0 [1208300814] 75671521 12 0 [605372164] 75938761 3 349 [] 76012003 13 1749 [] 76528513 10 0 [2448912415] 76536631 6 0 [] 76545829 12 255 [2449466527] 76578841 6 1843422049 [] 76616191 9 229 [] 76728329 2 0 [] 76845859 3 255 [2459067484])))) (middle 86121559 7 59233 [688972471] (middle 80699161 11 518775 [2582373150] (middle 78177103 10 45531 [] (bundle15 76923607 16 0 [9846221694] 76980619 8 26109 [] 77009731 1 0 [616077844] 77181823 8 80601 [39517093375] 77181913 7 0 [] 77388181 2 0 [] 77497771 1 0 [619982167] 77502391 3 0 [620019127] 77507377 3 879 [] 77585041 14 228063 [158894163967] 77793593 1 0 [] 77793727 8 0 [] 77895661 1 0 [] 77939137 8 1755 [] 78167833 3 0 []) (bundle15 78508543 8 241 [] 78538783 13 359 [] 78543499 14 603 [2513391967,2573713375231] 78773671 13 20594943 [10083029884] 79133251 1 0 [] 79136611 9 118637677 [] 79157371 10 845 [162114295807] 79167337 10 237 [] 79179763 2 0 [] 79485463 24 3067 [2667089563222015] 79560097 8 0 [10183692414] 79682047 15 26049 [] 79691149 13 114099405054848495 [40801868287] 80068801 16 30437 [] 80103451 3 373 [])) (middle 81672503 13 1007207116239087 [1338122289148] (bundle15 80785423 12 0 [2585133534,661794185214] 80791169 10 0 [82730157054] 81030563 2 0 [1296489006] 81064693 8 0 [2594070175] 81070069 3 0 [2594242207] 81070109 11 0 [] 81115397 6 489 [] 81153889 8 601 [649231108,41550791167] 81214897 14 231 [649719174] 81314047 8 0 [650512374,10408198015] 81347459 1 0 [] 81475771 3 255 [] 81476041 8 0 [2607233308,10428933247,41715732990] 81619457 6 583 [5223645247] 81619637 2 7879 []) (bundle14 81708541 8 110608975 [] 81739823 2 41673 [] 81754093 5 0 [] 83082887 16 404187381949843403 [21269219068,1361230020607,5444920082430] 83093321 7 0 [] 84666619 1 3047 [] 85098763 9 0 [43570566655] 85104223 7 0 [] 85141769 4 0 [] 85208387 10 5203 [1363334188,21813347070] 85338679 6 41599697 [] 85753249 16 10728358355 [] 85768789 14 48195 [] 85885321 18 6007 [2748330270,11257160794108]))) (middle 89583337 1 0 [] (middle 88592107 17 235 [181436635134] (bundle15 86548753 3 0 [] 86548849 3 12080869 [] 86578651 5 731932109 [11082067327] 86690581 4 0 [693524644] 86810263 15 329 [] 86991367 5 125223539 [] 87350953 19 969 [] 87351553 13 950073283 [] 87379429 5 0 [2796141727,11184566908] 87485717 2 467 [] 87948641 2 0 [] 87949301 11 57409 [360240336894] 88373483 2 0 [] 88417373 14 1063303383 [] 88426613 1 0 []) (bundle15 88657811 11 0 [1418524974] 88691339 6 0 [] 88704841 7 37762901885269 [] 88882813 15 0 [11650048065535] 88899619 4 0 [2844787804] 89290091 1 0 [] 89357213 8 2931 [5718861631] 89379851 5 497 [] 89390411 8 329 [22883945214] 89390741 9 0 [22884029695] 89391103 9 583 [] 89456641 12 489 [715653124,45801800190] 89456671 15 37274857 [732829048831] 89544043 9 129659 [] 89578207 4 0 [])) (middle 95435929 9 255 [12215798908] (bundle15 89590027 6 0 [] 90144643 26 48276386883913 [] 90166183 17 0 [2885317854] 90166399 29 20513827089487 [12101929215721470] 90371041 7 404734535 [] 90371131 4 0 [] 91536901 9 0 [11716723324] 92263291 18 110641389 [738106327,755820879871] 92274421 21 22161542042236004385405 [] 94019257 2 0 [] 94632479 7 0 [] 94644337 14 0 [12114475134] 94690819 4 0 [] 95389649 13 7657059 [] 95389793 11 141901 [24419787007]) (bundle14 95444801 6 0 [] 95581441 7 0 [] 95929027 3 0 [767432215] 96381697 2 331 [] 96393127 13 715 [] 97057669 1 0 [] 97113241 12 131620817 [] 97152511 11 4051 [12435521404] 97165567 8 0 [777324534] 97778189 14 0 [] 97795969 15 1653 [782367748,50071536124,12818313248767] 97814491 7 91548565827 [] 98400667 13 10338535 [] 98434321 7 27111 [50398372350])))))
set_option maxRecDepth 8192 in
theorem t28ok : t28.valid = true := by decide +kernel
def t26 : RowTree := middle 59426083 8 3277 [1901634655] t27 t28
theorem t26ok : t26.valid = true := validNode (by decide +kernel) t27ok t28ok
def t30 : RowTree := (middle 118702501 2 0 [949620004] (middle 108720127 7 0 [869761015] (middle 103810561 16 329 [] (middle 100323367 7 146019 [] (bundle15 98553971 13 38814037 [] 99123463 4 0 [3171950815] 99356287 22 331 [] 99356671 16 7851363 [50870615548] 99440903 3 0 [] 99441403 3 0 [3182124894] 99494467 10 449 [] 99496591 7 3786439 [12735563644] 99502849 17 209729711488656757 [12736364668,3260509356030,13042037424127] 99551743 6 0 [] 99615751 16 24987591 [3187704030] 100126211 16 0 [1602019375,410116960254] 100138817 16 602859 [1640674377727,26250790043644] 100266031 7 29639 [] 100278271 20 412724219011384011 [205369899004,210298776584191]) (bundle15 100335583 26 2633 [821949095935] 100388513 7 2663 [1606216207] 100646911 8 0 [51531218431] 102031123 6 0 [] 102036553 7 0 [] 102044119 14 0 [816352950,3265411804,52246588927] 102049621 10 0 [] 102821623 3 0 [] 102858751 12 0 [3291480028] 103449013 1 0 [] 103693087 8 225275 [829544694] 103712431 9 0 [13275191164,212403058684] 103731221 2 0 [] 103752671 8 0 [1660042734] 103771573 1 0 [])) (middle 105643603 7 0 [] (bundle15 103939303 7 0 [] 103940083 12 0 [53217322494] 104047691 2 0 [] 104053153 10 2275 [] 104197711 9 2397 [] 104207939 1 0 [] 104395903 6 0 [] 104474089 15 941717709 [13372683388,213962934268] 104501641 2 0 [] 104580739 3 0 [] 104588569 5 4045 [] 105062441 2 633 [] 105578881 12 8417875412201 [] 105580513 2 0 [] 105643213 2 0 []) (bundle15 105643903 10 0 [54089678335] 105769961 5 0 [1692319374] 105850019 1 0 [] 105854771 2 0 [] 105890047 16 0 [] 106390973 2 5321 [] 107085007 2 0 [856680055] 107146471 8 3752803 [13714748284] 107871433 16 3709065593 [] 107981953 13 2034221429 [] 107990041 16 169489645909 [55290900988] 108003019 14 7874241282639 [] 108003121 15 1477 [221190391804] 108451541 14 0 [444217511934] 108720109 3 0 []))) (middle 112029203 1 0 [] (middle 109996939 3 845 [] (bundle15 108782221 3 2007 [3481031070] 108835213 5 0 [] 108864559 8 5103 [] 108973063 12 1653 [55794208254] 109051903 23 24932567827555 [14293651030014] 109265623 2 0 [] 109292513 8 1271 [] 109562189 5 0 [] 109562797 11 0 [876502375,14024038014] 109575983 1 0 [] 109836161 3 0 [] 109837821 2 0 [] 109837823 6 30307 [] 109851571 12 329 [] 109934107 10 42097 []) (bundle15 110276767 15 0 [882214135,14115426174] 110914561 2 0 [887316487] 110947891 14 4709 [] 111087251 4 0 [] 111088001 5 331 [] 111088373 10 0 [28438623484,113754493948] 111144601 16 3755853 [56906035711,910496571388] 111371329 13 241 [] 111767563 5 0 [3576562015] 111803563 2 0 [] 111857141 3 0 [1789714254] 111859453 3 0 [] 111872059 3 0 [894976468,3579905887] 111872071 5 12306771 [] 111872371 6 0 [])) (middle 115353839 7 0 [] (bundle15 112042417 4 0 [] 112405093 7 891 [3596962975] 112426861 7 0 [899414884,14390638204] 112907593 7 0 [] 113064703 13 1345 [] 113072177 4 0 [] 113105803 9 0 [] 113154451 3 3035 [] 113154529 18 100159209969 [14483779710,231740475390,59325561700351] 113327173 7 0 [] 113328577 2 0 [] 114207113 2 0 [] 114220543 12 46409 [3655057375] 114324733 11 0 [] 114367663 13 16288654075 []) (bundle14 115545823 8 0 [] 115545853 12 341 [] 115600447 12 0 [14796857214] 115736801 3 0 [1851788814] 115787071 5 383 [926296567] 116673961 4 881 [933391687] 116861023 5 3791 [] 116901283 16 0 [] 116916001 16 3850481 [239443970044] 116916223 19 0 [] 117378949 7 9850611 [] 117380239 16 63641272917 [15024670591] 118002683 6 235 [1888042927] 118145179 3 5245 [945161430])))) (middle 133577963 1 0 [] (middle 128958847 15 3290433 [16506732414] (middle 125238667 3 757 [] (bundle15 118726921 6 837 [] 118881397 5 0 [] 118931011 9 4825 [3805792350] 118951969 8 0 [951615748,15225852030] 119518183 17 633069 [] 120661621 7 6341312767 [] 121633859 4 0 [] 121634467 6 483 [] 122965453 2 0 [] 123151801 5 489 [15763430527] 123154543 5 0 [] 123154837 15 1867 [15763819134] 123954499 5 507 [] 124063939 1 2007 [] 125101171 2 1529 []) (bundle15 126015451 2 0 [] 126346909 15 1357 [1010775271,1035033878527] 127255423 8 0 [] 127640353 14 6167413603 [] 127648057 12 58483374573 [] 127836937 12 32784985 [] 127860223 17 1749 [65464434175] 127880209 19 0 [65474667007,261898668028] 127910473 14 4855 [65490162175] 127926013 19 913639 [65498118655] 128082667 5 0 [] 128162329 6 2137 [] 128238277 3 0 [] 128861311 14 14906016743 [1055631859708] 128958721 15 124422028881 [1031669764,16506716287,4225719369724])) (middle 131028181 7 0 [] (bundle15 129006853 12 20627815 [] 129059839 1 0 [1032478711] 129262471 1 4065 [] 129278647 6 175095 [] 129482587 3 4305 [] 129498889 3 0 [4143964444] 129852187 16 5241 [] 129860113 11 0 [1063814045694] 129891361 15 2625726635339255 [4256280117244] 129950473 11 1897 [4158415134] 130022401 12 235 [16642867327,66571469308] 130400819 6 0 [8345652415] 130415597 3 0 [] 130447369 3 6901772379 [] 130464907 12 0 [16699508095]) (bundle14 131389487 8 4677 [2102231791] 131474059 5 24762989 [] 131483929 1 0 [1051871431] 131589847 4 0 [] 131834923 3 0 [] 132241471 2 237 [] 132629827 8 0 [] 133152769 16 715 [17043554428,1090787483647] 133168771 19 56457248620867 [1090918572030] 133341289 2 0 [] 133417093 13 3789945 [] 133470853 3 75385 [] 133486271 16 20824655 [] 133573451 1 0 []))) (middle 142842739 5 3886541 [] (middle 136816591 14 173353281814129603325 [] (bundle15 133584077 2 0 [2137345231] 133584341 7 7891 [] 133599859 2 0 [] 133690741 5 0 [1069525927,4278103708] 133696159 10 0 [1069569268,68452433407] 134718943 7 1147 [] 134724797 12 798638315 [] 134725567 8 0 [] 134741759 14 0 [2207608979455] 134742007 7 349 [1077936055] 134825941 15 3219149965991383744979 [] 134825983 7 231 [] 135396343 3 961 [] 135511387 3 0 [] 136799827 8 0 [1094398614]) (bundle15 136971659 4 3321 [] 137346557 3 0 [] 137363063 3 341 [] 137688703 12 618725 [4406038494,70496615935] 137755621 2 869 [] 137876981 10 1357 [2206031694] 137893877 12 1007524083969241 [] 138051583 10 2559 [] 138304783 4 0 [] 141933283 12 0 [4541865054] 142319539 2 343 [] 142615517 5 3933 [] 142624493 5 0 [] 142831733 2 0 [] 142834903 7 0 [])) (middle 146450389 7 0 [18745649788] (bundle15 143543377 5 0 [] 143692729 7 0 [4598167327,73570677247] 143707883 2 0 [2299326124] 143801491 1 0 [] 143863393 7 495 [] 143969383 9 0 [4607020254] 144469993 8 0 [] 144477313 7 0 [] 144692497 6 3533 [] 144699817 2 0 [] 145072027 4 62077 [] 145118369 1 0 [] 145591969 16 2243 [74543088124] 145607479 11 37763489385825 [18637757310] 145911223 14 0 []) (bundle14 146754469 10 264629171951 [] 146982307 6 0 [1175858454] 146982361 4 0 [1175858887] 147164551 6 106595 [] 147333197 3 1241 [] 147338623 12 235 [1206997999614] 147338741 5 0 [] 148157473 14 597 [] 148158391 1 255 [] 148297193 1 0 [] 148486447 8 0 [] 148503443 13 10438133 [] 148504063 11 0 [1216545284094] 148504567 15 5981803 [1188036534])))))
set_option maxRecDepth 8192 in
theorem t30ok : t30.valid = true := by decide +kernel
def t31 : RowTree := (middle 178780811 3 1867 [] (middle 162694871 4 0 [2603117935] (middle 154344277 1 0 [1234754215] (middle 151584289 2 0 [1212674310] (bundle15 149434489 12 231 [] 149607673 2 0 [] 149633023 7 0 [76612107775] 149634943 11 0 [1225809453055] 149857667 4 0 [9590890684] 149882563 1 0 [] 149903491 6 0 [1199227924,4796911711] 149921791 9 0 [19189989244,307039827967] 149945213 7 1907 [] 149945939 5 0 [9596540094] 150880633 5 0 [] 150885391 3 0 [4828332508] 150912967 6 329 [] 151343041 9 5817559 [19371909247] 151573393 4 0 []) (bundle15 151868251 6 879 [] 151869331 6 113011 [] 151887871 11 443899591 [1215102964] 151895047 16 3173963 [] 152664541 10 7019 [] 152818591 14 349 [1222548724] 153047683 6 0 [] 153064063 9 0 [4898050014,78368800255] 153073189 18 389436519984699061367023 [19593368190] 153866623 11 2635385967 [] 153966121 1 0 [] 153970591 8 78037 [4927058911] 153984553 3 0 [] 154082659 4 323 [] 154148257 7 0 [])) (middle 159093793 8 341075 [5091001375] (bundle15 154754773 1 0 [] 155004721 1 0 [] 155494499 1 0 [] 155850463 10 125511 [] 155878561 9 968282607 [] 156354103 3 355 [] 156354721 14 131285369699 [5123431497727] 156814057 3 0 [1254512455] 157077409 8 3153 [] 157528711 1 0 [] 158256841 2 0 [] 158315497 15 0 [] 158334523 15 107617 [20753222598655] 158611951 5 63583 [] 158989123 16 0 []) (bundle15 159101377 14 7389 [] 159353983 11 0 [] 159363487 9 331 [] 159363943 14 229 [] 160073681 10 331 [] 160137499 11 16433475 [] 160154581 6 0 [1281236647,5124946588,20499786367] 160492249 1 0 [] 160510639 3 329 [] 160628717 3 0 [] 161141543 2 0 [2578264687] 161583001 1 235 [] 162120961 2 0 [1296967684] 162429643 6 0 [] 162628093 12 47530621 []))) (middle 174459871 8 31153499 [] (middle 170416693 6 0 [] (bundle15 162965491 10 231687456835551 [83438331391] 163236821 3 495 [] 163238689 9 8763601909315 [20894552188] 163239197 5 0 [] 163249573 1 0 [] 163459637 2 0 [] 163479549 9 0 [1307836390] 163479551 6 100155975 [] 163508213 3 0 [2616131404] 163566079 2 0 [] 163586029 5 331 [5234752927] 163728917 3 0 [] 166186513 6 0 [] 168496823 1 0 [] 169334953 1 0 []) (bundle15 171527731 7 0 [] 171689261 15 3395 [] 171720481 9 124541 [1373763847] 171864193 12 0 [5499654174] 172243117 11 0 [22047118975] 173000797 4 0 [] 173096809 6 31065 [] 173097283 3 0 [] 173097571 5 323 [5539122268] 173352841 1 0 [] 173391223 5 0 [] 173878291 1 0 [1391026327] 173909887 5 0 [] 174362371 9 1387 [22318383487] 174362983 6 4195 [])) (middle 176781889 8 0 [5657020447] (bundle15 174460927 7 0 [] 174539783 7 25025 [11170546111,44682184447] 174670603 1 0 [] 174673567 5 12075367 [] 174702883 7 45368939 [] 174717601 15 43631045 [357821646847,22900585398268] 174717643 1 0 [] 174971353 1 0 [] 174971423 2 0 [] 175797247 7 0 [] 175876481 7 480276301 [] 175898591 13 767 [720480628734] 175898623 7 329 [] 175900769 6 1097 [] 176327657 1 0 []) (bundle14 176805961 2 0 [] 176834933 2 0 [] 176848417 3 0 [] 176851961 1 0 [] 177184303 12 383 [] 177385441 12 8095752376435 [] 177691477 4 63227 [] 177758107 6 0 [] 177758141 12 0 [] 177770917 5 0 [1422167334] 177789649 5 0 [5689268767] 178569281 2 0 [] 178759361 3 0 [2860149774] 178760353 16 5347 [])))) (middle 205668223 8 7914441 [] (middle 194983043 1 0 [] (middle 190493983 9 0 [97532919294] (bundle15 178781471 6 343 [] 178781867 5 3579 [2860509868] 178913281 8 5424107 [] 179055991 5 323 [] 179166601 3 0 [1433332807] 179179831 6 1217 [] 180353653 19 597 [] 180737527 11 5601701447 [] 183106187 15 5511835419427707 [] 184526581 20 975 [1511641751550,386980288397308] 184549013 13 1748904526183 [2952784207] 187794703 6 0 [] 187795409 7 0 [] 188040869 4 589 [] 188049517 3 0 [1504396135]) (bundle15 190751503 6 845 [] 190763257 17 7712743 [100014886486014] 190872823 17 329 [] 191249563 8 0 [97919776255] 191888863 7 155859 [98247097854] 191888887 8 237 [24561777535] 192786127 1 0 [] 192786889 10 781099023943 [1542295110] 192803231 11 0 [] 194060887 8 231 [] 194118509 2 0 [] 194213401 3 0 [] 194215523 7 495 [49719173887] 194288377 2 455 [] 194331133 13 0 [1591960641535])) (middle 200253377 8 0 [] (bundle15 195591937 14 0 [1564735494] 195651763 6 3017 [] 195755929 4 0 [] 196044169 4 229 [] 196845361 13 7345813373785 [403139299327] 196870111 24 873460408548215 [403189987324,25804159188988] 197096191 14 26201 [403652999167] 197130737 14 574193780589 [] 198536647 10 631 [25412690814] 198689087 7 591 [] 198712831 22 31080685 [1589702647] 198989569 12 237 [101882659324,407530637310] 199005823 16 0 [] 199102471 17 79446245 [1592819764,1631047442431,104387036315644] 199233409 6 0 []) (bundle14 200277443 16 228605 [12817756350] 200523871 11 89640135 [102668221948] 200548351 17 35519237554216130445530751 [] 200555743 14 294733 [6417783775] 200581207 14 81127 [] 200669701 9 30443 [] 200776643 15 5547519087 [13158098075647] 200777791 10 0 [6424889310] 200801921 15 0 [13159754694654] 201325053 5 0 [3221200847] 204061441 8 6765 [] 204073033 8 0 [] 204088237 10 0 [417972709375] 204099199 28 99513178827452402243 []))) (middle 214306783 17 373 [109725072894] (middle 209045401 3 6783 [] (bundle15 205684201 1 0 [] 205695487 7 195029 [] 205709311 17 4510558585687454990695 [6582697951,421292668924,6740682702847] 205716127 18 4450429384836943 [] 206863273 2 0 [] 207334721 3 0 [3317355535] 207378247 1 0 [] 207386071 2 0 [] 207386173 5 0 [] 207457633 1 0 [] 207505331 7 92143 [53121364735] 207755203 5 0 [] 207880153 13 3668033507 [] 208536053 2 479 [] 208765471 10 690011231 []) (bundle15 209230873 18 1228651648373 [6695387935] 210125437 10 0 [26896055935] 210406361 5 0 [] 211106209 7 3886273 [] 211234699 4 47053 [] 211261063 5 2409 [] 211287193 4 0 [] 211287661 1 0 [] 211730123 1 0 [] 212063093 10 974538305 [217152607230] 213131743 4 0 [] 214058881 18 5076567155 [109598147068] 214059007 18 4815 [] 214233457 3 0 [] 214279861 2 0 [1714238884])) (middle 219151757 4 373 [] (bundle15 214987883 3 0 [] 215717353 10 449 [] 215950723 17 969 [] 215979979 13 492873327 [27645437311] 216903103 10 0 [] 217070051 5 0 [] 217413713 1 0 [] 217440253 11 0 [6958088094] 217670717 4 5721301 [] 217708931 2 0 [] 217741553 6 0 [3483864847] 217971073 7 0 [6975074335] 218103379 22 455 [6979308127] 218571683 3 28659 [] 219125423 11 438001 [56096108284]) (bundle14 219674429 4 0 [14059163455] 219701131 3 1133 [] 219702319 10 0 [28121896828] 220259227 1 0 [1762073815] 221539181 1 0 [] 221626493 3 0 [] 221895773 3 0 [] 222175619 5 0 [14219239614] 222414847 15 341 [455505606655] 223282627 6 467 [] 223283551 10 73353305 [] 223580683 2 0 [] 223613441 6 0 [] 223741897 8 0 [28638962815])))))
set_option maxRecDepth 8192 in
theorem t31ok : t31.valid = true := by decide +kernel
def t29 : RowTree := middle 149425387 7 0 [] t30 t31
theorem t29ok : t29.valid = true := validNode (by decide +kernel) t30ok t31ok
def t25 : RowTree := middle 98435053 16 203215487207 [] t26 t29
theorem t25ok : t25.valid = true := validNode (by decide +kernel) t26ok t29ok
def t17 : RowTree := middle 37463347 9 7495 [4795308415] t18 t25
theorem t17ok : t17.valid = true := validNode (by decide +kernel) t18ok t25ok
def t1 : RowTree := middle 4141757 9 0 [] t2 t17
theorem t1ok : t1.valid = true := validNode (by decide +kernel) t2ok t17ok
def t36 : RowTree := (middle 285231089 3 0 [] (middle 255719521 10 583 [] (middle 233803903 7 0 [] (middle 226296703 9 0 [7241494495] (bundle15 224059121 6 0 [3584945934] 224071447 1 0 [] 224112499 1 0 [] 224500567 13 941653871 [] 224528761 5 715 [] 224812771 7 627 [] 224853721 8 0 [1798829764] 224859331 7 0 [] 224873779 1 0 [] 224882801 1 0 [] 225809137 2 0 [] 225815017 1 2021 [] 226129361 2 0 [3618069775] 226144307 1 0 [] 226181381 2 0 []) (bundle15 226323481 1 0 [] 226633151 1 0 [] 226642267 2 0 [] 226656751 2 3657 [] 226963351 7 323 [] 228890551 6 0 [1831124404] 230167963 13 525680971 [] 231090961 2 1259 [] 231091711 10 3437 [] 231544031 4 94657 [] 231977311 12 0 [7423273950] 232913167 9 241 [] 233699593 9 0 [119654191614] 233744383 11 0 [119677124095] 233803681 15 2054043096676457 [])) (middle 241368961 2 0 [] (bundle15 233831779 15 30277 [29930467711] 234389279 5 371 [] 234748309 4 0 [] 234758947 4 0 [] 235578107 11 0 [15076998844] 237707971 3 0 [7606655070] 237903937 11 59759 [487227262974] 238151149 10 0 [487733553151] 238267999 1 0 [] 238942433 11 224605 [] 238944127 12 0 [1911553015] 239015171 5 0 [3824242734] 239058943 6 0 [] 239073447 8 46214798288745 [] 239075327 5 0 [15300820924]) (bundle15 245031943 1 0 [] 246308263 5 0 [] 246309067 9 205693 [] 246309661 6 778085349 [] 247878049 3 6889 [] 250840717 4 0 [] 252678409 7 0 [] 253317121 11 0 [2075173855228] 253675657 6 0 [] 254510953 8 231 [] 255265123 13 6007 [130695742975] 255295627 20 189447789163 [2042365015] 255311743 27 5873753 [130719612414] 255327769 16 3488979 [32681954430] 255658267 18 13100892911 []))) (middle 264894491 9 0 [4238311854] (middle 258996277 5 0 [] (bundle15 255721471 23 261786812871 [2045771767] 255813121 8 0 [32744079487] 255850531 19 42566623480819 [130995471871] 255850591 9 231 [2046804724,32748875647] 255852511 16 208898210440102866911 [2046820084] 255873859 8 27733 [] 256053409 1 0 [2048427268] 256293601 8 1511 [] 256327471 13 0 [2099834642428,8399338569727] 256338781 1 0 [] 256483393 2 0 [] 257755009 12 0 [] 257950081 2 0 [] 258087043 9 0 [8258785375] 258557311 13 7454955 []) (bundle15 259752001 12 1460584206173 [] 259979263 12 3694485365 [133109382654] 260045791 18 158686954203 [33285861244,532573779967,2130295119868,136338887671804] 260046847 18 613 [] 260831467 4 0 [] 260844289 7 1257 [2086754310,8347017244] 260864789 3 0 [] 260894719 5 589 [] 262010849 5 0 [] 262321301 2 0 [] 262331383 1 0 [] 262778927 9 964576449 [] 262779067 15 1541091904247 [8610744467454] 263847187 5 0 [2110777495] 264603103 4 0 [])) (middle 270760663 5 0 [8664341214] (bundle15 265082147 10 36948695 [] 265260413 1 0 [] 265274609 3 0 [] 265873277 2 365 [] 266305411 14 12030628315 [2130443287] 266713351 20 7653597 [8739663085567,559338437476350] 266972351 9 0 [68344921855] 267169067 5 26109 [] 267329983 13 887 [] 267539851 3 0 [] 269450879 2 0 [] 269483261 14 1085837164915 [] 269496781 12 235 [137982351868,2207717629950] 269496823 18 386249 [] 270399473 3 0 []) (bundle14 271022257 1 0 [2168178054] 271056379 10 62013883379 [] 273599653 7 0 [] 273761581 1 0 [] 274692983 1 0 [] 275378143 11 677474543 [] 275380171 2 0 [2203041364] 275382271 14 5858425 [2203058164] 275765071 13 488329055 [] 275872421 3 0 [4413958735] 275917301 8 0 [] 276052229 4 0 [] 276103157 10 29393 [] 276778997 2 627 [])))) (middle 308006173 16 1081052132361669 [2523186569214] (middle 299847937 2 0 [] (middle 293510527 11 0 [] (bundle15 285479743 5 0 [] 285670517 1 0 [] 287692493 3 0 [] 287726221 5 5599281511 [9207239070] 287726483 4 0 [] 287922463 4 0 [] 287938663 9 0 [] 288924403 6 479 [] 288942943 11 2663 [147938786815] 289542601 12 17195168321011197 [37061452927] 291663583 10 0 [149331754495] 291791233 5 0 [] 292352663 1 0 [] 293023231 21 5423463 [] 293510467 6 0 [2348083734,37569339775]) (bundle15 294666289 10 0 [] 294671827 9 0 [] 294671861 2 29173 [] 294687371 6 0 [] 294687751 5 0 [37720032124] 296938387 5 0 [] 296971763 5 0 [] 297009133 14 27371 [] 298868533 5 0 [] 299657633 4 961 [] 299715301 3 0 [] 299759377 4 0 [] 299769149 6 0 [] 299806981 6 0 [2398455847,38375293564] 299837813 3 0 [])) (middle 303720121 6 0 [] (bundle15 299854399 1 0 [] 299854411 4 1782171855 [] 299892727 11 3395 [] 300290251 7 780124667 [] 300326311 4 449 [] 300326911 11 467 [615069513724] 300370249 5 159699 [] 301607041 1 0 [2412856327] 302145563 8 7125 [309397056508] 302918851 1 0 [] 303146299 8 28759891525861 [] 303149761 6 483 [38803169407] 303152233 5 2403 [] 303288157 4 0 [] 303324577 5 489 []) (bundle14 303775741 15 5881554191483561427781 [9720823710,155533179390,2488530870270] 303792127 15 191958467429 [] 304943827 1 77429 [] 305636041 6 0 [] 305636161 4 0 [9780357151] 305637181 19 4224885801307706110723023 [156486236668,10015119147007,160241906352127] 305711071 8 0 [39131017084] 306151423 15 0 [] 306181783 10 28791 [] 306313459 4 6517 [] 306464617 7 0 [39227470975] 307383751 1 1011 [] 307907881 11 0 [39412208767,157648835070] 307945471 14 0 [157668081148]))) (middle 324461441 2 495 [] (middle 316489981 10 2868822895 [10127679390] (bundle15 308042563 10 757 [157717792254] 308295907 6 371 [] 308725357 4 0 [] 308727637 5 0 [2469821094] 309970627 2 0 [] 311137293 7 195638399371231573 [] 311700703 7 196573 [9974422494] 311700799 5 0 [9974425564,39897702268] 312712223 11 435994965 [1280869265407] 314031017 6 30463 [20097985087] 315056821 10 91493 [2520454564] 315096487 11 583 [] 315097087 17 54192563665 [] 315495391 11 14238671 [] 316274323 5 0 []) (bundle15 316630843 4 0 [10132186974] 317222239 4 26691197 [] 317940643 13 9454181 [10174100575] 318168163 2 0 [] 318184543 9 231 [10181905374] 318202147 10 173155 [] 318242209 13 12855495533 [2545937671,10183750687,162940011004] 318766477 7 5607 [2550131815] 320235961 3 62800469 [] 320236801 1 48237 [] 320339357 13 1293005812819 [20501718847,5248440025084] 321062627 3 0 [] 321101653 4 633 [] 321255021 1 31607 [] 321257471 4 0 [5140119534])) (middle 340833547 13 29523 [] (bundle15 326473129 5 37738571 [] 326473631 10 441664461 [] 326474357 2 0 [] 326476771 3 0 [] 326649983 2 0 [] 326795263 9 0 [10457448414] 326959103 4 0 [] 327016429 1 0 [] 327880081 8 0 [10492162590,41968650364] 336918811 1 0 [2695350487] 338167591 3 25841 [] 338170019 2 0 [] 338171339 3 0 [] 340355047 3 0 [] 340416409 8 3657 [10893325084]) (bundle14 340833581 9 31737 [] 343034521 7 0 [] 343440961 12 1537258979 [] 343722523 5 715 [] 344028113 2 0 [] 344589529 7 0 [11026864924] 346677361 5 25983 [11093675548] 346681171 2 0 [] 346705459 2 0 [2773643668] 347246041 3 0 [11111873311] 347965069 3 0 [] 348725983 16 0 [11159231455] 349066223 5 0 [22340238271] 349078433 9 1991 [357456315388])))))
set_option maxRecDepth 8192 in
theorem t36ok : t36.valid = true := by decide +kernel
def t37 : RowTree := (middle 438250637 2 1147 [] (middle 391112629 5 0 [] (middle 366169067 6 136330587326975 [] (middle 353567093 1 0 [] (bundle15 349305469 1 0 [] 349368961 4 0 [] 349406881 10 172395 [] 349409161 9 64703283523 [] 349409413 4 0 [] 349517401 1 583 [] 351076351 11 3935846885 [] 351690121 5 2789 [] 351732821 2 28275 [] 351752291 2 0 [] 351796577 2 0 [5628745230] 351797237 5 696107889 [] 351827011 7 3850589 [] 352270127 10 26513279280633445707 [] 353549617 6 1235252291 []) (bundle15 354631243 5 0 [] 354727637 3 0 [] 354769547 6 16368631 [90821004028] 354770933 9 6079077 [] 355304939 2 0 [] 355513513 9 79435 [] 355536289 3 0 [11377161244] 357520427 5 0 [22881307327] 357562997 10 17011516160371 [] 357563393 15 1545677939 [22884057148,366144914430] 357563723 7 241 [] 357826687 19 597 [187604238073854] 358312609 5 0 [] 358398421 4 0 [] 361136107 9 1487 [])) (middle 381558271 7 505523027 [] (bundle15 366212363 10 1601 [] 366215167 15 1441863235293253 [] 369031157 8 77962990969845 [23617994047] 369095837 13 279924780103131875 [377954137084] 372656561 1 0 [] 375067423 7 0 [192034520574] 375237901 1 94427 [] 375282961 4 0 [12009054750] 375283651 6 0 [] 378578999 3 0 [] 378810647 7 75985 [] 378991399 4 0 [12127724764] 381487423 12 0 [] 381526027 11 0 [3052208214] 381558169 15 1773388135 [3052465351]) (bundle15 381799001 12 0 [] 382809397 1 0 [3062475174] 385572127 6 0 [] 385573777 9 597 [] 385577207 4 0 [24676941244] 385833331 4 30327 [3086666647] 387647297 6 0 [] 388267081 6 1345 [49698186367] 388363373 1 0 [] 388426699 1 0 [] 388433929 4 343 [3107471430] 388562401 3 0 [] 388610017 13 3483400957 [795873314814] 388645603 3 365 [] 389853209 8 651999 []))) (middle 411343291 4 0 [3290746324] (middle 400504843 16 43637233 [] (bundle15 391183873 11 239209 [] 391303039 11 0 [50086788990] 391304713 4 0 [12521750814] 391509077 5 0 [] 393689971 9 68473667813 [806277060607] 393739537 7 0 [] 397353917 8 0 [25430650684] 397425151 22 753627377 [12717604828,50870419324,3255706836991] 397764121 1 2899 [] 397986583 9 329 [] 398011903 13 0 [] 398101867 10 497 [] 398204941 23 923813690783973611 [208774072107004,13361540614848510] 398206849 11 7946477 [3185654791] 398526199 5 0 [3188209588,51011353468]) (bundle15 400506563 13 0 [25632420028,102529680124,6561899528188] 401023261 10 88879055337 [] 401096887 13 30827 [] 401208331 20 2129390077 [51354666364,3286698647548,210348713443327] 401285281 19 16140373027700965 [205458063871] 401291941 20 763 [] 401554051 7 26735 [] 401555201 12 0 [102798131454,1644770103295] 401603459 10 449 [] 402497551 9 343 [51519686524] 408141001 7 1753 [3265128004,208968192510] 408145993 5 0 [13060671775] 408146503 11 329 [] 408198613 10 0 [13062355614] 408216607 9 5979 [3265732855])) (middle 427578391 6 7371 [] (bundle15 411410431 16 2078666141911421 [3291283444,13165133790,52660535167] 411431869 2 0 [] 415010683 9 4849 [] 416847307 1 0 [3334778455] 418509703 5 0 [] 420249731 2 0 [6723995695] 420812513 3 0 [] 422418061 2 0 [] 422469631 6 719370977 [] 422574451 1 0 [3380595607] 422574919 4 43623 [] 423558979 9 41895925 [] 423560093 11 7059241807725543 [] 423560161 13 507 [3388481284,13553925148] 424179503 1 0 []) (bundle14 428561311 5 3029 [3428490487] 428605663 16 0 [] 429974633 1 0 [] 431433883 18 930567470105971 [] 431488201 18 1407947467073 [] 432009913 11 74893047 [] 432539521 12 12567527 [3543363756031] 435453833 3 0 [6967261327] 435890593 10 0 [] 436127731 10 43190688178533 [] 436204171 22 51563456723705019613773 [57174153101308] 436204183 18 1365 [13958533854] 436206367 18 349 [] 438248737 5 0 [3505989895])))) (middle 508613537 1 0 [] (middle 462952673 4 0 [7407242764] (middle 449000911 4 47431 [] (bundle15 438304757 10 1605 [] 441326143 9 0 [14122436575,225958985215] 442648081 14 0 [3541184644,56658954364,3626173079548] 443193241 2 0 [3545545924] 443515523 3 0 [] 444800929 14 19939557 [14233629727,14575236841471] 444801151 12 28820087 [] 446170577 1 0 [] 446567311 10 1017150203 [228642463230] 447089353 1 0 [] 447225601 9 4758545145 [] 447226901 2 0 [] 447434803 2 0 [] 448118231 4 0 [] 448176529 6 505004261 []) (bundle15 449704601 5 0 [7195273614] 449707441 16 241 [3597659524,57562552444] 452288567 7 58861 [7236617071] 452593441 3 0 [] 452593663 15 5882085 [] 453183457 6 371 [3625467655] 453238783 13 0 [] 453284473 1 0 [] 453313429 3 867 [] 453313453 1 0 [] 457722913 5 0 [] 457781101 4 61261 [] 460334713 2 0 [] 460397789 8 0 [] 461415497 4 0 [])) (middle 478072813 3 0 [] (bundle15 463088063 10 0 [118550544124,474202176508] 463926301 12 99860835 [237530266111] 465795487 2 0 [] 467343913 11 0 [239280083454,3828481335295] 467579263 9 0 [] 467607139 17 9454157 [3830637682684] 468058111 9 3850471 [14977859551,59911438207,239645752828] 468778367 3 583 [] 471156271 7 6683116287 [15077000670] 471702631 4 0 [3773621044] 474611113 5 0 [] 475408663 5 467 [] 475528309 5 26591 [] 475627363 9 589 [] 477888253 12 16256615167 []) (bundle14 486537871 8 0 [] 486538307 2 715 [] 491884843 5 453 [] 492617527 11 518855 [63055043455] 492727783 11 237 [] 495756739 4 6650181219 [] 495757849 6 1271 [3966062790] 496255009 5 999 [3970040068,63520641151] 500954761 2 0 [] 501682441 1 0 [] 501682669 2 0 [] 506605159 4 329 [] 507381463 7 2119 [] 507447169 12 3047 [16238309407]))) (middle 521729661 3 577 [8347674573,16695349149] (middle 516026527 11 0 [4128212214] (bundle15 510226393 1 0 [] 510591253 20 0 [66924216713215] 510593689 10 0 [] 510655051 17 8012225 [65363846527,1045821544447,66932578844671] 511378561 5 0 [4091028484] 511442941 21 1013019647 [] 511595011 18 12297650655 [] 511701181 13 16047035950703 [] 511703623 19 0 [] 511705021 19 16947481440394141177 [4093640167,1047971883007] 512618111 10 485743 [] 512656621 1 0 [] 512953081 2 0 [] 514279273 4 0 [16456936734] 515445247 12 480305493 []) (bundle15 517073257 5 467 [] 517080841 5 145377 [] 517901677 4 0 [] 517932571 1 0 [] 517996531 6 5463 [] 519503011 10 25634025528278598347 [265985541630] 519568417 10 0 [] 519825433 9 0 [266150621694] 519958657 5 489 [4159669255] 519962623 18 0 [16638803934,4259533807615] 520022017 3 0 [] 520029463 10 0 [] 520092673 15 42707 [16642965534,68169586835454] 521662921 3 2775 [] 521688577 10 4239934711 [])) (middle 530162897 1 0 [] (bundle15 521797333 7 341 [] 522186533 3 63097 [] 524020701 3 0 [] 524637031 2 0 [] 524642591 2 0 [] 524661733 3 0 [] 524695193 1 0 [] 524954257 2 0 [] 525902761 5 4855 [] 526291993 1 0 [] 526366301 2 0 [] 527587841 3 5215 [] 529234081 4 0 [] 529255711 4 0 [] 529793023 16 2539 []) (bundle14 530163953 4 0 [] 530477617 2 0 [] 530482937 6 0 [] 530519693 4 0 [] 530519821 3 0 [] 531264359 1 0 [] 531330281 1 0 [] 532610821 15 0 [68174185087,17452591382524] 532672417 17 323 [] 533006377 6 0 [] 534336703 8 26461 [] 534337397 1 0 [] 534338453 5 845 [] 534398833 3 0 [])))))
set_option maxRecDepth 8192 in
theorem t37ok : t37.valid = true := by decide +kernel
def t35 : RowTree := middle 349236889 7 129009 [2793895110] t36 t37
theorem t35ok : t35.valid = true := validNode (by decide +kernel) t36ok t37ok
def t39 : RowTree := (middle 681667081 4 0 [] (middle 607501897 4 255 [] (middle 575877817 12 0 [] (middle 551834623 4 0 [17658707935] (bundle15 538901501 11 694183255 [8622424015] 538973653 7 944095 [] 539238103 3 0 [] 541060959 7 235 [17313950685,34627901374] 541520293 1 0 [] 541588471 1 0 [] 542112241 2 2789 [] 546461569 5 3679 [] 550629271 3 631 [] 550689121 4 4319 [] 550695211 8 0 [17622246750] 550756351 5 63427 [17624203231] 551507923 10 0 [] 551508221 5 0 [8824131535] 551564651 11 47191 []) (bundle15 552205973 3 0 [] 552206303 4 5345 [] 553534783 13 0 [] 569314201 7 121589711 [] 570462167 2 0 [] 570483163 12 0 [] 570958091 4 0 [] 570959477 3 0 [] 571325449 3 0 [18282414367] 574747811 6 0 [] 575451833 2 0 [] 575455129 9 26463 [] 575455133 6 0 [] 575455201 12 30729512572273013 [294633062911] 575877223 4 0 [])) (middle 597631303 3 0 [] (bundle15 577855207 4 0 [] 580471813 2 0 [] 582405223 19 0 [1221392278224894] 582430207 12 767 [] 585975949 13 1015 [4687807590,4800314974207] 587020933 6 0 [] 589377433 11 0 [4828179931135] 593070061 3 60381 [4744560484] 593187949 12 22364531 [] 593942393 13 483 [9731152166911] 593945689 9 24913 [304100192764] 593945693 10 0 [9503131084,2432801558524] 593945791 4 0 [4751566327,19006265311] 594017171 11 2147562087203879761 [] 594018293 6 10043757 []) (bundle15 598459033 4 0 [] 598601257 6 0 [] 598735183 5 2633 [] 599425013 8 1089741074007 [38363200831] 599613961 8 406465 [] 599659267 1 0 [] 599780753 2 0 [] 599783743 4 0 [] 600634591 12 0 [4920398569468] 605800099 2 359 [] 606292111 2 0 [] 606300703 6 0 [] 606576253 12 1363 [] 606785293 2 0 [] 606787723 3 1619 []))) (middle 635961343 19 6078913 [] (middle 616466173 5 0 [] (bundle15 607551103 10 155891 [311066164734] 607551487 9 343 [] 607576063 12 383 [19442434014] 609920167 1 41329 [] 609924479 2 0 [] 609957559 17 3434518213475749371 [] 611274241 5 719364589 [] 612228103 11 274407 [] 612356561 2 0 [] 612366631 8 0 [] 614687779 4 0 [4917502231] 614766799 5 2923 [4918134390] 614766829 1 0 [] 615140413 1 0 [] 616083913 6 637 []) (bundle15 617380243 3 0 [] 620019289 3 0 [] 620755771 8 1381 [79456738684,317826954750] 623264129 4 355 [] 623401183 11 2245 [] 627995779 1 0 [5023966228] 630113641 5 8417888060005 [] 630192373 9 0 [] 632476129 10 431440509 [5059809031] 632548627 12 5720049 [] 633204001 2 0 [] 633318627 3 0 [10133098030] 633334921 6 743 [5066679364] 635880073 11 26319 [20348162334] 635960131 14 492856691 [1302446348284])) (middle 650512193 1 0 [] (bundle15 636407329 7 1477 [20365034527] 636452863 9 7271 [] 636483811 8 355 [] 636484417 9 0 [] 637417453 6 0 [] 637453951 8 1222717169 [326376422908] 637529173 5 0 [] 637532953 11 231 [] 642470869 3 30703 [] 642514849 2 0 [] 645593287 9 0 [82635940734,1322175051774] 645848353 14 229 [5290789707775] 646283383 10 0 [] 649799183 3 1519 [] 650511871 10 14415151953 [5204094967,20816379868]) (bundle14 651808327 6 141901 [] 651849133 1 0 [] 652945651 12 331 [83577043327] 652957183 10 231 [] 653686913 4 751 [] 653913219 1 0 [] 655880593 3 0 [20988178975] 664663049 8 0 [] 664746721 3 767 [] 664748951 3 349 [] 676051939 3 7651941 [] 676345501 4 0 [5410764007] 677334911 3 0 [] 680709607 9 0 [87130829695,1394093275135])))) (middle 765617971 14 115815263238207055 [6124943767] (middle 715037413 1 0 [] (middle 709530701 10 1043939569 [181639859455] (bundle15 682709359 3 260721 [] 687082567 5 329 [] 692001913 2 0 [] 692389801 7 0 [88625894527,354503578111] 693326401 4 3545 [] 693414913 4 0 [22189277215] 694483747 9 0 [] 698473777 11 0 [89404643454] 698694229 6 329 [] 698747893 1 0 [] 699036437 1 0 [] 702147347 2 0 [] 703592483 5 0 [] 703652809 5 14402669 [] 703656437 4 0 [11258502991]) (bundle15 709537697 2 0 [11352603150] 709541761 2 0 [5676334087] 709541887 10 43509 [1453141784574] 709596961 5 0 [5676775687] 709634161 6 164556522487 [] 710644801 2 0 [5685158407] 710645857 5 0 [] 710756863 9 331 [22744219614] 711026803 3 355 [] 711032597 2 0 [] 711168631 3 349 [] 711187363 2 0 [] 711196909 4 0 [] 714230627 3 61639 [] 714407573 3 207193 [])) (middle 732428939 5 0 [] (bundle15 715040513 3 25553 [] 715040843 5 0 [] 715125917 3 0 [] 715778731 9 3097688807 [5726229847] 716318467 1 0 [] 716391997 3 0 [] 716395093 1 0 [] 716789791 5 0 [] 721283713 21 1641 [369297261055,5908756176895] 721329463 15 0 [] 721418869 17 238122778965 [1477465843708,94557813997567] 727958743 5 0 [] 732336737 5 130779 [46869551167] 732340801 8 12816985780841 [5858726404] 732340927 5 757 []) (bundle14 738191861 10 0 [] 738196051 18 96099 [387027331186684] 738197503 18 341 [] 752300653 3 147307 [] 757093609 8 27217 [24226995484,96907981951] 757154971 14 3955933 [1550653380604,6202613522428,24810454089727] 763052053 8 474181 [] 763054489 12 0 [390683898367] 763116337 12 0 [] 763116577 12 801623 [] 763168577 1 0 [] 764602537 5 365 [] 764684227 2 44111 [] 764751619 5 0 [24472051807]))) (middle 801105761 12 0 [3281329197054] (middle 782362799 11 0 [801139506175] (bundle15 771154031 6 371 [] 771211261 1 341 [] 771212317 11 0 [98715176574] 771665023 6 2919 [] 776390497 8 75727 [6211123975] 776568403 5 235 [] 776862179 1 0 [] 776903069 3 0 [] 777218569 12 1405 [] 777219103 12 489 [] 777324161 2 190149 [] 777344327 1 0 [] 779937789 3 0 [] 781233007 6 0 [6249864054] 781328257 5 0 []) (bundle15 782503321 6 129225 [100160425084] 782593843 5 0 [] 782644063 7 0 [25044610014] 782880751 8 237 [] 783033113 4 255 [] 787343497 6 41337 [] 787383697 9 0 [6299069574] 787478323 10 3271 [25199306335] 788527601 12 0 [12616441614] 795531151 5 1749 [6364249207] 795955609 8 12598923977 [] 796413697 6 0 [] 796651039 11 22069607 [] 796788221 1 0 [] 796926007 12 503789 [])) (middle 816441217 11 7357053 [] (bundle15 802193407 12 231 [] 802224127 11 26563 [] 802285591 12 1259 [1643080890367] 802321771 10 30564375152069 [1643154987007] 802521571 14 8320181870819029 [25680690270] 802582351 12 1217 [25682635228] 802668511 18 0 [102741569407] 802683397 19 12501489 [26302329552895] 803102977 3 0 [] 803110019 3 0 [] 805169153 2 0 [12882706444] 816282001 10 24827 [6530256007,1671745538047] 816352951 12 782317037 [] 816433213 10 0 [] 816435883 8 0 []) (bundle14 816441271 1 0 [6531530167] 822670201 5 472297 [6581361607] 822715009 9 731 [] 822766429 1 0 [] 822820861 16 120590123491 [] 822870007 13 955498147055 [] 827337529 4 0 [] 828537967 3 0 [6628303735] 830021357 7 0 [] 830482591 2 1641 [] 830486401 3 0 [6643891207] 831019393 2 0 [] 831039487 11 2769 [1701968869375] 831039859 9 1011 [])))))
set_option maxRecDepth 8192 in
theorem t39ok : t39.valid = true := by decide +kernel
def t40 : RowTree := (middle 1060414843 4 0 [33933274974] (middle 935322433 9 767 [] (middle 876607009 8 1249790023 [] (middle 856426387 4 1217 [] (bundle15 833988607 5 0 [] 836632729 8 359 [] 836708449 10 3883263 [107098681470] 836949121 10 0 [107129487487] 837019303 7 0 [] 837022393 6 3283 [] 837023743 12 130117 [] 837025663 11 0 [] 840502129 2 0 [6724017028] 844827931 2 583 [] 845148811 7 731 [27044761948,108179047807] 846159677 2 0 [13538554830] 846786809 4 1655 [] 847120321 15 60381 [108431401084,6939609669630,27758438678524] 856131511 2 0 []) (bundle15 857171641 13 57823 [109717970044] 859948133 5 97377 [] 859951429 10 1235367791 [] 862871881 12 27987 [] 862975579 18 3822091591775093 [] 867815797 8 2045 [] 870502721 1 0 [] 870902749 3 3726731879 [] 870966211 4 0 [] 871779523 3 189821 [] 871889281 12 489 [27900456988] 872408563 17 29049275505137 [446673184254] 872413567 21 4525539823 [111668936575] 874340093 8 13913051 [] 876501673 6 857 [])) (middle 896236451 4 0 [] (bundle15 879974479 3 0 [28159183324] 880650503 2 0 [] 880756811 3 2369 [] 880934899 1 4041 [] 882213649 1 0 [] 882704737 9 111181 [7061637894] 885295339 3 0 [28329450847] 885296161 12 591 [] 887690771 6 0 [227248837375] 888639281 7 329 [] 888702859 3 2807 [] 889550791 4 715 [7116406327] 892383407 8 0 [] 894449539 1 0 [] 894454517 3 0 []) (bundle15 896236471 2 0 [] 896236483 4 0 [28679567455] 899145727 9 467 [] 905235547 3 32465 [] 906366913 6 0 [29003741215] 913764343 12 0 [] 915001783 1 0 [] 915107863 4 1519 [] 915113911 2 757 [] 920668213 3 0 [] 924294001 2 0 [] 925903523 3 0 [] 926176109 9 303695 [948404335615] 934686043 5 0 [] 934803721 24 60322924095835524113752260049748299 [31366807889641470]))) (middle 1026031597 1 0 [] (middle 983769559 8 1357 [] (bundle15 937551613 1 0 [] 942946171 11 228569 [7543569367] 949347253 2 0 [] 949639967 1 0 [] 950369731 17 548893286381692739 [7785428836351] 951076129 3 0 [] 951204257 2 0 [] 951448087 7 0 [] 951552193 5 43585 [] 955654883 7 26349 [] 955775201 9 0 [] 956028947 2 126581 [] 972900323 3 0 [] 973070843 3 141277 [] 983729773 5 0 [31479352735]) (bundle15 985223089 9 96388629057 [] 985235353 3 0 [31527531294] 990391453 4 0 [] 1013148469 9 331 [] 1014659143 10 0 [] 1015500793 12 0 [] 1017920143 1 0 [] 1021186891 11 5481 [32677980511] 1022755171 15 5816561 [] 1022883937 9 627 [] 1023375349 8 110151119 [] 1023408163 19 231 [] 1023408223 16 7031 [32749063135] 1023410041 20 235966579017 [130996485247,523985940988,2095943763967] 1025875639 3 0 [8207005108,32828020447])) (middle 1039790113 1 0 [] (bundle15 1030889983 10 449 [] 1031669641 10 0 [8253357127,33013428511,528214856188] 1031931007 3 0 [] 1032052927 7 479 [8256423414] 1032053023 15 784247 [] 1032053053 11 0 [] 1034281261 2 0 [] 1035370477 6 0 [] 1035866611 8 4178269 [] 1035984937 1 0 [] 1038999817 13 507 [] 1039010977 11 4677 [] 1039135843 10 0 [] 1039587403 13 0 [] 1039786243 9 978927989 []) (bundle14 1039980547 2 0 [] 1040179177 13 5424351 [34084591271934] 1043322953 9 355 [] 1044361103 1 0 [] 1049274217 4 0 [8394193734] 1049286139 1 42335 [] 1049948369 1 0 [] 1051308031 15 43270745 [137797046239231] 1052792057 1 0 [] 1058467939 7 1139 [] 1058525569 9 1347 [33872818204] 1059577963 13 108485 [] 1060324397 3 27329 [] 1060328461 10 15565441804645 [542888172030])))) (middle 1195262119 8 7271 [611974204927] (middle 1103151103 11 480524261 [] (middle 1078585813 11 127092441 [] (bundle15 1060425901 2 0 [] 1060486627 1 0 [] 1060958033 1 0 [] 1061097223 2 0 [] 1062528671 3 0 [] 1066011763 2 0 [] 1066853407 13 999 [] 1067888831 10 453 [] 1068549697 1 0 [] 1068676237 5 310393 [] 1068677621 2 0 [] 1069525801 8 176731 [] 1073602561 16 16076456740075 [8588820487] 1073733343 23 255 [140736376733695] 1077927647 3 140123 []) (bundle15 1081467923 5 0 [17303486767] 1081604081 2 0 [17305665295] 1083175909 2 0 [] 1084093681 8 143209 [] 1093443457 12 43631335 [] 1094531339 5 27721 [] 1095773261 1 0 [] 1101128311 7 229 [] 1101388321 5 589 [] 1101509503 11 25677 [] 1101509623 10 0 [] 1101526987 5 0 [8812215895] 1101917797 1 0 [] 1102050223 10 3208679 [] 1103093273 2 0 [])) (middle 1178611181 2 455 [] (bundle15 1104273643 3 0 [] 1106632453 3 0 [35412238494] 1135466263 9 0 [] 1138540729 10 146907 [145733213308] 1140503209 5 604971771497 [] 1141916171 6 331 [] 1142753377 3 1015 [] 1150904977 3 0 [] 1150907551 6 0 [] 1155744361 2 81881 [] 1155829921 7 3416959 [147946229887] 1157524369 8 0 [9260194950,148163119230] 1160819329 14 0 [594339496444] 1166654431 8 4477 [37332941790] 1176667483 2 0 []) (bundle14 1178749357 11 0 [9429994855] 1185110281 9 599417 [9480882247,37923528990] 1186134661 1 0 [] 1186463713 1 0 [] 1186585763 3 0 [] 1186586623 9 0 [37970771935] 1187801483 3 0 [19004823724] 1187890451 9 0 [19006247214,304099955455] 1188033209 8 373 [76034125374] 1188034331 9 0 [] 1188036607 26 230729826653 [] 1194733027 8 0 [152925827454] 1194809653 1 0 [] 1195257103 6 0 []))) (middle 1250832721 1 0 [] (middle 1221162277 9 672581455 [] (bundle15 1196845003 1 0 [] 1197060937 5 0 [] 1197065503 7 0 [] 1198628869 3 0 [38356123807] 1199044369 3 371189 [] 1199076469 9 626488599795252945 [] 1199567473 5 2503 [] 1199570933 5 0 [76772539708] 1201175491 8 62413 [] 1207083067 2 1257 [] 1210736161 3 743 [] 1214929627 5 0 [] 1215159241 3 46411 [] 1219840207 3 1495 [] 1219848701 11 7353415 [19517579214]) (bundle15 1223318809 5 0 [] 1224512503 10 0 [] 1224579073 12 228051 [39186530334] 1224596353 14 757 [] 1224734359 16 1974922344743147 [] 1224734431 9 14240849 [] 1231721041 3 485 [] 1231764607 11 343 [] 1231764727 10 226897 [] 1233976717 1 0 [] 1246104823 3 0 [] 1246325803 4 0 [39882425695] 1246331221 11 241584085988093 [] 1246802143 10 3850737 [] 1246803577 8 331 [9974428615])) (middle 1266669841 5 633 [] (bundle15 1250835193 3 272605 [] 1254494431 6 0 [10035955444] 1255911169 12 79323 [] 1256139349 9 237 [2572573386751] 1256620927 14 7279 [2573559658495] 1256839819 11 705778139 [] 1260232693 9 355 [] 1260289663 11 3917 [] 1261831741 16 11383418776691 [40378615711] 1264945273 6 76281 [] 1265104531 2 2119 [] 1266002539 4 158837 [] 1266003671 2 0 [] 1266276931 1 0 [10130215447] 1266520351 12 198366582123 [162114604924]) (bundle14 1271766211 9 61397 [40696518751] 1271767423 19 160832842482917 [10418318729215] 1271919049 13 20033768422729 [] 1272742153 5 483 [] 1272750343 7 0 [] 1272814051 9 30278854590807 [2606723176447] 1272815743 8 495 [] 1272971263 17 25849 [] 1275058669 4 1381 [10200469348] 1275065983 5 45891 [] 1280588161 2 0 [] 1282552807 5 0 [164166759295] 1289132153 4 1357 [] 1291029913 9 79169 [])))))
set_option maxRecDepth 8192 in
theorem t40ok : t40.valid = true := by decide +kernel
def t38 : RowTree := middle 832386731 5 0 [13318187695] t39 t40
theorem t38ok : t38.valid = true := validNode (by decide +kernel) t39ok t40ok
def t34 : RowTree := middle 536866807 24 4601 [281472824508415] t35 t38
theorem t34ok : t34.valid = true := validNode (by decide +kernel) t35ok t38ok
def t43 : RowTree := (middle 1664773451 3 41289 [] (middle 1464680459 5 0 [] (middle 1395679231 8 96071 [] (middle 1329487321 16 0 [] (bundle15 1291188121 9 455 [165272079484] 1297846337 4 373 [] 1298029513 2 0 [] 1299436993 2 0 [] 1299440617 5 0 [166328398974] 1301023741 9 25843 [41632759711,166531038847] 1301507719 1 0 [] 1301666101 1 77391 [] 1305996131 3 74203 [] 1307171083 1 0 [] 1307399299 5 7848279 [] 1307568673 13 10692444757 [41842197535] 1308241121 1 0 [] 1329384841 8 0 [170161259647] 1329399451 1 0 []) (bundle15 1352690989 7 28129 [10821527910,173144446588] 1354669811 2 0 [] 1361418727 2 0 [] 1362263087 4 0 [] 1363268353 8 0 [697993396734] 1363499489 1 0 [] 1372301311 9 30823 [] 1372989521 11 175601 [21967832334] 1372993801 5 1897 [] 1373755151 12 2636494165 [21980082415] 1374913543 11 5292261 [] 1378123651 3 591 [11024989204] 1384006249 6 495 [11072049990] 1384779379 2 0 [] 1395508861 9 0 [])) (middle 1430253541 14 3949121 [] (bundle15 1396263679 4 0 [] 1397622841 12 23020235 [44723930911,2862331578367,11449326313471] 1398072073 1 0 [] 1406194183 3 0 [] 1406682299 8 0 [] 1407009103 1 0 [] 1407312793 12 114673 [] 1414255111 7 8144195 [] 1417474421 11 8307155 [] 1419061297 3 0 [] 1422065117 2 495 [] 1422308941 2 0 [] 1428461243 3 0 [22855379884] 1430081677 12 0 [11440653414] 1430246411 3 0 []) (bundle15 1431308287 23 47425 [] 1431388171 9 1147 [732870743551,2931482974204] 1431557419 10 3883373 [183239349628] 1431557461 8 0 [183239355007] 1432524451 5 0 [] 1432627591 3 349 [] 1432783951 8 1529 [] 1433251327 10 349 [] 1433584267 9 1217 [] 1433593633 6 0 [45874996255] 1442396833 14 341 [46156698655] 1442576341 12 5871 [46162442910,2954396346364,11817585385471] 1442576383 20 239091 [3025301946761215] 1442829181 26 2284146367396077849429 [193653254565920764] 1445938687 7 0 []))) (middle 1591062229 2 975 [] (middle 1554434071 6 0 [198967561087] (bundle15 1464681601 8 92557918043 [11717452807] 1464856481 9 0 [] 1476212671 9 72663606346341 [3023283550204] 1476392191 14 86343700673 [] 1504600289 2 0 [] 1514125369 7 48229 [] 1514186731 1 0 [12113493844] 1525996441 5 0 [48831886108] 1526982169 13 3440677322659857643095 [] 1542291937 8 0 [] 1545412087 1 0 [12363296694] 1552780993 7 0 [795023868415] 1553266823 1 0 [] 1553430409 3 255 [49709773084] 1554250441 1 0 []) (bundle15 1554440191 12 20152797151573 [] 1554612613 4 0 [] 1562457823 12 837 [] 1562466013 5 0 [] 1564725551 7 0 [] 1565214061 4 0 [50086849951] 1566066179 4 0 [] 1566940943 4 0 [] 1574500777 6 0 [] 1574766643 9 627 [50392532575] 1574767393 9 0 [50392556574] 1574961151 9 0 [806380109308] 1576769489 4 0 [] 1577045849 11 1477 [] 1577046271 10 331 [12616370167,201861922687,807447690748])) (middle 1632564001 11 1620990067008237 [] (bundle15 1591062301 4 0 [] 1591852417 6 507 [] 1592047489 13 240483 [3260513257471] 1604381431 9 0 [821443292668] 1604440111 9 0 [12835520884] 1604445943 12 0 [] 1604452351 27 499367525347184339903524848199 [841195114201087] 1604842507 18 6983 [] 1605165697 8 0 [12841325574] 1605172357 8 2175 [205462061695] 1605365263 18 300524431325 [] 1606222327 7 6337 [] 1606405793 5 0 [] 1610283007 8 479 [] 1610600063 6 50250059 []) (bundle14 1632707809 11 950745575 [13061662471] 1632817663 10 0 [836002643455] 1632880279 6 0 [52252168924] 1632882469 8 631 [13063059750] 1645334263 2 0 [] 1645340401 5 47845 [] 1645422307 10 0 [] 1645674487 12 0 [3370341349375] 1645739989 4 120768377 [] 1654665601 1 0 [] 1654948987 2 0 [13239591894] 1657075111 3 163397 [] 1660255543 8 41443 [53128177374] 1660973023 14 603 [])))) (middle 1841189653 4 0 [] (middle 1743567361 7 0 [223176622204] (middle 1710338137 12 1477 [] (bundle15 1667354191 7 37045073 [213421336447] 1668288511 4 41051 [] 1670333473 8 0 [53450671134] 1670333641 5 3687 [] 1671597769 7 81403 [] 1672145161 7 27737 [] 1673410819 2 0 [] 1673846953 2 0 [] 1673846983 12 0 [] 1674044683 8 0 [857110877695] 1674048391 2 507 [] 1674051553 15 0 [] 1681004501 4 0 [26896072014] 1683250033 1 0 [] 1693599091 1 95741 []) (bundle15 1712158501 5 3179 [] 1713373141 3 0 [] 1713373183 6 6467 [] 1714539751 7 1017194447 [] 1714552831 14 735694203 [13716422647] 1725742939 12 341 [] 1727834113 5 0 [] 1727908993 21 0 [] 1728049849 18 56545377 [56624737452028] 1729947391 1 0 [] 1735230337 24 489 [222109483135,909760442925054] 1735230463 11 104350151 [] 1739522023 5 0 [] 1740855247 3 0 [13926841974] 1741349443 5 0 [])) (middle 1781944831 7 601 [] (bundle15 1743776899 11 0 [223203443071] 1748880353 12 4284935493 [111928342588] 1750031723 1 0 [] 1750115147 7 0 [] 1753002529 1 0 [14024020228] 1753003373 10 75211 [] 1753213999 7 6009 [56102847967,224411391868] 1761512489 2 0 [] 1761869777 1 0 [] 1765409473 8 1991 [903889650174] 1774061269 3 0 [] 1775377687 2 0 [] 1777395913 3 0 [] 1778992981 6 0 [] 1779093391 4 721 []) (bundle14 1786260767 1 0 [] 1788909023 6 76281 [28622544364,457960709887] 1796004409 5 4512661869 [] 1798687333 3 0 [57557994654] 1798832081 5 0 [28781313294] 1809154267 9 0 [] 1810153663 3 0 [57924917215] 1810373623 7 0 [] 1810493059 4 360403 [] 1810576673 3 0 [] 1815682327 1 0 [] 1820745691 2 0 [] 1831115647 9 1147 [] 1834289713 1 0 []))) (middle 2029526143 6 0 [] (middle 1902914371 3 0 [] (bundle15 1841342491 7 3885517 [] 1845662129 2 0 [] 1851816961 3 0 [] 1851816991 10 57929 [948130299388] 1855818487 9 341 [237544766334] 1863295009 15 405611561415 [59625440287,954007044604] 1869374593 5 1351 [] 1869381001 11 51918057601351 [239280768127] 1869605659 15 0 [59827381087,3828952389630,15315809558527] 1877986249 7 6095 [] 1885886221 4 0 [60348359068] 1885891129 11 0 [241394064510,15449220128767] 1885892341 9 857 [] 1898469973 1 0 [] 1899279743 12 0 [486215614207,1944862456828,31117799309308]) (bundle15 1906376077 1 0 [] 1911548579 3 0 [] 1911552991 16 54553734323611149939 [978715131391] 1912602623 5 24643 [] 1946142179 8 0 [124553099454] 1960253593 1 0 [] 1967459059 3 0 [62958689887] 1967459533 4 0 [] 1983031777 4 0 [] 1985007691 1 0 [] 2005998739 2 0 [] 2013571141 1 1655 [] 2013670471 5 0 [] 2028267697 1 0 [] 2029308943 3 3657 [])) (middle 2049557227 1 0 [] (bundle15 2029528129 1 59129 [] 2030764543 10 143945 [1039751446014] 2030854333 3 961 [] 2031008383 9 0 [64992268255] 2034599309 5 235 [] 2042479393 13 89833713 [] 2042609977 10 0 [16340879814] 2042610463 11 811746784617 [16733064912894] 2045625097 8 0 [] 2045763583 15 6245 [268142324350974] 2045765923 7 0 [] 2046445507 3 0 [] 2046804187 11 0 [] 2046816223 20 591 [16767518498815] 2046820351 16 740049393 [67070209261567]) (bundle14 2061663517 6 0 [] 2063585281 3 0 [16508682247] 2063600521 1 226379 [] 2063858077 1 0 [] 2064105853 7 4933 [] 2064117919 7 731 [] 2064696343 9 0 [66070282975] 2067334561 1 0 [] 2068317901 10 2125621171907301 [] 2068458367 11 87177773399 [16547666934] 2071986157 4 0 [] 2077753897 10 35637587 [] 2077761823 7 47709 [] 2078020963 4 0 [])))))
set_option maxRecDepth 8192 in
theorem t43ok : t43.valid = true := by decide +kernel
def t44 : RowTree := (middle 2520757471 7 28655847 [] (middle 2329620991 8 141118298081646165 [] (middle 2142055679 8 495 [] (middle 2117022847 7 979 [] (bundle15 2079833983 8 0 [] 2079846529 3 2033 [] 2080112641 4 767 [66563604510] 2080358881 13 6830901543277 [1065143747070] 2080366303 12 0 [1065147547134] 2086918637 1 0 [] 2088746129 1 0 [] 2088748033 4 0 [] 2096082773 10 0 [] 2098395827 6 4591 [33574333231] 2102232497 5 0 [] 2105464981 12 15503242161337085 [] 2110777493 3 0 [] 2115855433 4 485 [] 2116936993 1 0 []) (bundle15 2117051263 9 331 [] 2117738149 2 0 [] 2120651461 1 0 [] 2120655779 2 0 [] 2120835541 1 0 [] 2120898349 5 20824395 [] 2130434143 24 3850689 [] 2130702241 24 234467958152079292784347 [17873625864470524] 2132134579 2 0 [] 2132515639 8 0 [1091848007167] 2133704809 1 341 [] 2134669757 3 2503 [] 2137352443 7 235 [] 2139029377 8 0 [] 2139133771 9 14099279427 [273809122684])) (middle 2203051873 4 0 [] (bundle15 2147074051 11 29791201313099 [17176592407] 2147205121 14 30950133 [1099369021950] 2147477503 33 1022516349927 [281474171273214] 2147483647 28 43097 [] 2155600897 10 0 [17244807174] 2157215743 7 4555 [] 2163732449 2 0 [] 2168448917 1 0 [] 2185846657 3 0 [] 2189064053 8 433537355 [] 2191546417 6 141807 [] 2191568513 1 0 [] 2202533887 9 613 [] 2202781057 3 7899 [] 2203019263 13 0 [70496616414]) (bundle15 2206031861 10 47083 [35296509775] 2206299391 8 731 [70601580508] 2208543073 11 5883769 [] 2208821131 9 128937210408288587 [] 2213537603 1 0 [] 2281906117 4 237 [] 2285307233 1 0 [] 2285364211 1 0 [] 2296420181 2 2033 [] 2299202569 1 0 [] 2299325137 7 0 [] 2301539603 12 7167 [2356776553468,9427106213887] 2311542091 3 0 [73969346910] 2311637023 9 0 [73972384734] 2316340681 3 0 []))) (middle 2442316627 8 0 [19538533014] (middle 2376073087 13 130043 [] (bundle15 2329705249 7 1210084719 [] 2333293321 8 238275 [] 2343206869 8 34724863 [] 2346684619 10 0 [18773476951,75093907804,4806010099708] 2354647691 3 1257 [] 2354649077 6 0 [] 2357374613 8 28629 [] 2357498713 10 0 [1207039341054] 2357510017 10 0 [] 2370220561 6 0 [] 2372738707 2 371 [] 2375769469 1 43485 [] 2375774977 8 0 [] 2375779769 4 0 [] 2375782771 7 64833905 []) (bundle15 2383768537 6 485 [] 2389450471 1 5617 [] 2394117307 2 343 [] 2394418729 5 0 [] 2397722281 5 4313 [] 2397798289 1 0 [] 2398730371 1 0 [] 2414607583 12 2031206743 [] 2430031081 8 16267732813 [19440248644] 2430187411 2 0 [] 2430205927 12 3581 [] 2430205951 6 31827 [19441647607] 2430318409 3 229 [] 2432376169 9 418667135 [4981506394111] 2439698687 2 0 [])) (middle 2479922341 3 0 [] (bundle15 2442323341 3 1529 [] 2446176547 3 0 [] 2448364801 4 0 [] 2448364909 7 8045 [313390708350] 2448903073 7 0 [] 2449008643 8 207451 [] 2449024951 2 0 [19592199604] 2449165183 13 168379958209 [] 2449454191 6 0 [19595633524] 2451410671 2 0 [] 2459043007 12 733 [] 2461555423 10 479 [] 2464041193 1 0 [] 2464049353 13 7360119 [] 2467935859 2 0 []) (bundle14 2482132831 11 23965795554761655369 [79428250588] 2483008987 6 627 [] 2492207863 13 412729573 [] 2492876593 1 0 [] 2493607153 9 1347 [79795428895] 2494060321 7 0 [319239721084] 2501665339 2 46309 [] 2501673991 1 212983 [] 2508988861 5 0 [20071910887] 2511813397 2 25983 [] 2513242111 9 0 [1286779960830,5147119843324] 2513382379 1 0 [] 2520468991 11 190433 [5161920493567] 2520756871 3 3019 [])))) (middle 2862770881 8 222325 [366434672767] (middle 2658980197 11 206659 [21271841574] (middle 2545922497 8 627 [20367379975] (bundle15 2520768511 32 103486208777704938737781554957299 [5286434724380668] 2523509431 6 6627 [] 2523655291 8 191957876991 [323027877247] 2523963391 16 434600856405 [] 2529902611 1 65521 [] 2530206649 1 60257 [] 2531847593 6 8308053 [] 2531919847 6 0 [] 2532355171 3 323 [] 2532830497 4 0 [20262643975] 2533354633 4 0 [] 2543525143 11 679200207 [] 2543531209 11 3917 [20348249668,5209151916028] 2545328923 4 0 [81450525534] 2545792033 2 0 []) (bundle15 2545937671 9 0 [] 2549823103 7 78177 [] 2560858813 7 0 [] 2570059733 10 131940943 [164483822910,657935291647,2631741166590] 2585329561 8 0 [20682636487,82730545948] 2594243459 2 0 [] 2596924321 1 0 [] 2599196713 1 0 [] 2611971013 4 0 [] 2614290127 6 721 [] 2614362103 14 3999447421 [] 2614619269 6 0 [83667816607] 2616818047 10 45369545 [] 2623040647 6 0 [] 2658661081 2 231 [])) (middle 2814377621 6 0 [] (bundle15 2705381977 7 0 [346288893054] 2722836967 3 0 [] 2723331271 5 845 [87146600668] 2748324769 8 14437843 [] 2768012371 1 0 [] 2768012497 5 0 [] 2770361311 2 0 [] 2773390567 1 737 [] 2789807863 9 0 [] 2795142433 9 0 [] 2795484961 2 0 [22363879687] 2808429173 8 0 [44934866764] 2808605459 3 0 [] 2813363281 3 0 [22506906244] 2814369871 7 67836633187 [360239343487]) (bundle14 2814411091 8 0 [90061154908] 2814612449 3 0 [] 2816627641 2 0 [22533021124] 2842513873 4 420675 [] 2844130421 8 0 [] 2844759487 3 0 [] 2844778537 4 0 [22758228295] 2848514029 2 0 [] 2860157953 1 0 [] 2860162021 3 0 [22881296164] 2860503701 3 0 [45768059215] 2860507051 7 57721 [] 2860515317 3 0 [] 2862612469 7 373 [91603599007]))) (middle 3108862021 3 0 [] (middle 2978719087 5 0 [] (bundle15 2863132543 14 0 [1465923862015] 2864883319 2 0 [] 2864894089 4 0 [] 2866880641 1 0 [22935045127] 2884788163 16 30952697 [] 2885151361 20 572377464248642559138579165 [] 2885156863 19 2529 [1477200313854] 2885659093 12 3449 [] 2891799847 3 3327 [] 2891800447 9 371 [] 2929180831 4 0 [23433446644] 2929346821 1 0 [] 2929359521 4 0 [] 2929720831 14 265494779026458715 [1500017065468] 2952249343 7 0 [1511551663614]) (bundle15 3028618657 2 80127 [] 3030106081 1 24945 [] 3052207729 6 0 [] 3052468721 10 7117 [] 3053753761 7 0 [24430030084,97720120351] 3053767813 6 0 [] 3053855261 11 60485 [] 3068156257 6 238327 [24545250054] 3084588319 7 5699 [] 3085600153 7 2015 [] 3106111431 4 485 [] 3106111469 1 0 [] 3106273651 3 0 [] 3107401333 3 0 [] 3107449843 1 0 [])) (middle 3154092541 15 574828400595583740460375 [100930961310,6459581523967] (bundle15 3108880351 8 8145151 [1591746739708] 3108905983 11 0 [25468157812735] 3109115833 6 0 [] 3110291617 8 229 [] 3129075149 7 0 [] 3129469103 4 1477 [] 3130428079 9 118612976072907899 [] 3131523007 6 6515 [] 3131904229 4 1405 [] 3132087551 7 583 [50113400814] 3148995547 4 0 [] 3149392009 5 0 [25195136068] 3149897521 2 4813 [] 3153539071 9 1013149901 [100913250268] 3154092497 10 0 [3229790716927]) (bundle14 3154110403 9 32601 [1614904526334] 3158995031 1 0 [] 3184091167 9 1025619967 [] 3185590657 10 110715 [] 3187736449 7 4161091 [] 3188209369 3 6629 [] 3204441953 10 365 [13125394239487] 3208504801 9 26065 [] 3208749151 7 1619 [25669993207] 3208756741 15 77055 [105144540889087] 3209160727 11 591 [] 3209166847 21 95299879509 [25673334775,410773356414] 3209296267 17 1239 [] 3210135427 12 0 [])))))
set_option maxRecDepth 8192 in
theorem t44ok : t44.valid = true := by decide +kernel
def t42 : RowTree := middle 2079326563 10 1139 [] t43 t44
theorem t42ok : t42.valid = true := validNode (by decide +kernel) t43ok t44ok
def t46 : RowTree := (middle 4128227329 1 0 [] (middle 3558407431 9 3198249173 [455476151167] (middle 3426719407 7 0 [438620084095] (middle 3321946009 13 5588697 [] (bundle15 3210739711 14 5391593 [102743670750,410974683007] 3212444671 11 3575 [1644771671548] 3220289603 2 0 [] 3220545541 5 0 [412229829247] 3221200127 4 467 [] 3265169623 6 28507 [] 3265588903 10 0 [] 3291283447 8 0 [] 3318797773 1 0 [] 3318797791 4 0 [26550382324] 3319260997 4 0 [] 3319948993 2 0 [] 3320447623 1 0 [] 3321540601 1 145407 [] 3321933031 3 0 [106301856991]) (bundle15 3324084163 7 2539 [] 3343170847 8 455 [] 3347691271 11 469469 [26781530164] 3348089881 8 43213 [107138876188] 3348096679 6 0 [] 3348096751 3 43263 [] 3362008991 8 0 [860674301695] 3366501757 1 1259 [] 3380595283 4 28867 [] 3380608993 8 0 [] 3380609011 2 0 [] 3388067903 1 0 [] 3388468193 2 45139 [] 3388481287 8 5091 [] 3394317697 3 0 [])) (middle 3489634303 17 502246080349 [] (bundle15 3428673991 3 0 [] 3428948431 2 222933 [] 3429079399 8 0 [] 3429105661 10 3240029 [7022808393727] 3439792429 1 0 [] 3439834453 8 3667 [] 3451885033 15 383 [452445475045375] 3455409313 13 637 [28306713092094] 3455457283 8 0 [] 3455473561 8 387563 [442300615804] 3456079201 11 7422529 [] 3470449301 6 715156831 [] 3482006053 4 0 [] 3483630473 2 0 [] 3489633463 12 0 []) (bundle15 3489654271 17 62633746142117178327 [446675746687,28587247788028,1829583858434044] 3497347073 2 0 [55957553167] 3500223617 5 0 [] 3500664299 5 78319 [] 3506009503 8 0 [] 3524148007 8 0 [] 3528630103 3 0 [] 3528856417 3 41051 [] 3530609143 6 341 [] 3544446847 6 0 [453689196415] 3550762981 8 3388665 [28406103844] 3552293809 2 1381 [] 3554811053 1 0 [] 3556399009 11 6320505061 [] 3556412809 8 453 []))) (middle 3739806563 1 0 [] (middle 3633441157 5 721 [465080468095] (bundle15 3558637567 8 0 [28469100534] 3572564141 3 0 [] 3579915859 1 0 [28639326868] 3584945923 3 42091 [] 3595907977 1 0 [] 3596552209 2 0 [] 3613497331 1 0 [] 3613546897 1 79101 [] 3619385677 2 0 [] 3620944193 1 0 [] 3620944927 14 507 [118651123367934] 3624402913 2 0 [] 3626494271 1 0 [] 3632063221 7 506814157 [] 3633424147 2 229 []) (bundle15 3659755873 3 0 [] 3659982943 7 0 [] 3682378093 2 0 [] 3682669213 3 2641 [] 3687156853 3 255 [] 3691322801 6 0 [944978637055] 3697178257 1 44787 [] 3697466791 3 0 [] 3699214303 12 0 [1893997723135,30303963570174] 3704704511 4 0 [] 3709330021 3 0 [] 3709992961 8 1871 [29679943687] 3712061791 9 50119253 [118785977308] 3738520963 1 0 [] 3738760219 24 183654066224239 [478561308030,7656980928510,30627923714044,490046779424767])) (middle 3966063487 9 0 [507656126335] (bundle15 3741311809 14 450282049 [478887911550] 3744454183 9 0 [] 3744464887 9 0 [] 3750222961 2 0 [30001783687] 3756116779 8 0 [120195736927] 3756167647 5 0 [] 3769249711 9 1501 [30153997684] 3771322531 2 0 [] 3776085473 10 1063822115159 [] 3798278851 2 5365 [] 3810418669 9 353261 [487733589628] 3822635939 7 0 [] 3825205247 4 1608573289 [] 3935078617 5 0 [31480628935,503690062975] 3966062689 8 80453 []) (bundle14 4059577351 13 973 [] 4067118739 5 5850449379 [] 4084475713 7 2119 [] 4084987903 14 0 [33464220901375] 4085219953 9 472131 [130727038494] 4090766377 9 715 [523618096254] 4090773793 7 0 [2094476182014] 4091543551 9 767217 [523717574524] 4093140991 8 63627512289 [] 4093609411 14 402605633421964162298597 [32748875284] 4098644521 8 112237 [131156624671] 4101252481 2 0 [] 4127735839 10 341 [] 4128178687 7 2149 [])))) (middle 4598397211 1 0 [] (middle 4260632449 9 15128228722202695 [] (middle 4160741383 10 0 [] (bundle15 4128231901 9 7445055319669 [] 4128235711 5 467 [] 4136081407 5 107997 [] 4136627911 1 0 [33093023287] 4136916733 8 0 [] 4143964201 1 0 [33151713607] 4155499867 12 59115 [531903982975] 4156023049 10 12867748075 [33248184390] 4156522561 5 237 [133008721948] 4158645193 18 7584345 [] 4159168771 18 1913 [133093400668,2129494410751] 4159668223 10 0 [] 4159689091 9 9910763749 [532440203644] 4160217091 5 6415264965 [] 4160716831 10 229 []) (bundle15 4173297281 1 0 [] 4174581133 1 0 [] 4174877023 8 0 [2137537035775] 4177492211 2 0 [] 4204462127 4 0 [269085576127] 4204463537 5 1619 [] 4205232127 4 0 [] 4231482643 2 0 [] 4231499401 5 383 [33851995207] 4234074463 6 383 [] 4236798221 6 0 [1084620344575] 4237568641 10 145407 [8678540576767] 4241293397 2 0 [] 4241297461 1 0 [] 4241311547 2 0 [])) (middle 4314430069 7 13042263647 [] (bundle15 4260888607 11 12502645 [] 4261379209 18 71297373777547557022771527 [34091033671,34909218480127] 4261412863 26 270401 [] 4264252777 4 0 [34114022214] 4266904969 2 7661 [] 4274349103 6 0 [] 4274710187 2 0 [] 4278262081 3 229 [] 4294148101 13 6003387139455855 [549650956924,140710644973564] 4294434817 16 525486951 [] 4311528961 5 239866306282069 [] 4311736031 8 229 [] 4311744511 10 453 [551903297404] 4311965653 4 322409 [] 4313904781 1 0 []) (bundle14 4336897787 2 0 [] 4378125229 8 1332953325 [] 4378130933 5 484846935 [] 4405553273 4 0 [281955409468] 4405553923 1 0 [] 4412065757 5 255 [282372208444] 4413291641 1 0 [] 4414138091 1 0 [] 4540079557 3 0 [] 4541862529 1 0 [] 4561702801 2 0 [36493622404] 4563992563 5 0 [146047762014] 4567662823 2 0 [] 4567664347 8 355 [36541314774]))) (middle 4853202337 8 1357 [] (middle 4751565631 11 2651 [] (bundle15 4603606733 2 0 [] 4603641577 4 507 [] 4622841529 4 57929 [] 4623086617 6 0 [] 4643299327 9 0 [] 4658871067 1 0 [] 4659439327 9 989144983509 [] 4666608439 6 0 [37332867510,597325880190] 4687799401 13 55790567257 [] 4693369237 7 0 [] 4714997809 7 0 [] 4745772713 7 27479 [] 4746370211 6 1239 [] 4751561701 6 0 [] 4751561803 11 206423 [152049977695]) (bundle15 4752109043 1 0 [] 4752132733 10 46719 [] 4779217843 10 601 [] 4781596801 7 416825829 [] 4788832891 1 0 [] 4788867847 1 0 [] 4795594291 6 0 [] 4795717991 1 0 [] 4796306257 1 0 [] 4796893411 5 0 [38375147287] 4798245881 2 0 [] 4798275583 7 597 [] 4805193931 3 0 [] 4829216617 1 0 [38633732934] 4850447521 2 231 [])) (middle 4927089961 7 3937589237 [39416719684] (bundle15 4859783959 7 1285629543 [] 4860052891 4 209867 [] 4860062161 8 0 [38880497287] 4860411901 6 0 [] 4860608503 16 775309513 [] 4860664777 4 0 [] 4860673921 6 12403037 [] 4884633253 9 0 [156308264094] 4890193801 5 7291 [] 4897796803 1 0 [] 4898342047 9 0 [] 4898413441 8 3163999207 [] 4898909623 6 97389 [] 4898937727 6 577 [] 4920927337 1 0 []) (bundle14 4927244527 9 6414385383 [] 4928662813 8 2647 [] 4935288019 3 0 [157929216604] 4960156867 1 0 [] 4966041727 8 237 [] 4978206131 1 0 [] 4978774777 3 0 [] 4984413943 2 0 [] 4987214689 5 0 [] 4988113729 8 4165 [] 4988120419 6 48205 [] 5003350969 1 0 [] 5026460707 10 0 [] 5026755169 2 0 [])))))
set_option maxRecDepth 8192 in
theorem t46ok : t46.valid = true := by decide +kernel
def t47 : RowTree := (middle 6530336983 3 0 [208970783454] (middle 5725569067 2 0 [] (middle 5446669849 7 47926649 [2788694962687] (middle 5164122433 2 0 [] (bundle15 5027397589 10 484516587 [] 5041160191 8 591 [] 5047002481 1 0 [] 5047943167 11 0 [646136725374] 5060427649 10 783213 [647734739068] 5065656163 2 0 [] 5065791337 1 1099 [] 5066679217 10 193529 [] 5087040583 7 14401885 [] 5087062417 8 106873063 [] 5087650723 10 0 [] 5091590143 9 5390937 [] 5099621887 7 383 [] 5140119549 4 30927 [164483825567] 5164095583 2 0 []) (bundle15 5170659019 1 1529 [] 5170659121 15 4230808805053616507350465 [661844367487] 5188487041 6 1004566741 [41507896324] 5204094967 15 1511 [666124155774,170527783878655] 5223564601 4 336489 [41788516807] 5223579169 3 0 [] 5228056033 3 0 [] 5228605189 6 0 [167315366047] 5228714251 3 0 [] 5229495293 1 0 [] 5231900993 2 497 [] 5234113477 8 287969 [] 5317304767 6 489 [] 5317960393 10 0 [] 5410733273 1 0 [])) (middle 5590573321 3 0 [] (bundle15 5451027151 3 47817 [] 5452132351 6 0 [697872940927] 5453324129 1 0 [] 5453336339 1 0 [] 5488535179 6 92025 [] 5491958083 14 999 [] 5495020603 6 0 [] 5511779743 10 0 [] 5540721631 8 59735 [177303092190] 5579595713 4 0 [357094125630] 5582060017 1 0 [] 5582707103 1 0 [] 5583644041 10 737 [178676609311,11435302995964] 5584946827 1 28115 [] 5587872769 11 5481 []) (bundle15 5592290761 10 0 [715813217404,2863252869631] 5628739853 4 0 [] 5657072003 1 0 [] 5658708547 2 0 [45269668374] 5669897717 2 373 [] 5670612001 2 0 [45364896007] 5675523583 9 3853637 [] 5676291797 7 225615 [90820668748] 5686054903 8 274295 [] 5714542591 10 114100294608583129 [] 5718079763 1 0 [] 5720324011 13 3183 [183050368348,732201473407] 5721014287 9 0 [45768114295] 5721019403 1 0 [] 5725227007 14 331 [11725264910334]))) (middle 6249863929 9 349 [799982582910] (middle 6103052789 10 0 [6249526055935] (bundle15 5725574401 7 195533 [45804595204] 5726257153 6 0 [] 5730907753 2 0 [] 5769603841 18 25327 [47264594665471] 5770297219 17 1256431267905 [] 5858719031 7 96213 [] 5858721709 5 0 [] 5859425797 6 24901 [46875406374] 5905534877 8 63102763373 [] 6009430481 5 0 [] 6056748871 5 449 [] 6057237187 8 25085 [] 6057844501 1 0 [] 6072464989 3 1233 [] 6076352383 8 0 []) (bundle15 6104162569 8 869 [] 6104189977 2 0 [] 6104931967 10 0 [] 6104938009 10 41069 [] 6105541003 7 255 [195377312094] 6107507521 10 63075 [48860060167,3127043850748] 6136312513 6 0 [] 6169180321 3 0 [49353442567] 6169180513 2 0 [] 6212546503 6 0 [198801488095] 6212547289 5 63861 [] 6214897903 1 0 [] 6216974431 5 0 [49735795447,795772727167] 6217736191 6 2255 [] 6217743871 7 47530213 [])) (middle 6377559829 7 259021 [] (bundle15 6258180143 8 32883071 [] 6258932237 9 4165 [100142915788] 6259987177 2 0 [] 6260855929 9 131281667405 [12822232942588] 6261121597 5 0 [50088972774,801423564414] 6269628433 1 0 [] 6298021129 2 1653 [] 6298778011 13 0 [206398357864447] 6299826583 8 112857 [] 6307454977 3 0 [50459639814] 6358026211 17 34126024724996293018960243 [203456838751,3255309420031] 6367413097 5 241 [50939304775] 6367781279 1 0 [] 6375468961 8 2615257413 [51003751687] 6375472771 5 2078323421 []) (bundle14 6408845897 7 613 [] 6416739391 6 49431787 [] 6416989261 2 0 [] 6417542017 7 1145 [51340336135] 6417544087 12 891 [821445643134,13143130290174] 6417797167 9 278131 [] 6417809407 12 5390659 [] 6418315333 10 255 [] 6418333183 17 0 [] 6418333693 16 0 [3286186850815] 6418589473 12 0 [] 6421299361 6 146267 [51370394884] 6425661089 1 0 [] 6442450941 3 55623917 [])))) (middle 7194010961 1 0 [] (middle 6920634241 4 6275521 [] (middle 6695379349 2 637 [] (bundle15 6530381233 1 0 [] 6530822401 4 49529073 [] 6531178453 3 237 [] 6531465601 1 0 [52251724807] 6531487021 3 0 [] 6580546213 2 0 [] 6581374711 3 237 [] 6581754709 1 0 [] 6581869321 1 27727 [] 6582516691 2 0 [] 6582566911 9 0 [] 6635500891 1 290039 [] 6635724727 8 237 [] 6641784703 2 0 [] 6647496151 8 42611 [53179969207,212719876828]) (bundle15 6695382439 4 0 [] 6695382541 10 41413 [857008965247] 6696179041 4 24901 [] 6759462541 1 869 [] 6759514099 2 7767 [] 6776961859 2 65485 [] 6776963071 5 0 [216862818268] 6857334901 1 0 [] 6857373001 1 0 [] 6857765791 1 73855 [] 6858198247 5 0 [] 6858211201 13 2137 [219462758430] 6911359327 8 0 [] 6911675521 9 866239875622009442944327 [] 6912160153 12 241 [])) (middle 7096199377 5 2137 [] (bundle15 6920634367 5 0 [885841198974] 6940920643 6 0 [222109460574] 6958034897 6 631 [] 6975072673 9 114147 [] 6975114247 6 173139 [] 6979268491 19 9886541 [55834147927,893346366844] 6994680803 1 0 [] 6994719619 10 3822238775788111 [] 6995561441 2 0 [] 6995574773 12 418205936236938727 [1790867141887,28653874270207] 7000043587 1 3283 [] 7001321921 2 0 [112021150734] 7029620607 3 0 [] 7039357987 2 0 [] 7085857993 9 0 [226747455774]) (bundle14 7101525859 3 1477 [] 7101525961 8 28754155 [908995323007] 7101526157 5 158295 [] 7104331883 5 36782421 [] 7112417311 6 0 [56899338487] 7116818431 9 1222719579 [] 7117242367 13 483 [] 7117275133 10 0 [] 7127632513 1 0 [] 7139067209 1 0 [] 7154248393 3 631 [] 7155630581 3 0 [] 7169891597 1 0 [] 7193884783 1 0 []))) (middle 7923131521 1 0 [] (middle 7424123359 10 64732054371 [] (bundle15 7194790501 1 0 [57558324007] 7237605787 2 0 [57900846294] 7252232803 1 0 [] 7263707977 3 0 [58109663815] 7266880783 16 0 [] 7309247041 2 231 [] 7310147393 4 1513439603 [] 7319502403 1 0 [] 7324497559 6 0 [] 7374826111 3 244979 [] 7382638223 2 0 [] 7407267937 6 66765029 [] 7419985921 10 7383 [] 7420018303 12 0 [3799049371134] 7423245631 5 28795 []) (bundle15 7478385193 10 323813 [] 7481268001 1 0 [] 7482579241 10 3265 [] 7500407401 1 0 [] 7500440419 1 0 [] 7511921407 8 0 [961525940094] 7512223969 2 0 [60097791748] 7547112541 1 0 [] 7609234849 3 0 [60873878791] 7612368553 13 979972089 [3897532699135] 7619898907 11 57107603521 [] 7646156033 4 0 [] 7723802623 7 222303 [] 7881715327 6 235 [] 7881909139 1 0 [])) (middle 8182547209 10 4225805771 [] (bundle15 7932089629 3 0 [] 7932126019 2 0 [63457008150] 8106610279 10 20754503630147315 [] 8112723103 3 0 [259607139294] 8117272921 3 2101302085 [] 8118620161 25 336105896308402291 [] 8123566531 1 113521 [] 8124033409 6 0 [259969069087] 8143352953 2 0 [] 8168935843 8 12018821065 [] 8169495127 8 0 [] 8169964321 5 0 [] 8170488121 10 26216985381203 [1045822479487] 8170488607 10 0 [] 8181517147 14 0 []) (bundle14 8183022721 5 87245522757703 [] 8185765891 8 3367389 [] 8185988641 8 6629 [1047806546047] 8187001579 10 156532719959 [] 8187002689 7 147439 [65496021511] 8202820051 10 121796455783 [] 8248160161 9 0 [] 8254341631 7 26231 [264138932190] 8255467741 6 0 [264174967711] 8255471551 7 349 [66043772404] 8274182143 12 0 [67782100115455] 8311039369 9 471122303 [] 8312038171 9 16632263 [265985221471] 8312046097 10 160738034761 [])))))
set_option maxRecDepth 8192 in
theorem t47ok : t47.valid = true := by decide +kernel
def t45 : RowTree := middle 5027388043 1 0 [] t46 t47
theorem t45ok : t45.valid = true := validNode (by decide +kernel) t46ok t47ok
def t41 : RowTree := middle 3210343183 12 0 [1643695709694] t42 t45
theorem t41ok : t41.valid = true := validNode (by decide +kernel) t42ok t45ok
def t33 : RowTree := middle 1291182103 9 0 [] t34 t41
theorem t33ok : t33.valid = true := validNode (by decide +kernel) t34ok t41ok
def t51 : RowTree := (middle 10280158221 3 0 [] (middle 9596549237 1 0 [] (middle 8811001363 2 0 [] (middle 8522760577 13 4158671 [] (bundle15 8319926281 1 308443 [] 8320475263 12 5362499451 [] 8321304577 9 0 [] 8321465311 11 141021 [66571722484,266286889950] 8346587521 4 25163 [] 8350221227 4 0 [] 8380331137 1 356445 [] 8393599379 2 0 [] 8396350327 4 2651 [] 8462997019 23 200251173805824792512955166180173 [] 8468204551 7 236013404533 [] 8475136213 8 4178399 [] 8483335487 5 4461 [] 8488293463 8 0 [] 8522758417 13 5296629 []) (bundle15 8522760703 18 449 [] 8528116897 2 0 [68224935175] 8534884129 5 627 [] 8534884279 6 955600333 [] 8543115041 9 0 [136689840654] 8556544687 6 0 [1095237719935] 8557089781 11 0 [68456718247,273826872988,17524919871484] 8588345347 9 583 [] 8588861443 15 343 [] 8588877823 18 30307 [] 8623420919 8 0 [] 8628797143 4 0 [] 8654056321 2 0 [] 8756250331 6 3017 [] 8756261887 5 467 [])) (middle 9245682931 7 2627813243 [] (bundle15 8812163371 2 0 [] 8812207301 6 92797 [] 8824127443 8 141269 [4517953250814] 8824127477 6 763 [] 8824465397 6 0 [141191446350,2259063141628] 8825141501 6 0 [141202264014] 8829353621 6 0 [] 8834171909 3 0 [] 9077566987 1 0 [] 9080159101 4 0 [] 9122898601 4 65247 [] 9141434357 5 0 [585051798847] 9202960019 4 365 [] 9207283123 6 479 [] 9214037113 1 0 []) (bundle15 9246611047 5 0 [73972888374] 9265363231 7 241 [1185966493564,4743865974268] 9375590611 7 22821017717850695 [] 9406875703 2 0 [] 9418531201 9 1405 [] 9428888051 7 0 [] 9429991807 7 455 [] 9466241023 6 0 [] 9480882247 8 2139 [] 9492731369 6 3176261 [] 9504265363 5 0 [] 9563838421 1 0 [] 9575467393 2 0 [] 9593768521 5 7422431 [] 9594976387 4 142801 []))) (middle 9857324413 5 0 [] (middle 9776538613 1 0 [] (bundle15 9596567539 1 0 [76772540310] 9597258337 6 355 [] 9610153471 7 41943 [307524911068] 9610459381 4 0 [] 9653524381 5 880471 [] 9666399991 2 0 [] 9668657969 13 1097 [] 9705183997 5 0 [] 9706404067 8 64249 [] 9720307711 7 0 [] 9720805267 3 0 [] 9721142857 2 0 [] 9728994841 8 229 [311327834910] 9764875693 5 631 [] 9769298089 6 1773 []) (bundle15 9784676113 5 42477 [] 9793459693 5 0 [313390710174] 9795640321 8 31845818277219175 [] 9796632583 9 3581 [] 9796817539 5 1843423831 [1253992644991] 9802091521 1 1755 [] 9806867593 9 6275313 [] 9835606777 5 0 [] 9841658707 1 0 [] 9842293693 1 0 [] 9853052191 7 2379 [] 9853300207 7 0 [] 9853663579 2 0 [] 9854179921 7 237 [78833439364] 9856159933 2 0 [])) (middle 10083086983 5 603 [] (bundle15 9857360803 6 278143 [] 9864800521 11 3753323 [78918404167,315673616668] 9870557209 2 0 [] 9871799923 2 0 [] 9876683227 1 0 [] 9920313673 2 0 [] 9956393373 2 0 [] 9974422273 3 0 [] 9974425441 5 371 [] 9975024373 6 0 [] 10005458143 1 0 [] 10006708633 1 0 [] 10049082499 4 90723 [] 10053558283 2 0 [] 10054766497 1 0 []) (bundle14 10094653801 7 299253262279 [] 10094653927 9 0 [1292115702655] 10095853567 14 0 [20676308105214] 10127384251 1 0 [] 10127389159 6 1653 [] 10130263753 2 0 [] 10133361001 3 0 [] 10174129687 6 1907 [] 10181944483 3 0 [] 10183226401 3 0 [] 10183750081 8 60027 [5214080041468] 10200467071 7 733 [] 10200469333 2 0 [] 10272730753 6 0 [])))) (middle 12215611417 8 0 [97724891334] (middle 11180933899 10 483 [89447471188] (middle 10821465149 3 0 [] (bundle15 10315705033 6 0 [] 10372407881 5 0 [] 10376973923 5 3809 [] 10376974081 6 12176479 [] 10408189927 12 583 [] 10408189951 7 5562947323588839 [] 10408197953 5 0 [] 10428913651 4 260821 [] 10441686061 7 0 [83533488484] 10454067041 1 0 [] 10551526649 6 0 [675297705535] 10635936163 7 0 [5445599315454] 10635945041 3 2387 [] 10637002549 6 0 [85096020390] 10809767161 1 0 []) (bundle15 10837453979 3 0 [] 10890662623 2 0 [] 10892636203 1 0 [] 10893324601 7 3144764590441417 [] 10893339211 8 0 [87146713687] 10906674841 5 0 [] 10908644647 1 0 [87269157175] 10931110657 1 0 [] 10978404949 22 261719442005 [1405235833468] 10979094067 9 0 [22485184649215] 11024903401 8 0 [5644750541308] 11024989147 5 0 [] 11093647231 6 365 [] 11170508723 7 357229 [] 11179108309 7 0 [1430925863548,5723703454204])) (middle 11462320393 1 0 [] (bundle15 11233716691 9 174419 [89869733527] 11258448583 8 0 [] 11352582197 1 0 [] 11352583583 6 365 [181641337324] 11352670081 1 0 [] 11352670207 8 0 [] 11372157649 6 31815 [] 11428997987 1 0 [] 11448369661 6 0 [91586957284] 11449060351 11 27887 [] 11450433667 7 365 [] 11450450047 5 107091 [] 11450451967 15 2858531153 [] 11450458111 12 4047 [5862634552828] 11451148801 7 7409 []) (bundle14 11468294143 10 12309475 [] 11468674093 15 96271225053 [] 11539174663 10 0 [369253589214] 11539202179 15 6276205 [] 11540610727 10 0 [] 11567164201 4 341 [] 11717437957 5 603 [93739503654] 11718851467 12 4715 [] 11760997091 5 0 [] 11811066773 6 0 [] 12009076771 5 264616604999 [] 12120362983 2 0 [] 12131562997 3 0 [] 12209893313 10 917237 [3125732688127]))) (middle 12841080001 1 0 [102728640004] (middle 12598133143 8 0 [] (bundle15 12216924023 9 24630490358345 [] 12234375457 3 0 [] 12338368897 4 5861 [] 12338369023 6 0 [] 12340027009 1 0 [] 12424546549 6 0 [99396372388] 12433995337 7 1327803339 [] 12436899373 1 0 [] 12479004669 2 633 [] 12516354317 4 4211 [] 12517884031 9 341 [6409156623868,25636626495487] 12521697247 7 93145 [] 12528350203 5 0 [] 12535527497 5 0 [] 12546086089 6 497 [401474754847,1605899019388]) (bundle15 12598139143 8 0 [] 12599664433 4 0 [] 12614139907 6 341 [] 12614156287 15 4178149 [1614612004734] 12715276201 7 62063 [] 12734818003 4 0 [407514176095] 12735340417 12 0 [] 12735570583 2 0 [] 12742619041 19 11319602346329 [101940952327] 12750848639 4 0 [] 12750937921 8 237 [6528480215548] 12833454301 7 3456727 [] 12835070047 8 0 [] 12835082053 9 0 [410722625694,6571562011135] 12838666591 10 2001581796114673 [])) (middle 13268209303 8 42075 [] (bundle15 12848993921 4 0 [] 12851118337 5 0 [] 12851245961 9 0 [] 12879905251 2 0 [] 12882796543 7 0 [] 13059940351 9 30950127 [6686689459708] 13059965203 1 0 [] 13062356863 9 0 [417995419614] 13063061377 2 383 [] 13162736869 7 0 [105301894948,6739321276927] 13163476531 5 255 [] 13163713531 10 1125553716697 [] 13165133791 8 1495 [] 13165370857 7 229 [] 13165688737 11 965077 []) (bundle14 13294992301 7 1139 [] 13296335233 2 0 [] 13339615123 6 0 [] 13360982281 6 11121667102491121 [] 13372682569 1 887 [] 13448035969 4 467 [] 13699671991 7 9553259 [] 13714735207 8 534089 [1755486106495] 13716383413 4 0 [] 13716396367 2 41691 [] 13807621609 10 21888095549911 [1767375565948] 13816340869 6 31323 [] 13822725247 7 0 [110581801975] 13823337859 12 467153 [28310195935231])))))
set_option maxRecDepth 8192 in
theorem t51ok : t51.valid = true := by decide +kernel
def t52 : RowTree := (middle 19126449493 1 0 [] (middle 16375879669 1 0 [] (middle 14848332127 4 0 [118786657014] (middle 14311261151 3 0 [] (bundle15 13989428321 1 0 [] 13991109539 6 0 [] 14002683893 7 0 [3584687076607] 14025752557 1 0 [112206020455] 14090407003 1 0 [] 14096143081 5 0 [] 14164738591 8 13170990367043 [] 14201329043 1 0 [] 14203069331 5 349 [] 14219245361 7 64597837419 [] 14224834621 5 0 [1820778831487] 14226508441 1 0 [] 14234441671 3 483 [455502133468] 14255529889 2 2275 [] 14306804713 3 1117 []) (bundle15 14332263877 1 0 [] 14370625183 1 0 [] 14383255403 1 0 [] 14387838181 5 0 [115102705447] 14388021943 4 0 [] 14390638111 7 35635583 [115125104884] 14483716249 1 0 [] 14506008961 3 2409 [116048071687] 14639051521 5 0 [1873798594687] 14640029623 5 237 [] 14730709603 4 0 [] 14814483713 4 492855745 [] 14814535843 6 0 [] 14840036863 8 0 [] 14846462941 9 837 [])) (middle 15740314873 4 0 [] (bundle15 14848360321 7 5017518315 [] 14956622881 1 0 [] 14956845271 8 0 [1914476194687] 14965162273 4 0 [] 14977741741 7 4552018679 [] 15000913633 6 0 [480029236254] 15021843521 2 0 [] 15094482661 1 0 [] 15192956227 1 0 [] 15204070723 8 59111 [486530263134] 15205933891 10 763 [121647471127] 15216904981 2 359 [] 15241674733 4 0 [] 15569137403 3 0 [249106198444] 15682026793 4 0 [501824857374]) (bundle15 15763760863 7 0 [504440347614] 15866175049 6 0 [] 16213220071 1 123615 [] 16234545619 7 0 [2078021839230] 16236175303 1 0 [] 16240786543 6 0 [] 16247444803 4 0 [] 16337949601 7 891 [8365030195710] 16338015769 20 21096557724497 [33460256294911,8565825611497471] 16339913059 7 365 [] 16340879329 9 5887555 [] 16340961631 10 0 [] 16365078811 5 731 [] 16368666751 8 2281 [] 16374560767 15 1510796359488213 [33535100450815]))) (middle 17176674313 15 0 [140711315972095] (middle 16642871017 10 95555185997897 [] (bundle15 16453530913 1 0 [] 16461707263 6 0 [] 16491227749 6 0 [2110877151870] 16496202847 8 497 [] 16510935451 4 4506872663 [] 16510943101 7 0 [132087544807] 16512844927 5 2781 [] 16520497771 1 0 [] 16622070811 7 12503917 [] 16624123903 14 455 [] 16624183297 1 0 [] 16626188353 7 0 [532038027295,8512608436735] 16634350393 6 235 [] 16634652169 1 1889 [] 16638673057 7 43487 []) (bundle15 16642930621 7 3951073 [] 16788340651 7 355 [2148907603324] 16798318531 4 0 [] 16798535473 1 0 [] 16926002953 5 0 [541632094495] 16943970811 5 9683393 [] 16973397029 3 0 [] 17042530303 13 0 [] 17043546271 12 463259373 [] 17086193161 5 4289 [] 17098842101 5 0 [] 17111384041 2 0 [] 17114176501 5 0 [] 17114179561 6 0 [547653745948] 17122894507 1 7673 [])) (middle 18635772031 7 849885 [149086176244] (bundle15 17245880131 2 0 [] 17255553463 2 0 [] 17510376587 1 0 [] 17512522379 1 0 [] 17650395127 7 2033 [] 17655818563 2 0 [] 17668428461 1 0 [] 17670551813 1 0 [] 17713113077 2 0 [] 18248119849 2 0 [] 18406572721 1 32487 [] 18412316813 9 41894373 [] 18493096183 8 3634531 [] 18530725321 2 0 [] 18635762689 1 0 []) (bundle14 18753486847 11 0 [38407141062655] 18782380741 1 0 [] 18784636201 24 10243386258528868516199 [] 18784673731 4 6369 [] 18860016001 2 0 [] 18860080009 4 0 [] 18958402921 2 0 [] 18978180103 4 0 [] 18983090029 13 552313 [] 18983419831 2 0 [] 19006237843 2 0 [] 19008531343 4 0 [608273002975] 19008548339 6 0 [] 19124201209 4 0 [152993609671])))) (middle 22515023861 1 0 [] (middle 20350722979 5 1038152161 [651223135324] (middle 19708359841 7 0 [157666878724] (bundle15 19182627047 2 0 [306922032750] 19192574209 12 1377 [] 19220885707 1 0 [] 19220922307 4 0 [153767378455] 19302970657 1 0 [154423765254] 19336290257 1 0 [] 19440295003 1 0 [] 19586909677 4 0 [] 19591271299 10 54947544651 [10030730905084] 19595507713 5 4577 [] 19668630391 6 0 [2517584690044] 19691321623 4 0 [] 19692443647 7 0 [] 19705991611 4 0 [630591731550] 19706600377 5 0 []) (bundle15 19708472617 8 975 [] 19712282263 1 0 [] 19714764061 8 231 [157718112487] 19714801633 12 329 [630873652255] 19729601041 8 24819 [] 19857049567 4 0 [158856396535] 19912786709 5 0 [] 19941298441 4 0 [159530387527] 19948837633 8 0 [] 20095788259 2 0 [160766306068] 20105908309 4 980859 [] 20166054367 1 0 [] 20191618621 9 3551 [] 20191705087 8 733 [] 20262523201 1 0 [])) (middle 21782706937 1 0 [] (bundle15 20366205193 7 339839 [10427497058814] 20366433379 1 0 [] 20367379369 7 603 [] 20367540223 12 365 [] 20643630793 6 0 [] 20656480153 4 0 [] 20679994229 8 0 [1323519630655] 20682597863 8 0 [5294745052927] 20682636487 6 500847 [] 20744815751 3 0 [] 20824218403 6 0 [] 20883372121 7 7585727337811 [] 20931856723 3 0 [] 21274005097 5 0 [] 21632273851 1 0 []) (bundle14 21786678421 6 4175057 [] 21804536147 6 0 [5581961253630] 21814855927 5 485 [] 21826752511 5 349 [] 21958167193 8 0 [] 21976225361 2 1239 [] 22164145621 4 0 [709252659870] 22176868093 3 143971 [] 22223479867 7 0 [2844605422974] 22330697341 3 0 [] 22330998593 3 260035 [] 22341019609 3 0 [] 22351160863 7 1529 [] 22362054433 2 0 []))) (middle 25043424589 7 144545787760201 [] (middle 24225926609 1 0 [] (bundle15 22515288727 6 0 [180122309814] 22517005123 7 0 [] 22705167187 5 0 [181641337494] 22753042037 5 28507 [] 22884122593 6 0 [] 22896722941 8 857 [2930780536447] 22898112511 1 235 [] 22922189161 7 108481 [733510053150] 23081073313 9 0 [] 23085272701 11 14830584980457413179605 [] 23317117801 3 0 [746147769631] 23434875787 4 3799 [] 23437724651 1 0 [] 23622252533 8 324929 [24189186593791] 23622320117 8 290919 []) (bundle15 24263071411 2 0 [] 24264545021 4 1753 [] 24288694501 1 0 [] 24431222833 6 0 [] 24645732649 1 1525 [] 24678794143 8 41549 [] 24680053891 4 7422295 [] 24850188883 1 0 [] 24868211831 4 0 [] 24870853321 5 1991 [3183469225087] 24870975487 15 0 [] 25002316783 4 0 [] 25031216257 4 1995 [] 25032708587 4 961 [] 25035603599 1 0 [])) (middle 25685344417 9 3866463 [] (bundle15 25228312567 9 1374110851141 [] 25232740327 9 5882705 [] 25456996759 7 64067 [3258495585148] 25469640577 6 28903 [3260113993854] 25470579361 5 1619 [] 25470664831 6 14599401 [] 25470975613 4 0 [] 25471181089 1 0 [] 25503988849 5 244695 [] 25506868753 3 0 [] 25667031007 1 0 [] 25668067213 7 235 [] 25670115613 8 0 [] 25673132791 15 492862919 [821540249310,52578575955967,210314303823870,3365028861181951] 25682774017 1 0 []) (bundle14 25685392351 11 17022714757605 [210414734139391] 25685590657 4 0 [205484725254] 25685867173 7 0 [] 25699532863 8 0 [] 25765406753 2 0 [] 26119864321 1 235 [] 26121348151 3 373320676565 [] 26124697429 3 0 [] 26124713941 1 0 [] 26125082497 5 349 [] 26125948129 6 78927 [] 26322297829 1 0 [] 26325473737 7 10181265095 [] 26330716603 9 323 [])))))
set_option maxRecDepth 8192 in
theorem t52ok : t52.valid = true := by decide +kernel
def t50 : RowTree := middle 13958533459 19 169386557805 [446673070684] t51 t52
theorem t50ok : t50.valid = true := validNode (by decide +kernel) t51ok t52ok
def t54 : RowTree := (middle 37100109961 6 2789 [] (middle 30584847871 14 34345049342293 [] (middle 28463798719 3 0 [] (middle 27431220127 1 231 [] (bundle15 26589326173 4 0 [] 26751898111 6 926833 [] 26774670367 5 3302081 [] 26784716473 3 0 [] 26784719047 6 25327 [] 26784825241 5 0 [3428457630847] 26865482897 3 2045 [] 27044761939 3 881 [865432382044] 27107850271 9 108611685 [] 27368305687 7 0 [] 27399343159 5 0 [876778981084,3507115924350] 27427766941 1 0 [] 27428421967 3 0 [] 27429457333 5 0 [] 27429492511 5 275275 []) (bundle15 27615079441 8 34718427 [14138920673788] 27645450493 7 0 [884654415774] 27648641023 5 3321537 [] 27763597301 4 5103 [] 27848581879 1 0 [222788655031] 27869043593 7 470651 [445904697484] 27897096193 8 0 [14283313250814] 27917207539 18 961131830591853 [] 27917287411 18 1213318111 [228698418470908] 28005287077 4 2037 [] 28048054133 3 0 [448768866127] 28125682499 1 0 [] 28230850891 5 2376857445 [] 28246685569 6 28927 [] 28438625171 4 0 [455018002735])) (middle 29696635933 8 0 [950292349854] (bundle15 28465516711 2 0 [227724133684] 28551214807 7 0 [] 28556074961 6 0 [] 28617157321 1 0 [] 28736072353 2 0 [] 28781276221 11 6595035501 [] 28957037701 8 0 [] 29136697951 5 42861 [] 29231331301 4 0 [] 29240236177 1 0 [] 29461461661 11 0 [] 29499141283 1 0 [] 29680074751 5 589 [237440598004] 29693067487 3 0 [] 29696494327 7 552313 []) (bundle15 29813054191 6 0 [] 29913416833 5 0 [] 29913717289 7 571717 [3828955812990] 29915514763 1 0 [] 30043629731 1 0 [] 30047412257 1 0 [] 30048934231 5 0 [] 30050911411 3 0 [] 30208378747 2 1871 [] 30237911293 1 0 [] 30378761641 2 0 [] 30387619117 3 0 [243100952935] 30388363007 4 57563 [] 30411867781 11 27597 [3892719075964] 30584804609 2 0 []))) (middle 33247986217 3 0 [] (middle 32681766937 12 0 [] (bundle15 30601401197 1 0 [] 31480629643 5 0 [] 31527636451 7 143109000294259 [] 32420750521 1 0 [] 32424591361 5 597 [] 32426626663 4 424545 [] 32467009087 5 0 [259736072695] 32470467817 4 0 [] 32496025273 4 0 [] 32553588817 4 0 [260428710535] 32573320303 3 0 [] 32673919363 5 0 [] 32675883619 6 991 [] 32679903103 10 0 [16732110388734] 32681759623 9 0 []) (bundle15 32726209051 4 0 [1047238689628] 32728344577 6 1641 [4189228105855] 32732284033 11 0 [] 32747983363 5 0 [] 32749121311 10 8589138291 [] 32793165001 7 10273605 [] 32805550649 1 0 [] 32992404703 2 0 [] 33021886201 9 13897889143 [67628822939644] 33025949569 11 633 [] 33039116479 1 0 [] 33077362081 3 0 [264618896644] 33092499067 4 0 [264739992534] 33096665449 4 2517 [] 33246352417 2 30963 [])) (middle 34200274163 3 0 [] (bundle15 33252179497 6 0 [] 33277345663 7 767 [] 33281218627 10 1605 [68159935748095] 33285611521 5 235 [4260558274687] 33285733633 11 5713 [17042295620095] 33285860863 11 373 [1065147547615] 33396645493 6 0 [] 33641600357 1 0 [] 33749718827 3 308711 [] 33872595577 8 0 [270980764615] 33900334511 5 7503 [] 33950907841 6 616137 [1086429050908] 34000917199 6 0 [] 34135321147 11 1529 [] 34197684193 6 0 []) (bundle14 34222761961 5 485 [] 34226096521 7 0 [4380940354684] 34355150881 8 7651671 [] 34355273761 9 731 [] 34495637461 6 5588077 [] 34514745973 11 0 [] 34515386071 8 1323393611 [276123088564] 35025041431 3 0 [] 35265429517 5 603509 [] 35300835317 10 0 [564813365071,144592221458430] 36316290649 8 421052651 [] 36828988691 3 0 [] 36854069761 4 849 [] 36856148761 6 341 [])))) (middle 41816266951 3 0 [] (middle 39417020287 8 229 [315336162295] (middle 38803168801 3 25977 [] (bundle15 37269385831 1 0 [] 37271544061 7 9808455153 [] 37442598833 3 0 [] 37502436163 4 0 [] 37720159891 7 1021 [] 37720162201 5 1495 [] 38007310867 3 0 [304058486935] 38012494423 8 371 [] 38016871211 7 0 [608269939375,9732319030015] 38248387321 3 0 [] 38301158923 5 0 [] 38365254047 1 0 [] 38369417521 3 0 [] 38441767207 3 0 [] 38672580467 1 0 []) (bundle15 38825512471 2 0 [] 38880589933 3 371 [] 38881230721 4 0 [] 38883294847 11 0 [4977061740414] 38885086441 1 341 [] 39077066023 7 261728088259 [] 39116783971 5 1025627 [] 39121558339 3 241 [] 39121559167 8 600959 [5007559573375] 39186380833 5 0 [] 39187073953 3 0 [1253986366495] 39191276911 1 0 [] 39222552151 1 0 [] 39416719681 10 1843347711 [80725441906684] 39416907643 24 3949145 [322903307411454,1322611947157323774])) (middle 40383236029 15 5642772665291102997603 [330819469549567] (bundle15 39424752541 4 597 [] 39424781953 4 0 [] 39424790113 6 4201 [] 39429490519 5 0 [315435924151,1261743696607,5046974786428] 39429526909 6 751034231419 [] 39429528121 10 3273 [1261744899871] 39714099031 3 955698771 [] 39825572687 4 0 [] 39830561671 7 782328147 [1274577973471] 39882595099 10 5718513 [1276243043167] 40026645193 4 0 [] 40026834943 20 108904791 [] 40196560003 19 34809212460730728791 [] 40218743137 7 480324803 [] 40378461661 6 1145 []) (bundle14 40478248717 2 0 [] 40511311021 3 507 [1296361952670] 40694072131 5 0 [] 40701204571 7 161870099679 [325609636567] 40734769057 3 0 [] 40735002751 9 245590842949961 [] 40802189293 6 0 [] 40995226009 2 0 [] 41120955727 7 1239 [] 41262798943 5 471519 [] 41312973343 6 0 [] 41312979361 2 0 [] 41536940203 5 0 [] 41582099593 1 0 []))) (middle 45874547041 3 0 [] (middle 44722282273 2 0 [] (bundle15 41914605359 4 0 [] 42543588151 1 331 [] 43285860469 4 1024617 [] 43562603743 8 0 [] 43626589393 5 721 [] 43626696583 7 0 [] 43626698357 4 5731 [] 43952450593 6 0 [] 44288199841 4 0 [] 44325773047 6 0 [] 44374673887 2 0 [] 44520930511 1 0 [356167444084] 44676992131 4 2303 [] 44702976649 11 763647 [91551696177150] 44716823233 1 0 []) (bundle15 44723686153 6 721 [] 44723930689 3 485 [] 44931506131 3 0 [] 45006979061 5 0 [] 45030047683 1 0 [] 45410550911 4 2529 [] 45710498537 4 0 [731367976591] 45716253539 4 0 [] 45762592087 7 0 [366100736694] 45767896063 5 0 [] 45793429501 4 0 [] 45796216831 4 0 [366369734644] 45801807871 13 5342642891 [] 45864013729 1 0 [] 45873176353 2 0 [])) (middle 49742495743 4 0 [] (bundle15 45874696321 10 1323936081 [23487844516350] 46170533749 11 448349159 [] 46628609641 4 0 [] 46869811201 8 8822669567 [5999335833727] 46875541493 4 618111 [] 47414594257 2 140383 [] 48030443137 6 0 [] 48036306943 10 0 [24594589154815] 48451853311 4 1377 [] 48832991399 5 0 [] 48860293921 5 0 [] 49353472159 5 58638949 [1579311109087] 49465242691 6 0 [] 49695485953 4 0 [] 49735824361 3 76921 []) (bundle14 49748767843 3 331 [] 50086978153 3 0 [1602783300895] 50113400713 1 0 [] 50392596481 2 0 [403140771847] 50456625151 6 88531494757 [] 50465467121 7 0 [] 50929954147 2 0 [] 50939304649 3 0 [1630057748764] 50953458037 4 25447 [] 50959742083 4 0 [] 51334037533 3 128873 [] 51335389867 3 0 [410683118935] 51342071311 6 449 [] 51342344191 8 1659 [6571820056444])))))
set_option maxRecDepth 8192 in
theorem t54ok : t54.valid = true := by decide +kernel
def t55 : RowTree := (middle 69022411351 1 0 [] (middle 59159466853 1 0 [] (middle 55297281121 13 145337042671395146892896728430583 [28312207933948] (middle 53151137791 8 48963 [425209102327] (bundle15 51362412547 9 68454460237 [] 51362427397 5 9663333 [] 51364466977 2 0 [] 51370639843 12 0 [26301767599614] 51371429677 13 601 [] 51371835391 21 3002285129685412956145 [410974683124,6733409208369151] 51398296387 3 0 [] 52249124737 1 0 [] 52650683863 5 0 [] 52655080123 5 231 [] 52660384633 2 0 [] 53085796993 10 58311 [] 53090860441 3 109049 [1698907534108] 53108276761 7 3285 [] 53151137761 1 0 []) (bundle15 53179962901 6 0 [] 53365025689 2 241 [] 53450675689 7 405595 [] 53490733567 7 887 [] 53569545319 8 455 [] 53730965783 2 0 [859695452527] 53792140447 6 1655 [] 53792144353 6 1477 [] 53864020489 4 112709 [] 54215290943 3 0 [] 54792103141 5 0 [1753347300508] 54858914563 3 3525 [] 55036680409 2 0 [] 55230172873 11 0 [28277848510974] 55290480673 6 0 [])) (middle 56877250331 3 0 [910036005294] (bundle15 55297597951 8 2342682235 [] 55527370783 14 16494587 [454880221454334] 55527374837 3 1271 [] 55664697343 5 349 [] 55697051881 3 3204327 [] 55790786563 1 0 [] 55790801281 8 9923961 [] 55800579721 1 64893 [] 55957712071 6 0 [] 55964436943 7 0 [] 56007491573 4 341 [] 56489746177 5 229 [] 56686863943 7 225987 [] 56805316069 2 0 [] 56812006411 2 0 []) (bundle15 56930771311 10 383 [] 56930924821 1 0 [455447398567] 56938092487 4 0 [] 56938200601 8 602235 [] 57160615679 5 392559 [] 57161026033 1 0 [] 57227382601 4 0 [] 57244712143 7 3753175 [] 57892936529 6 241 [] 58256528749 1 237 [] 58266365791 4 0 [] 58273562587 3 0 [] 58462624999 6 42105 [] 58462662571 4 0 [467701300564] 58560118711 2 0 []))) (middle 66043741801 3 20529607 [] (middle 63449263447 2 0 [] (bundle15 59382566401 1 0 [] 59816595721 9 43663703 [] 59820192031 7 226863006039 [] 59827079761 20 9214699830342890399693 [] 59969971561 4 31851 [] 60097791529 7 32686529 [] 60348352951 1 255 [] 60348516127 7 2905 [] 60475707223 2 0 [] 60866446633 7 6269139 [] 60893258659 5 75383 [1948584277084] 60893295049 2 0 [] 62276847587 2 0 [996429561391] 62277025763 3 58619 [] 62961258691 2 0 [503690069524]) (bundle15 63457006939 2 0 [] 64845398503 3 4106861 [] 64901783041 2 0 [] 65102500097 2 26345 [] 65359324993 3 0 [] 65459872033 4 961 [] 65459987497 7 0 [] 65474667007 12 159097221731 [] 65488065283 4 0 [] 65489756221 2 627 [] 65503893493 3 2943 [] 65504017219 14 0 [] 65504018329 5 1304472609095 [] 65660233267 6 359 [8404509858175] 66042273259 3 359 [])) (middle 67283713921 2 0 [] (bundle15 66051769471 6 0 [] 66194505121 3 0 [] 66496305367 7 0 [] 66504375841 5 0 [] 66537591961 4 0 [] 66545588299 7 0 [] 66563350561 2 25173 [] 66563350591 2 1641 [] 66570754051 3 0 [] 66571091971 5 0 [] 66571802593 8 0 [2130297682975] 66571993057 8 0 [] 66798027397 2 0 [534384219174] 66839860231 4 0 [] 67283200667 1 0 []) (bundle14 67499437643 3 881 [] 67745191153 6 30829 [] 67801090001 2 0 [1084817440015] 67812989653 2 0 [] 68182084489 16 16506720105532736633 [] 68271767329 1 857 [] 68387011213 2 0 [] 68440490627 3 0 [] 68706353251 8 3877851 [] 68710170691 15 29121 [2251494873202687] 68718821377 12 0 [140736146180094] 68718952447 20 110659 [] 68980203433 5 0 [] 68983175137 1 4059 [])))) (middle 81838769401 5 0 [10475362483327] (middle 76621394761 5 0 [] (middle 73965463321 6 973 [] (bundle15 69030772141 8 258553 [2208984708508] 69222134017 2 0 [] 69971317783 2 0 [] 70041506221 1 231 [] 70480945783 1 0 [] 70488002713 3 0 [] 70601468663 3 0 [1129623498604] 70601665013 4 0 [] 70601670623 7 44117 [] 72911304061 7 3539 [] 73082810527 5 310853 [] 73494208033 1 0 [] 73574379157 6 6078705 [] 73658265697 7 0 [589266125574] 73658265727 5 0 [9428258013055]) (bundle15 73968636289 1 2429 [] 73969393177 2 338629 [] 74292222439 4 0 [] 74546203177 7 507 [] 74665236769 1 0 [] 74843143069 4 0 [] 75013375081 3 0 [600107000644] 75138288091 3 235 [] 75431102503 2 0 [] 75434589313 1 0 [] 75941848483 8 900441 [] 76034193253 3 0 [] 76034342809 3 0 [] 76280593057 5 627 [] 76293988663 1 0 [])) (middle 79456667611 5 1774142191 [] (bundle15 76726181893 2 0 [] 76730508047 3 0 [1227688128748] 77641760323 2 0 [] 77769513691 2 0 [] 77822141377 2 485 [] 78065570371 1 0 [] 78154124137 5 495 [] 78242557051 2 0 [] 78372612163 4 0 [] 78382479361 6 272323 [] 78382534039 2 7155 [] 78824304763 26 11747654897 [] 78834040573 8 0 [40363028773375] 78849503869 6 14533191 [] 78918404167 8 173169 []) (bundle14 79456894939 5 798571 [2542620638047] 79800194941 4 91125 [2553606238111] 80054321161 3 991 [] 80383383043 1 0 [] 80393043337 2 2429 [] 80756769271 2 0 [] 80756961121 6 721 [] 80766936637 7 0 [646135493095] 80767090561 5 89063973735 [2584546897950] 81064782593 5 0 [] 81402409141 8 0 [2604877092510] 81402429763 10 0 [] 81455031643 6 0 [] 81465286921 4 0 []))) (middle 92324838049 14 530128268233966235297361 [2954394817564] (middle 89439862753 2 0 [] (bundle15 82022740831 2 0 [] 82625920921 2 48503 [] 83255103263 2 0 [] 83577042721 1 0 [] 83632636951 8 973 [] 85071695329 1 25421 [] 85087560281 1 0 [] 87253393063 8 0 [] 87448883479 1 975825 [] 88199435869 1 0 [] 88706106343 8 0 [] 88750375183 2 0 [] 89312055991 1 0 [] 89323300477 6 3285 [714586403814] 89428433053 4 0 []) (bundle15 89449201663 7 0 [] 89455411711 7 1735 [] 89469457813 3 0 [] 89874240403 1 0 [] 90013249931 2 0 [] 90057017369 3 0 [] 90821345761 5 0 [] 91421433059 2 0 [] 91432507067 5 969 [1462920113070] 91525184173 7 0 [] 91609184257 4 0 [] 91619546497 3 0 [] 91620196363 4 292325 [] 91698172477 2 47585 [] 91723510393 2 0 [])) (middle 97679341567 8 0 [12502955720575] (bundle15 92341532629 8 13926157383 [47278864706047] 92341796821 12 0 [47278999972350] 92341796863 12 0 [] 93750366347 1 0 [] 93750367733 9 0 [1500005883727] 93751082881 7 1139 [48000554435070] 94477205503 6 0 [] 94477656053 4 3265 [] 94488534271 6 731 [3023633096671] 94489008127 14 0 [193513488644094] 96907920103 2 0 [] 97052503939 1 0 [] 97667046937 1 0 [] 97670646841 1 965975 [] 97678911487 7 12299841 [781431291894]) (bundle14 97735391993 2 0 [] 98706758263 1 0 [] 98706826081 5 1619 [3158618434588] 98706826177 1 0 [] 98706888703 7 941959493 [] 98715252451 2 0 [] 99359166217 1 255 [] 99395565953 5 523453911 [] 99471458971 3 359919 [] 99471757921 1 0 [] 99475641871 2 0 [] 99483982537 2 0 [] 99484172257 7 0 [] 100009318111 1 0 [])))))
set_option maxRecDepth 8192 in
theorem t55ok : t55.valid = true := by decide +kernel
def t53 : RowTree := middle 51354957163 9 0 [] t54 t55
theorem t53ok : t53.valid = true := validNode (by decide +kernel) t54ok t55ok
def t49 : RowTree := middle 26572320871 5 2612445513 [] t50 t53
theorem t49ok : t49.valid = true := validNode (by decide +kernel) t50ok t53ok
def t58 : RowTree := (middle 138044756869 5 748210657 [] (middle 119640327007 12 0 [] (middle 106252356583 1 0 [] (middle 102691306507 3 228079 [] (bundle15 100368688639 5 0 [3211798036447] 100797496831 6 383 [] 100912480397 4 2261 [] 100931442641 6 0 [] 100931600383 18 1045969763821159 [3229811212254] 100931731409 9 0 [103354092962814] 101878562689 2 0 [] 101882464129 2 0 [] 101884350961 5 453 [13041196923007] 101890270057 4 583 [] 101938900897 5 29557 [815511207175] 102679948351 5 454184941 [] 102680748031 9 484507261 [] 102680795137 5 0 [] 102683608171 6 2037 []) (bundle15 102692424577 2 0 [] 102693137143 8 0 [3286180388575] 102693339103 9 0 [] 102728884963 11 201598565095 [841555025616895] 102797083009 5 1062329294373213 [] 102809436931 2 762437 [] 104485504951 2 0 [835884039604] 104498249347 2 0 [] 104498854861 3 2911 [] 104498854903 7 0 [] 104504490889 3 816865 [] 105294968809 5 7117 [] 105322339081 7 0 [] 105323167231 7 4077 [] 105326012131 6 129509 [])) (middle 111648489511 5 702925 [] (bundle15 106302275491 1 6721 [] 106302275581 14 1054524997 [] 106359663691 2 0 [] 107584280767 3 3503103 [] 108308432137 2 0 [] 108576309229 4 369001 [] 109213831483 3 0 [] 109474795609 1 0 [] 109584728887 5 0 [] 109597898533 2 0 [] 109802267539 3 631 [] 110580750403 9 0 [] 110594534329 4 0 [] 110594672641 5 0 [] 110729938687 5 0 []) (bundle15 111928872673 9 5589102547 [] 112021250891 1 0 [] 113624557591 1 0 [] 113861325421 10 6718610992213 [] 113861849419 2 0 [] 113875660687 11 4047 [14576084567935] 113876401663 7 20300005 [] 114490089461 4 0 [] 114555895807 9 22805337 [916447166454] 115089766669 3 0 [] 115124336641 7 991 [3683978772510,14735915090044] 116048071561 3 449 [] 117845995843 1 0 [] 118318936711 1 0 [946551493684] 119639289283 7 0 []))) (middle 132526380787 2 0 [] (middle 130293654031 2 849 [] (bundle15 119721297961 5 3047 [] 119800932877 2 485 [] 120696955837 2 869 [] 121553903551 8 7403 [3889724913628] 121932336667 5 0 [] 122339391487 9 1013018349 [15659442110334] 123579899137 4 228079 [] 125484137881 1 0 [] 125917410457 4 0 [] 125922210493 5 163321 [] 129690735157 2 0 [] 129876364729 5 0 [16624174685310] 129881920801 5 135809512175 [] 129889401937 1 0 [1039115215495] 129974242273 2 0 []) (bundle15 130309312429 3 849 [] 130979512381 1 0 [] 130991277601 5 357713 [] 130991919733 1 0 [] 130992044569 8 8028135 [1047936356548,67067926819327] 130996485247 8 0 [1047971881975,16767550111614] 130996502467 9 961 [] 131007662047 1 0 [] 131007785773 1 0 [] 131221952021 2 341 [] 131231657929 4 568901 [] 131952976759 4 0 [] 132087546817 2 0 [] 132103798753 9 1003 [] 132388751053 4 231 [])) (middle 135602113967 6 778068975 [] (bundle15 132975995743 10 5890253 [] 132992729641 7 46799 [] 133069136923 4 0 [] 133093007521 5 0 [1064744060164,17035904962684] 133109002339 3 0 [1064872018711] 133125445891 5 60350972253 [] 133127184451 4 129658121839 [] 133143207937 1 0 [] 133143444991 10 43837765 [] 133679720311 5 0 [] 134297589577 4 0 [] 134566401301 1 0 [] 135483895969 2 323 [] 135489462049 2 0 [] 135490382689 5 240077 []) (bundle14 135602372561 4 0 [2169637960974] 135625979263 10 0 [] 135722059253 1 0 [] 136020535657 9 17085610073 [] 136347525247 4 0 [1090780201975] 136364134561 15 585305 [279273747580924] 137412739231 7 476684665299 [1099301913847,17588830621567] 137420996737 12 25435 [] 137421389857 10 0 [1099371118854] 137421905953 9 0 [] 137422045183 16 268123237239 [4397505445854] 137437511683 10 0 [4398000373855] 137437872127 15 0 [4503564193857534] 137965706443 3 323 [])))) (middle 165958524883 1 0 [] (middle 156140633471 1 0 [] (middle 149095743001 5 2781 [] (bundle15 138061807573 1 0 [] 139960378321 2 0 [1119683026564] 140082999391 1 0 [1120663995127] 140100190081 4 0 [4483206082591] 140975615017 1 0 [] 140995723073 1 0 [] 141203341267 11 0 [289184442914814] 141363705571 5 334746628177 [] 141710761973 4 0 [] 146970805091 2 455 [] 147298534561 2 349 [] 147316531393 12 0 [75426064073215] 147929278753 1 0 [] 147938785867 6 26865 [] 148245811639 4 22856187 []) (bundle15 150009008521 6 0 [] 150509005687 1 0 [] 150527991577 3 887 [] 150862204903 1 0 [] 152048756323 4 455 [] 152049977717 2 0 [2432799643471] 152050114561 4 0 [] 152067484843 5 0 [] 153198109723 4 0 [] 153476798737 1 0 [] 153766571521 1 4041087 [] 155520263131 7 239582038249 [] 155523736831 1 0 [] 155539472383 10 323 [] 155541263593 3 0 [])) (middle 160766689417 18 30485017305807 [] (bundle15 156486238177 4 0 [] 156745971841 5 0 [20063484395644] 156749220769 7 0 [] 156764809219 4 0 [] 156765857719 1 32333 [] 156766306231 9 261732024817 [1254130449844] 157558220893 1 0 [] 157672275931 1 58619 [] 157718413063 8 8087761 [] 157909748011 2 0 [] 159206824333 4 0 [] 159527487781 1 0 [] 159590857729 2 0 [] 159618657013 1 0 [] 160756624129 3 0 [5144211972127]) (bundle14 160875893089 4 2045 [] 160876407787 3 0 [] 161513014321 2 0 [1292104114567] 161514308797 1 0 [] 161514462721 2 241 [] 161533348987 1 257749 [] 161533719223 6 757 [] 161533873273 7 0 [5169083944734] 161933684767 5 128085 [20727511650175] 162133734793 4 8252257 [] 162930418459 9 1975369961911417 [] 163188678637 4 0 [] 163961229871 1 0 [1311689838967] 165051292873 5 8088009 []))) (middle 192139077121 1 1365 [] (middle 178898344489 3 0 [] (bundle15 166348566367 1 0 [] 167154532801 1 0 [] 167658421417 4 0 [] 170153501311 6 7654599 [] 170161151047 1 406229 [] 170174159887 2 0 [] 172502294723 1 0 [] 174282251041 3 0 [] 174466904177 3 0 [2791470466830] 174614019961 1 0 [1396912159687] 175654479829 1 0 [] 178721749699 2 0 [1429773997591] 178728724711 5 11092564167273 [] 178879213789 3 5423459 [] 178895980321 3 0 [1431167842564]) (bundle15 178953304351 6 0 [1431626434807] 181078779893 3 77819 [] 181642199707 1 0 [] 182022918529 1 0 [] 182065201909 1 0 [] 182865362933 3 0 [] 183184397791 3 0 [1465475182324] 183205932031 1 0 [] 183207200641 6 5519341 [1465657605127] 183218360323 7 7111 [] 183239305987 3 4158073 [] 183240753109 11 30843191678193655 [] 184616223361 6 53301002611 [] 185075228071 2 613 [] 189658276573 1 0 [])) (middle 200452644437 1 0 [] (bundle15 193831609567 3 0 [] 194067468541 3 0 [] 195298328107 1 0 [] 195759177667 1 0 [] 197413904257 5 371 [] 198943866697 5 0 [] 198967775323 3 0 [] 198968328673 7 20825297 [] 198968344483 6 0 [] 198969975049 6 24643 [] 199995363661 2 0 [] 200018445469 5 1013331 [] 200286404561 5 4679 [] 200355891061 1 0 [] 200356879897 2 24643 []) (bundle14 201824960747 3 0 [] 201837789217 5 8822178147 [] 203655973999 3 0 [] 203764634761 1 0 [] 203765448577 3 0 [] 203769448489 2 0 [] 203780409043 3 0 [] 203780533993 1 0 [] 204045389407 1 255 [] 205360561057 15 3023 [] 205361410783 13 329 [] 205368985057 8 225883 [] 205369497103 1 0 [] 205385062327 7 0 [])))))
set_option maxRecDepth 8192 in
theorem t58ok : t58.valid = true := by decide +kernel
def t59 : RowTree := (middle 310604099161 1 229 [] (middle 263874744919 1 179653 [] (middle 227624142847 6 45465837 [] (middle 218248428463 4 383 [] (bundle15 205458055681 1 0 [] 205487273983 20 1147 [] 208968632989 3 0 [6686996255644] 208969462783 5 999 [] 208970710237 1 0 [] 208986307489 2 0 [] 208986587779 1 0 [] 209000659849 1 0 [] 210603978199 3 52561027797 [] 210616450999 3 4485884781 [] 212578566841 5 0 [27210056555644] 212604547231 1 161373 [] 212745703147 2 235 [] 216836308189 4 0 [6938761862044] 216862817963 6 0 [13879220349628]) (bundle15 218949382411 5 7651565 [] 219462330823 4 0 [] 220426368937 1 0 [] 220920563713 7 0 [113111328621055] 221190182809 3 3793 [] 221190815641 7 961270686445 [7078106100510] 222107804831 5 0 [] 222108755957 4 0 [] 222829187209 5 438227 [1782633497670] 223830742753 9 359 [] 227221281683 1 0 [] 227248053889 2 0 [] 227267313409 2 0 [] 227479936519 4 87900875 [] 227508576493 3 42477 [])) (middle 243461387401 2 81517 [] (bundle15 227724676693 2 0 [] 228448599641 3 1605 [] 228449806237 4 0 [] 229088086681 2 27515 [] 231640683553 1 0 [] 231696959191 5 0 [7414302694110,29657210776444] 233093583571 3 0 [] 234269173783 9 0 [119945816976894] 235723664329 2 627 [] 237411387127 2 3019 [] 237573087463 5 0 [] 238137939331 2 0 [] 239308475779 6 207713 [1914467806228] 239442535489 5 93995243 [30648644542590] 243265149763 2 0 []) (bundle15 244678782847 8 0 [] 253797048949 3 1405 [] 253858663339 2 0 [] 259411467079 1 0 [] 259968229273 1 0 [] 261437231233 1 0 [] 261438842689 6 637 [] 261454135009 14 231 [] 261455386111 12 77949 [535460630755327] 261456134143 12 0 [133865540681215] 261808024483 6 0 [] 261840986401 8 2122148050759 [] 261841495081 9 6160826863 [] 261898512649 2 0 [] 262464379843 3 0 []))) (middle 273809417743 2 0 [] (middle 266254704733 3 0 [] (bundle15 263905945591 4 3271 [] 264175337473 1 0 [] 264205577887 3 0 [] 264205581793 8 769131 [135273257878014] 264279592663 1 0 [] 264312930841 3 0 [] 264585589951 1 0 [] 264714191611 3 2598403065 [] 264771745417 1 0 [] 264775931797 3 0 [2118207454374] 265983881809 3 489 [8511484217887] 265985982463 9 0 [8511551438815] 266181020473 5 0 [] 266252370121 1 0 [2130018960967] 266254409857 6 0 []) (bundle15 266255212513 3 733 [] 266285936767 6 0 [34084599906174] 266287972351 12 1261918501191 [] 267394052587 1 0 [] 272041071233 1 0 [] 272678404477 2 0 [] 272695042303 12 805002983 [8726241353695] 272695050367 2 5319415 [] 272729642881 5 8153967 [] 272730423169 19 1780579287 [] 272899739713 1 0 [] 273084986719 1 0 [] 273115762057 8 0 [34958817543295] 273579386531 1 0 [] 273798613087 3 0 [])) (middle 298155086161 2 0 [2385240689287] (bundle15 273826869931 3 161873 [2190614959447] 274825478461 8 0 [] 274827034723 9 0 [] 274841862403 7 235 [] 274842181897 7 2261 [35179799282815] 274842255427 14 2923 [562876939114494,9006031025831934] 274842517603 10 1537309929 [] 274842779647 20 29177677 [] 274842779713 7 0 [] 281950967923 3 3935 [] 281989591171 1 0 [2255916729364] 283248187141 2 4171239 [] 290677329211 2 163777 [] 292295529581 2 4076233 [] 294297540409 4 1659 [2354380323268]) (bundle14 298163361121 3 1003 [] 298166727049 1 0 [] 298202122369 2 0 [] 298204116919 8 1233 [9542531741407] 299928124939 3 484547 [9597699998047] 300017444731 1 0 [] 300541128577 3 0 [] 301724417621 2 0 [] 301761245593 3 64097 [] 301761282049 5 7652065 [] 303426355201 1 0 [] 304098795697 4 0 [] 304135051253 2 1641 [] 306959124229 2 0 [])))) (middle 407480109727 1 306417 [] (middle 357792874273 2 0 [] (middle 321751479331 4 0 [] (bundle15 311043978241 1 0 [] 311076497257 6 4443 [] 311083138999 3 0 [] 312475873669 5 0 [] 312934267831 1 0 [] 312934271737 4 329 [] 313491794179 3 0 [] 314953395037 1 0 [] 315308507299 6 0 [2522468058388] 315436825411 8 5764699 [] 315858354157 3 0 [] 319060760791 10 1529 [40839777381247] 319181748001 4 867 [] 320099103421 1 241 [] 321750907363 2 0 []) (bundle15 323027693161 1 455 [] 323028463543 4 3533125 [] 324269102953 3 0 [] 324270030697 4 0 [] 325821525019 1 0 [] 328727378593 6 0 [] 330544185241 4 0 [] 333020150941 8 457075 [2664161207524] 340345662697 4 341 [] 346286926073 1 0 [] 349013572561 2 1365 [] 354305598601 2 0 [] 355575678427 2 0 [] 357788082721 5 0 [] 357791445289 2 467 [])) (middle 390668189209 1 0 [] (bundle15 357880558603 5 0 [] 359502183961 2 0 [] 360272078329 4 0 [11528706506527] 363908871817 18 0 [46580335592575] 364015358911 5 92743 [] 366411732991 5 0 [] 366414921601 9 0 [2931319372804,46901109964927] 366985410601 4 4141263 [] 369297255553 14 0 [] 369300078463 14 0 [] 375001470931 7 12427975 [192000753116671] 375004266367 11 188007635404253 [] 377909895301 4 0 [] 388232720233 3 0 [] 388936803719 4 0 []) (bundle14 390683149849 1 229 [] 390882278533 10 0 [] 390899564857 1 0 [] 391518355273 3 303445 [] 397563887137 3 0 [] 397564366033 1 0 [] 397887842593 5 0 [] 397934357287 1 0 [] 397936689151 6 0 [50935896211324] 397939704361 4 1525 [12734070539550] 399990726571 2 0 [] 400569752707 5 0 [] 400569753041 4 0 [6409116048655] 403652231309 2 0 []))) (middle 454442706773 1 0 [] (middle 432345514369 2 0 [] (bundle15 407564189569 3 290149 [] 407677936621 3 0 [] 410168594431 4 0 [] 410687834017 2 0 [3285502672135] 410722217023 5 0 [] 410770216471 4 3584767 [13144646927068] 410772048769 2 0 [] 411239870369 2 0 [] 421263031639 2 0 [3370104253110] 425156791417 3 0 [] 428016486301 1 0 [] 428070374047 1 3728743 [] 428504482657 1 0 [] 428556362449 3 0 [] 430337123449 1 229 []) (bundle15 438338705683 1 0 [] 438620084053 2 0 [] 438871526521 4 0 [] 438925524889 6 483 [] 441841382161 5 0 [] 442267067521 7 25401998535540388059 [] 442326786151 2 0 [3538614289204] 442327621633 11 0 [226471742276094] 445657017109 4 355 [] 447716785471 5 0 [] 448085002957 2 0 [] 448085884321 2 0 [3584687074567] 450946898587 1 0 [3607575188694] 451076577841 1 0 [] 453891020629 1 0 [])) (middle 478887483169 4 0 [] (bundle15 455220837769 17 440506335821 [14916676412014590] 455249412127 3 307711 [] 455472904639 1 0 [] 458223583231 4 0 [3665788665844] 466130926291 3 0 [3729047410327,14916189641311] 471383950621 3 0 [3771071604964] 473499430783 5 0 [] 474794226307 1 0 [3798353810455] 475086813889 4 1991 [] 475146599743 1 0 [] 477026830933 1 0 [] 478530666883 2 0 [] 478559211139 3 113497 [3828473689111] 478616951557 6 767 [3828935612454] 478797513373 2 0 []) (bundle14 478888853281 7 92068821 [] 489297829921 5 731 [15657530557471] 503117225059 1 0 [] 518789750239 3 0 [] 518793463681 1 0 [] 522908138041 4 0 [16733060417310] 523679884369 3 0 [] 523968202273 5 453 [] 523983462403 19 16071702299103 [] 531967898377 2 173255 [] 532573779967 6 27515 [68169443835774] 532574420743 5 0 [] 534818058109 3 456213727 [] 544117669601 1 0 [])))))
set_option maxRecDepth 8192 in
theorem t59ok : t59.valid = true := by decide +kernel
def t57 : RowTree := middle 205418662411 7 479 [] t58 t59
theorem t57ok : t57.valid = true := validNode (by decide +kernel) t58ok t59ok
def t61 : RowTree := (middle 1085007834061 2 0 [] (middle 815126047291 1 0 [] (middle 661088317849 6 2021 [] (middle 607536544969 1 0 [] (bundle15 547167453173 1 0 [] 549650809627 12 7727993797615 [] 549683986633 8 323 [] 549684503041 8 5622099 [281438465556988] 549686607871 10 21739742459865 [] 549687132289 2 0 [4397497058310] 552146713249 5 757 [] 552246177127 6 383 [70687510672255] 563971842331 1 2015 [] 588597886873 3 0 [] 596310148723 1 0 [] 597577170793 2 0 [] 600036820417 3 0 [4800294563334] 600109910227 1 0 [] 600112622209 4 0 []) (bundle15 625235084611 1 0 [] 626950389763 1 0 [] 630611212027 1 2175 [] 630796642303 6 0 [20185492553695] 632192261761 1 0 [] 638478557089 1 6751 [] 643389914623 5 0 [] 643389980449 3 0 [] 646131641821 3 0 [] 646631948161 2 0 [] 649670954719 3 0 [] 651219436891 2 255 [] 651756139201 2 0 [] 660596184553 5 0 [] 661007040961 3 0 [])) (middle 715590249601 4 343 [] (bundle15 661088370379 6 5882097 [] 666122886397 7 0 [] 668616268321 1 42215 [] 697993396249 1 0 [] 698085461617 1 715 [] 698149942657 4 0 [5585199541254] 702532487329 1 28353 [] 702534678067 3 1133 [] 702657811147 3 0 [] 703239212833 1 0 [] 711154429129 2 0 [] 711159683161 3 0 [] 714588868051 2 0 [] 714837327829 9 1097 [] 715491656023 6 507 []) (bundle15 725657948437 4 272505 [] 732827921407 3 603 [] 732962914303 7 0 [] 733556167273 5 0 [] 755819782411 6 55026206451 [] 775326359809 3 59235 [] 781333823441 6 796229 [] 781509245323 2 0 [] 795128702983 2 0 [] 795871336009 10 0 [407486124036607] 800998924241 6 0 [12815982787854] 801828367303 5 0 [] 807353467009 2 0 [6458827736070] 807450492931 3 0 [6459603943447,25838415773790] 815028099049 2 577 []))) (middle 926794899721 1 1753 [] (middle 850313582707 1 0 [] (bundle15 815126300371 3 8678721747701 [] 815128314241 6 417865 [] 815128379011 3 0 [] 821295614047 3 371703 [] 821444594689 1 1259 [] 821543314051 2 589 [] 821545097143 5 0 [] 821546712703 10 129836934467 [] 821674661887 7 4955 [] 821943081517 1 0 [6575544652134] 822486236801 1 0 [] 835793677153 2 0 [] 835996240663 1 0 [] 842359750399 1 0 [] 842612336641 1 0 []) (bundle15 855096849391 1 0 [6840774795124] 856140747991 3 881 [] 883574907703 2 0 [] 884648379193 3 0 [] 884653564111 2 0 [] 884654415769 4 9611381 [] 890628362497 3 0 [] 895433571139 3 5961 [] 899903965111 2 0 [] 901782594943 1 0 [] 910952302369 6 0 [] 910999855471 8 7172881828697 [116607981500284] 920528344129 2 0 [7364226753031] 926676470341 1 0 [] 926793139927 1 0 [])) (middle 1037652053089 1 10254699 [] (bundle15 937129505803 4 0 [] 942766771939 2 0 [] 942767901211 4 3287775 [] 950295068449 3 1299196195265 [] 952555950607 2 371 [] 957238097407 6 0 [] 957659420671 7 140125 [] 957660782593 1 0 [] 966671246491 1 229 [] 972431228407 6 0 [7779449827255] 973172421883 1 0 [] 973179768991 9 1411123813397347 [] 974383174783 8 0 [] 1037525881129 1 0 [] 1037651991367 2 0 []) (bundle14 1038428512609 6 0 [] 1039054969921 1 0 [] 1039749200533 3 0 [] 1042346248873 3 857 [] 1045754908801 3 0 [8366039270407] 1045824536089 8 33014089 [] 1047840497923 18 0 [536494334936574] 1049841891071 1 0 [] 1055629854319 1 114543 [] 1056700358401 3 323 [] 1056805681279 2 0 [] 1064069742913 1 0 [] 1064739933193 6 0 [] 1065151889407 8 0 [136339441844094])))) (middle 1767379041481 7 44025 [] (middle 1337232692641 1 0 [10697861541127] (middle 1130012835493 6 0 [36160410735774] (bundle15 1090785403261 1 237 [] 1090787483521 2 0 [] 1092330276481 1 0 [8738642211844] 1092348271489 3 9904965 [] 1092952698913 2 0 [] 1094325894827 3 0 [17509214317228] 1095127572607 4 0 [8761020580854] 1095307488907 3 329 [] 1095843082723 5 0 [] 1099301897731 12 100887347435 [2251370286553087] 1099364566081 5 329 [] 1099373216131 9 18151895 [8794985729044] 1099373740291 14 468895593 [36024278721855484] 1099376361463 12 0 [35180043566814] 1099503239167 17 0 []) (bundle15 1177195702609 1 0 [] 1183510286449 3 1139 [] 1204072037569 1 3277 [] 1207039260673 1 0 [] 1214379696241 5 0 [9715037569927] 1227622447489 3 371 [] 1244108026723 1 0 [] 1251880316899 4 633 [] 1261737341701 2 0 [] 1274422385329 3 9649655 [10195379082628] 1286999473537 1 0 [] 1296920551273 1 0 [] 1302438545059 6 0 [] 1303522573729 1 0 [] 1323678333983 2 0 [])) (middle 1614895380991 8 0 [] (bundle15 1338122287939 1 0 [10704978303508] 1360980771947 2 485 [] 1361399828641 2 0 [] 1395735233369 1 0 [] 1405059629689 2 0 [] 1429005319891 1 0 [] 1431171485743 1 0 [] 1431184496851 3 0 [] 1465473347551 3 0 [11723786780404] 1465654445053 2 0 [] 1467723426553 1 0 [] 1551382649959 1 0 [] 1563529389889 2 591 [] 1592469244417 4 0 [] 1599962909161 1 0 []) (bundle14 1630711738729 3 0 [] 1642888405891 3 229 [] 1643080759297 1 763 [] 1643597185123 3 763 [] 1671768074881 2 0 [] 1671981678421 2 0 [] 1714004900863 1 0 [] 1714215714751 3 0 [] 1721348494273 3 0 [] 1734897545233 2 0 [] 1734902543693 5 158697 [] 1753567944343 1 0 [] 1767372937219 5 0 [] 1767373984969 7 485 []))) (middle 2156110727087 5 0 [] (middle 2030376390379 2 5117 [] (bundle15 1785618549409 3 3194339 [] 1817179037239 1 0 [] 1821905503009 3 9891703 [] 1827607164631 1 0 [] 1853584339549 2 0 [] 1870803999937 2 0 [14966431999494] 1885535951683 2 0 [] 1889955375499 1 177009 [] 1900575636769 2 1271 [] 1914466550569 2 597 [] 1915319754529 2 43515 [] 1919039084449 1 0 [] 1922941133119 1 0 [] 1931153604157 3 25713 [] 1946357209087 6 0 [249133722763135]) (bundle15 2030624533789 5 715 [259919940324988] 2069688716329 1 0 [] 2078820677377 1 0 [] 2079745623961 2 4289 [] 2079752584003 1 0 [] 2095679930401 7 46429 [] 2111263735681 2 507 [] 2113627455487 6 0 [] 2113644619159 1 126705 [] 2114236733377 2 0 [] 2129074937881 4 1123 [17032599503047] 2129448100321 2 0 [17035584802564] 2129745941569 1 0 [] 2130043723777 5 383 [] 2130253400329 3 631 [])) (middle 2448342625843 1 0 [] (bundle15 2188669812353 1 0 [] 2198724937891 8 229 [] 2198745383689 18 235 [72048488732721148] 2199001759777 9 0 [4503555604023295] 2199002152993 11 467 [] 2199006445567 12 25285 [] 2207720800213 1 0 [] 2208971476111 2 7929685 [] 2208988921813 15 235 [] 2338364235251 2 0 [] 2340144316801 5 0 [299538472550524] 2400153285121 8 0 [] 2400154149409 4 0 [76804932781087] 2400442594531 2 0 [] 2432780887501 1 0 [19462247100007]) (bundle14 2488524575491 13 1676383281511 [318531145662847,5096498330605567] 2503779786751 15 15185644049908941123 [1281935250816510] 2508239190049 3 0 [20065913520388] 2523474683371 1 0 [] 2553450788641 1 0 [] 2572564429723 15 12448219 [] 2580960239617 4 0 [] 2592611745481 1 0 [] 2604890211139 2 0 [] 2604897663811 5 0 [] 2792108577913 3 0 [] 2863022649793 1 0 [] 2882176654531 2 359 [] 2906261399723 2 126573 [])))))
set_option maxRecDepth 8192 in
theorem t61ok : t61.valid = true := by decide +kernel
def t62 : RowTree := (middle 15144703086697 1 0 [] (middle 5719319190649 6 597 [45754553525191] (middle 3846315671509 2 0 [] (middle 3343174736641 1 3273 [] (bundle15 2929159251937 3 0 [] 2929167695861 3 27243 [] 2931310112767 2 0 [23450480902134] 3000026071691 1 0 [] 3000034654859 1 0 [] 3023281586881 2 0 [] 3126687713563 3 0 [] 3160056233881 4 0 [] 3183487251433 2 0 [] 3183513655151 1 0 [] 3229790765009 4 0 [] 3285899042329 2 0 [] 3286161725647 3 0 [] 3287705223841 5 0 [105206567162910,420826268651647] 3287787010051 2 0 []) (bundle15 3369824784289 1 4937 [] 3369835876387 1 25943 [] 3537394397497 2 14542017 [] 3571254040579 2 371 [] 3571265304961 2 0 [] 3584021236909 4 0 [28672169895268] 3644021141983 7 5081 [] 3665781673919 1 0 [] 3707179630369 4 47987 [] 3748489436533 3 0 [] 3800484257569 4 733 [] 3828917223553 5 0 [] 3828939035809 1 0 [30631512286470] 3828952387849 3 0 [] 3828963342601 4 0 [])) (middle 4733992715041 1 31453 [] (bundle15 3846516657547 2 0 [] 3897532543753 2 0 [] 4015492410529 1 0 [] 4182261662083 2 0 [] 4182511006339 1 0 [] 4191359598691 5 744896855 [] 4258984102921 7 6629 [2180599860695550] 4259005662979 3 239857 [] 4260083400673 2 0 [] 4369031402731 6 0 [139809004887388] 4377303579277 4 0 [35018428634214] 4397476016137 4 0 [] 4397484213313 5 404433 [] 4397999325283 7 0 [] 4708301498881 2 2157 []) (bundle14 4770481181593 6 0 [] 4770757624609 2 0 [] 4771548285481 1 4547 [] 4949457209887 1 0 [39595657679094] 4950080351989 1 0 [] 5083408037761 13 748064461667 [650676228833404] 5144534061301 1 0 [] 5169093802819 4 1609647213 [] 5209159360513 1 0 [] 5213443343551 3 975 [] 5213747130961 2 0 [] 5576013263521 1 0 [] 5620277424049 1 0 [] 5625913702441 1 0 []))) (middle 8511484209961 1 0 [] (middle 6739314270211 2 0 [] (bundle15 5724041895289 1 0 [] 5858226166027 5 0 [] 5862588427231 1 0 [] 5870894298721 1 0 [] 5908754586529 8 64148707 [] 6250679084701 2 0 [] 6252029421973 1 0 [] 6264979319119 4 2403 [] 6271176800461 1 0 [] 6366203734273 1 0 [] 6366932737897 7 0 [] 6411133178473 2 0 [] 6451039797247 21 782377057 [825733094047614] 6572360644609 2 0 [] 6575441899903 6 0 []) (bundle15 6856915284871 1 383 [] 6938753025343 3 0 [] 7014232058569 1 0 [56113856468550] 7077220780459 5 0 [] 7078051983487 7 0 [56624415867894] 7163468054527 7 0 [] 7400544342601 9 4000237893325078757 [] 7571475922651 2 0 [] 7656490704001 1 0 [61251925632007] 7657832655241 1 0 [61262661241927] 7785438150979 7 41837155 [3986144333301247] 8312938868623 5 0 [266014043795935] 8319010186813 3 0 [] 8383758598147 4 255 [] 8453546311393 2 0 [])) (middle 10891061175073 1 0 [] (bundle15 8754581065639 2 767 [] 8794937500003 4 0 [] 8794951649443 6 0 [] 8795010891703 13 0 [4503045576551934] 8796067856383 9 4707 [] 8965310319379 2 449 [] 9732367837081 2 341879 [] 9952887946249 16 1851377263928967512447 [] 9999324273451 1 737 [] 10022637173953 2 0 [] 10031780331553 2 0 [] 10338108579901 3 7123 [] 10427496903433 2 0 [] 10577393125729 1 0 [] 10577413927609 1 0 []) (bundle14 11438638381297 5 867 [] 11523461681929 1 0 [] 11740609320961 1 0 [] 11817602509441 14 130468135611353 [] 12919219437601 1 0 [] 13044184773643 1 0 [] 13141233049057 2 0 [105129864392454] 13144704777121 2 0 [105157638216964] 13144747403287 3 0 [105157979226295] 13158097551427 1 0 [] 13712156270623 1 0 [] 14154470653849 2 0 [] 14214966829471 2 0 [] 14325173552257 1 0 [])))) (middle 139620797905801 2 0 [] (middle 41673194939881 5 540375 [] (middle 20316782974711 3 733 [650137055190748] (bundle15 15313939952869 2 0 [] 15315756531841 5 127550461 [] 15324326395681 2 0 [] 17452599738241 2 0 [139620797905927] 17520763503619 2 0 [] 17588930746369 2 0 [] 17589798978907 2 652525 [] 17589987184801 4 0 [] 17589988227073 5 0 [] 17590038552577 6 60155 [] 17592013553929 10 7356745 [36028443758446590] 19574496024067 11 0 [2505535491080574] 20063522390083 2 0 [] 20066048409601 3 0 [160528387276807] 20181514452991 6 170639243513 []) (bundle15 22507776104207 1 0 [] 24186094363279 3 25559 [] 26747928592009 2 229 [] 27427661152153 4 0 [] 28312369889281 5 0 [] 28312423890943 5 0 [] 28532614279993 3 0 [] 30222245330749 2 455 [] 33515645735041 1 331 [] 34905232760833 4 0 [] 34958886289513 1 0 [] 35177827944451 1 0 [] 35177929621507 4 0 [] 35179957592419 1 0 [281439660739351] 40060476827197 1 125783 [])) (middle 81974902445641 4 97265 [] (bundle15 42278036590789 1 583 [] 42309600938881 1 0 [338476807511047] 47273070832513 9 0 [] 50959015757857 2 0 [] 51667189914121 1 0 [] 52572567101953 4 222567 [] 67070075076607 6 792707437 [] 69440501382613 2 0 [] 69806204108803 3 0 [] 70359497903131 13 196284197957 [] 70368004933123 3 0 [] 70368206127103 12 4716603841 [] 77858550366241 4 3797 [] 80725826815273 16 32123 [41331623329419775] 80726057774377 13 9873908928312821 []) (bundle14 82343744652451 1 96091903 [] 84619311408409 2 1629 [] 91595982502153 10 0 [] 94758209097001 16 260144742773 [3105036995690528767] 98378160037921 5 0 [787025280303364,12592404484853887] 105207070349473 1 0 [] 105207371350177 1 389835 [] 107006556746113 7 3899001 [] 113235765230689 1 6369 [] 114615166858051 3 0 [916921334864407] 120659489232241 3 0 [965275913857924] 133856627802241 7 0 [1070853022417924] 134140137963553 1 0 [] 136337294297089 1 0 []))) (middle 1259655753400321 8 743819465 [] (middle 330779086313539 2 0 [] (bundle15 141375290997253 1 0 [] 148827260010409 2 0 [] 159264618786331 12 984535341825597897 [] 160527430451233 1 0 [] 162669057208351 6 0 [1301352457666807] 183169340647717 1 0 [] 187868350317433 1 0 [] 206432682901603 2 0 [] 210315528091681 9 16614283571269 [6730096898933790] 226497609072673 2 0 [] 229230526858273 7 0 [] 237304675192969 1 0 [] 267713255604481 7 2925634789 [] 281474439839743 11 0 [] 323007310461763 2 0 []) (bundle15 333383572382473 2 0 [] 412815557665123 3 0 [13210097845283935] 427974181688707 7 601 [] 535361406714499 6 341 [4282891253715988] 536543405040829 1 0 [] 626383872770143 10 0 [20044283928644574] 756456582818947 5 359633 [] 773959465568257 1 0 [] 1070722813428997 6 32193 [] 1073118130501633 8 112207 [] 1073121200726017 8 225139 [] 1073121201225727 7 390621 [137359513756893055] 1116966383246281 5 6176577 [8935731065970244] 1125761394137983 6 0 [] 1211835400967299 5 1975235292030033 [])) (middle 8566772861683081 2 0 [68534182893464644] (bundle15 1321608681095167 7 273369 [10572869448761335] 1683352302092287 8 0 [] 1960183378938853 3 0 [] 2251793370185731 8 169948510931 [] 2643209799884803 6 229 [] 2643217362190333 7 4831 [] 3025458409834633 4 0 [] 3938627247592579 4 857 [] 4292484804902911 12 0 [] 4437039318100453 2 0 [] 4503030543698179 12 64700793701 [9222206553493870590,36888826213975482367] 4503043427008771 7 4443973593 [] 5285781845336323 11 497 [] 5755834995496363 2 0 [] 6848378607812233 3 0 []) (bundle14 8936762178142081 2 37534017 [] 11511669990992683 2 0 [] 12103400913108949 3 0 [] 14892997614286849 3 0 [] 17745999208161967 1 0 [] 19697062335191173 4 0 [] 19931907566338081 2 0 [] 23020540488723457 1 0 [] 39389372157423493 3 0 [] 46041080977446871 1 0 [] 82653037718253199 3 28867 [] 82663483199455231 7 100584529 [] 242501037018311977 4 0 [] 5413293667643308033 1 0 [])))))
set_option maxRecDepth 8192 in
theorem t62ok : t62.valid = true := by decide +kernel
def t60 : RowTree := middle 2912494108969 3 7413 [] t61 t62
theorem t60ok : t60.valid = true := validNode (by decide +kernel) t61ok t62ok
def t56 : RowTree := middle 545867987209 3 0 [] t57 t60
theorem t56ok : t56.valid = true := validNode (by decide +kernel) t57ok t60ok
def t48 : RowTree := middle 100009747021 3 3657 [3200311904668] t49 t56
theorem t48ok : t48.valid = true := validNode (by decide +kernel) t49ok t56ok
def t32 : RowTree := middle 8318158873 4 5569 [] t33 t48
theorem t32ok : t32.valid = true := validNode (by decide +kernel) t33ok t48ok
def t0 : RowTree := middle 224056963 1 0 [] t1 t32
theorem t0ok : t0.valid = true := validNode (by decide +kernel) t1ok t32ok
def pool (w : ℕ) := t0.seek w
theorem pool_valid (w : ℕ) : (pool w).valid = true := t0.seek_valid w t0ok
end SeventeenCore
/- A subtree certificate either reaches the complete ordered witness or rules out the 56-bit band. -/
namespace SeventeenCore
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
end SeventeenCore
namespace SeventeenCore
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b0 : Closes 16382 67 [16381,487,223,73,43,127,12241] none := certifyMarker [] (by decide +kernel)
def g0 := saveMarker b0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b1 : Closes 131072 89 [131071,15583,8191,223,73,43,127,24481] none := certifyMarker [] (by decide +kernel)
def g1 := saveMarker b1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b2 : Closes 15584 71 [15583,8191,223,73,43,127,12241] none := certifyMarker [g1] (by decide +kernel)
def g2 := saveMarker b2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b3 : Closes 131072 90 [131071,9343,127,43,223,487,8191,12241] none := certifyMarker [] (by decide +kernel)
def g3 := saveMarker b3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b4 : Closes 8192 65 [8191,487,223,73,43,127,6121] none := certifyMarker [g0,g2,g3] (by decide +kernel)
def g4 := saveMarker b4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b5 : Closes 131072 89 [131071,6121,487,223,73,127,5503,8191] none := certifyMarker [] (by decide +kernel)
def g5 := saveMarker b5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b6 : Closes 5504 58 [5503,127,73,223,487,3061] none := certifyMarker [g5] (by decide +kernel)
def g6 := saveMarker b6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b7 : Closes 18542 72 [18541,8191,1531,43,1783,15583] none := certifyMarker [] (by decide +kernel)
def g7 := saveMarker b7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b8 : Closes 15584 71 [15583,1783,73,43,127,1531,8191] none := certifyMarker [g7] (by decide +kernel)
def g8 := saveMarker b8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b9 : Closes 9344 73 [9343,1783,487,43,127,1531,8191] none := certifyMarker [] (by decide +kernel)
def g9 := saveMarker b9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b10 : Closes 1784 53 [1783,487,73,43,127,1531] none := certifyMarker [g8,g9] (by decide +kernel)
def g10 := saveMarker b10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b11 : Closes 8192 55 [8191,257,127,73,223,487] none := certifyMarker [] (by decide +kernel)
def g11 := saveMarker b11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b12 : Closes 149504 100 [149503,15607,5503,223,127,191,8191,131071] none := certifyMarker [] (by decide +kernel)
def g12 := saveMarker b12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b13 : Closes 131072 89 [131071,8191,191,73,127,223,5503,15607] none := certifyMarker [g12] (by decide +kernel)
def g13 := saveMarker b13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b14 : Closes 8192 69 [8191,1951,191,73,127,223,5503] none := certifyMarker [g13] (by decide +kernel)
def g14 := saveMarker b14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b15 : Closes 8192 67 [8191,1783,191,73,61,127,5503] none := certifyMarker [] (by decide +kernel)
def g15 := saveMarker b15
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b16 : Closes 128 33 [127,61,7,3,43,73] none := certifyMarker [g4,g6,g10,g11,g14,g15] (by decide +kernel)
def g16 := saveMarker b16
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b17 : Closes 16382 73 [16381,7933,73,47,127,1783,5503] none := certifyMarker [] (by decide +kernel)
def g17 := saveMarker b17
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b18 : Closes 3968 51 [3967,73,43,47,127,1783] none := certifyMarker [g17] (by decide +kernel)
def g18 := saveMarker b18
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b19 : Closes 131072 80 [131071,127,47,43,73,223,7927,16381] none := certifyMarker [] (by decide +kernel)
def g19 := saveMarker b19
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b20 : Closes 8192 62 [8191,127,47,43,73,223,7927] none := certifyMarker [g19] (by decide +kernel)
def g20 := saveMarker b20
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b21 : Closes 524288 113 [524287,131071,5503,223,47,127,991,8191,149503] none := certifyMarker [] (by decide +kernel)
def g21 := saveMarker b21
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b22 : Closes 8192 66 [8191,991,127,47,73,223,5503] none := certifyMarker [g21] (by decide +kernel)
def g22 := saveMarker b22
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b23 : Closes 854 41 [853,127,37,43,751] none := certifyMarker [] (by decide +kernel)
def g23 := saveMarker b23
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b24 : Closes 131072 74 [131071,8191,601,61,751,37591] none := certifyMarker [] (by decide +kernel)
def g24 := saveMarker b24
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b25 : Closes 752 41 [751,127,37,61,601] none := certifyMarker [g24] (by decide +kernel)
def g25 := saveMarker b25
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b26 : Closes 128 36 [127,47,37,7,43,61] none := certifyMarker [g23,g25] (by decide +kernel)
def g26 := saveMarker b26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b27 : Closes 44 24 [43,31,3,7,37] none := certifyMarker [g16,g18,g20,g22,g26] (by decide +kernel)
def g27 := saveMarker b27
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b28 : Closes 38 22 [37,7,3,11,31] none := certifyMarker [g27] (by decide +kernel)
def g28 := saveMarker b28
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b29 : Closes 8192 61 [8191,5503,127,29,103,7933] none := certifyMarker [] (by decide +kernel)
def g29 := saveMarker b29
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b30 : Closes 104 26 [103,31,29,43] none := certifyMarker [g29] (by decide +kernel)
def g30 := saveMarker b30
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b31 : Closes 48 23 [47,19,13,43] none := certifyMarker [] (by decide +kernel)
def g31 := saveMarker b31
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b32 : Closes 38 18 [37,13,3,11] none := certifyMarker [] (by decide +kernel)
def g32 := saveMarker b32
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b33 : Closes 8192 55 [8191,823,151,11,191,991] none := certifyMarker [] (by decide +kernel)
def g33 := saveMarker b33
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b34 : Closes 131072 86 [131071,7927,19,11,127,823,8191,24481] none := certifyMarker [] (by decide +kernel)
def g34 := saveMarker b34
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b35 : Closes 8192 68 [8191,1213,103,11,127,1531,7933] none := certifyMarker [] (by decide +kernel)
def g35 := saveMarker b35
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b36 : Closes 131072 68 [131071,1213,103,11,31,127,24481] none := certifyMarker [] (by decide +kernel)
def g36 := saveMarker b36
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b37 : Closes 12242 50 [12241,1213,103,11,31,127] none := certifyMarker [g36] (by decide +kernel)
def g37 := saveMarker b37
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b38 : Closes 262112 67 [262111,6121,127,31,11,103,1213] none := certifyMarker [] (by decide +kernel)
def g38 := saveMarker b38
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b39 : Closes 253952 75 [253951,6121,127,11,103,1213,8191] none := certifyMarker [] (by decide +kernel)
def g39 := saveMarker b39
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b40 : Closes 210944 73 [210943,6121,127,31,11,1213,8191] none := certifyMarker [] (by decide +kernel)
def g40 := saveMarker b40
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b41 : Closes 4194272 99 [4194271,127,31,11,103,1213,783487,2096893] none := certifyMarker [] (by decide +kernel)
def g41 := saveMarker b41
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b42 : Closes 12535808 110 [12535807,8191,1213,103,11,31,127,131071,1048573] none := certifyMarker [] (by decide +kernel)
def g42 := saveMarker b42
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b43 : Closes 1048574 99 [1048573,131071,6121,127,31,11,103,1213,8191] none := certifyMarker [g42] (by decide +kernel)
def g43 := saveMarker b43
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b44 : Closes 12535808 116 [12535807,524287,1213,103,11,31,127,131071,1048447] none := certifyMarker [] (by decide +kernel)
def g44 := saveMarker b44
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b45 : Closes 1048448 105 [1048447,131071,6121,127,31,11,103,1213,524287] none := certifyMarker [g44] (by decide +kernel)
def g45 := saveMarker b45
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b46 : Closes 524288 98 [524287,8191,1213,103,11,31,127,6121,131071] none := certifyMarker [g43,g45] (by decide +kernel)
def g46 := saveMarker b46
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b47 : Closes 131072 79 [131071,6121,127,31,11,103,1213,8191] none := certifyMarker [g41,g46] (by decide +kernel)
def g47 := saveMarker b47
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b48 : Closes 8192 62 [8191,1213,103,11,31,127,6121] none := certifyMarker [g38,g39,g40,g47] (by decide +kernel)
def g48 := saveMarker b48
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b49 : Closes 262112 88 [262111,1213,127,11,103,383,7927,131071] none := certifyMarker [] (by decide +kernel)
def g49 := saveMarker b49
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b50 : Closes 210944 94 [210943,8191,1213,127,11,383,7927,131071] none := certifyMarker [] (by decide +kernel)
def g50 := saveMarker b50
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b51 : Closes 98048 74 [98047,7927,103,11,127,1213,8191] none := certifyMarker [] (by decide +kernel)
def g51 := saveMarker b51
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b52 : Closes 1214 50 [1213,127,11,103,383,991] none := certifyMarker [g49,g50,g51] (by decide +kernel)
def g52 := saveMarker b52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b53 : Closes 48992 72 [48991,8191,823,11,31,127,19423] none := certifyMarker [] (by decide +kernel)
def g53 := saveMarker b53
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b54 : Closes 608 44 [607,127,31,11,103,383] none := certifyMarker [g35,g37,g48,g52,g53] (by decide +kernel)
def g54 := saveMarker b54
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b55 : Closes 8192 60 [8191,1051,19,127,823,3967] none := certifyMarker [] (by decide +kernel)
def g55 := saveMarker b55
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b56 : Closes 128 32 [127,31,3,11,19,103] none := certifyMarker [g34,g54,g55] (by decide +kernel)
def g56 := saveMarker b56
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b57 : Closes 1532 39 [1531,571,61,607] none := certifyMarker [] (by decide +kernel)
def g57 := saveMarker b57
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b58 : Closes 19424 48 [19423,487,11,13,12241] none := certifyMarker [] (by decide +kernel)
def g58 := saveMarker b58
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b59 : Closes 6122 42 [6121,487,11,13,607] none := certifyMarker [g58] (by decide +kernel)
def g59 := saveMarker b59
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b60 : Closes 1532 40 [1531,487,11,13,607] none := certifyMarker [g59] (by decide +kernel)
def g60 := saveMarker b60
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b61 : Closes 488 33 [487,19,11,13,383] none := certifyMarker [g60] (by decide +kernel)
def g61 := saveMarker b61
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b62 : Closes 131072 77 [131071,15607,13,607,8191,67231] none := certifyMarker [] (by decide +kernel)
def g62 := saveMarker b62
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b63 : Closes 8192 52 [8191,607,11,13,191,1951] none := certifyMarker [g62] (by decide +kernel)
def g63 := saveMarker b63
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b64 : Closes 262112 59 [262111,1663,191,11,61,607] none := certifyMarker [] (by decide +kernel)
def g64 := saveMarker b64
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b65 : Closes 8192 54 [8191,607,61,11,191,1663] none := certifyMarker [g64] (by decide +kernel)
def g65 := saveMarker b65
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b66 : Closes 4832 36 [4831,13,3,11,1951] none := certifyMarker [] (by decide +kernel)
def g66 := saveMarker b66
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b67 : Closes 8192 47 [8191,1951,11,13,3623] none := certifyMarker [] (by decide +kernel)
def g67 := saveMarker b67
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b68 : Closes 1664 33 [1663,61,11,3,151] none := certifyMarker [] (by decide +kernel)
def g68 := saveMarker b68
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b69 : Closes 152 26 [151,13,3,11,61] none := certifyMarker [g66,g67,g68] (by decide +kernel)
def g69 := saveMarker b69
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b70 : Closes 62 23 [61,19,11,3,13] none := certifyMarker [g57,g61,g63,g65,g69] (by decide +kernel)
def g70 := saveMarker b70
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b71 : Closes 19424 50 [19423,1033,13,31,8191] none := certifyMarker [] (by decide +kernel)
def g71 := saveMarker b71
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b72 : Closes 992 36 [991,47,11,13,607] none := certifyMarker [] (by decide +kernel)
def g72 := saveMarker b72
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b73 : Closes 608 31 [607,31,13,11,47] none := certifyMarker [g71,g72] (by decide +kernel)
def g73 := saveMarker b73
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b74 : Closes 48 26 [47,19,11,13,31] none := certifyMarker [g73] (by decide +kernel)
def g74 := saveMarker b74
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b75 : Closes 3968 31 [3967,13,3,19,43] none := certifyMarker [] (by decide +kernel)
def g75 := saveMarker b75
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b76 : Closes 8192 48 [8191,2063,13,19,3967] none := certifyMarker [] (by decide +kernel)
def g76 := saveMarker b76
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b77 : Closes 524288 98 [524287,131071,5503,13,1823,8191,253951] none := certifyMarker [] (by decide +kernel)
def g77 := saveMarker b77
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b78 : Closes 131072 66 [131071,5503,13,31,1823,8191] none := certifyMarker [g77] (by decide +kernel)
def g78 := saveMarker b78
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b79 : Closes 1664 31 [1663,31,3,19,43] none := certifyMarker [] (by decide +kernel)
def g79 := saveMarker b79
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b80 : Closes 44 24 [43,19,3,13,31] none := certifyMarker [g75,g76,g78,g79] (by decide +kernel)
def g80 := saveMarker b80
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b81 : Closes 32 22 [31,13,3,11,19] none := certifyMarker [g33,g56,g70,g74,g80] (by decide +kernel)
def g81 := saveMarker b81
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b82 : Closes 12 14 [11,5,3,7] (some [13,31]) := certifyMarker [g28,g30,g31,g32,g81] (by decide +kernel)
def g82 := saveMarker b82
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b83 : Closes 5 8 [3,3,3] (some [5,7,11,13,31]) := certifyMarker [g82] (by decide +kernel)
def g83 := saveMarker b83
open Finset PrimePrefix
theorem prefixes_from_root (result : Closes 5 8 [3,3,3] (some ([5,7,11,13,31]:List ℕ))) {U : Finset ℕ}
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (budget : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p))
    (near : 2^57*459*(∏p∈U,p) ≤ (2^57+1)*256*(∏p∈U,(p+1))) : Starts ([5,7,11,13,31]:List ℕ) U := by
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


end SeventeenCore
open Finset PrimePrefix SeventeenCore in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro U pr budget short near
  have starts := prefixes_from_root b83 pr budget short near
  have sub : ({5,7,11,13,31}:Finset ℕ) ⊆ U := starts.subset
  refine ⟨sub,?_⟩
  intro q hq hn
  have n5 : q≠5 := by rintro rfl; exact hn (by decide)
  have n7 : q≠7 := by rintro rfl; exact hn (by decide)
  have n11 : q≠11 := by rintro rfl; exact hn (by decide)
  have n13 : q≠13 := by rintro rfl; exact hn (by decide)
  have n31 : q≠31 := by rintro rfl; exact hn (by decide)
  cases starts with | cons _ _ h =>
    cases h with | cons _ _ h =>
      cases h with | cons _ _ h =>
        cases h with | cons _ _ h =>
          cases h with | cons _ floor _ =>
            have low := floor q (Finset.mem_erase.mpr ⟨n13,Finset.mem_erase.mpr ⟨n11,Finset.mem_erase.mpr ⟨n7,Finset.mem_erase.mpr ⟨n5,hq⟩⟩⟩⟩)
            omega
