import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1

/-! Project proof for the prime-17 normalized tail after 31. The least-prime search, dyadic composite certificates and chain estimates build on @hkvst #87843 and #367708/#376831, @adammcarter, @nocluetoday, @alanaut24, @sobrien032 #363488/#367831 and @intellicoins1 #70284. This forest has 26675 states. The full unbounded classification is in note #401265. -/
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

namespace SeventeenCore
def middle (w k c : ℕ) (h : List ℕ) (l r : RowTree) := RowTree.n ⟨w,k,h,c⟩ l r
theorem validNode {r : RowData} {l h : RowTree} (hr : r.valid = true) (hl : l.valid = true)
    (hh : h.valid = true) : (RowTree.n r l h).valid = true := by simp only [RowTree.valid,hr,hl,hh,Bool.and_self]
def bundle15 (w0 k0 c0 : ℕ) (h0 : List ℕ) (w1 k1 c1 : ℕ) (h1 : List ℕ) (w2 k2 c2 : ℕ) (h2 : List ℕ) (w3 k3 c3 : ℕ) (h3 : List ℕ) (w4 k4 c4 : ℕ) (h4 : List ℕ) (w5 k5 c5 : ℕ) (h5 : List ℕ) (w6 k6 c6 : ℕ) (h6 : List ℕ) (w7 k7 c7 : ℕ) (h7 : List ℕ) (w8 k8 c8 : ℕ) (h8 : List ℕ) (w9 k9 c9 : ℕ) (h9 : List ℕ) (w10 k10 c10 : ℕ) (h10 : List ℕ) (w11 k11 c11 : ℕ) (h11 : List ℕ) (w12 k12 c12 : ℕ) (h12 : List ℕ) (w13 k13 c13 : ℕ) (h13 : List ℕ) (w14 k14 c14 : ℕ) (h14 : List ℕ) : RowTree :=
  (.n ⟨w7,k7,h7,c7⟩ (.n ⟨w3,k3,h3,c3⟩ (.n ⟨w1,k1,h1,c1⟩ (.n ⟨w0,k0,h0,c0⟩ .x .x) (.n ⟨w2,k2,h2,c2⟩ .x .x)) (.n ⟨w5,k5,h5,c5⟩ (.n ⟨w4,k4,h4,c4⟩ .x .x) (.n ⟨w6,k6,h6,c6⟩ .x .x))) (.n ⟨w11,k11,h11,c11⟩ (.n ⟨w9,k9,h9,c9⟩ (.n ⟨w8,k8,h8,c8⟩ .x .x) (.n ⟨w10,k10,h10,c10⟩ .x .x)) (.n ⟨w13,k13,h13,c13⟩ (.n ⟨w12,k12,h12,c12⟩ .x .x) (.n ⟨w14,k14,h14,c14⟩ .x .x))))
def bundle14 (w0 k0 c0 : ℕ) (h0 : List ℕ) (w1 k1 c1 : ℕ) (h1 : List ℕ) (w2 k2 c2 : ℕ) (h2 : List ℕ) (w3 k3 c3 : ℕ) (h3 : List ℕ) (w4 k4 c4 : ℕ) (h4 : List ℕ) (w5 k5 c5 : ℕ) (h5 : List ℕ) (w6 k6 c6 : ℕ) (h6 : List ℕ) (w7 k7 c7 : ℕ) (h7 : List ℕ) (w8 k8 c8 : ℕ) (h8 : List ℕ) (w9 k9 c9 : ℕ) (h9 : List ℕ) (w10 k10 c10 : ℕ) (h10 : List ℕ) (w11 k11 c11 : ℕ) (h11 : List ℕ) (w12 k12 c12 : ℕ) (h12 : List ℕ) (w13 k13 c13 : ℕ) (h13 : List ℕ) : RowTree :=
  (.n ⟨w7,k7,h7,c7⟩ (.n ⟨w3,k3,h3,c3⟩ (.n ⟨w1,k1,h1,c1⟩ (.n ⟨w0,k0,h0,c0⟩ .x .x) (.n ⟨w2,k2,h2,c2⟩ .x .x)) (.n ⟨w5,k5,h5,c5⟩ (.n ⟨w4,k4,h4,c4⟩ .x .x) (.n ⟨w6,k6,h6,c6⟩ .x .x))) (.n ⟨w11,k11,h11,c11⟩ (.n ⟨w9,k9,h9,c9⟩ (.n ⟨w8,k8,h8,c8⟩ .x .x) (.n ⟨w10,k10,h10,c10⟩ .x .x)) (.n ⟨w13,k13,h13,c13⟩ (.n ⟨w12,k12,h12,c12⟩ .x .x) .x)))
def t5 : RowTree := (middle 2503 40 80908051642444235141 [80095,328073215] (middle 655 2 7 [] (middle 237 7 11 [3790,30334] (middle 79 44 281892551066009965 [628,2524,40445,10354687,2779565395017727] (bundle15 1 64 128517769810822996713703890411234626055662855111043 [4,12,28,124,508,32764,524287,2097148,8589934588,9223372036854775807] 3 34 152232263235170929964124789808235628165 [21,44,93,188,767,1533,24573,3145727,206158430207] 5 18 180611 [76,316,5116,20478,81919,327679,5242879] 11 42 42448568466815631747 [172,2952790014] 13 49 118504628969532899971 [412,6655,436207615] 15 9 7 [116,237,958,1916] 31 41 2564190822188675 [246,3966,15868,253948,1015804,1040187390,1065151889407,4260607557630,17042430230527] 33 22 9881733 [525,1053,8445,33791,135166,553648127] 39 18 1939980935 [1247] 43 51 63087755909 [22012,369367187455] 47 40 1911809372880465369220483 [3004,3080188] 55 6 3 [436,1756,7036] 59 40 359507479580113102530726789 [966654,15466495] 61 45 78200344755903526232475385317343 [1949,7804,124927,1998847,31981564,127926271,8187281404,134140418588671] 65 9 50051 [4156,16636]) (bundle15 93 13 5882757 [2973,5951,47615,380925] 103 42 6283794884940794268948283781 [3292,52735,843774,216006654] 109 6 6504839 [] 127 50 3949195 [17045651454] 129 29 3450731092459577434914443 [1029,4125,8254,16511,132092,264189,2113535,33816573,138512695294] 131 23 449 [2092,8585215] 143 27 2352095719523509895043 [2287,9150,36604,146430,2342910,149946364,38386270207] 155 6 4739 [2476] 157 32 9896655491 [1254,20094] 165 4 903 [2637,5279] 183 18 116869 [11711,1499135] 191 36 13574906245 [] 195 4 19 [1556,6237,12478] 215 11 42115 [3438,55039] 235 7 7 [7518])) (middle 465 3 0 [3718,14876] (bundle15 239 5 0 [15294] 257 34 284023162810174000920461 [16444,65791,1052668,67371007,17246978047] 263 24 237 [4206,67327] 305 7 677497731 [] 309 7 5 [2469,19775,39550,158205] 311 13 5 [] 313 45 1990436415410994987337 [10012,160254,656408574,168040595455] 327 3 0 [2614,5228] 341 35 780837445135541661 [1396735,22347775,357564415] 381 8 5 [3046,6092,195070] 383 34 46533861254503218413680469315977091 [6124,392188,6275071,100401148] 389 3 387 [] 403 24 5 [3301375] 429 14 943 [3430,27454,878589,14057469] 439 3 0 [3508,14044]) (bundle14 471 5 0 [3765,15069] 479 3 3 [] 487 45 11718260015747 [62334,1045824536574] 515 6 29 [] 517 29 7869632129923 [4132,16941054,271056894] 559 32 273039178590012407 [4468,286207,18317311,293076988,18756927487] 571 25 1566490853 [18268,1169407,4789895167] 611 32 290435 [156415,2502654,640679934,10250878975] 617 24 7388291 [9868,39487,631804,40435710] 619 3 0 [4948,19804] 631 46 28762571974285 [330825724] 635 6 0 [10156,40638,162558] 645 3 7 [5158,10318] 649 2 0 [5188]))) (middle 1457 13 0 [23310,93247,5967870] (middle 991 37 877573281432035 [31710,8118270] (bundle15 671 25 9552101 [10732,171774,703594495] 715 2 0 [5716] 743 6 0 [11887,47548] 751 31 5292278163 [24031,24608767,6299844607,6451040878590] 761 12 241 [] 767 3 3 [12268] 793 37 123617521 [25372,406015,103940095,1663041534] 823 38 4291566187487621 [6742014] 859 9 0 [27487,109948] 869 5 3 [55612] 915 2 31 [14639] 939 7 74631 [7509,120190] 941 5 53 [] 947 6 237 [242431] 955 3 407 [30556]) (bundle14 1023 5 0 [16365] 1027 25 1512095621 [8213,137841606655] 1031 7 7 [263934] 1033 23 196123615877 [33055] 1039 5 31 [33247,132991] 1117 25 391 [2287615,585629695] 1133 32 80563096452985526412008309881 [72510,1160188,74252287,4752146430,4866197946367,19464791785468] 1209 7 0 [9671] 1279 6 3 [10228,163708] 1285 2 0 [] 1315 1 0 [] 1333 20 59781 [42654,10919934] 1397 32 12270321893 [22888444,1464860668,6000069312511] 1417 1 0 [11335])) (middle 1915 2 0 [] (bundle15 1461 11 30861 [23372,187005,374015] 1523 20 30083 [24367,99811327] 1531 38 13831101503884825119355093379 [12244,195967,783871,12541950,12842958847,205487341564] 1545 2 0 [12356] 1555 1 0 [12436] 1651 35 4141549133964381485955 [13204,3462397951] 1663 34 1499510139 [13623295,217972734] 1677 7 231 [] 1703 8 0 [435964] 1727 28 712124378760795657848189 [27631,110527,442110,7243563007,1854352130047] 1829 1 3 [] 1877 13 3 [30028,7688190] 1879 5 0 [60127,240510] 1893 6 0 [484607] 1905 2 0 []) (bundle14 1951 35 1212327121652242912993389231 [62431,998910,15982588,1022885884,16366174207,65464696828,1047435149310,4189740597247,67035849555967] 2013 14 10338515 [64415,515325,16490493] 2015 1 3 [] 2021 29 13187537224147 [8278015,2119172094,542508056575] 2041 5 63623 [] 2053 9 3 [1051135] 2063 24 1587703683 [2112510,8450047,8652849151] 2101 26 12501351 [16807,268924,1075708,17211390,68845564,1101529084] 2379 6 9650371 [76125] 2435 9 0 [38956,155839] 2449 6 59 [313468] 2467 11 3 [19735,5052415] 2469 11 1233 [19751,79005,158015,1264127] 2483 31 26702938769521028154095 [39724,158910,10170364,41657827327,2666100948988])))) (middle 6751 18 1949115957981 [13826044] (middle 4429 22 63363 [2267647,9288286207] (middle 3341 15 30343 [] (bundle15 2537 8 3 [162364,2597887] 2539 3 0 [20308] 2557 12 0 [20454] 2585 1 0 [] 2623 27 2640344015 [83934,1342974,5500829694] 2683 16 5 [1373695] 2795 3 0 [] 2867 19 0 [45868,733948,187891708,3006267391] 2927 14 355 [187324] 3055 3 0 [97758] 3061 37 11995288087171 [24484,105175159144444] 3081 1 0 [] 3085 1 0 [] 3193 32 63623309959 [1634815,26157055] 3301 28 14018029953021558407 [105628]) (bundle14 3351 3 0 [26806] 3397 30 12358600247405 [27172] 3443 4 0 [] 3599 34 133421875697 [3864396824574] 3713 18 21434333806833 [59407,237630,950527,3802110] 3755 7 3 [961276] 3937 30 74089 [31492,129007615] 3965 2 0 [63438] 3967 30 18006753 [31735,507775,8124414,2079850495] 3999 8 10043629 [127967] 4069 30 15525245575 [133332988,34133245948] 4111 21 1536394902095485 [32887,131548,34485567487] 4115 9 237 [263359] 4127 21 93571 [1056510,17309892607])) (middle 5827 29 66372039 [782086701055] (bundle15 4819 9 237 [] 4841 22 0 [1239294,317259774] 4867 4 0 [38935] 4937 22 0 [1263871,20221951] 4943 3 0 [] 4953 2 0 [] 4979 6 3715 [] 4989 20 6135400249802987 [319294,653918205,1307836415,2615672829] 5023 30 643 [] 5113 27 3416318083 [163614,41885695] 5119 10 0 [10483711] 5357 27 88348377461 [342847,1371391,1404305404] 5461 31 429673923486594435 [2796028,44736508,732963012604] 5503 45 63111053701 [11540627454] 5585 2 0 []) (bundle14 5843 8 30339 [93487,373948,1495807] 5853 14 0 [2996735,383582207] 5921 4 0 [] 5969 29 1950064092403 [6409164947454] 6007 33 0 [196837375,12899934273535] 6077 4 237 [388924] 6091 10 3 [779644] 6121 37 51581428328516174587 [48964,3133948,50143231,12836667388,210315958550527,841263834202111,3365055336808447] 6123 1 5 [] 6143 24 26691271 [98284,6290428,100646908,402587647] 6283 20 0 [201054,51470334,823525375] 6331 35 367063376408464878208700609 [202588,810367,3241468,12965887] 6343 16 5 [] 6721 18 753504404417 [53764]))) (middle 9893 2 0 [] (middle 8203 8 329 [] (bundle15 6793 31 3632773 [] 6871 11 331 [879487,56287228] 6907 14 7423989 [] 6941 3 0 [111054] 7379 16 0 [] 7493 29 234707353588818861703569 [31427919871,8045547487228] 7507 26 2565009521459689 [60055,62973280255] 7509 9 22332029 [60071,961150,3844607] 7747 28 841622361231212893 [61974,253853695] 7869 2 0 [62950] 7873 20 77189 [251932,64495614] 7927 31 1089689864919 [66496495615,1063943929855] 7933 38 5617 [253854,4061695] 8137 13 0 [65094,16664574] 8191 37 88419132197430492551 [65524,1048444,4193788,4503049871556604]) (bundle14 8213 28 62013883083 [134561788] 8221 28 45649 [1052287,4209150,16836604,4310171647,17240686590] 8255 2 7 [] 8261 15 82285 [33837054] 8263 18 136100954755 [264415,4230655] 8315 2 0 [] 8723 6 62615 [] 9053 26 823335305603 [579390] 9577 23 235 [1225854] 9703 7 0 [] 9739 16 7403 [77908,4986364,19945468,319127548] 9755 2 0 [156079] 9763 12 341 [] 9871 10 0 [5053950])) (middle 13287 2 0 [106293,212589] (bundle15 9931 25 91636780245 [79447,5084670,20338687,1301676030,83307266047] 10033 26 0 [321054,5136892,1315045374,21040726014] 10105 2 0 [] 10111 25 134046245071596028464064387 [82829310] 10191 2 0 [163054] 10663 30 3926915 [341214,5724654534655] 11167 2 0 [] 11467 6 17 [] 11651 29 1088726000237 [] 12207 1 0 [97653] 12241 28 2651 [97927,391711,1566844,6267391,401113084,6417809407,25671237628] 12883 33 149288514209107 [6596095,1688600575,110664127348734] 13081 28 87785265181027640976916963 [104644,6858211324] 13115 1 0 [] 13183 38 1762804295 []) (bundle14 13373 8 6275413 [13693950] 13403 1 0 [] 13459 28 24126549982801283 [430687,6891004,1764098047,28225568767] 13759 5 0 [] 14711 24 613 [3766015] 14851 17 386435 [] 15013 16 0 [480414] 15017 9 0 [961084,3844350] 15089 24 331 [15451135,1012605648895] 15493 22 0 [7932415] 15583 30 331 [7978495] 15607 33 7146566658691 [1997694] 15677 17 11814117 [1027407868] 16171 17 4725 [129367,2069884,8279551,529891327])))))
set_option maxRecDepth 8192 in
theorem t5ok : t5.valid = true := by decide +kernel
def t6 : RowTree := (middle 66103 22 0 [2115294,33844735,138628038655] (middle 37271 3 0 [] (middle 24481 29 16803444080983 [50137087,802193407,3208773628] (middle 19903 7 0 [636894,10190335] (bundle15 16381 38 93258110895371044749540205511178238366716354249077 [134193148] 16383 3 0 [524255] 16447 23 43387 [] 16469 8 0 [1054015,16864255] 16509 8 329 [528287] 16627 1 0 [] 17329 5 349 [2218110] 18127 21 30341 [152060297215] 18941 5 495 [] 18971 1 0 [] 19093 18 1529 [] 19477 6 0 [155815,2493054] 19673 16 3 [314767] 19751 7 455 [5056254] 19861 16 235 [40675327]) (bundle14 19939 20 62114927 [159508,2552191,10208764] 20023 27 3883987 [640734,10251774,164028414] 20303 11 341 [1299390,83161084] 20479 19 100130603373 [] 20941 28 8235345560041 [] 20983 20 0 [671455] 21461 24 5622091 [343374,1406468094,360055832574] 22145 1 0 [] 22889 12 2789 [] 23281 19 93736059109 [744990,11919871,3051487228] 23311 20 131233529547 [2983807] 23363 7 241 [5980924] 23371 18 449 [2991487] 24257 28 39140172972487 [1552444,397426684])) (middle 30035 6 0 [] (bundle15 24571 31 5510299956846473593181 [3145087,824465948668] 24573 8 483 [786335] 25363 21 5817035 [] 25513 8 0 [] 26161 24 85789606069701 [209284,53577727] 26273 15 341 [1681468] 26407 25 0 [211255,54081534,221517971455] 26471 8 0 [423535] 26531 19 4709 [424494,108670975] 27133 27 0 [56902025214] 27515 6 3 [440239,1760958,7043839] 27533 1 0 [] 27631 15 70533479 [884188] 29657 7 633 [7592190] 29987 7 1357 []) (bundle14 30257 2 0 [] 31231 32 51954005 [] 31537 12 0 [252295] 32239 13 1093880201949 [] 32293 11 0 [] 32341 22 1792950509 [264937468] 32539 33 19045156059743473028045793307831035024458083 [1091827662847,69876970422270,279507881689084,1118031526756348] 32639 24 5 [33422334] 32723 1 0 [] 32887 19 17 [] 33023 6 3 [8453887] 34099 5 0 [] 34627 6 0 [] 35389 32 102850380007 [1132444,4529790,296864448510,1187457794047,18999324704764]))) (middle 50161 12 5391215 [1605148,6420604,410918910] (middle 40377 1 0 [] (bundle15 38473 21 0 [] 38491 25 63094342015 [315318268] 38681 25 2304723399 [618894] 38959 6 483 [] 39103 19 16263494791 [320331774] 39449 27 763 [40395774] 39497 6 12009827 [] 39503 18 991 [41421897724] 39727 17 0 [] 39751 25 326695829739 [1272030,1302560764,83363889148,333455556607] 39793 16 0 [20374014] 39877 25 106873197 [20907032575] 40063 31 7422181 [20512254] 40349 6 0 [2582334] 40373 1 0 []) (bundle14 40903 6 0 [] 40955 5 497 [655278] 42613 18 0 [1363615,349085694] 42943 14 0 [1374175,351789054] 44161 19 203176311442515630720074207 [353284] 45811 23 2410861261 [366487,23455230,375283711,384290521087] 46577 24 2100245102933839692907495 [2980927,3052470268] 46749 7 3273 [373989] 46751 8 0 [748015] 48269 7 0 [] 48557 25 12200615944323 [12430590,49722367,198889468] 48641 18 0 [] 48991 32 114537471738910979475292893 [100333567,410966294527] 49143 13 0 [1572575])) (middle 61849 27 88861983203 [] (bundle15 50203 19 479 [105283321855] 50263 26 32687723 [] 50647 30 5434583 [405175] 51181 2 0 [] 51553 12 3277 [] 51571 18 302759767939 [412564,1650268,105617407,1689878524] 52321 27 64720126541 [6697087,26788351,107153404,27431272447,109725089790,438900359167,1755601436670] 52499 15 0 [53758974,860143614] 52813 26 28426623 [432644095,6922305534] 53251 2 0 [426007] 55253 2 0 [] 59329 18 15026234503 [7594110] 59407 22 0 [498342035455] 59783 26 61483437167 [62687019007,250748076031] 60069 6 0 []) (bundle14 62647 1 0 [] 62651 8 323 [] 62823 3 0 [1005165] 62983 23 125317 [] 63013 7 0 [2016414] 63073 5 0 [] 63463 29 96903 [] 63487 32 1210330503 [] 64993 25 0 [2079772,532422654] 65017 25 0 [8322174] 65489 4 0 [] 65659 12 0 [525271,33617407] 65833 27 778747134555 [539303935,8628862974,138061807615] 65839 5 0 [8427391])))) (middle 106483 31 4178443914858788352623 [3407454] (middle 88309 8 2281 [] (middle 78359 3 0 [] (bundle15 68137 5 0 [545094] 69113 5 0 [4423228] 70993 23 5983711 [2271775,36348415] 71509 25 255 [9153148,146450428,9372827647,2399443877884] 71539 35 581922058967962858388534609223 [2289244,9156988] 71551 26 12541050603207 [] 75751 5 24593779 [] 76459 7 0 [2446687] 77353 11 0 [2475294,633675775] 77593 8 0 [2482975,39727614] 77597 23 619907 [4966204] 77915 4 0 [1246638,4986556] 78091 19 637 [2498910,39982591,639721468,10235543548] 78161 22 60258711257845 [1250575] 78289 13 1259 [626308,10020988,2565373950]) (bundle14 78383 1 0 [] 78691 22 483 [161159164] 79573 21 0 [651862015] 80137 26 0 [2625929214,42014867455] 80263 23 32227 [168323710974] 80441 10 1259 [] 80711 4 0 [] 81169 12 64438527 [10389630] 81905 4 0 [1310479] 81919 5 255 [2621407] 83893 19 11 [42953215] 85217 16 11715923 [87262204,5584781311,22339125247] 88243 9 0 [45180414] 88279 3 0 [706228])) (middle 101293 22 98199300439 [3241375] (bundle15 88321 9 0 [706564] 88477 1 0 [] 90101 22 2119353087 [23065854,94477746175] 91621 13 0 [2931871] 91697 16 0 [1467151] 93017 22 162801 [1488270,95249407,6095962110,1560566300671] 93391 6 0 [] 93487 4 373 [] 93497 7 1021 [1495951,23935231] 93503 5 0 [] 95377 23 7138099801 [763015] 97343 1 0 [] 97927 26 0 [200554495,821471215615] 98047 26 1441363096584541 [] 100711 20 0 [3222748,51564030,206256127,211206275071]) (bundle14 101443 22 6623117787501 [51938815] 101503 20 18388806759497963 [] 102073 22 1423010070178906561 [13378912254] 102331 6 231 [] 102349 1 0 [] 103051 16 3657 [] 103129 34 52036217137639466347083518372866688677011338150383 [13200510,13517324287,13841740070910] 104521 25 371 [856236030,3507142787068] 104705 2 0 [1675279] 105347 18 126954674045531 [1726005247,6904020988] 105883 7 0 [] 106081 6 0 [848644,3394590,13578367] 106167 2 0 [1698670] 106399 6 961 []))) (middle 149071 1 601 [] (middle 126943 25 12203043537363 [64994814,1039917055,16638672894] (bundle15 106769 11 3 [109331454] 107629 23 2053235199 [3444127,220424191] 107671 23 456212803 [13781884,882040828] 109951 2 0 [] 110059 4 0 [] 110527 22 191858028619 [226359294] 117641 23 322596794075170096249 [] 117907 14 91587 [943254,15092095,241473534] 119879 3 0 [] 120949 13 14041437 [247703548,3963256828] 123281 3 0 [1972495] 125159 19 262805766399 [] 125233 3 0 [] 125857 28 0 [65985314814] 126137 3 0 [2018188]) (bundle14 129211 16 25529798804455 [1033687,4134750] 130183 19 0 [] 131071 35 1785140107785840109 [16777087,268433407,274875809791,4398012956670] 131191 11 3 [4198111,16792447,1074716670] 131317 5 0 [] 131377 15 10272999 [16816254] 131443 8 0 [4206174] 131623 27 48615 [] 132071 6 0 [] 141859 16 7651687 [4539484,1162108927] 141943 23 22233317 [1162797055] 143891 18 0 [150880649214] 144847 20 343 [296646655,4746346495] 145013 20 3785571 [9280828])) (middle 159659 11 0 [10218175,163490814] (bundle15 151457 3 0 [] 151463 16 28407 [38774524] 152431 26 0 [19979436030,1278683906044] 152683 33 2205500798716692675 [4885854,20012466174,320199458815] 154129 17 8030605906635195335257 [] 154723 14 0 [4951135] 154757 2 0 [2476108] 155147 17 323 [9929407,158870527,635482111,40670855167] 155587 10 0 [1244695,19915135,318642175] 156577 16 0 [1252614,20041855,5130715134] 157193 7 0 [] 157693 13 0 [1291821055] 157951 6 231 [5054430,20217727] 159133 10 329 [] 159223 4 0 []) (bundle14 160183 29 77023175 [5125855,20995506174] 162167 4 0 [10378684] 162181 2 0 [1297447] 167863 21 10155574735 [85945855] 169291 9 6081523 [1354327] 170423 15 235 [698052607,11168841727] 170581 23 5396505904103655 [5589598204,89433571327] 170593 23 255 [22359965694] 174967 22 1783 [1399734,358332414] 176641 13 3330098352276305 [22610047,5788172284] 176945 2 0 [] 177881 9 0 [2846094,45537535] 180191 22 2139 [2883054,11808997374] 183487 13 3035 [1467895,375781375])))))
set_option maxRecDepth 8192 in
theorem t6ok : t6.valid = true := by decide +kernel
def t4 : RowTree := middle 16273 26 981732935119 [520734,133308415] t5 t6
theorem t4ok : t4.valid = true := validNode (by decide +kernel) t5ok t6ok
def t8 : RowTree := (middle 384977 24 169436365159 [394216444,6307463167,100919410684,25835369136127] (middle 270169 8 0 [34581628] (middle 221047 9 881 [28294014] (middle 202579 11 0 [1620630,6482527,1659527167] (bundle15 186449 23 495 [] 186521 4 0 [] 186721 27 1038116843 [23900287,1566329274364] 187003 11 6367 [95745535] 190753 25 446569676129 [6400608567295] 191243 16 98079427443 [3059887,783331327,50133204991] 193063 5 0 [6178014] 193121 5 0 [] 194437 17 5465 [398206974] 194911 8 169923593161 [99794428] 195967 26 0 [] 196583 5 0 [12581311] 200953 21 5719249 [1646206974] 201361 6 0 [6443551,25774204] 201409 7 3752947 [1611268]) (bundle15 202591 26 130089458442420821 [] 202891 24 12062049217 [1623124,25970047,103880188,106373316607] 207217 3 0 [1657735] 208163 16 3215130698563821 [53289727] 210943 30 349 [] 211201 24 12345380198007267 [6758428,27033724,27682537471] 211511 11 0 [54146815,866349055] 212161 5 467 [6789150] 212291 17 5390685 [] 212953 24 14042109 [109031934,7145516957694] 215989 22 92089402075 [6911644,27646590] 219329 14 0 [14037055] 219859 20 38816605553355 [] 219871 8 0 [112573950] 220117 3 449 [])) (middle 253951 22 133891400968193227 [2031607,32505724,130022911,133143461887] (bundle15 235813 17 0 [7546014] 236081 2 0 [] 237631 20 4508402035 [121667068,486668287] 240271 8 1655 [1922167,30754687] 240287 5 0 [15378367] 240311 2 0 [3844975] 241663 16 507298381 [] 241673 6 1867 [15467070] 241819 16 0 [30952828,495245311,31695699964] 247777 20 118605802390101 [31715455] 249727 23 0 [511440895,8183054334] 250561 16 1501 [2004484,32071807,128287228] 250771 3 41894471 [] 251249 3 0 [] 253921 27 6629579278953 [8520174927870]) (bundle14 256667 18 416991819 [4106668,65706751,4205232127,16820928510] 257599 2 1381 [] 257809 14 396507595773 [2111971327] 258301 22 758858471 [2116001790] 258421 20 1525 [33871757308,541948116988] 258641 25 6275313 [] 260299 17 349 [8329567,33318271,136471642108] 261913 5 0 [] 262111 35 19606423838705448090940039493468489 [2096887,2198746431487,2251516345843710] 263071 20 33309305 [8418268,33673084,34481242108] 263167 23 12304619 [] 263203 23 845 [8831627165695] 263371 3 0 [2106967] 264149 3 0 []))) (middle 324629 7 0 [] (middle 312643 20 224451 [10004574] (bundle15 272233 22 15044833445108564197 [] 272749 4 0 [2181988] 272779 4 20333181 [] 283111 24 531198859832029337141577 [36238207,2319245310,148431699967] 287771 15 3159 [4604335] 290047 21 3799 [2320374,594016255] 297557 4 737 [] 300479 15 329 [] 306307 2 0 [2450455] 306403 5 0 [9804894] 306463 14 0 [156909055,2510544894] 307297 14 2261 [629344254] 309823 20 0 [] 310183 18 396529420737 [] 311173 11 751 []) (bundle14 313153 14 231 [] 313309 4 3 [2506468] 315209 6 0 [] 315283 23 229 [10089055,161424895,661196374015] 315341 20 869 [5045454,80727295] 315967 20 450807415 [40443775] 317297 3 0 [5076750] 317633 20 0 [5082124,325256188,83265585151,1332249362428] 317881 25 8149971 [40688764] 318007 28 5773410633 [651278334] 318253 6 0 [] 319271 7 0 [5108334] 322199 1 0 [] 322801 14 12541811311223 [10329630])) (middle 352213 22 241 [180333054] (bundle15 324677 25 5432698431230382063853 [332469247,5319507964] 324847 11 2895 [] 333121 3 0 [10659870] 335683 27 2665 [171869695,43998642174] 335743 15 0 [] 338539 5 0 [2708308,10833247,43332988] 338581 6 0 [10834591,43338364] 340861 24 145633987530854088945 [10907550,174520830] 340903 16 0 [10908895,2792677374] 341119 15 28795 [2728951,174652924,698611710] 343541 20 715080913 [87946494] 343543 17 255 [] 349621 13 6078693 [2796967,11187868,11456380927] 349891 6 1239 [44786047] 349933 21 0 [11197855,2866651135,45866418174]) (bundle14 352729 2 453 [] 355751 10 0 [5692014,91072255] 364109 12 0 [372847614,5965561855] 365737 3 0 [] 366427 3 0 [] 366973 5 837 [] 370031 12 0 [] 372067 5 341 [] 372569 24 973 [] 372641 20 22070755 [1526337535] 372851 21 4194222317 [5965614,24435163135] 373381 20 129763034079 [3058737150,783036710908] 373987 6 0 [47870334] 382439 6 0 [])))) (middle 524287 35 90977 [4194294,67108734,1125897759358974] (middle 475217 2 0 [7603470] (middle 423433 2 0 [] (bundle15 385541 2 0 [] 388111 27 153988525380662576971 [3104887,12419548,794851324,3179405310,50870484988] 388747 21 455 [] 391711 27 14343568546744039438303380673 [3133687,3208896510,205369376767,210298241810431] 393213 13 987582058193 [1610600447] 400801 13 0 [13133447167] 401287 11 455 [3210295] 402817 6 0 [3222535] 405157 12 960350663 [] 405781 21 1122208657162495 [3246245,3324157950] 406003 2 0 [] 414373 5 0 [] 419809 1 0 [3358468] 420367 22 0 [3362934] 421327 2 0 []) (bundle14 424307 6 0 [27155644] 424453 1 0 [] 425491 20 479 [217851388,871405564,55769956350,223079825407] 427033 13 373 [] 427811 1 0 [] 431419 20 196893196529 [] 434737 16 27261 [] 434773 9 0 [] 438647 19 2669594609 [28073407,114988679167] 450119 9 1227 [460921855] 456041 2 0 [] 457073 22 1351 [7313167,29252671,119818944511,7668412448767] 471551 9 331 [] 474553 26 41009605 [])) (middle 501481 1 0 [] (bundle15 478073 25 100170089409 [1958187004,8020733984767] 479203 4 0 [] 480541 13 9782611 [] 480549 3 0 [3844389,15377565] 480577 3 0 [] 483269 5 0 [] 483559 14 95323702135 [247582207] 499423 28 0 [255704575] 499651 22 22296050085629823762805 [16372563964,261961023484] 499711 39 16119939907788784616061 [255852028,268280300306428,4292484804902908,17169939219611647] 500149 3 0 [] 500993 5 0 [8015887] 501121 8 229 [4008967,16035871] 501161 14 231 [] 501407 8 5233 []) (bundle14 503809 10 7661959104217 [64487548] 503921 4 0 [] 504043 2 0 [] 507811 11 132040043 [64999807] 507901 22 78319 [1065145597948] 516763 18 230065130205 [] 517369 4 0 [16555807] 517471 14 26821 [4139767,16559068] 519313 8 0 [] 519943 16 5 [] 520519 21 44782974472153528877683 [266505727,1066022910] 520819 4 751 [] 522097 9 0 [4176774] 524221 33 11796392790324835240807 [1099371118591,281439006359551]))) (middle 632573 10 0 [] (middle 605501 21 479 [] (bundle15 526363 14 1759 [] 526639 5 1773 [67409788] 528823 11 27107 [] 552233 7 2137 [8835727,141371644] 552893 2 0 [] 553969 9 849 [4431751,283632127] 562483 15 337430792263 [17999454] 566809 21 1432677106860409317 [18137887,72551550,18573197310,297171156990] 566869 19 20202061 [18139807,1160947711] 566911 28 264354384067 [1161033727] 567943 15 1271 [18174175] 571903 19 0 [292814335,74960470015] 572311 32 1200287883202784883421747408605 [4578484,73255804,1172092927,75013947390,19203570532348] 575531 10 0 [] 580093 22 18761687 [1216543195135]) (bundle14 605791 2 0 [] 610663 7 343 [] 614807 15 18662387 [40291991550] 616771 2 0 [] 618073 3 0 [] 618721 11 421636423846609865 [4949764,79196287] 618823 16 0 [] 619601 15 5292881 [9913615] 620713 3 0 [] 620743 5 0 [19863774] 624727 14 14242937 [20471054335] 625663 20 633 [5125431294,82006900734] 630463 25 7455471 [] 630491 5 1495 [])) (middle 699007 33 5423469 [89472894] (bundle15 636883 5 0 [] 636929 3 0 [] 637921 9 7651651 [] 638047 21 5501 [81670014] 638593 12 509461857 [] 645559 8 0 [5164470] 647089 15 1429386386025988445 [5176708,20706847] 648827 19 4899046281173067 [] 666199 5 0 [] 670069 19 939040674399355 [5489205247] 671101 21 991 [85900924] 677077 4 5 [5416614] 682237 20 1019810660675 [87326334] 695353 6 0 [] 698881 38 824953693949150720303548489 [5591044,5725233148,1500835519397887,96053473241464830]) (bundle14 699241 9 881 [1432045564] 699679 2 0 [5597428] 699739 5 371 [5597908] 704383 29 485 [5770305535] 711523 11 583 [364299775] 720763 22 0 [1511549566974] 728171 10 0 [11650734] 732401 13 74990165 [11718414] 732967 6 613 [] 740029 11 27084507 [94723710] 741701 11 0 [3038007294] 744241 3 0 [5953924] 745231 21 373 [95389564,1526233087,6251450728447] 745597 21 0 [95436415,390907559935])))))
set_option maxRecDepth 8192 in
theorem t8ok : t8.valid = true := by decide +kernel
def t9 : RowTree := (middle 1245259 2 0 [] (middle 986201 1 0 [] (middle 825019 16 40913123 [] (middle 786333 4 0 [] (bundle15 746701 5 0 [] 747871 14 2511 [] 764971 13 1643 [97916287] 769907 23 765449177 [12318511,788384767,12614156287,50456625148,201826500604,3229224009724] 770047 33 248591157107783090767 [403726401535,6459622424575] 771277 1 0 [] 772171 1 0 [6177367] 772291 10 0 [395412988,1581651967] 776221 30 158156308711 [397425150,1589700607,416730476183550] 777179 9 60485 [] 777367 23 0 [6218935,1592047614] 778433 2 1867 [] 783421 21 256149267527716337 [25069468,1642952916990] 783487 33 41140981 [26920408334729215] 786271 27 5395427 [6441132030,412232450047,105531507212287]) (bundle14 797941 3 365 [] 802573 19 2037 [] 804037 17 20187694583281 [26346684415] 804163 21 14238287 [25733214] 805561 2 731 [] 805633 9 0 [412484094] 805687 21 6394071025 [] 809881 8 0 [25916191] 810343 22 751 [414895614] 810367 22 0 [6482934,103726975,26554105854,6797851099134] 811561 21 4523912835 [6807867097084] 816481 20 63094506049 [1712284762111] 818617 1 0 [] 820999 3 1217 [])) (middle 914099 4 0 [] (bundle15 838867 6 0 [6710935,107374974] 840733 17 0 [430455294] 843673 21 4045 [26997534] 845939 5 0 [54140095] 850883 6 0 [13614124,217826047] 851089 1 0 [6808710] 851863 26 1455714481915769 [6978461695] 854023 8 0 [437259774] 855829 2 0 [] 860989 14 20856096604613 [110206591,7053221887,28212887548] 861031 22 2306818893 [1763391487] 862711 14 453 [110427007,441708030] 863971 3 1759 [6911767] 877189 7 27987 [7017508,28070047,112280190] 914087 9 33309285 [234006271]) (bundle14 937133 9 0 [] 941081 16 0 [15057295,3854667774] 941503 16 961 [30128095] 943099 11 5295181 [7544790,30179167] 950527 13 7457277 [] 958093 4 637 [] 958649 2 0 [] 959393 2 0 [] 960997 1 849 [] 961013 11 341 [246019327] 966061 18 500646229 [7728484,123655804,31655886844] 966479 22 274407 [] 967039 21 17424015049087 [7736311,7921983487] 984227 2 0 []))) (middle 1056553 20 28661 [] (middle 1041433 7 0 [] (bundle15 999241 22 93791 [127902847,2046445567] 1002241 19 0 [32071710,2052589564,32841433087,131365732348] 1002373 1 0 [] 1003267 3 0 [] 1004953 12 0 [] 1006729 21 85737701 [8053830,515445247,2061780988,527815933950,8445054943231] 1007491 22 130200846679 [515835391,8451447062524] 1007831 4 0 [] 1015423 25 7941655741017 [32493534] 1026667 18 373 [8213334,131413374,33641824254] 1033213 8 0 [529005054] 1033399 6 467 [8267188] 1033687 11 14402299 [] 1034941 24 1210364739 [529889788,2119559167] 1040257 26 64440055 [545394262014]) (bundle14 1041457 18 631 [546023407614] 1043051 18 132797983827 [] 1044067 21 12630871834305 [8352535] 1044193 13 0 [8554029055] 1045733 4 5883 [] 1048447 31 54680306005 [8387574,34355511294,549688180735] 1048573 39 733 [8589910015,35184271425534] 1049147 8 845 [] 1049353 1 0 [] 1049401 6 0 [8395204] 1049527 7 0 [] 1051073 23 14231916660269826685 [269074684,17220780028] 1052287 15 1381 [2155083775] 1052683 13 29433 [33685855])) (middle 1211521 1 0 [9692164] (bundle15 1057663 10 2121 [] 1090609 3 0 [8724871,34899487] 1105747 4 0 [8845975] 1107937 10 0 [] 1124923 5 0 [35997534] 1132447 17 235 [144953215] 1134871 24 825860842628085009700602008513029588089 [145263487] 1135501 11 521453799 [9084004,36336028,581376510] 1144621 20 7512725340881 [2400444219388] 1149731 15 341 [] 1151083 21 2627 [589354495] 1192061 1 0 [] 1201429 2 0 [9611430] 1202403 1 0 [] 1211513 1 0 []) (bundle14 1216279 12 489 [9730230,155683708] 1218961 5 331 [] 1221403 13 0 [625358335,10005733375] 1221463 24 49027 [39086814,625389054,40985497174014] 1231057 9 6225 [] 1231081 19 28009 [39394591,630313468,161360248830,2581763981308] 1232953 20 237 [631271935,10100350975] 1237441 6 0 [9899527] 1237783 20 45695821 [] 1241129 5 0 [] 1241551 22 1040116413494730717611585 [2603721162750] 1241671 10 0 [39733470] 1241953 1 0 [] 1244539 1 0 [9956310])))) (middle 1657657 9 453 [] (middle 1441781 22 15877483 [1511816953854,24189071261694] (middle 1294099 20 20103801 [] (bundle15 1246591 9 10373991 [] 1248913 14 0 [639443455] 1253429 6 0 [] 1253617 1 0 [10028934] 1260823 6 0 [] 1261237 12 0 [10089894] 1261363 12 4165 [] 1271167 17 0 [] 1273051 8 1259 [10184407] 1281463 28 349 [656109055] 1284097 9 3851085 [2629830655] 1284223 15 5 [] 1285987 12 3449 [] 1289441 1 0 [] 1291117 8 0 []) (bundle14 1294177 6 0 [10353414,165654654] 1296977 6 0 [83006524,332026108] 1297291 1 0 [] 1298657 9 383 [332456190] 1299313 4 0 [] 1342933 17 1586807805 [] 1354201 12 0 [10833607] 1386277 3 0 [] 1390663 11 231 [] 1397761 24 0 [11182084,178913404,45801832447,732829319167] 1399177 4 0 [] 1399723 13 2275 [] 1421321 12 3539 [22741134] 1423003 6 0 [])) (middle 1595821 3 0 [] (bundle15 1465201 5 589 [11721607,46886430] 1467857 19 11718647 [96197476350,1539159621631] 1479677 17 3357214613029501 [] 1490707 13 1601 [190810494] 1491403 20 577 [47724894] 1493341 13 583 [191147647,764590588,12233449470] 1529333 8 0 [97877311] 1544771 3 0 [24716334] 1554167 3 0 [] 1554607 20 5587575 [12436855] 1554733 24 194251 [796023294] 1556677 1 0 [] 1564481 14 42215 [] 1566847 22 0 [] 1595779 6 0 [12766230,51064927,204259710]) (bundle14 1605049 5 24819 [51361567] 1605151 10 0 [12841207,821837308] 1605673 13 96087 [51381535,822104574] 1607521 13 731 [205762687,3292203007,52675248127] 1607587 8 0 [] 1610827 4 0 [] 1614731 1 0 [] 1620631 19 234689317798104312594663 [51860190,53104836604,3398709542911] 1620733 24 5426027 [51863455,212432715774] 1627067 6 0 [104132287] 1636141 25 471253540423660218951850059134451 [] 1637203 2 0 [] 1649023 14 14436431 [13508796414] 1654339 16 30084383100747 [13234710]))) (middle 1915873 20 359 [] (middle 1711099 1 0 [13688788] (bundle15 1663283 1 0 [] 1674241 30 96374047205 [13393927,53575711,3511137861631] 1674271 14 743 [] 1677733 7 2627 [] 1681429 14 1067937124857824473 [13451428] 1685491 2 0 [] 1685503 37 229 [231653768393916414] 1687243 20 15762271191269 [221150314495] 1689607 24 3883515 [] 1694041 2 0 [13552327] 1698371 1 0 [] 1701953 7 1605 [108924990] 1703923 24 0 [54525534,13958537214,223336595455] 1708261 1 0 [13666084] 1709293 19 540913190251 [14002528254]) (bundle14 1722439 11 0 [13779510,55118047,220472191,3527555070] 1722709 13 162691 [] 1722751 20 20830785 [13782007,55128030] 1727911 11 159813 [13823287] 1754377 6 0 [14035014] 1808231 2 1495 [] 1823851 19 2775 [14590807,933811708,956223193087] 1828291 12 142799 [234021247,936084991] 1868297 12 36947179 [] 1874219 19 837 [] 1882961 15 42057 [123401732095] 1886197 10 0 [241433214] 1886503 18 12503799 [965889534] 1898527 8 0 [])) (middle 2006107 5 0 [16048855,256781694] (bundle15 1916303 17 349 [125586833404] 1921837 2 0 [] 1931201 1 0 [] 1931491 20 2782678718868603507 [4050630213628] 1932121 9 26200700764503 [] 1933999 2 0 [] 1934077 19 231 [247561855,63375835135] 1966579 4 32784985 [] 1979041 16 5392865 [] 1981603 21 0 [] 1982089 20 29114599 [] 1983103 14 6481 [] 1984879 23 485 [65040515070,1040648241150] 1994623 22 241 [1021246975,16339951614] 2002811 8 1735 []) (bundle14 2013457 16 453 [4123559935,65976958975] 2018321 3 0 [] 2018357 7 3179 [] 2029567 29 1285600491 [259784575] 2031103 24 637 [64995294] 2053333 16 0 [269134462975] 2053717 1 0 [] 2059969 5 0 [16479748] 2062369 7 235 [16498948] 2066671 15 1560265471 [] 2066719 4 0 [] 2066797 6 3793 [16534375] 2069503 24 18763745 [] 2069731 13 0 [264925567,1059702270,4238809084,67820945407])))))
set_option maxRecDepth 8192 in
theorem t9ok : t9.valid = true := by decide +kernel
def t7 : RowTree := middle 745951 18 488457167 [1527707647,6110830591] t8 t9
theorem t7ok : t7.valid = true := validNode (by decide +kernel) t8ok t9ok
def t3 : RowTree := middle 185039 6 0 [11842495] t4 t7
theorem t3ok : t3.valid = true := validNode (by decide +kernel) t4ok t7ok
def t12 : RowTree := (middle 3300127 18 15995850113279 [] (middle 2562943 24 332620747381 [] (middle 2404319 2 0 [] (middle 2156923 7 0 [1104344574] (bundle15 2075567 1 0 [] 2080387 21 241 [266289534,68170121214] 2080543 19 0 [1065238014,272700932094] 2082379 14 12403071 [] 2082391 11 100547982187 [66636511,17058947071] 2088133 14 0 [] 2088769 10 483 [4277798910] 2091563 1 0 [] 2096893 43 91999 [] 2098283 2 371 [] 2098801 5 2249 [16790407] 2104567 20 975 [269384575,4310153215] 2105087 12 8309199 [538902270] 2106613 11 4591 [] 2107649 3 0 []) (bundle15 2161249 2 229 [] 2161309 1 0 [] 2177821 25 72859977 [69690268,4567221665790] 2179267 2 359 [] 2208931 4 0 [] 2216779 3 231 [] 2249803 15 93701983443 [] 2270959 12 0 [18167670,72670687,4650924031] 2271001 11 371 [18168007,18604040188] 2288287 15 8310753 [] 2289247 28 845 [18313974] 2302129 11 0 [73668127] 2320373 13 89309773 [37125967,148503871] 2359541 5 0 [] 2380409 3 0 [])) (middle 2501143 18 0 [1280585214] (bundle15 2422991 2 0 [38767854] 2432401 14 22016601746481108994663 [19459207] 2432497 2 0 [] 2432557 6 0 [] 2443843 13 2255 [78202974] 2446201 21 132892279021 [19569607,78278428,5009819647] 2446531 8 2645 [] 2464249 10 329 [] 2467249 12 1487 [315807870,20211703804] 2474881 5 22036853 [] 2481151 13 7 [19849204,1270349308] 2482211 15 5613 [39715374,635446014] 2482351 14 966642986959303 [] 2490031 8 1879 [] 2498471 9 237 []) (bundle14 2505247 13 603 [20041974] 2517953 17 341829 [40287244] 2519203 5 0 [] 2521543 17 49629771 [80689374] 2522263 16 1773 [] 2522347 6 341 [] 2522473 12 0 [] 2542591 22 11977931 [21328799203327] 2542921 17 113211321172705 [20343367] 2546053 6 0 [81473694] 2547571 1 637 [] 2552191 16 876459770229 [] 2554501 11 18566871 [326976127,20926472188] 2554543 11 371 []))) (middle 2925409 16 31855 [] (middle 2726887 14 5 [5584664575] (bundle15 2563783 19 261193318895 [21002510335] 2570669 10 979 [] 2571817 18 14912873937 [84273299454] 2578481 4 373 [] 2582407 11 0 [5288769534] 2588353 8 0 [82827294] 2588671 23 3809 [331349887] 2593943 13 1519 [664049407] 2594041 1 0 [] 2597407 12 0 [] 2659507 16 0 [340416894,5446670334] 2664841 7 0 [85274911,341099647] 2679961 12 355 [] 2708269 7 0 [346658428] 2708401 12 42571 [86668828,5546805247,22187220990]) (bundle14 2727223 17 0 [1396338175] 2728909 18 12504649 [21831271,1430734241788] 2729941 18 63086119497 [] 2794699 9 672973521 [] 2795521 24 1056167409 [22364167,357826684,1431306751,22900908028] 2795731 12 0 [1431414268] 2795851 5 23019975 [] 2796967 8 0 [22375734] 2799463 12 0 [] 2842631 12 92749 [] 2845939 8 0 [22767510,364280188] 2845993 5 0 [] 2883221 19 991 [] 2912683 9 8035 [])) (middle 3104887 28 52859879653 [24839095] (bundle15 2929603 8 631 [] 2959163 8 7113 [] 2960201 8 0 [] 2960497 10 0 [378943615] 2961977 13 6629 [47391630] 2966317 1 0 [] 2980927 16 1139 [6104938494] 2980937 14 0 [190779964,12209917948] 2982761 18 26232135 [195478224895] 2983889 17 1471373721835 [782208598015] 2986981 20 15941991 [95583388,6117337087] 2988451 10 20627935 [] 3079627 16 117227775 [] 3089137 12 7265 [24713095] 3089203 1 0 []) (bundle14 3107647 12 371 [] 3108143 1 0 [] 3109087 17 0 [] 3109213 17 0 [] 3128771 15 973 [] 3135487 23 136100627405 [401342334] 3191557 13 1033585763 [] 3191581 10 4165 [] 3216793 16 5619 [] 3221101 3 0 [] 3241471 21 8111339 [] 3244513 12 231 [] 3246451 11 6111615 [] 3287737 1 631 [])))) (middle 4107307 7 0 [] (middle 3509137 8 0 [] (middle 3396521 1 0 [] (bundle15 3308677 7 0 [423510654] 3336499 2 0 [26691988] 3336671 7 0 [] 3348481 23 162289 [6857689084,1755568406527] 3357913 13 15565382664677 [] 3360923 12 1232881985 [3441585150] 3362333 20 143559547894153471 [] 3362857 10 8111853 [] 3362897 8 0 [215225407] 3366427 6 991 [] 3371093 8 0 [3451999230] 3383713 4 0 [] 3387361 4 0 [] 3388031 18 3657 [] 3395351 1 0 []) (bundle14 3403531 4 449 [27228244] 3405823 22 4095603 [] 3407443 22 1271 [] 3421171 7 5619 [437909884] 3421639 9 0 [437969788,7007516668] 3444877 10 0 [] 3445471 29 401160263540655609168449 [462443289509884,7399092632158204] 3445501 19 6978585297 [451608707071] 3445891 20 166910279237 [1764296191] 3451309 9 4701 [] 3455821 9 365 [1769380348] 3456511 10 0 [27652084,7078934527] 3472393 24 4199 [] 3508753 6 373 [])) (middle 3862783 9 3425 [] (bundle15 3509263 7 158588756827 [] 3646763 3 0 [58348207] 3646871 2 0 [58349934] 3647701 12 721 [466905724] 3655909 5 0 [116989087] 3679583 5 0 [] 3764323 20 1405 [120458334,30837334015] 3772361 6 47700941 [] 3773023 5 467 [] 3824393 7 0 [61190284] 3831433 6 0 [] 3832093 2 0 [] 3839863 7 1217 [1966009855] 3843421 1 0 [] 3862351 18 12200383005517 [31640379390]) (bundle14 3866623 9 28507 [] 3962719 3 0 [] 3964573 1 0 [] 3966337 18 0 [8123058174] 3989017 17 62667 [2091393744895] 3995647 26 436536729233241309413954775 [] 3999731 16 341 [16382898175] 4001113 2 0 [] 4005199 6 3657 [32041588] 4010999 7 0 [] 4032283 1 0 [] 4032379 13 44533 [32259030] 4063201 19 365 [32505604] 4107277 9 31561 []))) (middle 4499863 12 24683 [143995614] (middle 4198111 12 479 [537358207,2149432828] (bundle15 4107331 1 0 [] 4124737 9 2157 [] 4126279 9 4547 [33010230,528163710] 4126489 12 0 [33011908,528190590,2112762364] 4132453 21 0 [2115815935] 4132753 13 1773 [] 4133359 14 3109208561 [33860476924] 4133929 7 25695 [] 4134091 20 3178980467307624286557 [135465893887,8669817208830] 4139767 10 0 [33118134] 4150523 2 0 [] 4151087 2 0 [] 4162489 11 255 [133199644] 4176649 4 2925 [] 4194271 28 467874342014262395365 [134216670,549751488510]) (bundle14 4204063 8 0 [134530015] 4209151 16 12305345 [134692828] 4209917 9 0 [] 4210861 11 0 [538990207] 4216021 1 0 [] 4234747 7 0 [542047614] 4235263 16 0 [135528415,34695274494] 4355599 9 401399008611 [8920266748] 4363879 22 235954288602558284031 [34911028,139644124,142995587068] 4389139 5 47891021 [] 4431139 4 0 [141796444] 4431193 7 0 [] 4431739 10 3781 [567262590] 4494403 13 78696907 [])) (middle 4864801 11 123613 [] (bundle15 4528969 12 2908778087 [37101314047] 4534471 22 603 [580412284,9286596604,594342182908,38037899706364] 4534951 10 0 [] 4541917 8 0 [] 4542001 12 455 [2325504511] 4543543 26 1845215727 [37220704254] 4578493 19 0 [9601795751934] 4578769 3 1605 [] 4579327 17 331 [] 4760771 3 0 [] 4797431 4 0 [] 4807177 1 0 [] 4843397 7 0 [77494351,1239909628] 4844333 3 0 [] 4847063 14 0 [77553004,4963392508]) (bundle14 4877479 8 323 [156079327] 4884991 10 1357 [156319710,10004461564] 4886071 6 837 [39088567] 4888357 8 0 [] 4892401 16 1139 [626227327,10019637247] 4903267 12 48069 [] 4912487 7 237 [] 4924057 9 8153 [] 4943761 7 0 [] 4951309 3 343 [39610471] 4962301 15 2663 [39698407,635174527] 4978783 5 0 [] 4986367 7 0 [39890934,638254974] 5004701 18 457002177 [])))))
set_option maxRecDepth 8192 in
theorem t12ok : t12.valid = true := by decide +kernel
def t13 : RowTree := (middle 8002147 2 0 [] (middle 6221857 20 0 [203877810174,3262044962815] (middle 5651581 3 0 [] (middle 5128063 22 31583 [10754327576575] (bundle15 5010493 15 77391 [2565372415] 5037583 7 255 [] 5043737 7 481577193 [] 5045329 5 1641 [] 5045443 17 25973 [] 5046073 10 767 [] 5053831 1 4317 [] 5055487 17 0 [] 5058563 17 32723 [80937004,323748030,1294992124,331517984764,1326071939071] 5060537 11 5822955 [] 5084671 15 30917 [162709468,10413406207] 5085841 15 254313 [162746910,650987644] 5088001 13 0 [162816028,2605056510,166723616767] 5101543 2 0 [] 5127253 18 0 [164072095]) (bundle14 5147911 2 0 [41183287] 5168521 17 241 [] 5188759 6 0 [41510071] 5411851 10 7946605 [692716924] 5457817 11 2645 [] 5458549 14 139153003663463 [698694268] 5496821 17 495 [22514978815,360239661054] 5556073 5 479 [] 5590639 21 222395293555835 [44725111,11449628671] 5591041 22 45277 [45801807868,183207231487,11725262815231] 5593933 8 0 [] 5597869 13 0 [179131804,45857742847] 5636053 18 7376343779709 [] 5649211 5 28353 [])) (middle 5972011 18 100131816155 [191104351] (bundle15 5652511 9 0 [723521404] 5652529 17 20103880203330287 [2894094847] 5684461 3 4045 [181902748] 5685283 6 1259 [] 5691877 6 0 [] 5692181 1 0 [] 5722111 21 855160115974559169 [11718883324,48000546111484] 5766431 19 0 [92262894,377908822014,6046541152254] 5766463 23 6490876026530042463005265611 [] 5767157 18 869679744565589 [5905568764] 5915279 16 3785087 [378577855,6057245694] 5952937 14 343 [761975934] 5961367 19 1867 [47690935] 5965121 14 1377 [] 5966321 10 507 []) (bundle14 5973547 19 969 [] 5975071 7 0 [191202270] 6072917 6 0 [97166668,1554666748] 6151441 13 18793565 [196846111] 6152191 16 11815139 [196870108,787480447,50398748671] 6160337 20 1094444912428007 [6308185084] 6166739 5 0 [] 6169189 11 0 [197414047,3158624764] 6177131 9 0 [] 6178261 16 881 [12653078527] 6178273 8 0 [3163275775] 6209773 27 450217577 [813927366655] 6214949 19 0 [101825724414] 6216589 5 0 [49732708,795723391]))) (middle 6807053 10 407774284157 [435651391] (middle 6565369 15 47101689285089 [] (bundle15 6267367 21 66110401 [802222975] 6273923 9 349 [401531071] 6370447 2 0 [] 6375781 6 24955 [816099967] 6383401 3 0 [51067207,204268828] 6420121 17 11100240244571 [51360964] 6432169 18 1433317176012403 [] 6433303 16 110805583 [] 6479047 6 28121 [] 6492499 16 343799757444137289 [] 6492511 17 229 [850986401788] 6495463 4 0 [] 6496243 19 231 [851475562494] 6547231 1 0 [52377847] 6554533 19 2137 []) (bundle14 6567679 8 1629 [210165727,840662908] 6567931 5 3787 [52543447] 6627547 11 27721 [53020375,848326014] 6667373 5 0 [106677964] 6671321 10 1519 [1707858175,27325730815] 6690241 4 329 [53521924] 6697087 21 473939 [857227134] 6732811 6 47225 [] 6741193 21 0 [55223853054] 6742051 2 0 [] 6742147 16 130557083469555 [862994815] 6749383 25 32199 [215980255] 6758431 17 27119809 [] 6765883 6 0 [])) (middle 7544791 10 1755391951 [241433308] (bundle15 6807809 8 591 [435699775] 6814873 28 591 [] 6815731 29 11045050788150827874203960198253 [3489654270,13958617084,14293623898110] 6836593 5 0 [] 6887869 23 8941320670236787 [14106355710] 6911647 8 0 [] 6913021 12 548962910445 [55304167] 7018351 22 11448627453 [] 7018517 6 0 [] 7232437 4 489 [] 7311331 7 201659203915 [] 7313167 10 0 [] 7359119 10 60249 [] 7528601 16 2943 [] 7532023 22 1405 [3856395775]) (bundle14 7592441 8 0 [121479055] 7593361 9 12567539 [15551203327] 7652033 4 0 [] 7661683 22 79177 [3922781694] 7662553 8 0 [] 7724071 10 993443613623153 [] 7733189 18 767 [] 7736233 9 0 [] 7881871 3 5831 [] 7928863 15 241 [] 7956677 1 0 [] 7977547 17 0 [] 7995331 22 162500335756570444255 [1023402364] 7995391 25 274076353771 [63963124,1023410044,65498243068,16767550226430,67070200905727])))) (middle 9151489 11 0 [18742249468] (middle 8360791 5 237 [] (middle 8126431 18 193547587663 [65011447,260045790,1040183164,1065147564030,4260590256127] (bundle15 8009881 5 0 [64079047,256316190] 8010397 4 2021 [] 8015197 4 0 [64121575] 8017307 17 485 [128276908,525422231548] 8017951 10 0 [16420763647] 8026367 4 3019 [] 8029003 15 5580606643663941 [1052377481215] 8059801 15 835826920262353255 [] 8062637 3 0 [] 8062849 19 9848389 [258011164,16512714750,4227254976511] 8063767 2 0 [] 8064757 11 0 [] 8117281 24 710332649 [4255793020924] 8123383 26 0 [] 8125441 19 633 []) (bundle14 8214397 3 0 [] 8223449 6 0 [526300735] 8252557 6 751 [] 8252977 10 81478121 [] 8254111 8 41183 [264131551] 8257159 11 1217 [1056916348,4227665404,67642646527] 8262403 15 3203297 [] 8265391 5 0 [] 8267089 7 0 [264546847,1058187388,4232749567] 8279533 6 4065 [] 8302127 6 2633 [] 8318473 24 194194205998795729 [] 8321353 11 1015 [] 8329567 11 0 [1066184574])) (middle 8710897 4 229 [] (bundle15 8381069 8 0 [] 8381173 1 0 [] 8395081 6 0 [268642590] 8404351 5 0 [] 8418271 13 984631517 [] 8425093 17 999 [269602974,4313647614] 8426581 18 9651063 [269650590] 8459263 5 0 [] 8461183 13 3854405 [] 8461303 7 0 [270761695] 8468977 6 0 [67751815,1084029054] 8470517 10 0 [135528268,542113087] 8640979 5 591 [] 8658523 1 0 [] 8660587 1 0 [69284694]) (bundle14 8711413 18 0 [] 8724313 6 0 [] 8727757 8 231 [] 8794141 7 0 [] 8835667 7 5617 [] 9059551 16 5718347 [1159622524,1187453468670] 9070549 21 16503339809087543113 [290257567,1161030270,1188894998527] 9081643 8 26433 [] 9084007 11 0 [72672054,18604046334] 9085453 14 0 [] 9086977 15 0 [1163133054] 9087091 13 36783859 [72696727,290786910,74441449468,297765797887] 9087103 10 0 [] 9149347 4 0 []))) (middle 10071811 6 0 [80574484] (middle 9848647 12 66110579 [] (bundle15 9156979 12 9557355 [1172093308] 9438103 4 0 [302019295] 9521213 1 0 [] 9688003 10 0 [310016095,4960257534] 9690301 19 924994017720945881455527674097 [77522404,20322034122748] 9691933 1 0 [] 9693631 7 11400319549935 [77549047] 9751201 10 507 [78009607,4992614910,19970459647] 9771163 12 365 [312677215] 9771703 17 0 [80049790975,1280796655615] 9772141 6 28511 [] 9775303 5 0 [] 9776083 9 0 [5005354494] 9823831 3 0 [314362588] 9848017 22 29553 [1260546175,5163197136895]) (bundle14 9854311 1 0 [78834484] 9914321 19 113016567294710867 [] 9924601 10 64611 [] 9926447 8 4195 [635292607] 9928843 16 0 [] 9929401 15 21168071567811307 [317740830,20335413244,1301466447870] 9942703 4 0 [] 9972733 7 0 [] 9973273 6 497 [] 9989641 6 0 [1278674044] 9993757 2 0 [] 9995647 6 0 [] 10008791 5 0 [] 10010611 25 61360194385 [20501731324])) (middle 10398217 10 0 [21295548414] (bundle15 10074343 18 3487081 [] 10090873 19 2037 [5166526974,21162094493694] 10105771 13 47987 [20696619004] 10110943 16 0 [5176802815,82828845055] 10168831 6 0 [] 10172191 20 3890965231747415 [5333157675004] 10185331 19 515720395 [325930588] 10216007 3 6981 [] 10218133 7 373 [] 10296191 18 81237 [] 10308463 3 29639 [] 10336411 24 448250111 [346832400023550] 10354609 16 249281401413829 [82836870,1325389950] 10377517 6 1653 [] 10378171 7 0 [332101468,5313623550]) (bundle14 10471423 13 0 [335085534] 10654411 11 280135915198019 [87280934910] 10736353 18 7879 [87952203775] 10738261 9 0 [21991958524] 10738303 11 0 [] 10919893 2 0 [] 10991651 9 343 [175866415] 11085787 9 0 [22703691775] 11090113 2 0 [] 11112103 9 3791 [] 11181277 9 485 [] 11184127 18 1839305111767 [89473015] 11270773 21 552035 [360664734,92330172415] 11370557 7 0 [727715647])))))
set_option maxRecDepth 8192 in
theorem t13ok : t13.valid = true := by decide +kernel
def t11 : RowTree := middle 5010463 12 60249 [] t12 t13
theorem t11ok : t11.valid = true := validNode (by decide +kernel) t12ok t13ok
def t15 : RowTree := (middle 16127431 9 0 [516077791,8257244671] (middle 13500313 16 0 [110594564094] (middle 12824809 10 0 [410393887] (middle 12239539 11 436191729 [] (bundle15 11532917 15 73893577507045 [184526668] 11534303 22 15495985578611 [184548844] 11635243 5 0 [] 11635867 6 7389 [] 11702833 4 0 [] 11847907 11 0 [1516532095] 11922247 15 591 [] 11931223 21 5980737 [] 11935697 1 0 [] 11942071 9 4075 [6114340348] 11961473 1 0 [] 11966077 20 0 [6273670578175] 12144421 2 0 [] 12145787 10 961 [777330364] 12234053 9 77316685 []) (bundle14 12302131 11 96401446251 [] 12319217 17 1094425396447 [12614878207] 12354191 10 0 [50602766335] 12355699 3 0 [] 12357311 5 0 [197716974] 12430591 18 15942005 [25457850367] 12436729 10 326765494727 [] 12451969 14 3753689 [398463007,408026120190] 12474893 7 0 [] 12534271 19 272518039537 [410722992124,6571567874044] 12535807 33 0 [25673332735] 12540421 9 111333 [401293471] 12740407 3 0 [101923254] 12750739 10 0 [6528378367])) (middle 13192579 5 0 [] (bundle15 12840241 11 0 [102721927,6574203390] 12844561 15 21689757069197547 [1683562299391] 12845383 9 0 [] 12864211 9 51495397 [] 12867523 14 331 [] 12867583 5 0 [] 12890881 13 10438851 [412508188,26400524287] 12891007 14 0 [422412517374] 12917591 18 597 [206681454] 12920597 10 95437 [206729548] 12963271 4 0 [103706167,414824668] 12965863 24 33478353 [] 13087477 5 0 [] 13095067 10 0 [26818697214] 13097383 15 8021 [6705860095,107293761534,1716700184575]) (bundle14 13200499 18 11251315789 [422415964] 13253143 10 0 [6785609215] 13322389 5 0 [106579108] 13322431 5 255 [] 13337869 9 25811 [1707247230] 13346671 11 231 [106773367,427093468] 13379069 9 0 [] 13380439 6 0 [] 13393927 18 92025 [1714422655] 13394431 16 0 [] 13439743 8 0 [] 13443649 4 255 [] 13465579 5 0 [1723594111] 13481563 20 229 []))) (middle 14718191 8 5741 [235491054] (middle 13668883 7 0 [437404254] (bundle15 13520383 17 0 [432652254] 13523341 18 68561543617771 [108186727] 13535881 6 0 [] 13536703 8 6079951 [] 13557169 10 0 [] 13559663 2 999 [] 13586581 14 114752493499511489 [108692644] 13615613 16 81361 [217849804,3485596924,223078203390] 13618039 5 0 [1743108988] 13621633 18 0 [435892255] 13629811 27 800596476012586923644595560295 [436153948,27913852924,111655411708,28583785398270] 13631383 18 1351 [6979268095] 13631449 29 8995716864842749758167 [1744825468,1786701283324] 13663949 10 715 [13991883775] 13666241 5 2775 []) (bundle14 13671523 9 26617 [] 13673197 4 0 [109385575] 13674217 11 0 [] 13674301 10 63666409681 [] 13684879 1 5345 [] 13774009 24 25816241072365 [1763073148,1805386907644] 13779511 14 0 [112881754111] 13782007 22 5441 [1764096895] 13826041 8 25935 [442433311,1769733244] 14145857 8 0 [905334844] 14384497 6 0 [] 14384593 2 0 [] 14403761 6 0 [230460175] 14578601 5 0 [])) (middle 15758233 7 757 [] (bundle15 14741443 1 0 [] 14940407 9 63305 [239046508] 14946329 18 5299403 [3918090469374] 15297571 7 837 [122380567] 15330233 5 0 [] 15334183 6 0 [] 15360523 3 0 [491536734] 15374539 8 241 [491985247] 15375403 2 0 [] 15447511 10 10273759 [] 15464549 7 0 [] 15479941 8 0 [123839524,1981432447,7925729791] 15481393 1 0 [] 15726349 3 1099 [] 15750067 11 0 [2016008574]) (bundle14 15763681 9 25051857 [504437788] 15879019 9 2119 [] 15980641 11 2901 [32728352767] 15988771 27 8953108710867681 [] 15990781 23 338349383508444115 [] 16020467 13 365 [1025309887] 16022441 8 1253 [] 16023563 11 4803 [] 16025461 1 0 [] 16028389 2 0 [128227110] 16032593 6 24819 [] 16039171 10 91636207 [] 16053187 5 455 [] 16123903 7 76489 [])))) (middle 19387261 9 30203 [] (middle 17255341 2 0 [138042724] (middle 16646017 28 0 [133168135,34091042815] (bundle15 16146427 14 53821811 [] 16146521 9 30153 [] 16248703 15 121393535 [8319335934] 16248823 16 276699 [] 16252861 17 433252809321 [] 16409797 3 0 [] 16426687 12 0 [] 16432187 7 5607 [] 16446851 9 0 [] 16478929 8 0 [] 16498849 3 485 [] 16507591 3 241 [132060727] 16530469 6 0 [528975007] 16533241 11 0 [529063708] 16554011 4 3029 []) (bundle14 16659019 20 2626038332868037 [2132354431,2183530938364,34936495013887] 16659127 11 0 [34117892095] 16664497 18 613 [2133055614] 16688773 18 11976933 [] 16709369 1 0 [] 16716121 11 7652815 [] 16777183 32 141293 [] 16814593 14 0 [538066975] 16823287 11 28873 [] 16842751 17 46037 [538968028,2207613059071] 16843573 19 3933 [] 16854217 5 0 [] 16937953 4 235 [] 17234443 5 0 [])) (middle 18313951 17 52403847813499 [] (bundle15 17289889 1 0 [138319111] 17321131 1 0 [138569044] 17421751 2 0 [] 17422567 14 583 [2230088575,570902675455] 17433019 10 18661617 [] 17448583 9 0 [558354655,8933674495] 17553569 1 0 [] 17732569 6 62146755 [] 18137887 11 0 [] 18165403 8 0 [] 18167671 14 7915 [] 18168013 5 0 [] 18170893 11 3726669649 [] 18174181 9 1003 [] 18297577 10 61679 [37473437694]) (bundle14 18395569 8 4815 [588658207,2354632830,9418531324] 18416981 10 12402919 [] 18417031 7 6735 [] 18540533 17 15042629157867209295 [] 19042379 1 0 [] 19043161 10 0 [39000393724] 19232263 8 633 [] 19234333 8 0 [] 19235801 9 0 [307772814] 19237961 8 0 [] 19358737 10 0 [154869894] 19373587 5 0 [] 19380601 6 359 [] 19387073 10 0 [4963090687]))) (middle 20578147 10 497 [42144045055] (middle 20143621 7 849 [161148967,10313533948] (bundle15 19388239 11 11584223080736928851575 [] 19388251 8 2781 [155106004,2481696124] 19390741 15 5816663 [2482014844,39712237564] 19510681 8 1655 [] 19550743 9 1365 [] 19574383 10 0 [10022084094] 19646911 7 27459 [] 19647559 2 4547 [] 19649821 2 0 [] 19706761 16 527614431 [161437786110] 19728433 8 46163 [] 19799071 15 4282206193 [] 19805297 15 0 [316884748,20280624127,1297959944188] 19856299 14 0 [158850390,2541606268,10166425087,650651205631] 19885279 5 453 []) (bundle14 20147863 10 0 [] 20181823 15 0 [645818334,165329494014] 20183173 22 7131 [645861535,10333784575] 20184601 16 0 [161476804,645907228] 20211529 15 75005 [161692230,41393211390] 20221933 15 0 [] 20234251 18 47351 [161874007,647496030,41439746047,2652143747070] 20276693 4 341 [324427087] 20338253 5 76251 [325412044] 20343241 16 12566851 [666607321084] 20405779 15 190437576374294356315 [652984924] 20417503 17 241 [] 20502073 21 7454949 [656066334] 20565161 8 25305 [])) (middle 21486463 13 45531 [687566814] (bundle15 20616409 13 8110683 [10555601404,675558490111] 20627591 5 0 [] 20706769 4 0 [] 20706823 8 0 [] 20707327 10 4051 [] 20709217 16 0 [2650779775] 20750881 2 0 [] 20751533 15 12403403 [84998279164,339993116671] 20751697 8 0 [166013574] 20790193 7 0 [] 20793037 3 489 [] 21318601 3 0 [170548807] 21475189 16 1357 [10995296764] 21475231 15 2261 [] 21484993 3 0 []) (bundle14 21487573 10 0 [] 21667207 8 0 [173337654] 21814133 8 0 [] 21815551 5 597 [] 21830401 2 1783 [] 21831583 10 0 [698610655] 21839743 10 26829 [] 21986623 12 0 [11257150974,180114415614] 22220809 10 0 [11377054204] 22251253 8 0 [712040094] 22357549 10 8307409 [] 22365691 7 0 [11451233788] 22365769 4 0 [178926150,715704604] 22368223 16 69189873 [11452530175,2931847725054])))))
set_option maxRecDepth 8192 in
theorem t15ok : t15.valid = true := by decide +kernel
def t16 : RowTree := (middle 31977481 24 4455454366510344070653 [4093117564,261959524350,1072986211745791] (middle 26605003 4 0 [] (middle 24479071 11 453 [] (middle 23679023 2 0 [] (bundle15 22395463 11 18567673 [] 22395763 11 38382132552419 [] 22541503 20 0 [] 22544341 30 14401324978544723932107660473451495 [] 22740313 5 0 [] 22740979 7 2121 [] 22767841 1 3917 [] 22768063 4 0 [728578015] 22768757 2 0 [364300111] 22884257 8 25677 [] 23065823 14 0 [369053164,5904850684,1511641776124] 23302849 3 0 [745691167] 23454481 14 3273 [] 23486417 8 14912873921 [375782671] 23674771 10 453 [12121482748]) (bundle14 23680927 8 7031 [] 23847391 9 27893 [190779124] 23857573 10 0 [12215077374] 23858617 9 0 [190868934,3053902975] 23859103 9 0 [763491295] 23871347 2 0 [] 23894317 5 0 [191154535] 23894371 8 603 [764619870] 23895847 8 0 [191166774] 24287861 4 349 [] 24288091 4 235 [] 24291511 2 27083 [] 24475993 14 866175101420365 [] 24476017 12 109681 [3132930174])) (middle 25720033 10 0 [] (bundle15 24638387 17 7060199583629671 [] 24641489 18 757 [] 24857293 6 973 [] 24864953 3 0 [] 24887809 13 7272727895787 [796409884] 24906349 6 857 [797003167] 24952831 9 0 [] 25034561 16 0 [] 25072651 24 5347 [200581204,802324831,210324640759804] 25079311 10 53825515 [] 25083391 21 2414560763090887767 [3210674047] 25480327 12 0 [203842614] 25521031 3 0 [816672988] 25680481 13 2281 [13148406268,210374500348,841498001404] 25703113 15 4973 []) (bundle14 25721881 8 16459842699853 [] 25729057 15 349 [] 25767157 5 0 [206137255] 25930099 7 0 [207440791,829763164] 25931743 19 409823377245 [] 25954441 9 235 [] 25970047 7 0 [207760374,3324166014] 25985023 16 106739 [] 26036543 3 715 [] 26038387 10 26215 [] 26174941 9 904591966785233 [209399527] 26186833 10 4165 [] 26384371 24 8244093196039535804651 [211074967,844299871,216140767230,885312582582270] 26436701 9 5979 []))) (middle 28074101 5 0 [] (middle 27038491 1 0 [] (bundle15 26644817 3 28111 [] 26693321 4 0 [427093134] 26693329 4 0 [] 26693341 5 0 [854186908,3416747647] 26756411 8 1123 [428102574] 26758127 3 0 [428130031] 26788351 13 6781 [13715635708,54862542844] 26789761 18 712086622729278877516667 [] 26863261 8 7241 [] 26879441 4 2911 [] 26898617 10 1790431683 [27544183807] 26903509 8 0 [13774596607] 26903539 18 2085056767866884165 [] 26931337 2 4051 [] 26997433 13 40911177 []) (bundle14 27045031 6 5718483 [] 27046681 10 0 [3461975167] 27109909 2 0 [] 27168311 4 0 [] 27173161 5 28153 [] 27241603 17 12501625 [] 27257983 16 5063 [223297396734,3572758347774] 27259609 21 94758978385357752424286811 [55827679231] 27345277 4 0 [218762214] 27551647 10 0 [] 27606751 13 43077 [] 27641569 6 237 [] 27824827 10 0 [] 28072969 1 2387 [])) (middle 30595141 8 0 [15664712191] (bundle15 28136839 14 3698540997 [900378847,57624246268,921987940350] 28289987 14 25584804404131819591 [463503147007] 28807459 3 0 [230459668] 29162453 17 637 [466599244,1866396991,7465587967,29862351871,1911190519807] 29438639 10 0 [] 29482949 16 101411181403 [483048636415] 29947627 1 0 [] 29948221 1 0 [] 29988209 4 0 [] 30114583 14 0 [] 30173161 5 0 [3862164604] 30179137 5 0 [] 30369763 8 0 [971832415] 30416767 10 0 [243334135] 30594953 1 0 []) (bundle14 30655213 9 0 [15695469055] 30660769 3 1233 [] 30691201 1 0 [] 30713791 7 262854428775 [3931365247] 30913321 19 123730582824837855 [989226271,1012967702524] 30913951 8 3957 [989246430] 30929039 6 0 [] 30932933 21 63101125075 [494926927,31675323390,8108882788351] 30945169 13 2149 [247561348,1014011297788] 30949771 6 45990117 [] 31701673 4 58349 [] 31715329 11 81481951 [] 31959331 11 0 [255674647,4090794367,261810839548] 31975711 10 255 [16371564030])))) (middle 34573591 12 53102013653 [276588724,4425419647] (middle 33112021 17 12844515777 [4238338687,271253676028] (middle 32261623 4 0 [1032371935] (bundle15 31981507 21 25315 [4093632895] 31981567 27 483 [] 32039513 6 0 [] 32044933 5 0 [] 32050819 4 2925 [256406550] 32056699 2 0 [] 32060671 5 4547 [256485367] 32065139 9 30059 [] 32065981 5 1558215031 [] 32069227 13 3951171 [] 32071807 10 0 [256574455] 32088097 5 0 [4107276415] 32158453 8 0 [] 32251777 10 751 [] 32254963 2 0 []) (bundle14 32493697 8 341 [] 32505727 19 0 [] 32818771 15 577 [262550167,16803210750] 32819467 8 0 [262555734] 32847407 16 1537321807 [2102234047,8408936190,134542979070] 32853329 17 237 [33641808894,8612303077375] 32853343 10 47431 [] 32864327 2 241 [] 32893753 6 0 [1052600095] 32997049 2 0 [] 33014551 6 2121 [] 33056521 10 5091 [264452167] 33057973 8 0 [] 33106001 12 67337498719 [])) (middle 33554167 34 294515 [4294933374] (bundle15 33118051 6 0 [264944404] 33208513 5 0 [] 33288097 18 507 [] 33292033 25 355 [1117095257440254] 33298249 8 0 [1065543967,4262175870] 33299911 9 7265 [17049554428] 33318259 8 597 [] 33327103 5 0 [] 33333247 11 0 [266665975] 33377503 11 3271 [273428504575] 33410017 10 0 [4276482175] 33418697 1 0 [] 33422209 9 9552509 [] 33426781 13 47164392457289 [1069656988] 33548287 29 73856673646117734317212493 []) (bundle14 33632503 5 0 [1076240095] 33640447 12 231 [269123575] 33652723 2 0 [] 33673207 14 106840301 [] 33683863 12 1347 [17246137855] 33685247 8 12204072005619 [] 33687103 14 0 [1077987295,17247796735] 33689941 17 4481639647 [68996999167] 33809653 20 0 [1081908895,276968677374] 33875861 8 1133 [542013774] 33875897 6 20629109 [] 33882067 7 0 [271056535] 33882103 16 1011 [17347636735] 34510639 4 2931 []))) (middle 38775893 5 31459 [] (middle 35449531 7 73925 [] (bundle15 34579009 10 16368205 [4426113150] 34581529 2 0 [] 34581571 4 2149 [276652564] 34642219 3 455 [] 34824883 3 0 [1114396255] 34844749 16 43139413 [278757991,1141792735231] 34845337 17 0 [71363250175] 34845781 16 33338808854785207637393643 [285456637950,1141826551807] 34885027 1 0 [279080214] 34894729 7 0 [] 34897123 9 0 [1116707934] 34910971 16 60529 [4575850790908] 34911031 14 90581 [279288244,285991165948] 35107127 1 0 [] 35113009 3 4337 []) (bundle14 35453899 10 4313 [1134524767] 35955097 10 0 [4602252414] 35998903 8 0 [] 36238303 16 25445 [] 36277939 2 0 [290223508] 36315871 13 113231 [4648431487] 36341773 16 1021 [] 36612607 8 2403 [292900854] 36630109 2 343 [] 37125967 17 0 [19464698986494] 38086121 1 0 [] 38717473 13 2409 [] 38752051 10 231 [] 38752181 5 341 [])) (middle 39712597 8 30823 [] (bundle15 38776501 9 0 [310212007] 38920801 5 715 [] 38920867 4 0 [311366935] 38920927 6 0 [311367415,4981878654] 39004249 9 27237 [1248135964] 39019831 6 3277 [1248634588] 39064873 9 0 [] 39079927 4 0 [] 39088081 2 0 [] 39227263 5 0 [] 39293071 8 20300007 [314344567] 39347521 11 633 [80583723004] 39393241 8 0 [315145927,1260583708] 39454417 14 0 [315635334] 39705661 3 0 []) (bundle14 39717631 15 255 [1301467332604] 39770431 4 0 [] 40035151 5 6007 [] 40037561 6 44383 [] 40040941 6 0 [] 40052491 6 0 [] 40287241 7 7543 [20627067388] 40289791 9 323 [322318327] 40290113 6 2635 [] 40346233 10 0 [] 40353163 10 0 [] 40356223 13 1850982783 [] 40363531 24 1517535720444519673698882929223 [330658045948] 40369201 7 331 [322953607])))))
set_option maxRecDepth 8192 in
theorem t16ok : t16.valid = true := by decide +kernel
def t14 : RowTree := middle 22368253 26 93759096295 [2931851657215] t15 t16
theorem t14ok : t14.valid = true := validNode (by decide +kernel) t15ok t16ok
def t10 : RowTree := middle 11384281 4 7643 [] t11 t14
theorem t10ok : t10.valid = true := validNode (by decide +kernel) t11ok t14ok
def t2 : RowTree := middle 2069887 13 92497 [] t3 t10
theorem t2ok : t2.valid = true := validNode (by decide +kernel) t3ok t10ok
def t20 : RowTree := (middle 53512811 5 0 [] (middle 46972867 8 0 [] (middle 43294681 9 0 [1385429791,5541719167,88667506687] (middle 41143393 11 0 [] (bundle15 40438967 3 0 [] 40466483 5 845 [647463727] 40468457 9 241 [647495308] 40468501 13 60660183493 [] 40484629 8 54980805409781082357 [] 40553257 5 517587393 [] 40674023 6 0 [] 40677367 13 1387 [325418934] 40686727 19 0 [] 40704007 14 0 [325632055,1333788901375] 40872661 5 4193 [] 41001643 13 0 [335885459454] 41007103 29 27490640464522560115 [] 41018023 15 0 [] 41025223 15 371 []) (bundle15 41151427 12 5424615 [] 41233979 13 22561901 [] 41255569 4 231 [] 41311021 2 0 [330488164] 41413459 14 26061 [21203691007,1357036224511] 41418673 15 5 [1325397535,21206360574] 41503253 1 0 [] 41503393 6 0 [] 41579953 8 31855 [] 41582677 6 81745 [] 41880583 4 43609 [] 42631741 13 534693595 [1364215710,21827451391] 42967363 5 0 [] 42967423 23 0 [21999320575,90109217079294] 43289347 13 0 [])) (middle 44785969 1 0 [] (bundle15 43629707 3 0 [] 43655299 20 1447044017144781 [] 43663189 9 1139 [22355552764] 43663231 13 82659608053089 [357689188351] 43966543 5 0 [1406929374] 43966603 5 0 [] 44401867 2 0 [] 44441491 7 0 [5688510847] 44448427 5 0 [355587414] 44448541 4 0 [1422353311] 44502463 19 159680083267 [] 44728351 21 32335 [] 44731051 14 7524046586323 [] 44750371 7 1217 [22912189951] 44782651 13 483 [91714869247]) (bundle14 44791123 22 11235672319 [] 44791513 12 0 [] 45075073 17 0 [23078437374] 45083221 16 164558950617 [] 45083263 16 231 [] 45088639 19 22626545 [] 45180047 1 0 [] 45180337 2 0 [] 45180377 3 4849 [] 45212569 1 0 [] 46131667 17 13910357 [] 46136981 15 172129 [] 46137211 20 85737727 [369097684,377956032510] 46964327 2 0 []))) (middle 50063201 18 3886031 [52495071051775] (middle 47792707 2 0 [] (bundle15 46972927 5 13912667 [] 47316263 14 226486153471 [193807413244] 47325407 12 5423855 [757206510] 47349481 17 1341374961 [6206191173630] 47352077 12 14386381583364697 [] 47690449 7 93795 [] 47694781 16 12304975 [24419727871,390715645948] 47694991 21 39112673 [6104958847,390717366270] 47697857 10 0 [] 47699563 18 2015 [] 47717233 8 0 [] 47724881 16 6852461401 [] 47776087 10 0 [] 47788681 5 881 [] 47791693 8 0 []) (bundle14 47814661 8 0 [382517287,1530069148] 48583289 5 5099 [] 48892079 13 0 [50065488895] 48936199 16 3753083 [6263833470] 49203337 6 25595 [] 49209343 19 62013981919 [] 49217527 13 0 [393740215] 49277009 15 63507841255 [] 49282931 17 0 [] 49353433 4 879 [] 49353511 8 4571 [1579312348] 49712083 2 0 [] 49722367 10 237 [] 49747297 14 25315 [1630119428095])) (middle 51963643 7 0 [] (bundle15 50137111 13 11982683 [1604387550,410723213311,1642892853247] 50138623 21 97703936355 [] 50142241 17 1147 [6572243812348] 50145301 20 240786383291131 [1604649628,102697576444] 51440569 4 3029 [1646098207] 51440671 11 343 [105350494207] 51470233 6 0 [] 51534187 2 0 [412273494] 51534313 4 30827 [] 51564031 14 181897123571200455 [] 51670363 6 0 [] 51860197 6 0 [6638105214] 51937153 7 56054473 [] 51940093 18 7455351 [] 51943411 11 309603 [415547284,1662189148]) (bundle14 52073039 4 0 [] 52349881 6 0 [1675196188] 52435777 3 0 [419486214] 52520329 7 0 [6722602110] 52522891 15 758469857 [420183124] 52522909 4 241 [] 52541431 6 5423427 [] 52768741 16 102835470815 [432281526270] 52935451 1 0 [423483604] 52936483 8 6337 [27103479295] 53016979 11 1545629257 [6786173311] 53338937 4 0 [] 53386609 13 38535255639511 [] 53386693 3 24825 [])))) (middle 63054907 1 1133 [] (middle 58502173 3 44631 [] (middle 54525523 21 3752909 [1744816734] (bundle15 53521771 2 0 [] 53593717 4 0 [] 53797187 13 2081520447457089341637 [] 53935937 1 0 [] 53936251 6 0 [6903840124] 53994763 17 3752319 [] 53995063 13 0 [] 54001561 17 60439203365187 [432012487,28312370413564] 54001663 24 7418309 [113249695563775] 54037357 1 849 [] 54073681 10 47319 [1730357788] 54233191 6 42949 [433865527] 54238609 1 27329 [] 54462847 7 231 [] 54493183 16 5620083 []) (bundle14 54660181 12 7360379 [437281447] 55102909 14 5396880084746747 [1805612122110] 55106047 19 86720892117 [] 55118047 8 1247 [] 55211599 8 0 [441692788] 55216171 2 0 [441729364] 55221553 9 6981 [28273435135] 55221589 10 2608416609 [] 55640833 6 507 [] 55641463 2 0 [] 55646257 13 100090111 [] 56589823 8 0 [1810874335] 57165113 2 751 [] 58358537 4 3153 [])) (middle 61321459 8 8308679 [490571670] (bundle15 58872763 8 121063631 [] 58873249 2 0 [] 58955219 16 0 [3773134014] 59761627 4 0 [478093015] 60228761 16 41453 [246697005055] 60358303 6 0 [] 60358481 4 0 [965735694] 60368383 9 0 [30908612095] 60441389 2 0 [] 60715271 13 1991 [] 60739337 8 229 [971829391] 60833533 16 0 [1946673054] 60833713 16 3183 [] 61275943 4 0 [] 61290403 7 0 [31380686334]) (bundle14 61336453 16 480272833 [] 61337671 1 455 [] 61411993 2 0 [] 61486543 1 0 [] 61489837 4 0 [491918695] 61501213 5 47079 [] 61504831 5 969 [] 61791937 16 6367 [7909367934] 61865807 3 0 [] 61890259 14 64449 [] 61890337 9 0 [495122694] 61890463 9 0 [1980494815] 61895473 8 237 [31690482175] 61895551 7 483 []))) (middle 65638933 13 349 [] (middle 64113319 9 256579 [8206504830] (bundle15 63403267 8 0 [] 63410983 15 90131963 [2029151454,8311404363775] 63426721 13 1405 [] 63463297 13 449 [] 63463423 17 0 [2030829535,8318277779455] 63504883 4 0 [] 63647447 7 235 [4073436604] 63831577 20 7270045106909 [8170441855] 63918661 12 241 [130905417724] 63926143 32 3454681 [32730185214] 63955267 20 0 [] 63962953 21 0 [2046814495] 63963007 16 275163 [511704054,8187264894] 64017097 4 0 [] 64100401 8 949899647 [512803207]) (bundle14 64115453 12 73384267 [] 64130329 6 41839 [] 64143613 9 329 [] 64160377 7 0 [] 64179839 3 0 [] 64487743 3 0 [] 64502791 20 34418080924013 [8454509821950] 64503427 12 331 [516027415] 64509913 2 0 [] 64946143 19 3757851091 [8512620855295] 64979203 20 589 [8516954095614] 64983427 15 28659 [2129376935934] 65011447 23 0 [8321465214,133143443455] 65637541 12 442215 [])) (middle 66576067 22 373 [8521736575] (bundle15 65694767 16 10277483 [1051116268] 65786981 6 0 [1052591694] 66025159 9 0 [] 66032761 9 1021 [8452193404] 66032887 4 0 [] 66056449 6 0 [2113806367] 66095923 6 0 [2115069534] 66105913 2 0 [] 66113041 10 0 [] 66115933 6 2511 [] 66218209 10 6765 [] 66231391 8 0 [] 66234367 15 121715641549 [529874934] 66236101 5 887 [8478220927] 66572383 16 165788089631103 []) (bundle14 66584449 26 6111469 [2234203366227964] 66624769 7 1259 [] 66626431 10 31247827 [8528183164] 66666493 17 1605753439 [] 66802087 2 0 [] 66837203 9 12226976039361 [] 66848101 7 2417 [2139139231,8556556927] 66853519 16 2017300103911 [8557250430,34229001724] 67108351 26 1280689657 [2147467230,8796025782268] 67160521 3 0 [] 67268671 24 1365 [538149364] 67280893 12 633 [551165075455] 67338211 9 0 [137908656127] 67342291 5 9882989 [])))))
set_option maxRecDepth 8192 in
theorem t20ok : t20.valid = true := by decide +kernel
def t21 : RowTree := (middle 86644099 5 1139 [2772611167] (middle 78951967 8 255 [] (middle 72653101 13 364293144813 [2324899230,148793550847] (middle 69821881 9 1259 [558575044] (bundle15 67362223 12 30786119 [] 67362527 15 261729961299 [] 67374421 10 96064266483 [] 67400743 12 26977 [] 67404679 3 255 [2156949724] 67412647 14 0 [8628818814,2208977616894] 67674101 3 0 [] 67763707 5 0 [] 67764133 9 0 [] 67764223 10 5981175 [] 69021493 5 323 [] 69147181 6 383 [553177444] 69687133 7 0 [2229988255] 69689497 14 349 [] 69691519 5 0 []) (bundle14 69822061 17 3313631983114353885533 [] 70354063 2 0 [] 70907041 6 0 [] 70907989 8 583 [567263910,9076222588] 71984743 3 0 [2303511775] 71992363 11 0 [36860089854] 71993653 7 0 [] 71997697 13 583 [] 71997721 15 2599145615435473 [] 72476629 13 3371621321 [579813031] 72546049 25 412653622227136725 [9508755734527,152140091752447] 72551449 1 0 [580411591] 72564391 14 0 [9288242044,148611872764] 72631681 9 435504733 [581053444])) (middle 76943203 7 633 [] (bundle15 72683497 12 1099 [] 72683533 12 2939306463 [] 72696727 8 627 [] 73203583 9 0 [2342514654] 73225213 14 0 [] 73268689 12 0 [] 73269247 14 0 [586153975,150055417854] 73667957 12 5713 [1178687310] 74153123 7 1659 [4745799871] 74161663 18 5365 [] 75504763 9 341 [38658438655] 76758793 1 0 [] 76898627 13 0 [] 76933271 8 0 [] 76943143 2 0 []) (bundle14 77504023 6 0 [] 77504081 7 0 [1240065294] 77504171 5 591 [] 77553001 14 28656833 [9926784124] 78009121 19 537322967273 [624072964] 78162913 19 6111487 [2501213214,10244969332734] 78164551 1 0 [625316404] 78169243 1 0 [] 78171193 4 0 [] 78454627 5 0 [627637015,10042192254] 78586141 7 4317 [] 78786481 7 1777 [] 78829567 12 0 [630636535] 78908833 17 1629 [2525082654,40401322495,646421159935]))) (middle 82281763 4 0 [] (middle 80699161 11 518775 [2582373150] (bundle15 79190281 11 1749 [] 79218641 7 0 [1267498255,20279972094] 79314841 2 0 [] 79314943 6 0 [] 79411529 13 27223 [81317405694] 79435207 12 4943 [] 79459201 8 0 [635673604,2542694428] 79540633 2 0 [] 79675879 3 999 [] 80082943 7 601 [] 80084381 13 2858564851 [] 80336771 3 1015 [] 80593921 6 0 [] 80692363 2 0 [] 80693143 13 7913979 []) (bundle14 80727049 16 14096581061 [10581055766524] 80738401 8 27005 [] 80937007 14 3271 [] 80967323 6 126581 [] 80969297 3 0 [1295508750] 81106471 4 0 [] 81106693 3 0 [] 81344821 1 0 [650758564] 81354733 8 0 [41653623295] 81408013 13 0 [666894442495] 81482647 12 48503 [] 81744031 16 2001 [] 82018303 31 8158443564117 [2624585694,2752077570768894,44033241132302334] 82040743 15 986726773 [])) (middle 83054113 7 0 [] (bundle15 82302697 12 341 [658421575] 82313059 11 589 [2634017884,42144286204,168577144830] 82314553 1 0 [] 82371271 2 0 [658970167] 82382539 14 80369 [] 82401029 11 0 [] 82467899 7 4601 [] 82705801 20 100297080876159 [661646404,2710103687167] 82706431 29 13361008206457570584471893153675741725677649 [10840497324031] 82819201 4 0 [] 82827313 2 0 [] 82837267 24 97907 [662698135,694889360654335] 82837471 16 24827 [10603196287] 83005777 13 0 [664046214] 83025211 3 2249 [664201687]) (bundle14 83117311 7 125275 [] 83122531 3 28754293 [] 83165311 5 237 [] 83756053 13 206407 [] 83771383 15 15879279 [] 85104223 7 0 [] 85208929 13 271340697333831 [] 85229827 8 1501 [] 85257979 3 3271 [682063828] 85263421 7 3927713199056178425 [] 85753249 16 10728358355 [] 85768789 14 48195 [] 85885321 18 6007 [2748330270,11257160794108] 86578651 5 731932109 [11082067327])))) (middle 100278271 20 412724219011384011 [205369899004,210298776584191] (middle 95389793 11 141901 [24419787007] (middle 90425059 7 0 [] (bundle15 87271381 18 7509 [698171047,44682947070,2859708612604] 87271423 14 0 [714927497214] 87337429 11 3395 [2794797727,178867054590] 87949301 11 57409 [360240336894] 88686193 6 0 [] 89005027 2 0 [] 89456641 12 489 [715653124,45801800190] 89456671 15 37274857 [732829048831] 89463313 7 278241 [] 89463349 5 3935 [11451308671] 89550319 13 3752171 [11462440831,45849763327] 89583103 16 0 [] 90144643 26 48276386883913 [] 90166183 17 0 [2885317854] 90166399 29 20513827089487 [12101929215721470]) (bundle14 91536901 9 0 [11716723324] 92263291 18 110641389 [738106327,755820879871] 92274421 21 22161542042236004385405 [] 93205841 2 0 [] 93607081 7 57685 [] 93747281 5 25173 [] 93820927 7 0 [] 93945667 7 0 [12025045375] 94632479 7 0 [] 94644337 14 0 [12114475134] 94644463 8 0 [3028622815] 94690819 4 0 [] 94735903 6 365 [] 95389649 13 7657059 [])) (middle 98434321 7 27111 [50398372350] (bundle15 95444801 6 0 [] 95452087 15 414861255 [195485874174] 95461841 7 126179 [] 95530447 1 0 [764243574] 95581441 7 0 [] 95629321 8 0 [] 97139197 4 5463 [] 97151317 4 0 [] 97155211 7 237 [] 97778189 14 0 [] 97795969 15 1653 [782367748,50071536124,12818313248767] 97871813 7 0 [] 97872377 4 231 [] 97916299 7 0 [3133321567,12533286268] 98400667 13 10338535 []) (bundle14 98435053 16 203215487207 [] 98553971 13 38814037 [] 98554111 15 20105289 [788432884,12614926204,201838819327] 98664127 6 0 [789313015] 98876009 2 0 [] 99356287 22 331 [] 99356671 16 7851363 [50870615548] 99444677 19 63474247776994504277 [6364459327,25457837310] 99494467 10 449 [] 99502849 17 209729711488656757 [12736364668,3260509356030,13042037424127] 99551743 6 0 [] 100126211 16 0 [1602019375,410116960254] 100138817 16 602859 [1640674377727,26250790043644] 100268101 13 16052362560869 [51337267708]))) (middle 106702639 4 0 [853621110] (middle 104740729 5 597 [] (bundle15 100335583 26 2633 [821949095935] 101926771 3 1271 [815414164] 102128701 4 440225773 [] 102598471 17 697483501 [840486674431,3361946697727] 102729241 9 603 [] 102815683 19 92083315313 [52641629694] 102854887 1 0 [] 102913561 14 109575576957775299 [210766972927] 102916609 13 235 [] 103068247 8 4211 [] 103723903 19 1004643803 [13595299414015] 103819133 1 0 [] 103886821 13 4156267581858145911 [53190052348] 103939303 7 0 [] 103940083 12 0 [53217322494]) (bundle14 104777413 1 0 [] 105045781 7 59625 [840366244] 105068779 5 46293 [] 105085249 4 22070625 [] 105186643 13 3427 [] 105200833 1 0 [] 105524653 20 1093568196274889 [] 105538969 8 365 [] 105578881 12 8417875412201 [] 105603979 8 449 [] 105603991 12 751063596909 [844831927] 106018351 2 0 [] 106091707 1 0 [] 106701961 8 47825239 [])) (middle 108003121 15 1477 [221190391804] (bundle15 106735073 7 0 [] 106741093 8 0 [3415714974] 106773091 6 2303 [] 106773367 7 2016690813 [] 107025643 9 453 [] 107071333 3 0 [] 107549149 7 0 [] 107549489 3 0 [] 107594609 6 489 [] 107613823 15 0 [] 107725621 2 0 [] 107871433 16 3709065593 [] 107981953 13 2034221429 [] 107990041 16 169489645909 [55290900988] 108003019 14 7874241282639 []) (bundle14 108161023 14 0 [886055100414] 108163063 14 0 [] 108186601 8 329 [] 108271979 12 0 [] 108280001 1 0 [] 108457309 6 9454051 [] 108460921 1 0 [] 108466339 3 0 [] 108477113 7 26215 [6942535231] 108912847 9 0 [] 108931129 4 804539251 [] 108973063 12 1653 [55794208254] 109038487 16 6493 [] 109051903 23 24932567827555 [14293651030014])))))
set_option maxRecDepth 8192 in
theorem t21ok : t21.valid = true := by decide +kernel
def t19 : RowTree := middle 67346143 14 0 [551699603455] t20 t21
theorem t19ok : t19.valid = true := validNode (by decide +kernel) t20ok t21ok
def t23 : RowTree := (middle 135528271 12 467 [4336904668] (middle 127926013 19 913639 [65498118655] (middle 120897379 6 0 [] (middle 115819703 3 0 [] (bundle15 109331413 3 0 [3498605214] 109345603 4 4165 [] 109350937 6 0 [13996919934] 110186569 15 373 [225662093311,14442373971964] 110206549 14 719350113 [] 110242669 3 0 [] 110423119 7 8175 [] 110423197 16 1345 [883385574,226146707454] 110427007 15 2854144971 [] 110608327 6 0 [] 111276133 17 56558123593 [] 111312853 14 455 [] 112695937 7 453 [] 113159791 6 38979527 [] 114322847 2 0 []) (bundle15 116614097 1 0 [] 116649811 12 3539 [59724703228,238898812927] 116674021 5 0 [3733568670] 116868253 5 0 [] 116981581 4 0 [3743410590] 117003077 4 0 [] 117746609 7 0 [7535782975] 117765853 7 0 [] 119517287 6 0 [] 119570881 7 973 [956567044] 119952977 4 757 [] 120458321 8 0 [1927333135] 120497801 2 0 [] 120716929 4 0 [] 120875399 2 0 [])) (middle 126065113 4 0 [] (bundle15 121478743 5 0 [] 121667071 8 5699 [] 121667537 15 0 [] 122624473 14 1395 [] 122689747 4 32723 [] 122742833 15 12226398262773755 [1963885327,2011018575868] 122813953 7 28755 [62880743934] 122823907 2 0 [] 122996311 7 61146691395 [] 123017353 6 0 [] 123655177 13 5203 [989241414,4051932839934] 123780673 7 0 [3960981535] 123780913 7 124755 [] 125792587 11 0 [257623218174] 126044881 4 1259 []) (bundle14 126109447 11 0 [1008875575] 126769441 14 677406965 [] 126801343 12 1537273049 [] 126903163 3 0 [4060901214] 126903607 14 259937839236591209 [] 127009453 3 0 [] 127032139 7 34333840670707 [] 127294847 6 483 [] 127367953 3 0 [] 127640353 14 6167413603 [] 127648057 12 58483374573 [] 127836937 12 32784985 [] 127860223 17 1749 [65464434175] 127910473 14 4855 [65490162175]))) (middle 132265927 6 879 [] (middle 129019813 1 0 [] (bundle15 128162329 6 2137 [] 128163689 8 231 [] 128179481 9 255 [] 128179861 5 0 [16407022204] 128180291 1 0 [] 128258723 11 1247 [8208558268,32834233087] 128280433 6 0 [] 128307227 12 260953 [2052915630] 128351711 1 0 [] 128425727 12 306913 [32876986108] 128610613 4 0 [] 128861311 14 14906016743 [1055631859708] 128958721 15 124422028881 [1031669764,16506716287,4225719369724] 128958847 15 3290433 [16506732414] 129019447 7 0 []) (bundle14 129891361 15 2625726635339255 [4256280117244] 129950473 11 1897 [4158415134] 131278249 3 0 [4200903964] 131389487 8 4677 [2102231791] 131457449 2 0 [] 131574761 3 365 [] 131574871 13 62531 [4311445372924] 131830609 10 5392475 [] 131990689 5 731 [] 132040927 4 0 [] 132047647 13 237 [] 132190939 15 590101491831314628957 [17326530756607] 132238483 12 12173943 [] 132265039 11 3688997591 [4232481247,16929924990])) (middle 133696159 10 0 [1069569268,68452433407] (bundle15 132423961 10 102418644991 [4237566751] 132468733 7 449 [] 132472447 7 467 [] 132832891 7 0 [] 133105033 15 61486121215 [] 133105663 8 0 [] 133152769 16 715 [17043554428,1090787483647] 133154737 12 1773 [] 133168771 19 56457248620867 [1090918572030] 133293313 4 0 [] 133486271 16 20824655 [] 133510141 13 23465218702013674319 [] 133510337 3 0 [] 133603657 1 733 [] 133640449 8 0 []) (bundle14 134516743 6 0 [] 134537153 1 0 [] 134537341 19 25160938313391032935 [] 134609917 2 2645 [] 134668201 3 0 [] 134717377 4 0 [] 134718943 7 1147 [] 134724797 12 798638315 [] 134741759 14 0 [2207608979455] 134742007 7 349 [1077936055] 134825941 15 3219149965991383744979 [] 135356203 3 0 [] 135396343 3 961 [] 135503443 6 97789 [])))) (middle 158870527 9 255 [] (middle 153886217 7 2255 [] (middle 145103071 14 123584841 [18573193087] (bundle15 137875057 15 4181 [] 138294361 5 2925 [] 139383253 14 3575 [] 139588663 9 0 [4466837215] 139643761 13 128858194194753535 [] 139644067 11 22724949 [] 140258129 1 0 [] 140707999 3 0 [4502655967] 141815647 5 0 [] 141815977 13 3787493 [] 143820769 7 1153066627669 [] 143963983 4 0 [4606847455] 143969383 9 0 [4607020254] 143984683 3 0 [] 144953257 11 0 []) (bundle14 145263361 7 8281396658411 [] 145317721 6 627 [1162541767] 145366867 12 2946557805 [] 145393651 12 7490552397 [1191064788991] 146406307 1 0 [1171250455] 146407423 8 0 [] 146450389 7 0 [18745649788] 146520049 7 3809 [] 146538493 16 44023 [] 148297193 1 0 [] 151009801 3 0 [] 153858043 3 0 [] 153873589 2 0 [1230988711] 153875903 1 0 [])) (middle 156593113 3 92373 [] (bundle15 154869409 9 125687 [] 155008151 10 355 [] 155098051 2 0 [] 155105899 14 51093985641045 [] 155105969 13 32686423 [] 155125801 7 10044609 [] 156018241 5 27763 [] 156319399 7 1917493036519 [] 156339523 2 0 [] 156339583 12 1913 [1280733863934] 156347263 13 467 [] 156347287 9 58201 [1250778295,320199243775] 156409543 1 0 [] 156556831 14 0 [5009818588,20039274367] 156585031 7 47923435 []) (bundle14 156649723 7 0 [] 156873313 9 61651 [] 156880837 5 0 [] 157198441 5 0 [] 157559713 4 1097 [] 157575217 11 0 [322714044414] 157577737 8 0 [1260621894] 157578367 19 2641 [322720495615] 157646449 1 0 [] 157659133 7 0 [] 157817983 14 12502007 [] 158418193 8 4963 [] 158842459 8 99672805503 [] 158861503 14 0 [5083568095]))) (middle 164016583 15 8301647 [5248530655,83976490495] (middle 161873827 10 235 [] (bundle15 158907961 18 0 [1271263687,5085054748,325443504127] 158918401 15 0 [1271347207,325464885247] 159860863 6 0 [] 159930367 8 343 [] 160073681 10 331 [] 160149821 5 0 [] 160154581 6 0 [1281236647,5124946588,20499786367] 160169983 19 2001 [] 160335793 15 55657081 [5130745374] 161373103 7 534599 [5163939295] 161438209 5 0 [5166022687] 161454583 11 355 [1322635943934] 161465383 7 128217 [5166892254] 161476807 10 498418797 [] 161719291 2 0 []) (bundle14 161874007 9 113011 [] 161937137 13 0 [2590994190,41455907071,165823628287] 161938547 4 6257 [10364067007] 162213307 2 0 [] 162679711 3 0 [] 162705833 2 0 [] 162745801 15 9300263143 [5332854407167] 162746911 13 601 [5207901151] 162819583 20 0 [83363626495,341457414127615] 162965491 10 231687456835551 [83438331391] 162965503 20 106731 [] 163246231 10 27719 [] 163490737 2 0 [] 164008393 13 49091 [1343556755455])) (middle 166011553 17 0 [1359966642174] (bundle15 164027263 16 0 [1343711338495] 164081173 17 0 [5250597535] 164101831 13 7412925427 [1312814644,21005034367,84020137468] 164102143 22 0 [21509196087295] 164350573 7 31459 [] 164605393 7 4035 [] 164606179 6 9453803 [] 164609083 7 2929706365 [] 164625961 2 0 [] 164929439 2 0 [] 165392041 13 11231076335975 [] 165411601 13 2449816318143851166283903904035944281 [] 165628291 11 4937 [1325026324,84801684990] 165654547 6 349 [] 165674533 31 262268404482543 [5559114851680255]) (bundle14 166012351 6 0 [] 170417371 8 0 [5453355870,87253693951] 170526781 11 446549853 [349238847487] 170552491 4 0 [] 171527731 7 0 [] 171812821 16 1025604049 [87968164348,5629962518524,22519850074111] 171864193 12 0 [5499654174] 171891703 14 63193 [] 173179231 6 489 [] 173392297 1 0 [] 173400491 2 0 [] 174513151 6 0 [] 174542761 15 857 [22341473407] 174652663 7 0 [])))))
set_option maxRecDepth 8192 in
theorem t23ok : t23.valid = true := by decide +kernel
def t24 : RowTree := (middle 218103379 22 455 [6979308127] (middle 200548351 17 35519237554216130445530751 [] (middle 191045287 14 1507 [391260747775] (middle 179092153 6 0 [5730948895] (bundle15 174673567 5 12075367 [] 175898591 13 767 [720480628734] 175898623 7 329 [] 177734437 9 16629995 [] 177758947 1 0 [] 177764821 6 1017147647 [1422118564] 177765913 5 1139 [] 177766159 7 0 [] 177794179 2 0 [1422353431] 178009981 4 1529 [] 178913281 8 5424107 [] 178924411 3 0 [] 178987027 2 2645 [] 179005639 1 0 [] 179062117 20 1004841929 [22919950974]) (bundle14 179166091 10 881 [5733314910] 180353653 19 597 [] 180720031 2 961 [] 184526581 20 975 [1511641751550,386980288397308] 184549013 13 1748904526183 [2952784207] 186417839 2 0 [] 187604617 6 1011 [] 187857247 3 0 [] 189301627 8 59481 [] 189398107 3 0 [1515184855] 189408181 11 26977 [387907954684] 189521813 2 0 [] 189566467 1 0 [1516531734] 190940401 2 0 [])) (middle 198689087 7 591 [] (bundle15 191147647 14 73428274793467 [] 191164951 12 11468371739213 [] 194278291 1 0 [] 194302277 14 0 [3108836430,12435345724,12733794025468] 194331931 11 39412705870277 [99497948668] 194332591 8 0 [1554660727] 195591937 14 0 [1564735494] 195636983 5 0 [] 195832519 6 4597 [] 195832831 7 1021 [25066602364] 196870111 24 873460408548215 [403189987324,25804159188988] 197096191 14 26201 [403652999167] 197108221 15 260636450586217543 [] 197130737 14 574193780589 [] 197328253 5 0 []) (bundle14 198712831 22 31080685 [1589702647] 198848413 10 355 [] 198888649 2 237 [] 198918287 11 765248983 [203692325887] 198943573 13 591 [] 198989569 12 237 [101882659324,407530637310] 199005823 16 0 [] 199102471 17 79446245 [1592819764,1631047442431,104387036315644] 199310173 7 0 [] 199621133 1 0 [] 200253377 8 0 [] 200277443 16 228605 [12817756350] 200519821 13 5299015 [1642658373631] 200523871 11 89640135 [102668221948]))) (middle 211716919 1 29553 [] (middle 209044513 7 0 [] (bundle15 200555743 14 294733 [6417783775] 200581207 14 81127 [] 200669701 9 30443 [] 201261061 12 12240044609 [] 204257341 5 0 [1634058724] 205430689 12 331 [105180512767] 205525321 4 0 [] 205526143 8 0 [] 205747081 11 0 [105342505471] 205833091 6 0 [] 206669891 3 0 [3306718255] 207854023 16 2025549479958097 [] 207880153 13 3668033507 [] 208266071 2 0 [3332257134] 208291733 2 26433 []) (bundle14 209045401 3 6783 [] 209425921 7 11733752112369 [107226071550] 209491363 3 0 [] 209509171 10 1913 [26817173884] 209570587 5 0 [] 210054613 3 6139 [] 210066121 2 3449 [] 210091561 7 0 [1680732487,26891719804] 210101053 1 0 [] 210173731 1 0 [] 210373243 10 0 [6731943774,107711100415] 211074967 14 53097778499 [] 211207981 10 485 [] 211493561 5 0 [3383896975])) (middle 215228369 11 7389 [] (bundle15 211815973 10 0 [] 212081503 7 0 [] 212159113 5 597 [] 213158809 2 0 [] 213470099 3 0 [] 213505249 3 4065 [] 213546521 1 0 [] 213546931 1 0 [] 214058881 18 5076567155 [109598147068] 214059007 18 4815 [] 214279861 2 0 [1714238884] 214284751 1 0 [] 214306783 17 373 [109725072894] 215183809 2 0 [1721470471] 215189171 5 231 []) (bundle14 215449909 6 0 [6894397084,27577588350] 215450617 6 0 [] 215451199 1 237 [] 215717353 10 449 [] 215748703 5 0 [] 215950723 17 969 [] 215979979 13 492873327 [27645437311] 216299737 2 81479 [] 216398221 14 22234847 [] 216586441 6 29297 [] 216954049 4 0 [] 217385009 5 0 [13912640574] 217385941 9 515331144177 [6956350108,445206407167] 217971073 7 0 [6975074335])))) (middle 255327769 16 3488979 [32681954430] (middle 241024711 9 6616076383311 [] (middle 228645647 3 0 [3658330350] (bundle15 218622611 3 0 [3497961775] 218640853 2 0 [] 218691163 10 975 [] 218749753 2 0 [] 218784043 4 0 [] 218789191 25 7937579920761 [28005016447,1792321052670,7169284210687,114708547371007,29365388126978047] 218789377 13 999 [] 220466689 16 8994231979917541 [112878944764] 220506709 11 81361 [28224858751] 220510207 20 197869716727 [] 220846159 12 57467 [] 220846393 12 3917 [] 222246403 6 0 [] 224592533 1 0 [] 226325521 2 0 []) (bundle14 231629077 2 497 [] 233228147 1 0 [] 233257303 5 0 [] 233299433 12 20435731136753 [59724654844] 233452927 8 2281 [] 235491761 6 5583 [] 235492321 10 339195 [1883938567] 235493171 4 0 [3767890734] 235493233 5 237 [] 235864003 1 0 [] 239034527 5 3 [3824552428] 239136047 8 30715730937587 [] 239141761 10 66503377 [1913134084,122440581630] 241018961 2 0 [])) (middle 247311607 6 224081 [] (bundle15 241472383 16 7954623329 [31650268184575] 242957173 13 1907 [] 242957347 12 0 [31098540415] 243315871 11 10045673 [] 244759433 1 0 [] 245101543 4 0 [] 245225623 10 123991 [] 245231431 12 323 [502233970687] 245286073 11 28757877 [] 245299357 11 0 [502373083135] 245627779 4 0 [] 245627827 9 3884515 [] 247169641 7 0 [1977357127] 247306567 19 1227 [] 247310353 18 92607732977 []) (bundle14 247461989 18 66967139 [] 247703473 2 0 [] 251663581 6 0 [] 252079633 8 0 [129064772095] 253317121 11 0 [2075173855228] 253582159 12 1345 [32458516350,519336261631] 253644871 13 31603 [2077858783228] 253790833 3 6627 [] 253987033 8 584909 [8127585054] 254018593 12 1003 [] 254062009 6 91001 [2032496068] 255265123 13 6007 [130695742975] 255295627 20 189447789163 [2042365015] 255311743 27 5873753 [130719612414]))) (middle 264229087 8 241 [] (middle 258350587 1 0 [] (bundle15 255658267 18 13100892911 [] 255719521 10 583 [] 255721471 23 261786812871 [2045771767] 255813121 8 0 [32744079487] 255850531 19 42566623480819 [130995471871] 255850591 9 231 [2046804724,32748875647] 255852511 16 208898210440102866911 [2046820084] 256551803 4 1117 [] 256796473 5 0 [] 257755009 12 0 [] 257917441 14 494912357 [528214919167] 257950081 2 0 [] 258000793 3 0 [] 258061753 3 162175 [] 258131887 3 0 []) (bundle14 259752001 12 1460584206173 [] 259979263 12 3694485365 [133109382654] 260045791 18 158686954203 [33285861244,532573779967,2130295119868,136338887671804] 262778927 9 964576449 [] 262779067 15 1541091904247 [8610744467454] 262808383 1 0 [] 262826881 11 0 [2102615047] 262855837 6 0 [2102846695] 262914851 3 0 [] 263147923 4 0 [] 263149429 5 0 [8420781727,33683126911] 263963209 14 122012943070183 [2111705670,540596652030] 263983129 12 763 [2162549792767] 264228961 6 0 [2113831687])) (middle 266505727 6 0 [] (bundle15 264462133 6 0 [] 264463657 3 0 [2115709255] 264513871 3 189305 [] 264529999 2 0 [] 264623971 5 0 [33871868287] 264894491 9 0 [4238311854] 264925567 8 0 [] 265275127 5 321139 [2122201015] 265616633 3 0 [] 265665223 5 0 [] 265665739 3 159979 [2125325910] 265668017 4 3736455517 [] 266305411 14 12030628315 [2130443287] 266309503 11 0 [] 266384329 3 0 []) (bundle14 266526949 6 0 [] 266546143 10 0 [] 266568013 12 2275 [8530176414] 266972351 9 0 [68344921855] 267020239 10 231 [] 267209171 1 0 [] 267280009 1 489 [] 267347093 3 0 [] 267349081 1 0 [] 267414247 7 331 [] 267539851 3 0 [] 269060017 6 0 [] 269219821 1 0 [2153758567] 269450879 2 0 [])))))
set_option maxRecDepth 8192 in
theorem t24ok : t24.valid = true := by decide +kernel
def t22 : RowTree := middle 174652927 12 7503 [] t23 t24
theorem t22ok : t22.valid = true := validNode (by decide +kernel) t23ok t24ok
def t18 : RowTree := middle 109311401 7 1097 [27983718654] t19 t22
theorem t18ok : t18.valid = true := validNode (by decide +kernel) t19ok t22ok
def t27 : RowTree := (middle 341053927 6 0 [] (middle 315145927 5 0 [2521167414,40338678655] (middle 290629939 4 0 [9300158047] (middle 279176983 10 0 [] (bundle15 269496781 12 235 [137982351868,2207717629950] 269496823 18 386249 [] 269597473 20 0 [] 270477223 11 0 [] 271023761 1 0 [] 271056379 10 62013883379 [] 276065203 10 0 [] 276267109 1 343 [] 276583267 9 453 [2212666135] 276588241 1 0 [] 276618889 6 484472173 [] 276632011 4 0 [] 276632029 2 0 [] 278710441 13 715 [8918734110,570798983167] 279156169 10 14439911 []) (bundle15 279177457 10 991 [2233419654,35734714494] 279178003 2 0 [] 279288073 8 0 [] 280903969 5 5471 [35955708031] 282734243 10 1123 [4523747884] 283631191 13 733659491 [9076198110] 287922463 4 0 [] 287938663 9 0 [] 289871299 11 0 [] 289905631 19 255 [148431683068,9499627716607] 290236927 11 627 [] 290257567 22 3437 [37152968575] 290258431 16 492871785 [148612316671] 290612449 5 0 [37198393470] 290612533 11 0 [])) (middle 310216339 1 485 [] (bundle15 290635441 7 0 [] 290699263 8 0 [] 290734369 12 341 [2325874948] 290783263 19 7923287 [] 290786899 13 70275429 [] 290787289 20 0 [2326298311,148883091967,38114071543804,609825144700924] 292777987 3 0 [] 293023231 21 5423463 [] 293023327 12 0 [2344186614,600111773694] 293039539 12 1822537567 [] 293076433 6 2121 [] 294671827 9 0 [] 294671861 2 29173 [] 310016083 4 0 [] 310155061 10 88333241693 []) (bundle14 311347171 4 0 [] 312018409 6 0 [9984589087] 312033991 17 143680890782293 [39940350847,159761403390,639045613567,40898919268350] 312498961 4 0 [2499991684] 312517033 4 0 [] 312694573 10 14442357 [] 312762433 4 0 [10008397855] 312811843 4 0 [] 313155811 10 941650161 [] 315106177 6 0 [] 315132343 6 0 [] 315135913 12 1222849987 [] 315136543 11 0 [] 315144937 9 0 [2521159494,645416830974]))) (middle 324426961 4 1097 [] (middle 320146303 11 4601 [163914907135] (bundle15 315155473 8 1099 [10084975134] 315279781 11 3827 [] 315317641 11 484518613 [] 316836071 1 0 [] 317587327 11 0 [2540698614] 317645161 4 0 [] 317646257 11 129781 [325269767164] 317738329 4 0 [] 317815921 12 408667211 [162721751551] 317819779 2 0 [] 317836801 12 0 [650929768444] 318166369 4 0 [2545330948,10181323807] 318642019 2 0 [] 319124257 1 0 [] 319780031 9 237 []) (bundle14 320299031 13 52481274331 [] 320309161 6 0 [] 320327401 6 147315 [2562619207] 320339357 13 1293005812819 [20501718847,5248440025084] 321346771 9 0 [41132386684] 322378153 10 0 [10316100894] 322733023 4 373 [] 322909057 7 0 [] 322953733 13 354543 [] 322955161 3 881 [] 323485079 5 0 [] 323729843 2 0 [] 323748031 10 1003 [2589984247,41439747967] 323876989 7 0 [])) (middle 328761343 11 0 [168325807614,2693212921855] (bundle15 325449293 10 92779 [1333040304124] 325493761 12 2043410403344613 [166652805630] 325600441 4 41921 [2604803524] 325640191 10 941700465 [] 326474963 3 27329 [] 326487487 5 627 [] 326620759 4 0 [10451864287] 326632507 4 0 [] 327996763 11 0 [167934342654] 328070713 12 0 [167972205054] 328156033 10 583 [] 328163911 10 0 [2625311287,672079689727] 328203349 25 14236892352068468441063206309357919 [10754567340028] 328203661 13 45797 [2625629284,672161097724,10754577563647] 328761217 13 2121 [42081435774]) (bundle14 329212201 2 0 [2633697604] 329452369 11 721 [] 329503651 3 0 [] 329862497 5 0 [21111199807] 330783451 17 5561956308935259509595 [] 330825097 17 231 [2646600774] 331256581 7 1558265173 [] 331347409 12 0 [2650779268,42412468348] 331347487 11 1629 [] 331349383 11 5359 [169650884095] 335466499 1 0 [] 340416409 8 3657 [10893325084] 340941109 1 0 [] 341053501 12 394962274402463535337 [43654848124])))) (middle 391489579 6 4175 [50110666108] (middle 361006481 9 0 [5776103694,92417659135] (middle 351732821 2 28275 [] (bundle15 343034521 7 0 [] 343722523 5 715 [] 343799233 8 0 [] 343801813 4 0 [] 346357321 6 0 [2770858564] 346357447 10 5965 [] 346571443 4 0 [] 346595449 1 0 [] 346702507 2 0 [] 346783603 4 589 [] 346784281 2 0 [] 349048771 5 0 [44678242687] 349084543 14 231 [] 349236889 7 129009 [2793895110] 349368961 4 0 []) (bundle14 351796577 2 0 [5628745230] 351797237 5 696107889 [] 354926773 2 0 [] 355057837 5 68403541 [] 355214623 1 0 [] 355214809 1 0 [] 355283329 9 20529647 [2842266630,181905064444] 355529641 5 631 [2844237127,45507794044] 355531801 5 77120239 [] 357656479 1 1619 [] 357720841 4 229 [11447066910] 357788551 3 631 [] 357826687 19 597 [187604238073854] 357853567 5 110659 [])) (middle 381558169 15 1773388135 [3052465351] (bundle15 361014137 3 2137 [] 361434253 1 0 [] 361766833 5 0 [] 366215167 15 1441863235293253 [] 369031157 8 77962990969845 [23617994047] 369095837 13 279924780103131875 [377954137084] 378577729 8 830297 [48457949310] 378578999 3 0 [] 378796153 12 577 [3103098085374] 378810647 7 75985 [] 378953903 2 0 [] 379043579 2 0 [] 379111889 5 0 [] 381512207 11 1121967717302725 [] 381526027 11 0 [3052208214]) (bundle14 381558271 7 505523027 [] 381584383 11 261923991635 [195371204094] 381799001 12 0 [] 381857491 3 75645 [] 381926911 12 5081 [] 382298671 13 62074865375 [] 382332037 2 0 [] 382517287 5 0 [3060138294,48962212735] 382840351 2 0 [] 382889893 6 0 [] 388332941 3 0 [] 388605463 2 0 [] 391112629 5 0 [] 391183873 11 239209 []))) (middle 411718273 14 0 [] (middle 401162407 19 0 [3209299254] (bundle15 391489649 5 891 [] 393739537 7 0 [] 394671169 3 48217 [] 394828087 7 371 [50537995135] 395485243 1 0 [] 397353917 8 0 [25430650684] 397425151 22 753627377 [12717604828,50870419324,3255706836991] 397425661 18 1042641686950365 [13022844059644] 398011903 13 0 [] 398204941 23 923813690783973611 [208774072107004,13361540614848510] 398206849 11 7946477 [3185654791] 400504843 16 43637233 [] 400506563 13 0 [25632420028,102529680124,6561899528188] 401023261 10 88879055337 [] 401096887 13 30827 []) (bundle14 401208331 20 2129390077 [51354666364,3286698647548,210348713443327] 401285281 19 16140373027700965 [205458063871] 401291941 20 763 [] 402497551 9 343 [51519686524] 407666863 3 0 [13045339615] 408514681 5 534798835 [] 408522307 5 0 [] 411025129 11 637 [] 411262153 12 809242878405 [] 411500281 3 0 [] 411549793 17 0 [] 411551641 8 5321 [13169652508] 411666817 12 2249 [3293334535] 411704233 2 0 [])) (middle 419301643 5 2119 [] (bundle15 412053151 3 0 [] 412299277 3 0 [] 413324627 1 0 [] 414849577 11 57799 [] 415296001 9 702813 [] 415471303 7 0 [13295081694] 415547287 6 3136635115 [] 415707253 18 451935 [54487581065215] 415759591 4 226283 [] 415760371 15 13233350346654309 [851477239807,13623635836924] 415760383 13 26526145 [] 416583697 8 5718895 [] 418965529 1 93901 [] 419038843 4 0 [] 419116129 2 343 []) (bundle14 420183121 7 242511 [] 420183229 4 0 [] 422150143 11 7545 [] 423491821 5 637 [13551738271] 426315803 6 0 [6821052844,109136845567] 426837221 3 0 [6829395534] 426940249 6 0 [] 426964243 4 145365 [] 426964543 4 0 [] 427016291 7 0 [109316170494] 427093277 7 235 [] 427093459 1 329 [] 427093841 1 0 [] 428128811 1 0 [])))))
set_option maxRecDepth 8192 in
theorem t27ok : t27.valid = true := by decide +kernel
def t28 : RowTree := (middle 527926417 18 373 [67574581374,1081193302015] (middle 486631429 11 6515 [15572205727,996621166588] (middle 437578627 8 0 [56010064254] (middle 433196749 4 0 [3465573991] (bundle15 428561311 5 3029 [3428490487] 428605663 16 0 [] 429499153 3 0 [] 429812821 1 0 [] 430456273 2 0 [] 431433883 18 930567470105971 [] 431488201 18 1407947467073 [] 431501311 11 3303529 [220928671228,883714684924] 432009913 11 74893047 [] 432539521 12 12567527 [3543363756031] 432573067 11 44993 [] 432589447 6 16631803 [] 432665371 11 335983 [] 432745261 8 633 [] 432796429 15 1259 [3462371428,886367086590]) (bundle14 433907539 4 961 [] 434770549 4 0 [3478164388] 435890593 10 0 [] 436127731 10 43190688178533 [] 436204171 22 51563456723705019613773 [57174153101308] 436204183 18 1365 [13958533854] 436206367 18 349 [] 437246177 6 0 [6995938830] 437404213 10 46061 [] 437487073 8 0 [13999586334] 437499193 5 0 [13999974175] 437499379 2 4175 [] 437541187 5 0 [] 437574817 17 2124702564773455 [])) (middle 466599247 5 0 [] (bundle15 437963671 4 0 [] 437969233 13 0 [14015015454,224240247294] 440768287 18 3035 [3526146294] 440847871 13 27005 [14107131868] 440993911 7 0 [] 441024223 20 3874735049589191 [225804402175] 441024511 14 7356999 [903218198527] 441073417 12 4707 [] 441074047 10 0 [] 441687289 3 0 [3533498310] 441692239 5 601 [] 445248187 10 3183 [] 450271189 4 0 [] 457291231 2 0 [] 463258027 1 0 [3706064214]) (bundle14 466681847 9 0 [] 466756153 4 0 [14936196894] 467362663 13 3785063 [] 467957533 2 0 [] 468013331 2 0 [] 471724529 5 323541 [] 471728069 5 0 [] 478069021 8 18007511 [15298208671] 478092977 10 34875932689735 [30597950527] 478283521 5 7261 [] 481833283 12 0 [] 483501439 3 0 [] 485963839 4 0 [] 486023089 2 383 []))) (middle 511442941 21 1013019647 [] (middle 503327149 4 0 [] (bundle15 486666623 1 0 [] 486668263 11 0 [] 489546751 9 0 [3916374007,62661984127,250647936510] 490411183 5 1777 [] 490505401 5 763 [] 490572067 9 6367 [] 491061121 2 0 [] 491985133 6 743 [] 494338651 10 20032153015639 [] 494339281 6 0 [] 494380297 6 3657 [] 494436161 2 0 [] 495121993 5 0 [15843903774] 495123703 12 223737 [] 495348001 5 6277347 []) (bundle14 504002143 8 1097 [] 506605159 4 329 [] 507287863 7 96387445 [] 507289429 11 255080567926479715 [1038928750588] 507426853 11 803552759 [16237659295] 507447169 12 3047 [16238309407] 507707383 13 0 [259946180094] 508039051 1 0 [] 508124017 6 0 [4064992134] 509518291 5 0 [4076146324] 510591253 20 0 [66924216713215] 510593689 10 0 [] 510655051 17 8012225 [65363846527,1045821544447,66932578844671] 511378561 5 0 [4091028484])) (middle 519503011 10 25634025528278598347 [265985541630] (bundle15 511595011 18 12297650655 [] 511611391 5 0 [] 511701181 13 16047035950703 [] 511703623 19 0 [] 511705021 19 16947481440394141177 [4093640167,1047971883007] 512907421 6 1097 [] 513042589 12 1578352869 [4202844889087] 513228907 12 323 [] 513251521 5 255223 [] 513684823 2 0 [] 515445247 12 480305493 [] 516077689 5 0 [] 516144199 4 0 [] 516263761 3 0 [16520440351] 516701537 1 0 []) (bundle14 519568417 10 0 [] 519825433 9 0 [266150621694] 519958657 5 489 [4159669255] 519962623 18 0 [16638803934,4259533807615] 520022017 3 0 [] 525112681 2 0 [] 525557947 13 174803 [67271417214] 525558511 12 4479 [269085957630] 525653761 17 26363992139461 [16820920348] 525653969 9 1139 [] 525698491 2 0 [4205587927] 525711517 5 42469 [] 525711673 5 0 [16822773534] 526300177 2 0 [])))) (middle 581574529 4 227183 [] (middle 539039701 17 782025 [68997081727,4415813230590] (middle 531230213 4 255 [8499683407] (bundle15 527990329 16 1941657241257754967 [67582762111] 528150529 12 0 [16900816927,1081652283388] 528190489 2 0 [] 528457921 7 196337 [] 528636103 1 0 [] 528747361 11 613 [16919915551,1082874595327] 528764083 11 373591 [] 528846991 1 0 [] 528927451 4 0 [16925678430] 528953983 12 12337652551 [] 529000447 12 371 [67712057215] 529726331 11 3957 [] 529793023 16 2539 [] 529889791 9 127083 [] 530550253 4 0 [16977608094]) (bundle14 532610821 15 0 [68174185087,17452591382524] 532672417 17 323 [] 533021359 2 349 [] 533088607 12 46315 [] 533092339 22 78059 [272943277564,279493916229630] 533263903 10 0 [] 533327899 11 15944265 [17066492767,273063884287] 533944511 12 141269 [] 534562177 2 0 [] 536866807 24 4601 [281472824508415] 537358207 6 0 [4298865655] 537878401 1 0 [] 538770943 9 0 [] 538892281 10 1755 [])) (middle 562831513 1 0 [] (bundle15 542047099 1 0 [4336376791] 551466787 4 0 [] 551501689 1 0 [] 552130363 4 0 [] 552316123 5 0 [] 553161073 2 0 [] 553166533 13 1099 [] 553303489 9 0 [17705711644] 554212633 5 0 [] 557522143 11 1021 [4567221395454] 557532109 17 1424937795043955 [4567303036924] 557855491 5 0 [] 558354913 6 0 [] 558571009 5 231 [] 558576499 16 96437063619 [71497791868,4575858679807]) (bundle14 563087881 1 0 [] 567518887 15 28529407152178173 [4540151094] 575179063 5 4813 [] 575282761 7 1907 [18409048350] 575877223 4 0 [] 575877817 12 0 [] 579707209 6 1257 [] 579811327 8 0 [74215849854] 580513459 1 0 [] 581224807 9 0 [] 581376469 5 0 [] 581468563 6 0 [18606994014] 581468611 9 343 [18606995548,74427982207,1190847715324] 581468737 6 28671 []))) (middle 630212227 1 0 [5041697815] (middle 615575249 4 0 [] (bundle15 581574577 10 0 [74441545854] 585554857 1 0 [] 585628579 5 0 [] 585628663 14 0 [] 585975949 13 1015 [4687807590,4800314974207] 586046653 10 2509 [] 586074241 4 365 [] 586149469 10 371 [18756783004] 586152307 9 0 [1200439924734] 593187949 12 22364531 [] 615117133 10 0 [] 615432313 1 0 [] 615468149 1 0 [] 615543253 13 331 [] 615573577 4 0 [4924588614]) (bundle14 615577001 4 0 [9849232014] 620032033 4 27371 [] 620032153 10 237 [] 620034883 2 0 [] 620072141 3 0 [] 620423453 8 613 [9926775244] 620503651 9 440512463077 [19856116831] 620503711 9 114665 [4964029687,19856118750,317697900030] 622714909 5 991 [] 624072481 5 0 [] 624301729 6 0 [] 625338313 9 631 [] 625416601 2 6765 [] 628067651 1 0 [])) (middle 640546243 5 0 [] (bundle15 630226213 4 0 [] 630289873 12 0 [] 631270663 12 0 [20200661215,323210579455] 633748681 12 63088214613 [324479324671] 634514711 1 0 [] 635174653 11 2045 [] 635254471 12 10085229415 [81312572284] 635597027 10 371 [40678209727,162712838908] 635639353 10 0 [] 635673607 6 0 [5085388855] 636328801 5 5587581 [] 636332611 1 0 [5090660884] 639559871 1 0 [] 639721459 5 95703563347 [20471086684] 640216751 1 0 []) (bundle14 640601117 10 2149 [] 640675001 12 0 [] 640678103 9 76401 [] 642437501 1 0 [] 642688199 4 0 [] 642692147 2 159215 [] 644755483 7 0 [] 645538801 4 0 [] 645696523 15 20103499 [] 645753217 1 0 [] 645848353 14 229 [5290789707775] 647097527 2 4943 [] 647098643 3 0 [] 647101033 17 1021 [84816826597375])))))
set_option maxRecDepth 8192 in
theorem t28ok : t28.valid = true := by decide +kernel
def t26 : RowTree := middle 428174011 10 13715403 [] t27 t28
theorem t26ok : t26.valid = true := validNode (by decide +kernel) t27ok t28ok
def t30 : RowTree := (middle 826675561 2 1381 [] (middle 740893007 1 0 [] (middle 687603583 1 0 [] (middle 658090691 1 0 [] (bundle15 647754439 11 753514759023 [20728142047] 650821613 11 1879 [2665765326844] 651264001 9 731 [] 651264127 11 2175 [] 653225137 1 0 [5225801095] 656063833 22 3265 [335904682495] 656146423 20 140085380238541 [] 656272003 6 0 [21000704095] 656327509 11 323 [5376634953727] 656402167 5 7131 [] 656407321 13 55322609543246955353 [5251258567] 656482303 12 0 [336118939135] 657434233 2 0 [] 657971507 1 0 [] 658084961 7 0 []) (bundle14 658369633 4 237 [] 658500547 3 0 [] 658504471 7 485 [5268035767] 658916161 1 0 [] 659054191 4 6111615 [] 661570057 19 157081112245875 [] 661649563 17 20529393 [] 661650193 12 0 [] 662694817 11 235 [] 662694943 11 5980649 [] 664936291 2 0 [] 677252881 2 0 [] 687082567 5 329 [] 687167563 3 241 [])) (middle 716397049 5 0 [] (bundle15 692714641 6 0 [5541717127,22166868511,88667474047] 692715937 9 5294703 [] 693142759 2 1501 [] 698096267 1 0 [] 698097653 6 4468524613 [] 698169343 6 0 [] 698694229 6 329 [] 698699389 9 2139 [] 698699431 9 0 [89433527167] 703593077 3 0 [] 708593947 2 0 [] 710011153 1 0 [] 711059281 5 4443 [] 715704529 1 0 [] 715778731 9 3097688807 [5726229847]) (bundle14 716573371 13 331 [22930347870] 716662783 9 0 [] 721283713 21 1641 [369297261055,5908756176895] 721329463 15 0 [] 721418869 17 238122778965 [1477465843708,94557813997567] 722012951 3 0 [] 722028263 4 0 [] 722967631 3 0 [5783741044] 723401341 5 59713 [] 723523711 7 96843 [] 732296213 6 0 [11716739404,46866957630] 732428939 5 0 [] 738196051 18 96099 [387027331186684] 738197503 18 341 []))) (middle 788527601 12 0 [12616441614] (middle 764414347 4 0 [] (bundle15 752158597 1 1133 [] 757154971 14 3955933 [1550653380604,6202613522428,24810454089727] 757155703 9 0 [] 757823441 2 0 [] 757989257 3 0 [] 758266051 4 0 [24264513630] 758445397 6 0 [] 758640469 1 43585 [] 763054489 12 0 [390683898367] 763116337 12 0 [] 763116577 12 801623 [] 763426753 8 161302474213 [] 763689041 1 0 [] 763694681 4 1257 [] 763750717 9 3752167 []) (bundle14 764566111 15 140891 [6116528884,97864462207,6263325581311] 764590531 1 857 [] 764602537 5 365 [] 764616613 9 0 [] 764684287 8 0 [] 777113473 4 0 [24867631134] 777209107 9 56076170095 [] 782362799 11 0 [801139506175] 782545429 4 0 [] 782973893 5 0 [] 782978969 5 231 [] 783232543 8 6645465443 [] 783330391 5 0 [25066572508,100266290044] 787343497 6 41337 [])) (middle 802521571 14 8320181870819029 [25680690270] (bundle15 789153349 2 0 [] 789298523 9 406637779 [202060421887,808241687548] 790823471 1 0 [] 794851327 17 241247 [1627855517695] 795412217 11 0 [12726595470,203625527551] 795873097 11 0 [101871756415] 795955609 8 12598923977 [] 796413697 6 0 [] 801105761 12 0 [3281329197054] 802120057 7 0 [] 802193407 12 231 [] 802224127 11 26563 [] 802285591 12 1259 [1643080890367] 802321771 10 30564375152069 [1643154987007] 802324813 14 373 []) (bundle14 802582351 12 1217 [25682635228] 802668511 18 0 [102741569407] 802683397 19 12501489 [26302329552895] 817029547 6 1655 [] 818855923 5 0 [26203389534] 820839961 10 14041325 [] 822375343 3 0 [26316010974] 822838609 2 2269 [] 822984979 2 6139 [] 823333633 17 14041317 [] 823358203 1 0 [] 824547373 1 0 [] 824548897 5 29157 [] 825024499 7 45990471 [])))) (middle 942298171 4 1889 [] (middle 865228411 4 733 [] (middle 840641929 3 0 [] (bundle15 827076319 2 25971 [] 829810501 8 0 [] 830552393 5 2015 [] 830942593 5 235 [] 831039487 11 2769 [1701968869375] 831039859 9 1011 [] 831418471 13 3183 [6651347764,425686257148] 831518389 13 1512174053 [6652147110,27247194570750] 831519091 11 6275301 [106434443647] 832425691 4 1139 [] 833166403 5 349 [] 833500889 4 0 [] 838959283 2 0 [] 838979737 5 0 [6711837894] 840214549 15 227980080530915 [1720759396348]) (bundle14 840681949 2 0 [6725455588] 841492657 2 0 [6731941254] 841698469 4 0 [] 844299859 10 1139 [108070381948] 844639363 2 0 [] 844729639 5 22370031 [] 853773941 1 0 [] 853820857 2 0 [] 853880537 1 0 [] 853928743 8 0 [] 854031971 5 0 [] 860755697 6 26585 [220353458428] 862871881 12 27987 [] 862975579 18 3822091591775093 [])) (middle 872408563 17 29049275505137 [446673184254] (bundle15 865440979 1 0 [] 865488871 13 202141024732253 [6923910967,27695643871] 865493791 7 0 [] 865592857 5 60257 [110795885695] 865597837 13 1210088169 [1772744370175] 865599487 15 1661 [] 866032201 4 2769 [27713030428] 867816713 13 2845881445 [] 869095747 10 371 [1779908089854] 869543119 10 0 [] 871399231 8 44265 [6971193847,446156406271] 871405051 1 631 [] 871435849 8 973 [] 871779523 3 189821 [] 871889281 12 489 [27900456988]) (bundle14 872413567 21 4525539823 [111668936575] 874492723 9 2175 [] 874759363 6 0 [27992299614] 881487049 12 631 [28207585567] 881536573 17 0 [] 881933161 9 29381 [] 881987191 5 0 [] 883546033 10 0 [] 890365303 3 0 [28491689695] 890496331 11 0 [] 933030151 5 272069 [119427859324] 933246053 8 0 [] 933908593 2 0 [] 941972257 2 0 []))) (middle 1023408163 19 231 [] (middle 990328753 4 0 [] (bundle15 943456079 5 0 [] 956132327 3 891 [] 956566921 6 0 [] 963597431 2 0 [] 963666943 6 0 [] 964098943 11 0 [493618658814] 971441833 9 365 [31086138655] 971829631 10 7167 [] 973333199 1 0 [] 979093501 11 168810297465 [] 980695423 13 114169 [] 980946793 12 341 [8035916128255] 982115003 2 0 [] 982501591 1 0 [7860012724] 989853797 14 229 [253402572031]) (bundle14 1010041771 7 178173 [] 1014345751 2 0 [8114766007] 1014408793 3 0 [] 1014410641 1 6517 [] 1014580423 9 29813 [] 1014720319 9 4443 [32471050204] 1015414657 6 0 [129973076095] 1016248033 7 244183 [32519937055] 1017426997 8 4523586765 [] 1022698591 8 329 [523621678588] 1022755171 15 5816561 [] 1022757121 4 80211 [] 1022883937 9 627 [] 1023279391 16 100239556967 [523919048188,33530819084287])) (middle 1051306481 4 141033 [] (bundle15 1023408223 16 7031 [32749063135] 1023410041 20 235966579017 [130996485247,523985940988,2095943763967] 1025437813 3 0 [] 1025814829 3 0 [] 1025941429 1 5215 [] 1027407811 4 157213043521 [] 1030894687 12 406077671 [] 1031669641 10 0 [8253357127,33013428511,528214856188] 1033371281 1 0 [] 1038999817 13 507 [] 1039010977 11 4677 [] 1039135843 10 0 [] 1039603783 9 0 [] 1039786243 9 978927989 [] 1039794337 12 108279 []) (bundle14 1051307891 8 2403 [] 1051308031 15 43270745 [137797046239231] 1052600053 5 0 [] 1054644049 9 3752301 [134994438268] 1056446071 6 0 [] 1056465001 3 0 [] 1056915529 2 0 [] 1057855009 2 0 [] 1057943641 1 0 [8463549127] 1058120311 10 3850605 [135439399807] 1058367301 3 0 [8466938407,33867753630] 1059391687 9 0 [135602135934] 1059584027 4 484469367 [] 1059584671 12 2911 [33906709470])))))
set_option maxRecDepth 8192 in
theorem t30ok : t30.valid = true := by decide +kernel
def t31 : RowTree := (middle 1317008941 8 3927884755 [] (middle 1208046311 10 0 [] (middle 1095654061 6 0 [] (middle 1075755659 2 0 [] (bundle15 1063552393 2 0 [] 1064650333 2 0 [] 1065043477 11 0 [136325565055] 1066237939 16 0 [34119614044,8734621196284] 1066529659 4 43231 [] 1067888831 10 453 [] 1068707321 3 29297 [] 1069120417 6 0 [] 1069120543 5 0 [] 1069986811 5 190949 [8559894484] 1070175787 5 46925 [] 1073602561 16 16076456740075 [8588820487] 1073733343 23 255 [140736376733695] 1074570241 6 881 [8596561927] 1074716413 6 0 []) (bundle14 1076109007 2 0 [] 1076486123 11 2600981482521823 [] 1076884471 5 0 [8615075767,34460303071] 1077538303 15 25075 [551699611134] 1077542911 9 28537 [] 1077927647 3 140123 [] 1078123993 5 355 [] 1078406401 7 0 [] 1078411903 9 0 [34509180894] 1078551559 8 0 [138054599548] 1078585813 11 127092441 [] 1082833243 2 0 [] 1084093681 8 143209 [] 1084226167 6 1759 [])) (middle 1135037773 11 119358693 [] (bundle15 1104260683 7 0 [] 1105961419 4 1240711399 [] 1106040883 1 0 [] 1106349451 8 45153 [] 1106354899 2 75497 [] 1106354911 8 0 [35403357150] 1106528287 5 0 [141635620735] 1108539643 3 0 [] 1114979233 4 0 [35679335454] 1115064949 10 0 [570913253884] 1116696457 3 48483 [] 1116709303 9 26863 [571755163134] 1117151011 8 0 [] 1130936971 9 744568391 [] 1134527953 2 0 []) (bundle14 1150357303 4 0 [] 1150562977 9 5891403 [] 1151755063 6 0 [] 1151959723 13 3886553 [] 1160819329 14 0 [594339496444] 1162107871 16 42051 [] 1162448641 1 0 [] 1162936723 9 449 [] 1171115299 1 0 [] 1171256041 1 0 [] 1171951897 10 0 [] 1172093269 6 0 [150027938431] 1172160379 10 583 [] 1172163187 1 0 [9377305494]))) (middle 1279208671 5 28151 [] (middle 1251207553 8 0 [640618267135] (bundle15 1230376381 3 0 [9843011044] 1230377041 4 0 [39372065310] 1230378019 3 44271 [] 1231091203 9 849 [] 1240059511 12 4656884571716316215251 [] 1240065437 6 969 [] 1240067309 1 0 [] 1240069601 4 973 [] 1240848127 6 737 [] 1245398587 10 923659223001 [2550576306174] 1248562321 1 0 [] 1250055769 11 0 [] 1250626453 2 0 [] 1250776633 9 2151 [] 1250778169 3 0 []) (bundle14 1252454911 10 0 [160314228607] 1252664641 1 0 [] 1259118767 10 0 [] 1260682777 3 0 [] 1265861477 4 0 [81015134527] 1270719649 1 0 [] 1270731739 16 7935 [] 1270892023 17 601 [40668544735] 1271194007 5 26298985 [] 1271263687 8 1377 [] 1271276203 6 0 [] 1271347213 6 287059 [] 1271347597 8 0 [] 1272664993 2 0 [])) (middle 1301640743 10 1042398549 [] (bundle15 1279441561 3 0 [] 1279545259 3 0 [] 1280588161 2 0 [] 1280870401 2 0 [] 1281201623 1 0 [] 1281203443 8 15823105227 [] 1281357823 9 0 [] 1282686343 9 3569 [] 1289515081 8 455 [10316120647] 1290971641 12 0 [10327773127,660977480188] 1291182103 9 0 [] 1291631731 14 266067755491 [10333053844,165328861567] 1291631743 17 13844969 [] 1291636723 11 24943 [41332375134,661318002174] 1293537037 9 0 [2649163851774]) (bundle14 1301804621 3 359 [] 1301975287 11 243173 [] 1305899809 2 0 [] 1307920981 5 1201790835037 [] 1312058953 16 455 [] 1312125163 13 0 [10748929335295] 1312132663 13 4329 [671811923454] 1312290361 16 98154955237 [] 1312649383 14 483 [] 1312724197 9 3059 [10501793574] 1312806823 12 2775 [10754513494014] 1312814641 11 5620715 [] 1315035343 8 0 [] 1316864443 1 0 [])))) (middle 1525996441 5 0 [48831886108] (middle 1422070753 1 0 [] (middle 1374913543 11 5292261 [] (bundle15 1317912191 8 0 [] 1320085561 1 0 [] 1320693013 2 0 [] 1323139483 16 189951 [] 1325258881 4 945800563 [] 1325397457 12 0 [2714413991934] 1328405731 4 1012950351 [] 1329871169 2 0 [] 1329876991 7 1233 [10639015927] 1361667583 8 32623 [] 1363338481 3 891 [] 1363759147 1 0 [10910073174] 1363762657 10 0 [174561620094] 1363764481 3 507 [10910115844] 1374247681 4 0 []) (bundle14 1374965833 2 0 [] 1375031683 7 255 [] 1375207381 2 0 [] 1375207423 14 0 [] 1385429281 6 229 [] 1387125493 3 0 [44388015774] 1395939677 2 1501 [] 1396166143 5 0 [] 1397399551 9 20202817 [] 1407186143 5 0 [90059913150] 1418978233 12 0 [11624269684734] 1419426793 7 2557 [] 1420022179 2 25409 [] 1422066553 12 881 [])) (middle 1442576383 20 239091 [3025301946761215] (bundle15 1422128959 13 5593159 [11377031670,45508126684,182032506748,728130027007,46600321728511] 1422349507 8 6523 [] 1431308287 23 47425 [] 1431388171 9 1147 [732870743551,2931482974204] 1431473209 1 241 [] 1431557419 10 3883373 [183239349628] 1431557461 8 0 [183239355007] 1431894553 1 0 [] 1432425397 4 0 [] 1432494433 10 0 [] 1433328727 10 143089 [] 1433329351 2 0 [] 1433329621 4 2911 [45866547868] 1442396833 14 341 [46156698655] 1442576341 12 5871 [46162442910,2954396346364,11817585385471]) (bundle14 1442829181 26 2284146367396077849429 [193653254565920764] 1444025923 8 1755 [] 1476212671 9 72663606346341 [3023283550204] 1476392191 14 86343700673 [] 1497961873 5 0 [] 1503133649 2 0 [] 1504409719 3 0 [] 1504683493 2 0 [] 1514311423 14 0 [48457965535,775327448575] 1514407171 5 363652479715 [] 1515265321 8 4759732707 [12122122567] 1516447543 9 1097 [] 1516643017 1 0 [12133144135] 1523990527 9 483 []))) (middle 1591852417 6 507 [] (middle 1564725551 7 0 [] (bundle15 1526234623 8 0 [48839507934] 1526982169 13 3440677322659857643095 [] 1527108221 8 0 [] 1527119681 8 91227 [390942638334] 1527707647 9 0 [] 1528346689 2 0 [] 1528733803 3 0 [] 1529132221 8 7279 [12233057767] 1529615371 3 0 [] 1530086851 4 0 [] 1542482237 9 489 [] 1542514949 3 0 [] 1553724731 2 3833 [] 1554421453 1 0 [] 1564540559 5 0 []) (bundle14 1565095817 1 0 [] 1565958367 8 0 [] 1566034489 2 96733 [] 1574500777 6 0 [] 1574961151 9 0 [806380109308] 1576769489 4 0 [] 1576865791 11 66015674727 [201838821244] 1577045849 11 1477 [] 1577046271 10 331 [12616370167,201861922687,807447690748] 1579223659 1 0 [] 1591114831 11 57703234557 [3258603173887] 1591545523 4 0 [] 1591547953 6 0 [50929534495] 1591745371 4 176711 [])) (middle 1641574729 9 0 [] (bundle15 1592047489 13 240483 [3260513257471] 1604142187 2 0 [] 1604381431 9 0 [821443292668] 1604440111 9 0 [12835520884] 1604445943 12 0 [] 1604452351 27 499367525347184339903524848199 [841195114201087] 1604640481 13 1783 [] 1604842507 18 6983 [] 1605165697 8 0 [12841325574] 1605172357 8 2175 [205462061695] 1605365263 18 300524431325 [] 1610283007 8 479 [] 1631259247 4 0 [] 1632093769 5 337507 [208908002431] 1634089411 7 0 [52290861151,209163444607]) (bundle14 1646664601 8 1867 [] 1653358871 2 0 [26453741935] 1659280633 6 0 [] 1659422881 10 495 [53101532188,212406128764] 1659424741 1 58051 [] 1661880181 3 46037 [13295041444] 1662182899 3 483 [] 1662836941 16 5982031 [13302695524,3405490055167] 1663036777 16 20301642214339 [3405899319295] 1663038169 12 207513368303842043 [13304305348] 1664851339 7 27473 [] 1666127957 1 0 [] 1666333253 4 0 [] 1676463373 6 111303 [])))))
set_option maxRecDepth 8192 in
theorem t31ok : t31.valid = true := by decide +kernel
def t29 : RowTree := middle 1059702271 4 108101 [] t30 t31
theorem t29ok : t29.valid = true := validNode (by decide +kernel) t30ok t31ok
def t25 : RowTree := middle 647754329 1 0 [] t26 t29
theorem t25ok : t25.valid = true := validNode (by decide +kernel) t26ok t29ok
def t17 : RowTree := middle 269483261 14 1085837164915 [] t18 t25
theorem t17ok : t17.valid = true := validNode (by decide +kernel) t18ok t25ok
def t1 : RowTree := middle 40423057 7 0 [] t2 t17
theorem t1ok : t1.valid = true := validNode (by decide +kernel) t2ok t17ok
def t36 : RowTree := (middle 2052169883 2 0 [] (middle 1767089617 8 3449 [] (middle 1730671387 8 0 [] (middle 1707246241 8 156659 [] (bundle15 1676465023 9 2303 [] 1677958987 2 1217 [] 1677959473 5 0 [] 1680421297 4 0 [] 1682985943 8 0 [] 1683149161 2 1257 [] 1688587693 11 3885015 [] 1691055391 2 0 [] 1691948441 1 0 [] 1693909363 2 0 [] 1696539931 8 0 [] 1696543249 6 365 [13572345988] 1696543327 8 0 [] 1697262793 8 81107 [] 1705263211 4 231 []) (bundle15 1707641671 2 0 [] 1707858133 8 0 [] 1708063331 4 0 [] 1712158501 5 3179 [] 1714422271 8 6644973809 [] 1720792529 2 0 [] 1725689207 2 229 [] 1725742939 12 341 [] 1726005247 4 0 [13808041974] 1727834113 5 0 [] 1727908993 21 0 [] 1728049849 18 56545377 [56624737452028] 1729182851 2 961 [] 1730453521 2 0 [] 1730576383 14 507 [])) (middle 1744615423 20 14599403 [] (bundle15 1730977741 9 7918327 [] 1730985997 7 172159 [] 1731185641 6 743 [] 1731194023 6 226289 [] 1735186009 4 0 [] 1735314571 15 55164225183377550203 [] 1735317589 6 124365 [222120651388] 1735321523 3 0 [27765144367] 1735631833 8 58576835 [] 1736283421 2 0 [] 1736492959 3 5055302255 [] 1739087527 10 0 [13912700214] 1742798461 8 577 [] 1743567361 7 0 [223176622204] 1743776899 11 0 [223203443071]) (bundle14 1744817023 11 359 [] 1744827031 14 18688357 [] 1748985433 12 37733591 [] 1749299143 10 0 [] 1749529261 3 0 [] 1749614521 8 0 [] 1750168099 3 0 [] 1750272301 9 0 [14002178407] 1750314889 15 29577065743309 [896161223164] 1763070649 8 0 [56418260764] 1763305429 16 121061605 [] 1763758651 7 736599 [] 1763973751 8 0 [225788640127,903154560511] 1764084589 6 2409 []))) (middle 2028641689 4 0 [] (middle 1944091921 2 4571 [] (bundle15 1767091987 10 5526102985 [] 1781002939 8 237 [56992094047] 1810890751 5 235 [] 1852903999 3 0 [14823231988] 1886566949 4 0 [] 1886908913 15 9683179 [30190542607,123660462522364] 1886912453 4 0 [120762396990] 1912276169 7 0 [] 1913088329 7 0 [] 1927077221 3 0 [] 1927333841 10 255 [30837341454] 1927427641 10 0 [] 1928185481 7 302696656357 [] 1942881163 12 41695 [62172197214] 1942888481 7 1239 []) (bundle14 1946520847 3 0 [] 1964229947 1 0 [] 1967667277 2 0 [15741338215] 1977341983 10 0 [] 1977730319 7 1773 [] 1978492297 4 0 [] 1979348933 13 28721381 [] 1980495871 11 8691569159129 [] 1980739429 3 0 [] 2012945833 5 25575 [] 2013302317 2 0 [] 2013686569 11 0 [16109492551,16496120373244] 2016634561 3 0 [] 2028288529 3 0 [])) (middle 2042610463 11 811746784617 [16733064912894] (bundle15 2029070761 3 0 [] 2029541407 4 231 [] 2029796383 2 0 [] 2030683003 3 6599 [] 2030764543 10 143945 [1039751446014] 2030829187 8 0 [16246633495] 2031882607 3 0 [16255060855] 2031896263 4 0 [] 2032152187 3 343 [] 2032514419 9 33374579 [] 2034853003 3 0 [] 2034992501 4 0 [] 2036974717 3 229 [] 2042479393 13 89833713 [] 2042609977 10 0 [16340879814]) (bundle14 2045513857 4 0 [] 2045520097 3 75881 [] 2045625097 8 0 [] 2045763583 15 6245 [268142324350974] 2045765923 7 0 [] 2046445507 3 0 [] 2046804187 11 0 [] 2046816223 20 591 [16767518498815] 2046820351 16 740049393 [67070209261567] 2047804321 1 975 [] 2050875583 9 0 [] 2050877473 1 0 [] 2051626207 4 0 [] 2051799053 6 7175848291 [])))) (middle 2154814561 1 0 [] (middle 2122200973 3 3957 [] (middle 2105182781 9 0 [] (bundle15 2053005667 4 0 [] 2053011937 2 0 [] 2054371741 2 0 [] 2054715643 5 0 [] 2054802241 3 0 [] 2063339281 9 8239171569 [264107427967] 2064462793 7 0 [] 2064951967 2 1907 [] 2079326563 10 1139 [] 2079453283 2 0 [] 2079833983 8 0 [] 2088750077 1 0 [] 2102232497 5 0 [] 2102234047 4 0 [] 2102846539 1 1147 []) (bundle14 2109302089 1 260687 [] 2111692489 4 0 [] 2112891511 14 908905202064933621 [] 2113048351 4 0 [16904386804] 2115695413 7 323 [] 2115709129 4 0 [] 2115709843 2 0 [] 2115743491 1 0 [] 2116001749 13 28997 [16928013991] 2116391119 8 0 [16931128948] 2116654579 2 0 [] 2118528431 12 237 [33896454895] 2118911387 7 5425349 [542441315070] 2119166033 9 11209932667 [])) (middle 2137651241 8 48963 [] (bundle15 2122201003 3 0 [] 2130434143 24 3850689 [] 2130476233 4 343 [] 2130702241 24 234467958152079292784347 [17873625864470524] 2132045791 6 637 [] 2132213089 15 583 [68230818844] 2132215579 11 31080679 [] 2132354419 10 31095 [] 2132527723 1 0 [] 2132544103 5 26079 [] 2132918383 3 0 [] 2133055249 11 24677 [273031071870,4368497149948] 2133323803 3 0 [] 2133327859 18 133448913 [17066622868,17476221820924] 2135774833 11 122924625379 []) (bundle14 2137665961 2 0 [] 2139133771 9 14099279427 [273809122684] 2139312607 11 0 [273832013694,4381312219135] 2139660427 10 174803 [] 2139973621 4 61917 [] 2147074051 11 29791201313099 [17176592407] 2147205121 14 30950133 [1099369021950] 2147477503 33 1022516349927 [281474171273214] 2147483647 28 43097 [] 2151511307 1 0 [] 2152717643 2 0 [] 2153380657 6 479 [] 2153768929 5 1252128603 [] 2154814531 10 591 [17238516244]))) (middle 2462158271 3 0 [] (middle 2269055893 1 0 [] (bundle15 2155585633 1 0 [] 2155600897 10 0 [17244807174] 2155960789 1 0 [] 2156247943 10 0 [] 2157204703 9 0 [] 2168438107 2 0 [17347504854] 2208521137 1 0 [] 2212666009 4 0 [17701328070] 2212705441 1 0 [17701643527] 2212937929 3 0 [70814013724] 2229683527 9 221391 [] 2230132249 5 3821 [] 2252064337 3 0 [] 2269049527 9 0 [4647013431294] 2269055863 4 0 [72609787615]) (bundle14 2300713783 2 0 [] 2303930059 2 0 [] 2321649151 11 8144253 [18573193207,74292772828] 2322060511 12 2198509962967753 [] 2322067123 3 0 [] 2322071509 9 94948714439 [18576572071] 2324476543 4 241 [] 2325168283 2 0 [] 2325871777 7 0 [18606974214] 2343206869 8 34724863 [] 2344597489 3 1239 [18756779910] 2357374613 8 28629 [] 2396877331 1 0 [] 2461542943 4 0 [])) (middle 2525087743 10 0 [] (bundle15 2462182337 3 0 [39394917390] 2462306353 2 0 [] 2480130827 7 5117 [634913491710] 2481247177 9 0 [317599638655] 2481693811 6 0 [19853550484] 2496131689 2 0 [] 2497366681 11 5718647 [] 2501433283 4 0 [] 2502099403 4 591 [] 2502758647 3 0 [] 2515272719 7 124405 [] 2517069727 1 0 [] 2520841489 3 31147349 [] 2521253257 6 193117 [] 2521749973 2 0 []) (bundle14 2538073367 3 355 [] 2538078161 1 0 [] 2540708953 1 0 [] 2541463007 2 25811 [] 2541603769 3 341829 [20332830151] 2541925147 8 2627 [325366418814] 2542518169 5 0 [] 2542695181 3 0 [20341561444] 2558882299 1 0 [] 2561179601 8 455 [] 2562406873 9 0 [1311952318975] 2562699581 5 0 [41003193295] 2562719743 9 1097 [1312112508415] 2565372961 4 0 [82091934751])))))
set_option maxRecDepth 8192 in
theorem t36ok : t36.valid = true := by decide +kernel
def t37 : RowTree := (middle 3153731551 15 186380329992995311 [100919409630,6458842216447,103341475463164] (middle 2839413553 3 2919 [] (middle 2644417123 1 0 [] (middle 2611775447 1 0 [] (bundle15 2581943281 10 5347 [] 2583263461 13 11719768501741 [] 2583266803 9 0 [] 2583432961 12 3889501 [] 2583446143 11 235 [] 2583589273 2 0 [] 2587075699 4 95065 [] 2588404919 3 0 [] 2589984209 6 29693 [] 2603024341 7 2529 [333187115644] 2603293901 1 0 [] 2603594153 9 341 [166630025791] 2603606759 9 1026509 [166630832575] 2604795337 9 0 [] 2611465159 4 0 [83566885084]) (bundle14 2611791491 1 0 [] 2615849659 10 92383 [334828756351] 2624262841 16 0 [21497961193468] 2624434633 7 0 [] 2624578219 17 473711041 [1376034865283068] 2625448393 13 0 [1344229577214,21507673235455] 2630070559 4 0 [] 2630070607 2 5241 [] 2630835719 8 1507 [] 2634017731 8 74995959 [] 2635487329 2 0 [] 2635615891 10 8143792976207 [] 2638900351 8 1659 [1351116979710] 2638972709 9 0 [])) (middle 2748824149 10 0 [21990593188,351849491070] (bundle15 2646585001 12 41897591 [338762880127] 2650204321 3 0 [] 2650314673 8 743 [] 2650779193 14 231 [] 2650799071 11 109267 [21715345989628] 2656196213 7 0 [42499139404,169996557630] 2659753981 8 5423611 [] 2661281137 3 0 [] 2680679431 7 1865498853 [85781741790] 2726672269 9 13911373 [21813378151] 2727349003 1 0 [] 2727354337 6 63173 [349101355135] 2728429411 3 0 [] 2744757811 9 3161872047455208195955 [] 2748324769 8 14437843 []) (bundle14 2748824191 18 224753336551 [351849496444] 2749579453 6 341 [] 2749763803 7 383 [1407879067135] 2749909633 11 3067 [87997108254] 2750076481 7 20431213 [22000611847] 2750262793 1 0 [] 2750406979 5 0 [22003255830,352052093308] 2750409301 4 763 [] 2772611041 1 0 [] 2792336473 1 0 [] 2792684149 7 331682104842011769 [] 2813960713 1 0 [] 2814377621 6 0 [] 2839408723 3 0 []))) (middle 3033064213 8 0 [] (middle 2864986363 7 0 [] (bundle15 2840582113 1 0 [] 2842263331 1 0 [] 2844223801 2 0 [] 2844259483 2 0 [] 2844261901 2 613 [] 2844263239 1 0 [] 2848077781 8 2053139031 [] 2861251201 9 3657 [366240153727] 2862407167 8 0 [366388117374] 2862612469 7 373 [91603599007] 2862770881 8 222325 [366434672767] 2862807331 3 0 [] 2862825937 2 0 [] 2863131307 6 16044643 [] 2863132543 14 0 [1465923862015]) (bundle14 2865610207 4 0 [] 2866632691 5 355 [] 2866659199 11 8077187075791 [91733094367] 2884788163 16 30952697 [] 2885151361 20 572377464248642559138579165 [] 2885156863 19 2529 [1477200313854] 2885659093 12 3449 [] 2929720831 14 265494779026458715 [1500017065468] 3000033961 3 27731 [] 3006261329 1 0 [] 3028618657 2 80127 [] 3029911771 3 241 [] 3030530641 10 3451 [] 3032892629 2 0 [])) (middle 3107448851 1 0 [] (bundle15 3033064387 2 0 [24264515094] 3033284083 1 0 [] 3052468721 10 7117 [] 3053753761 7 0 [24430030084,97720120351] 3053767813 6 0 [] 3053855261 11 60485 [] 3054022541 6 237 [] 3054239171 9 0 [] 3055020349 10 60995 [] 3055396081 2 0 [24443168647] 3058456003 2 0 [] 3058456969 1 601 [] 3063260341 1 0 [24506082727] 3084964427 7 389191 [] 3085029851 1 0 []) (bundle14 3108448297 1 91485 [] 3108454147 7 1271 [] 3108454159 5 0 [24867633271] 3108836431 6 6070390109 [] 3128902001 6 2919 [] 3129075149 7 0 [] 3129469103 4 1477 [] 3131364143 1 0 [] 3133321243 3 0 [100266279775] 3148995547 4 0 [] 3149392009 5 0 [25195136068] 3149897521 2 4813 [] 3153539071 9 1013149901 [100913250268] 3153719551 13 2133312679494375 [])))) (middle 3415709977 10 8304214365 [] (middle 3288417481 2 0 [] (middle 3204439087 16 122675567620940761 [] (bundle15 3154092497 10 0 [3229790716927] 3154092541 15 574828400595583740460375 [100930961310,6459581523967] 3154110403 9 32601 [1614904526334] 3158443249 1 0 [] 3163269631 7 175171 [404898512767] 3179017201 2 255 [] 3179389247 6 2139 [50870227948] 3179401207 20 20202203 [104182618750975] 3181648867 7 27773 [] 3182692039 1 0 [] 3184091167 9 1025619967 [] 3184226677 4 763 [] 3185590657 10 110715 [] 3188008603 3 0 [102016275295] 3188970991 4 0 [25511767927]) (bundle14 3204441953 10 365 [13125394239487] 3208504801 9 26065 [] 3208756741 15 77055 [105144540889087] 3209160727 11 591 [] 3209166847 21 95299879509 [25673334775,410773356414] 3209296267 17 1239 [] 3209681953 15 43467 [102709822495] 3210135427 12 0 [] 3210739711 14 5391593 [102743670750,410974683007] 3220545541 5 0 [412229829247] 3266444191 3 648923 [] 3268139899 2 0 [] 3287101567 8 255 [420749000575] 3288416353 4 467 [])) (middle 3332249209 6 146169 [26657993668] (bundle15 3292151041 10 0 [] 3292413127 6 733 [] 3293331361 12 0 [421546414207,1686185656830] 3294101443 9 341 [] 3296423257 1 0 [] 3300097921 9 0 [] 3308130653 3 0 [] 3318843151 16 49463745 [] 3319260997 4 0 [] 3324379123 7 0 [106380131935] 3325673881 9 30545 [26605391047,425686256767] 3326056903 15 0 [] 3326057683 2 0 [] 3326076337 8 0 [26608610695,425737771134] 3326082643 2 0 []) (bundle14 3350815117 7 329 [] 3351911323 4 229209 [] 3352926733 10 0 [] 3362200867 2 0 [] 3376776013 2 0 [] 3379331071 12 0 [108138594268,432554377087] 3387818683 1 0 [] 3393079819 3 0 [] 3393086497 6 6442336599 [] 3405182083 6 0 [] 3410526377 2 0 [] 3414461761 14 24943 [] 3414491491 3 633 [] 3414695747 8 241 [54635131948]))) (middle 3489654271 17 62633746142117178327 [446675746687,28587247788028,1829583858434044] (middle 3455409313 13 637 [28306713092094] (bundle15 3415713901 7 0 [] 3416124359 3 0 [] 3416126051 3 0 [] 3416127871 9 89538891 [] 3416745643 1 0 [] 3416746169 3 0 [] 3416749453 7 0 [1749375719934] 3424818881 1 0 [] 3428908927 7 6225 [438900342655] 3441583489 1 0 [27532667908] 3441585011 6 505104487 [] 3443023489 4 1901 [110176751644] 3443566549 2 0 [] 3451885033 15 383 [452445475045375] 3451979203 1 0 []) (bundle14 3455457283 8 0 [] 3455473561 8 387563 [442300615804] 3456079201 11 7422529 [] 3461191897 1 0 [] 3461339473 8 0 [110762863135] 3464131273 4 0 [] 3469330561 7 125771 [444074311807] 3469437889 2 349 [] 3472990921 2 0 [27783927364] 3478175053 7 0 [] 3485621449 1 349 [] 3487133059 6 359 [] 3489633463 12 0 [] 3489634303 17 502246080349 [])) (middle 3556376533 11 2403 [113804049055] (bundle15 3497964641 7 1901 [] 3499894921 6 0 [447986549884] 3500544559 2 0 [] 3500544601 7 0 [] 3500631751 3 603 [] 3500632063 12 0 [] 3503753821 6 404702691 [] 3503753863 8 0 [] 3505355041 3 634475 [28042840327] 3526588927 16 0 [] 3526782967 7 26865 [] 3526787029 11 129024879 [] 3527751949 8 582385 [] 3527946871 8 2127 [] 3533539729 6 1139 [452293085310]) (bundle14 3560930767 1 0 [28487446135] 3561481591 2 0 [] 3562002481 7 1773 [28496019847] 3562011253 3 3963 [] 3601510279 6 778152001 [115248328927] 3602169469 6 0 [] 3703631531 1 0 [] 3733454729 7 0 [] 3738707153 3 0 [59819314444] 3738714583 1 0 [] 3768338941 8 4187147619 [] 3769308157 8 0 [30154465255] 3773817413 2 0 [] 3824552041 6 341 [])))))
set_option maxRecDepth 8192 in
theorem t37ok : t37.valid = true := by decide +kernel
def t35 : RowTree := middle 2579025223 6 0 [] t36 t37
theorem t35ok : t35.valid = true := validNode (by decide +kernel) t36ok t37ok
def t39 : RowTree := (middle 4433695561 2 0 [35469564487] (middle 4228877623 1 0 [] (middle 4091038243 7 0 [130913223774] (middle 4027373137 13 355 [] (bundle15 3854860241 7 0 [] 3887538097 7 0 [] 3893051431 8 2020656509 [] 3893361137 10 3833 [] 3923707591 9 109177 [] 3925991767 10 4041 [] 3928482491 10 7422311 [1005691517694] 3935123683 7 0 [] 3935856493 13 0 [125947407775] 3954708577 4 0 [] 3959392709 4 0 [] 3960951217 1 0 [] 4003731223 1 0 [] 4026446023 6 0 [128846272735] 4026974443 4 146887 []) (bundle15 4058101459 2 0 [] 4058315119 3 371 [] 4059414193 4 3397 [] 4059414823 10 0 [129901274335] 4059577351 13 973 [] 4060915363 4 0 [] 4061140087 7 0 [] 4061651389 9 15902179864348443215 [2079565511164] 4061658373 9 0 [] 4061659009 20 160455 [] 4084475713 7 2119 [] 4084987903 14 0 [33464220901375] 4090766377 9 715 [523618096254] 4090773793 7 0 [2094476182014] 4090777987 4 0 [])) (middle 4156023049 10 12867748075 [33248184390] (bundle15 4091543551 9 767217 [523717574524] 4093132801 10 2896295771 [] 4093140991 8 63627512289 [] 4093478401 13 844749 [32747827207,8383443765247] 4093609411 14 402605633421964162298597 [32748875284] 4095724543 9 0 [] 4101754907 2 0 [65628078508] 4103035087 1 0 [] 4103388931 7 32689357 [] 4104859163 1 0 [] 4104968353 5 0 [] 4106010217 2 0 [] 4109830063 2 0 [] 4126679071 9 0 [132053730271,528214921087] 4126683103 11 0 []) (bundle14 4156522561 5 237 [133008721948] 4158645193 18 7584345 [] 4159168771 18 1913 [133093400668,2129494410751] 4159689091 9 9910763749 [532440203644] 4159700983 15 366391439333 [] 4177508023 3 0 [] 4200802687 8 0 [537702743935] 4204463537 5 1619 [] 4205226667 7 229 [] 4205230087 13 0 [33641840695,8612311218175] 4210400857 2 879 [] 4223711689 2 0 [33789693511] 4225204231 9 66797909 [] 4225861897 8 8110547 []))) (middle 4278262081 3 229 [] (middle 4260632449 9 15128228722202695 [] (bundle15 4229086321 13 11529039791833 [8661168785407,34644675141631] 4230109363 2 0 [] 4231228681 7 159607 [33849829447,2166389084668] 4231418893 1 0 [] 4232003497 8 0 [] 4232481247 6 0 [] 4232782237 10 3265 [] 4233194401 2 0 [] 4233322369 2 26747 [] 4233322483 7 3059 [] 4237568641 10 145407 [8678540576767] 4237810601 8 0 [1084879513855] 4237820753 7 36750789 [] 4238967211 2 0 [] 4258853113 3 406493 []) (bundle14 4260888607 11 12502645 [] 4261379209 18 71297373777547557022771527 [34091033671,34909218480127] 4261412863 26 270401 [] 4262174209 3 0 [] 4264919269 3 5831 [] 4266622879 6 6111715 [] 4266623191 11 3197 [546127768444,8738044295167] 4266643537 9 0 [] 4266647593 3 0 [] 4266655717 9 1038148693 [] 4271544163 8 255 [] 4272320341 4 4555 [] 4272336769 1 4329 [] 4276497289 1 0 [34211978311])) (middle 4311744511 10 453 [551903297404] (bundle15 4278621847 8 0 [] 4278622507 9 453 [] 4279942651 14 16433789 [] 4294434817 16 525486951 [] 4302234347 1 0 [] 4305195007 10 57904454469 [] 4305427073 1 0 [] 4305969131 1 0 [] 4307516317 2 0 [34460130534] 4309629061 5 10085235701 [] 4310163427 3 0 [] 4310683603 1 0 [] 4311201793 9 0 [] 4311528961 5 239866306282069 [] 4311736031 8 229 []) (bundle14 4311949183 8 763 [] 4311965653 4 322409 [] 4336374677 2 341 [] 4411734253 8 1015 [] 4412001337 2 57593 [] 4418513377 1 0 [] 4425283123 1 0 [] 4425308989 3 0 [35402471908,141609887644] 4425357799 6 0 [35402862388] 4425414187 8 597 [] 4426099969 2 0 [] 4426427851 6 0 [35411422807] 4426427911 9 42910762385773 [] 4433695513 2 0 [])))) (middle 5045092291 9 258505 [645771813244] (middle 4912526303 2 0 [] (middle 4643298301 17 782658903 [9509474920447,38037899681791] (bundle15 4433700937 1 0 [] 4433701051 2 0 [35469608407] 4460127829 9 0 [] 4466020183 3 27111 [] 4538099059 9 1907 [] 4538175667 2 0 [] 4540143163 2 0 [] 4601426743 4 0 [147245655774] 4602264481 9 7955858525 [589089853567] 4607020153 1 0 [] 4637641291 2 0 [] 4638471619 5 879 [] 4642732519 1 0 [] 4643223979 6 235 [] 4643298271 8 359287 [2377368714748]) (bundle14 4643568001 15 113521 [2377506816508] 4644143017 12 406209 [] 4649801089 1 0 [] 4650923989 8 1162106716737 [] 4651746931 8 3025 [] 4651748887 8 601 [] 4687799401 13 55790567257 [] 4687802089 14 97982792159 [37502416708] 4689195751 6 237 [] 4689231829 8 329 [37513854631] 4689231871 9 59475 [] 4746370211 6 1239 [] 4793754601 1 869 [] 4875046927 3 449 [])) (middle 4963387577 1 0 [] (bundle15 4912549333 7 691854157 [] 4920935113 1 0 [] 4920936961 1 0 [] 4921510477 3 229 [] 4923713761 1 0 [] 4953539623 1 0 [] 4959658691 8 867 [] 4960256197 5 1525 [] 4960256407 7 225999 [39682051255] 4960257523 2 0 [] 4960331543 2 0 [79365304684] 4962207407 6 16343884789 [] 4963139393 8 613 [] 4963384579 1 0 [] 4963387013 1 0 []) (bundle14 4963387621 6 0 [39707100967] 4964029687 7 5501 [] 4994859007 7 0 [] 5000283721 3 0 [160009079068] 5000301793 2 0 [] 5002675273 1 0 [] 5003116483 13 0 [2561595639295,40985530228734] 5003116543 20 556361 [] 5010710959 1 0 [] 5014992167 1 0 [] 5030541839 1 0 [] 5042694583 1 0 [] 5045053861 7 90701 [] 5045091721 1 0 []))) (middle 5182035511 7 5853 [2653202181628] (middle 5125439441 11 0 [82007031055] (bundle15 5050165297 9 0 [] 5050165303 8 0 [2585684635135] 5063352397 7 633 [] 5063931679 1 0 [40511453428] 5070156031 6 0 [] 5083568081 8 48893 [1301393428734] 5083850809 9 0 [40670806468,10411726456828] 5083853311 7 1913 [] 5085390349 3 0 [] 5099583001 1 0 [] 5124805633 2 0 [] 5124808889 8 0 [5247804302335] 5124943531 1 0 [] 5125429711 5 715 [] 5125432831 10 719368145 []) (bundle14 5126524411 1 24809 [] 5130745297 5 731 [] 5139492499 3 241 [] 5139499627 3 0 [] 5141547883 1 0 [] 5158043041 8 31248859 [] 5163926113 9 129137 [] 5164122433 2 0 [] 5166526963 18 5425607 [677187022094334] 5166533593 8 0 [165329074974] 5174154739 6 0 [] 5177697713 1 0 [] 5178768743 1 0 [] 5179966009 9 0 [663035649151,2652142596607])) (middle 5259218257 1 0 [] (bundle15 5206274753 4 0 [] 5206562959 7 3852911 [2665760235004] 5207902081 10 737 [] 5210203321 5 41843 [] 5222930239 2 0 [] 5226718267 2 373 [] 5226758143 7 4271975137 [] 5231704091 3 0 [] 5248248553 6 127083 [] 5248523179 11 1755 [671810966908,42995901882367] 5248876543 9 0 [2687424790015] 5250627583 6 2255 [] 5251097473 3 1259 [] 5251258279 10 1097 [] 5251258591 8 0 [672161099647]) (bundle14 5260181503 8 0 [] 5266982179 10 470365 [674173718911] 5267081059 2 763 [] 5268004219 3 2078433907 [] 5301065857 6 0 [] 5301559729 4 0 [] 5301590143 8 27107 [] 5316233683 1 0 [] 5318533937 8 5449234549599347 [85096542990] 5319490171 1 0 [] 5321615617 2 0 [42572924935] 5361353749 7 390133 [2745013119484] 5367771169 1 0 [] 5446669849 7 47926649 [2788694962687])))))
set_option maxRecDepth 8192 in
theorem t39ok : t39.valid = true := by decide +kernel
def t40 : RowTree := (middle 6651347707 9 0 [] (middle 6104938009 10 41069 [] (middle 5725653691 5 1052655845 [] (middle 5628744703 8 1867 [] (bundle15 5456862721 6 1210084435 [] 5456862847 8 0 [] 5461404331 2 0 [43691234647] 5488535179 6 92025 [] 5497648297 8 0 [43981186374] 5497989589 2 7255 [] 5498823223 10 13910613 [] 5499830143 12 192879 [] 5500152961 6 3023 [] 5500818559 7 3416309197 [176026193887] 5541028489 8 2021 [44328227911] 5544222973 10 637 [] 5584781213 7 5359 [1429703990524] 5585368351 9 27093 [] 5587872769 11 5481 []) (bundle14 5628755231 1 0 [] 5668716187 4 0 [] 5675922841 7 0 [726518123644,2906072494590] 5684210377 1 0 [45473683015] 5687396677 5 63353 [] 5688472621 13 445516628205 [] 5688522151 5 75383127 [] 5696315221 1 0 [45570521764] 5723516419 9 6666940271 [2930440406524,11721761626110] 5724534271 2 0 [] 5725227007 14 331 [11725264910334] 5725566337 8 0 [732872491135] 5725569067 2 0 [] 5725574401 7 195533 [45804595204])) (middle 6016491017 1 0 [] (bundle15 5726257153 6 0 [] 5727582361 1 0 [] 5729985241 8 467 [] 5729987731 7 27107 [2933753718271] 5729987743 18 2355130877 [] 5732586889 4 0 [45860695108] 5732586967 13 3785211 [] 5733314899 6 1217 [] 5733318643 2 0 [] 5769603841 18 25327 [47264594665471] 5769609343 14 0 [] 5770297219 17 1256431267905 [] 5782883167 1 0 [] 5788270513 1 0 [] 6012522611 1 0 []) (bundle14 6057237187 8 25085 [] 6057263857 2 423251 [] 6057627839 3 0 [] 6057634537 1 0 [48461076295] 6060733507 9 691883257 [] 6060756931 7 19944005 [48486055447] 6061059887 8 0 [387907832764,6206525324284] 6061065809 8 4453 [] 6063914009 1 0 [] 6065790211 1 0 [48526321684] 6066125297 13 404308209 [388232019007] 6067563049 2 0 [] 6104893967 6 5594826973 [] 6104931967 10 0 []))) (middle 6368453227 13 416894915 [208681475342335] (middle 6258932237 9 4165 [100142915788] (bundle15 6107672231 5 879 [] 6107698871 7 365 [] 6108479297 10 0 [] 6108782851 13 419234745245022308484821 [] 6108790783 9 0 [] 6110034871 2 0 [] 6110084641 5 2641 [] 6113433577 6 0 [782519497854] 6113436943 7 757 [3130079714815] 6116354161 1 0 [48930833287] 6117335137 1 0 [] 6117335557 5 0 [] 6120245377 5 14912889935 [] 6216890587 2 0 [] 6258180143 8 32883071 []) (bundle14 6260360929 6 349 [801326198908] 6298778011 13 0 [206398357864447] 6307454977 3 0 [50459639814] 6326208577 7 27585 [] 6326552497 1 355 [] 6326582831 1 0 [] 6358026211 17 34126024724996293018960243 [203456838751,3255309420031] 6358026527 5 329 [] 6358778303 5 0 [] 6364105273 6 0 [] 6364107763 3 7409 [] 6364414547 8 1011 [] 6364459327 15 0 [13034412701695] 6367605121 6 0 [815053455487])) (middle 6580157413 2 0 [] (bundle15 6407722817 1 0 [] 6408845897 7 613 [] 6416617891 6 13910251 [] 6417544087 12 891 [821445643134,13143130290174] 6417797167 9 278131 [] 6417809407 12 5390659 [] 6418315333 10 255 [] 6418333183 17 0 [] 6418333693 16 0 [3286186850815] 6418589473 12 0 [] 6420172567 13 1575006417 [] 6420658807 7 731 [] 6421299361 6 146267 [51370394884] 6440329381 2 26443 [] 6440345761 10 3198313305 [824364257407]) (bundle14 6580206793 8 0 [210566617374] 6583893409 8 1073365447 [] 6587690113 9 0 [] 6587960833 4 0 [] 6588189721 1 343 [] 6600195979 7 1786276806495955436005 [] 6637686289 9 1740436972925 [212405961247] 6638352937 2 97109 [] 6638483521 2 0 [] 6638515663 7 383 [] 6638526463 13 0 [] 6644760673 1 0 [] 6644760961 2 0 [] 6648758233 5 0 [])))) (middle 7052704921 1 0 [] (middle 6857765791 1 73855 [] (middle 6731943733 8 60143 [] (bundle15 6651347761 10 7781 [13621960214527] 6652115353 1 0 [] 6652147099 16 534798703 [3405899314684,871910224560127] 6652152673 17 11842574471915 [212868885534] 6652165273 3 1145 [] 6652166083 9 235 [212869314654] 6664490491 4 0 [53315923924] 6664498417 5 3919102301 [] 6701630107 3 0 [] 6704671003 7 2911 [] 6711837409 12 5818471 [] 6721734157 1 0 [] 6722113921 4 229 [] 6722602069 1 0 [] 6722933341 1 0 []) (bundle14 6733156333 1 0 [] 6753539143 3 0 [] 6775869781 9 12566759 [] 6786173269 3 2015 [] 6831044629 6 1513832927 [] 6831429403 3 0 [] 6831432661 1 0 [] 6832242749 6 0 [] 6832253311 2 0 [] 6832255153 9 0 [218632164895] 6832260643 6 0 [] 6833042323 6 235 [] 6833491243 1 0 [] 6833498893 9 0 [])) (middle 6937282441 1 365 [] (bundle15 6858198247 5 0 [] 6872768239 2 0 [] 6877005781 2 365 [] 6877005811 3 0 [] 6886444003 2 0 [] 6886646983 1 0 [] 6894439099 9 1405 [220622051167] 6910805443 17 6086349 [221145774174,3538332386814] 6911359327 8 0 [] 6911675521 9 866239875622009442944327 [] 6912160153 12 241 [] 6920634241 4 6275521 [] 6921843793 1 0 [] 6923910967 6 308289 [] 6924741421 6 127843 []) (bundle14 6941278643 8 35083920648045 [] 6945974377 1 0 [55567795014] 6956320381 1 0 [] 6975072673 9 114147 [] 6975114247 6 173139 [] 6978463231 11 24461189071993 [893243293564] 6979268491 19 9886541 [55834147927,893346366844] 6997189063 8 0 [] 6999818113 5 0 [] 7001242069 13 277222642947298636708163 [56009936548] 7001253799 3 0 [] 7001254111 17 143582509758628095 [896160526204] 7001263189 4 0 [] 7051890889 15 1492994943 [57769090162687]))) (middle 7860062893 1 0 [] (middle 7652520401 3 235 [] (bundle15 7053172309 5 7875 [902806055548] 7055490439 9 1493584238760005 [] 7056392149 9 0 [225804548767] 7056392191 20 122311394809 [] 7067074639 1 0 [56536597110] 7124004919 3 26969 [] 7124004961 6 603 [] 7464234793 1 0 [] 7465595573 2 0 [] 7468674167 6 4065 [1911980586748] 7487312813 8 4075 [479188020028] 7538616313 10 0 [] 7547635651 8 0 [] 7649052647 8 42215 [] 7649104817 1 0 []) (bundle14 7708306381 4 0 [] 7709281361 10 5217 [] 7711815131 5 3917 [] 7712786057 5 0 [] 7712800721 5 0 [] 7725858691 6 1210302317 [] 7725881551 6 0 [] 7771532161 1 0 [62172257287] 7771534663 7 0 [] 7773652693 6 46057 [] 7776369187 1 0 [] 7847525353 6 0 [] 7851025921 3 272459 [] 7856979967 7 0 [])) (middle 8116635559 7 27845 [] (bundle15 7864038673 3 0 [] 7870272481 9 0 [62962179844] 7871763811 5 5441 [] 7910094217 1 0 [] 7910094847 9 57685 [16199874246655] 7918830847 9 591 [] 7921983409 4 224843 [] 8053194841 6 0 [64425558727] 8055476899 1 0 [] 8066548243 5 0 [] 8066998531 1 0 [] 8106610279 10 20754503630147315 [] 8112788401 13 96064285145 [1038436915327] 8114629087 19 108614391 [] 8115610039 1 179701 []) (bundle14 8117762551 7 3674030533 [1039073606527] 8118620161 25 336105896308402291 [] 8123301889 2 255359 [] 8139969961 3 0 [] 8142662531 4 0 [] 8144753347 6 485 [1042528428414] 8168935843 8 12018821065 [] 8169964321 5 0 [] 8170488121 10 26216985381203 [1045822479487] 8170488607 10 0 [] 8181048163 8 485 [] 8181517147 14 0 [] 8182546303 19 0 [] 8182547209 10 4225805771 [])))))
set_option maxRecDepth 8192 in
theorem t40ok : t40.valid = true := by decide +kernel
def t38 : RowTree := middle 5453344537 7 0 [] t39 t40
theorem t38ok : t38.valid = true := validNode (by decide +kernel) t39ok t40ok
def t34 : RowTree := middle 3826176611 2 0 [] t35 t38
theorem t34ok : t34.valid = true := validNode (by decide +kernel) t35ok t38ok
def t43 : RowTree := (middle 10327839043 6 0 [] (middle 8619282817 1 0 [68954262534] (middle 8474113723 6 0 [271171639134] (middle 8258308123 8 0 [4228253758975] (bundle15 8185765891 8 3367389 [] 8185988641 8 6629 [1047806546047] 8187218821 6 92822069349 [] 8187265783 11 9651835 [] 8203509767 9 343 [] 8206777793 9 1500161389 [] 8206777801 8 211037 [4201870234108] 8207190709 4 1477 [] 8209718401 1 0 [] 8217855523 1 0 [] 8219246527 8 6783 [] 8219262719 2 0 [] 8248160161 9 0 [] 8252358781 1 145371 [] 8253357127 5 597 []) (bundle15 8312038171 9 16632263 [265985221471] 8317329793 11 0 [68135565664254] 8317330051 8 0 [] 8318329609 5 0 [] 8321304577 9 0 [] 8410452223 8 0 [269134471134] 8410453291 2 0 [] 8410460173 10 0 [4306155608574] 8420807707 5 142941 [] 8447885209 1 0 [] 8451009409 13 109911 [] 8451567937 2 0 [] 8457753583 1 0 [] 8462457361 7 0 [] 8466281569 6 0 [1083684040828])) (middle 8544673411 2 191225 [] (bundle15 8476621691 6 0 [135625947054] 8476677367 9 3450235 [] 8518762393 3 0 [] 8521843207 3 0 [] 8522758417 13 5296629 [] 8522760577 13 4158671 [] 8522760703 18 449 [] 8524774969 2 0 [] 8526621739 7 3662685 [68212973910,4365630330367] 8528829829 11 201813812698979 [] 8529903499 14 0 [1091827647868,17469242365950,69876969463804] 8529903511 14 3681286545588721 [17469242390527] 8533295173 4 0 [] 8533311487 17 255 [68266491894,279619550806015] 8543121217 17 0 [4479055936618495]) (bundle14 8553486341 5 0 [] 8555002321 4 28511 [273760074271] 8555104493 1 0 [] 8556544687 6 0 [1095237719935] 8557250389 8 0 [4381312199164] 8557250431 15 1025115 [68458003444,280403982123004] 8561406169 7 6721504404291 [] 8561406253 8 0 [] 8588345347 9 583 [] 8588861443 15 343 [] 8588877823 18 30307 [] 8615032621 1 0 [] 8615100337 17 15745389 [] 8619282787 2 0 []))) (middle 9378445297 8 0 [] (middle 9204537301 7 16728665 [] (bundle15 8620318633 8 254317 [] 8621909759 9 0 [551802224574,8828835593215] 8623420919 8 0 [] 8623896949 8 2103517687 [] 8624991901 7 24955 [] 8627295223 8 0 [] 8654225623 6 0 [] 8664186313 5 0 [] 8672749307 5 2627 [] 8833519627 5 303695 [] 8850566119 4 3025 [] 8850715597 6 27231 [1132891596415] 8925690121 2 0 [] 9080278393 6 30923 [] 9204536521 6 343 [294545168670]) (bundle14 9213348223 17 239210840571 [] 9215022463 4 0 [] 9215677657 7 0 [] 9275323009 25 6279643 [] 9284898229 4 2387 [] 9287139097 1 255 [] 9288242143 16 2781 [1217428474167294] 9299602051 3 751 [] 9305176063 12 837 [4764250144254] 9368343043 4 30545 [] 9375590611 7 22821017717850695 [] 9375604177 11 9852507 [] 9376688269 8 47567 [] 9377283019 7 114673 [300073056607])) (middle 10021421791 10 12508867 [5130967956988] (bundle15 9378463657 9 0 [1200443348094] 9825092111 1 0 [] 9843014623 6 0 [] 9845339989 5 0 [78762719910] 9846931037 1 0 [] 9848729921 3 0 [] 9849224083 8 5292387 [] 9849231127 2 0 [78793849014] 9920506693 10 0 [] 9920512381 7 0 [5079302339068] 9920523449 8 0 [10158616011775] 9926775107 2 331 [] 9928059391 6 591 [1270791602044] 9963757411 5 0 [79710059287] 10004812801 1 0 []) (bundle14 10090182811 5 1913 [] 10100330623 11 2037 [82741908463614] 10126145723 1 0 [] 10165845979 12 878753204959605 [325307071327] 10165848727 4 343 [] 10167136183 14 0 [5205573725695] 10167701617 7 59873 [1301465806974] 10169544241 9 185169407031230719 [] 10169552431 6 324571 [] 10170716387 6 1605 [] 10198507399 1 0 [81588059188] 10229846383 1 0 [] 10250858813 8 0 [164013741007] 10283091977 5 0 [164529471630])))) (middle 11377031671 7 8307285 [] (middle 10544951533 6 0 [] (middle 10462582453 5 0 [] (bundle15 10328709121 2 0 [] 10333067251 6 0 [330658152028] 10333093783 10 0 [330659001055,5290544016894] 10348302847 11 731 [] 10352360741 1 0 [] 10363976767 13 12053865 [1326589026174] 10413378463 5 25209 [] 10414374893 9 7633 [166629998287,666519993151] 10414456831 6 3539 [] 10416324481 19 3429329492515327255069001 [] 10419174361 7 0 [5334617272828] 10420406329 6 627 [] 10429712683 4 0 [333750805854] 10451847907 7 0 [1337836532094] 10451864131 5 3963 []) (bundle14 10496463433 8 3067 [] 10496477083 7 913791 [] 10497798601 7 2911 [5374872883710] 10498260313 11 96329 [5375109280255] 10500952993 8 0 [5376487932415] 10502454271 7 209781 [5377256586750] 10503636727 1 1145 [] 10503716737 17 9652297 [] 10503716863 12 192887 [] 10520332909 1 0 [84162663270] 10520358817 7 0 [1346605928574] 10520358943 11 0 [336651486175,5386423778814] 10536011107 2 0 [] 10543259521 5 94163 [1349537218687])) (middle 10976410369 3 62437 [] (bundle15 10544958871 2 0 [84359670967] 10547301139 6 0 [337513636444] 10561996561 4 229 [] 10586402473 15 24774946389375 [5420238066175] 10603117087 12 449 [] 10624784851 6 0 [84998278804] 10639673857 1 0 [] 10821533983 1 0 [] 10890662623 2 0 [] 10893324601 7 3144764590441417 [] 10906729453 7 846273 [] 10909402249 3 0 [] 10913712031 14 5562611857098903832281 [89405128957948] 10921442419 2 1995 [] 10922789137 11 601 []) (bundle14 10977711961 9 1003 [] 10978404949 22 261719442005 [1405235833468] 10993305481 2 0 [] 10995939403 2 0 [] 10996023253 6 0 [351872744094] 10999660543 13 0 [351989137374] 11082056977 12 5617 [] 11083465387 5 0 [1418683569534] 11083469857 1 25209 [] 11083470721 1 27861 [] 11088438013 6 453 [] 11170736767 6 3815905 [] 11361850741 1 0 [] 11372890513 2 0 []))) (middle 12233526241 1 0 [] (middle 11576540947 1 2635 [] (bundle15 11448369661 6 0 [91586957284] 11449060351 11 27887 [] 11450433667 7 365 [] 11450451967 15 2858531153 [] 11450458111 12 4047 [5862634552828] 11451105241 6 0 [366435367708] 11451132673 5 0 [] 11459331637 1 0 [] 11459967979 7 3851645 [] 11459975449 9 737 [91679803591] 11462440831 10 9078861643 [] 11466604543 7 453869 [] 11539174663 10 0 [369253589214] 11539202179 15 6276205 [] 11540610727 10 0 []) (bundle14 11811066773 6 0 [] 11854247791 2 0 [] 12114485423 1 0 [] 12121482691 7 0 [96971861527,387887446108] 12121513793 1 0 [] 12121513861 8 58603 [] 12122119727 8 98043 [] 12209893313 10 917237 [3125732688127] 12216081973 3 0 [] 12216924023 9 24630490358345 [] 12216934337 2 0 [] 12226851547 6 2497 [] 12230675467 4 0 [] 12233449411 6 235 [])) (middle 12735340417 12 0 [] (bundle15 12516372097 6 0 [100130976775] 12516372223 6 483 [] 12517884031 9 341 [6409156623868,25636626495487] 12599664433 4 0 [] 12628743829 1 371 [] 12629473979 8 323 [] 12634498993 1 0 [] 12650764097 5 0 [] 12715276201 7 62063 [] 12716028797 9 0 [] 12717604831 15 1072456315257835 [] 12717621247 13 0 [101740969975] 12717629759 9 1759 [] 12717653887 13 0 [101741231094] 12728215513 5 0 []) (bundle14 12735582163 4 0 [] 12742619041 19 11319602346329 [101940952327] 12817695041 10 2397 [] 12833219401 2 190589 [] 12834039727 8 743 [] 12834300547 1 507 [] 12834316927 7 5818749 [] 12835082053 9 0 [410722625694,6571562011135] 12835389817 6 0 [] 12835582093 7 0 [] 12838663531 8 988726444048613 [] 12838666591 10 2001581796114673 [] 12841080001 1 0 [102728640004] 12842598721 6 6111561 [])))))
set_option maxRecDepth 8192 in
theorem t43ok : t43.valid = true := by decide +kernel
def t44 : RowTree := (middle 16503710071 3 323 [] (middle 14114348713 3 0 [451659158814] (middle 13666084603 6 2919 [] (middle 13304306119 13 3883349 [6811804732927] (bundle15 13057591741 7 15651715860991 [] 13072713763 6 0 [] 13160407423 6 1133 [] 13172935681 5 3451 [105383485447] 13176379339 6 16728293 [] 13185699169 1 46705 [] 13226550961 1 0 [105812407684] 13275383047 18 6275709 [106203064375,1699249030014] 13276209151 9 5393731 [106209673204] 13276574803 5 0 [] 13288509421 5 0 [1700929205887] 13295081683 2 0 [] 13297491181 2 343 [] 13297513087 7 0 [106380104694] 13302632083 6 583 []) (bundle14 13304330533 5 0 [] 13304330623 6 0 [425738579934] 13330665977 7 55471942487 [853162622527] 13401630931 8 6337 [] 13411706857 4 451151 [] 13445866639 1 0 [] 13448803399 1 6977 [] 13508765959 1 1605 [] 13517221159 2 0 [108137769270] 13550690749 1 0 [108405525988] 13551149047 1 0 [] 13642105649 8 0 [] 13658782987 6 973 [1748324222334] 13658789051 5 0 [])) (middle 13956833293 8 0 [] (bundle15 13666955521 1 5103 [] 13699384457 4 157143 [219190151310] 13750541333 4 0 [220008661324] 13766291029 1 235 [] 13772091857 7 0 [3525655515388] 13773293923 1 0 [] 13805955073 4 0 [] 13805963263 6 0 [] 13807621609 10 21888095549911 [1767375565948] 13821676801 16 8026007105 [110573414407,442293657631,28306794088444,452908705415164] 13823337859 12 467153 [28310195935231] 13842868243 5 0 [] 13845288571 2 0 [110762308564] 13847887849 7 330651641025020936557 [] 13849591681 14 507179126723 []) (bundle14 13956919807 10 235 [] 13958533459 19 169386557805 [446673070684] 13958536981 10 497088241 [] 13993694263 3 0 [447798216415] 13994375623 6 0 [447820019934] 13996231723 5 721 [] 13999973863 6 0 [] 14002484137 9 65216267231 [] 14002528213 1 0 [] 14103875329 9 0 [112831002631,451324010527,28884736673790] 14104548811 1 0 [] 14107040659 3 31561 [] 14112545641 1 0 [112900365127] 14112744007 7 0 []))) (middle 15841065859 7 63094310641 [] (middle 15095184869 4 451167 [] (bundle15 14134149199 1 231 [] 14136732331 7 0 [] 14136737749 2 29659 [] 14245456513 9 0 [] 14247938587 5 78201 [] 14247941941 3 88779045999 [] 14248023469 1 0 [] 14406061567 5 241 [] 14931163711 8 414303867 [] 14931175807 6 0 [119449406454] 14936176873 3 0 [] 14937348287 5 307783 [] 14954828533 2 0 [] 14973634861 4 54678405349 [] 15095181329 12 255 []) (bundle14 15095298149 1 0 [] 15298206767 1 0 [] 15418651081 4 0 [] 15419323511 1 0 [] 15425572067 4 0 [246809153071] 15451777199 8 12403071 [] 15543049303 9 241 [7958041243134] 15543061819 5 5424615 [] 15573308071 7 455 [498345858268] 15665495873 9 117424995 [] 15671754751 6 0 [501496152028] 15692915743 4 0 [] 15820842781 1 767 [] 15827619721 11 0 [2025935324287,129659860754428])) (middle 16371946051 4 4181 [130975568407] (bundle15 15843903697 2 0 [] 15845255191 5 31703 [] 15845915353 2 0 [] 16099719007 7 0 [] 16106389681 5 577 [] 16246603651 2 3183 [] 16260128767 8 0 [] 16337949601 7 891 [8365030195710] 16337956993 5 0 [] 16338015769 20 21096557724497 [33460256294911,8565825611497471] 16339913059 7 365 [] 16340879329 9 5887555 [] 16340961631 10 0 [] 16365078811 5 731 [] 16366174207 11 721 [130929393655]) (bundle14 16372540543 8 24671 [] 16374007297 6 0 [] 16374529663 15 789114321497 [] 16374560767 15 1510796359488213 [33535100450815] 16382897689 1 0 [] 16405619161 5 239455 [131244953284] 16406973521 8 0 [262511576335] 16407001267 8 29763 [] 16408128469 3 2789 [] 16417367299 1 0 [] 16417709821 5 0 [] 16437356443 4 163427 [] 16496202847 8 497 [] 16496328703 7 0 [])))) (middle 18593742721 1 0 [148749941764] (middle 17099316979 2 0 [] (middle 17042530303 13 0 [] (bundle15 16516615933 1 0 [] 16624123903 14 455 [] 16626188353 7 0 [532038027295,8512608436735] 16634350393 6 235 [] 16638673057 7 43487 [] 16710008617 4 0 [] 16803604969 7 211657 [] 16817854289 4 0 [1076342674495] 16820906539 5 2175 [] 16893645343 7 0 [] 16904339191 8 3416303691 [8655021665790] 16910661553 6 0 [] 16916352793 5 0 [541323289375] 16967304607 4 32377 [] 16977607741 2 0 []) (bundle14 17043546271 12 463259373 [] 17043685591 5 1659 [] 17053243477 7 0 [2182815165054] 17057627119 9 0 [] 17057704711 12 383 [136461637684,139736716992508] 17057724619 5 2552886261 [] 17059774693 9 0 [8734604642815] 17063215993 2 0 [] 17063428429 6 5423559 [] 17064441979 8 1783 [] 17066590333 4 0 [546130890655] 17086224161 2 0 [] 17086242307 9 89802861 [] 17089281493 1 0 [])) (middle 17674115113 1 0 [] (bundle15 17103897403 1 0 [] 17109999139 5 6083915351 [] 17114500861 10 2342550361 [136916006887,2190656110207] 17114511829 1 3545 [] 17176674313 15 0 [140711315972095] 17221740953 2 0 [275547855247] 17238508297 4 0 [] 17246846207 8 22725973 [4415192628988] 17249249791 7 0 [551975993308] 17249270431 12 0 [2207906615164,141306023370751] 17249983501 9 11373805633391 [35327966210047] 17251958233 2 0 [] 17254584961 10 65187296259433 [] 17347504339 2 0 [] 17674100329 3 0 [565571210524]) (bundle14 17701673131 7 715153515 [9063256643070] 17701678579 4 0 [] 17702011879 3 0 [141616095031] 17705711587 7 0 [] 17874417091 6 2615862873 [] 17874447967 6 0 [142995583735,2287929339774] 18409047529 5 308863 [147272380228] 18409072219 8 25063 [] 18426683263 4 0 [] 18426690943 3 0 [] 18428090017 5 60621 [] 18551656969 10 92077540219 [9498448368127] 18553992643 13 13844803 [] 18573193207 9 0 [148585545654]))) (middle 20197003093 6 0 [] (middle 19838987017 1 584057 [] (bundle15 18604610953 6 467 [] 18607007731 16 893773 [2438857717317631] 18610388611 4 189305 [] 18740113411 1 0 [149920907287] 18750036601 4 0 [150000292804] 18751158829 10 479 [] 18751222177 6 0 [] 18753486847 11 0 [38407141062655] 18753492979 1 0 [] 18756779353 5 0 [600216939295] 18756779869 2 721 [] 18756873781 5 0 [600219960991] 18983172329 4 106731 [] 19686048499 10 110838337 [40317027325950] 19698449173 3 0 []) (bundle14 19841043991 2 4051 [] 19841050099 1 226153 [] 19850085331 4 70735199 [] 19979283601 3 178917 [] 20008882759 7 975 [] 20012313493 2 0 [] 20012452609 12 0 [] 20012463673 4 0 [640398837535] 20019921793 5 0 [] 20042883841 7 130043 [] 20067871543 5 0 [] 20096594509 4 28511 [160772756070] 20118051601 3 241 [] 20180330917 6 142707 [])) (middle 20501699249 8 98039 [] (bundle15 20201996209 1 0 [161615969668] 20276123323 5 0 [] 20279945447 6 4815 [] 20328142759 6 0 [162625142068] 20328143071 6 1529044303694273 [] 20329351423 5 0 [] 20331814729 3 0 [] 20331826819 6 0 [2602473832831] 20332827649 6 33309651 [] 20341587841 2 485 [] 20362645711 5 0 [162901165684] 20499255283 7 631 [] 20501596037 7 720912987 [] 20501596601 4 0 [] 20501601523 7 0 []) (bundle14 20501757763 8 123001 [] 20506102237 4 0 [164048817895] 20557998011 4 0 [] 20566016399 5 757 [] 20632242223 7 0 [] 20696618881 12 96213 [165572951044] 20715069469 4 44501 [] 20719849937 2 343 [] 20828913473 9 0 [333262615564] 20831462401 5 1641 [2666427187324] 20838308971 4 0 [] 20840906623 10 1483883891 [] 20840972161 7 5819757 [] 20840972287 7 323 [])))))
set_option maxRecDepth 8192 in
theorem t44ok : t44.valid = true := by decide +kernel
def t42 : RowTree := middle 12882255877 6 1145 [] t43 t44
theorem t42ok : t42.valid = true := validNode (by decide +kernel) t43ok t44ok
def t46 : RowTree := (middle 27112443913 11 343 [867598205214] (middle 24264467027 6 485 [] (middle 21999277063 11 66308689 [] (middle 21094598881 3 321911 [] (bundle15 20925151447 5 45257 [] 20991645403 13 42953 [] 20993054281 6 1127212861529 [] 20993066113 4 0 [] 20994122623 16 0 [] 20995345993 6 0 [] 20995577179 7 929481 [167964617430] 21001865923 11 1310015995 [] 21004510081 7 0 [] 21004913863 13 5717 [672157243615] 21005034367 8 0 [168040274934] 21007273327 3 4201 [] 21040665691 7 359 [168325325527] 21068324863 5 0 [] 21069954403 6 0 []) (bundle14 21099962857 3 0 [] 21168969097 11 1117 [169351752774] 21172679377 11 1519 [169381435014] 21249569791 5 12304837 [] 21274135747 4 0 [] 21290249017 6 0 [170321992135] 21445307623 2 0 [] 21820228267 4 359 [] 21955423879 7 48193 [] 21958167193 8 0 [] 21988045441 3 0 [] 21988050943 8 113491 [] 21992041087 10 1117 [175936328695] 21992046463 7 4955 [])) (middle 22928717233 5 0 [] (bundle15 22003255789 3 0 [704104185244] 22166930647 4 2007 [] 22176868093 3 143971 [] 22194201133 1 0 [] 22338683593 2 0 [] 22358392789 9 467707 [2861874276988] 22358392831 6 0 [] 22515023861 1 0 [] 22703584147 5 6830296426873 [] 22736855569 6 453 [] 22896722941 8 857 [2930780536447] 22896739321 7 13639370605 [183173914564] 22902265303 8 231 [] 22904913931 5 0 [2931828983164] 22919950897 6 507 []) (bundle14 22930347829 3 733 [] 22933273591 7 0 [733864754908] 22933274311 3 76655 [733864777948] 23081073313 9 0 [] 23082543103 11 2149 [] 23085272701 11 14830584980457413179605 [] 23148842833 3 0 [740762970654] 23622320117 8 290919 [] 24049337857 4 0 [] 24242934211 7 1019279226519935 [193943473687] 24242965321 6 41455 [3103099561084] 24242965381 7 603 [] 24255709063 4 637 [] 24262751449 6 20829415 []))) (middle 25470579361 5 1619 [] (middle 25194985897 5 371 [] (bundle15 24417509401 7 349 [781360300831] 24421302593 2 0 [] 24430795423 7 5853 [] 24438243281 4 0 [] 24453781129 4 0 [] 24457359457 1 0 [] 24467232193 1 0 [] 24473708191 10 260969 [195789665527] 24473891851 1 0 [] 24680239057 1 7899 [] 24874487167 5 479 [] 25032744067 5 0 [200261952535] 25035728947 7 155938251089 [] 25055339933 7 735715 [1603541755711] 25194763537 1 24943 []) (bundle14 25229852671 8 2919 [201838821367] 25232739929 8 231 [25838325687295] 25232740327 9 5882705 [] 25257455119 3 0 [] 25262622449 3 0 [] 25306393267 1 144243 [] 25432129417 1 0 [] 25435242493 10 359287 [] 25435307773 13 0 [13022877579774] 25456431103 7 4012307837 [] 25464776713 3 0 [814872854814] 25467874087 4 0 [203742992695] 25467926863 6 0 [] 25467939103 7 0 [13039584820735])) (middle 26550009523 4 0 [] (bundle15 25473813289 6 0 [3260648100991] 25666520707 1 0 [205332165654] 25673132791 15 492862919 [821540249310,52578575955967,210314303823870,3365028861181951] 25674394111 14 365 [205395152884,52581159139327] 25677455623 6 0 [] 25685344417 9 3866463 [] 25685392351 11 17022714757605 [210414734139391] 25685590657 4 0 [205484725254] 25685867173 7 0 [] 25685917687 7 751 [] 25761391237 2 323 [] 25764487183 10 0 [] 26144945443 7 0 [] 26305645321 5 326987 [] 26466178087 5 0 []) (bundle14 26553563689 4 0 [] 26553929701 1 0 [212431437604] 26553936019 3 653419 [] 26595026173 13 235 [] 26608454431 8 44179041787619077995 [] 26608588387 3 0 [] 26608610899 8 419348809 [212868887188] 26608610911 12 1247 [] 26608664563 9 0 [] 26823413587 2 47203 [] 26886865507 7 1501 [] 26888355817 5 0 [] 27017595487 5 10170876141 [] 27034648567 7 5392463 [])))) (middle 31098517831 8 27391 [15922441129468] (middle 27999270883 6 1031511 [] (middle 27690715783 6 0 [] (bundle15 27144638509 2 373 [] 27315955399 3 0 [] 27317565929 4 124365 [] 27329042611 1 0 [] 27399536767 7 341 [3507140706175] 27425741821 5 7132168521 [] 27431268223 13 0 [] 27577678897 2 42229 [] 27610224643 8 0 [] 27610240201 5 0 [] 27615079441 8 34718427 [14138920673788] 27643340419 10 0 [] 27648509953 3 0 [] 27685683673 7 2769 [] 27689169331 4 0 []) (bundle14 27695643859 8 0 [886260603484] 27699129133 5 3289049 [] 27764950489 10 1853213825209665572347 [] 27765072829 3 0 [888482330524] 27811063891 6 0 [] 27825344419 10 1605284564388309 [] 27897096193 8 0 [14283313250814] 27900455329 3 0 [] 27913666573 5 1247 [] 27913852927 9 26443 [223310823414] 27917207539 18 961131830591853 [] 27917234143 8 0 [] 27917287411 18 1213318111 [228698418470908] 27987368503 1 0 [])) (middle 29856960137 3 0 [] (bundle15 28004352043 3 0 [] 28004796289 5 4547 [224038370311] 28214296189 10 41589 [] 28219730689 3 0 [] 28219736191 7 365 [225757889527,14448504929790] 28221852961 13 359 [231193419456511] 28222015279 8 373729 [3612417955710,14449671822847] 28222082887 6 0 [] 28223589481 4 141537 [] 28228739029 5 0 [3613278595710] 28442371063 4 0 [] 28447538953 6 0 [] 28451012263 10 0 [] 28495877131 2 0 [] 28495882549 1 0 [227967060390]) (bundle14 29862327233 5 1133 [] 29862362269 6 88320689101 [] 29862374359 6 68797407 [] 29876503231 5 0 [] 29954736127 7 0 [3834206224255] 30145166257 5 1395 [] 30146708467 1 0 [] 30146710897 1 0 [] 30185139739 5 47215 [3863697886588] 30190596239 3 0 [] 30609413969 3 0 [] 30707164219 4 5717 [] 30838881881 6 0 [] 30851144087 3 0 []))) (middle 32681766937 12 0 [] (middle 32207410069 3 28913 [1030637122204] (bundle15 31098540353 3 0 [] 31144391737 5 5366769 [] 31339504043 7 61283 [501432064684] 31373280313 6 0 [] 31390581961 5 7383 [] 31396586929 1 4477 [] 31408414831 1 0 [] 31427672603 6 3667 [502842761647,8045484186367] 31486827373 5 0 [] 31637471113 11 8727418353 [] 31641684931 8 323 [253133479447,16200542684670] 31675141613 9 12154390478685 [] 31682115337 5 1345 [] 31687921711 3 3663477 [] 32204934193 1 0 []) (bundle14 32212898617 3 0 [] 32256136729 3 0 [258049093830] 32266192963 6 331 [] 32418670621 1 763 [] 32422544629 8 5713 [1037521428127,16600342850047] 32424591361 5 597 [] 32468599909 1 0 [] 32470985191 4 0 [] 32476626817 4 688097 [] 32493017437 6 0 [] 32493268897 3 1991 [] 32557663753 7 41845 [] 32673935743 8 0 [] 32679903103 10 0 [16732110388734])) (middle 33281218627 10 1605 [68159935748095] (bundle15 32731967617 6 0 [] 32732284033 11 0 [] 32744048257 6 0 [] 32747983363 5 0 [] 32748867967 12 1501 [] 32748875227 4 338167 [] 32749121311 10 8589138291 [] 32814002491 5 0 [1050048079711,4200192318847] 32841433087 5 352853 [4203703435134] 32872429141 3 3797 [] 33013432567 7 0 [] 33252179497 6 0 [] 33271498243 1 0 [] 33273151843 6 0 [] 33273350167 9 603 []) (bundle14 33285611521 5 235 [4260558274687] 33635744767 6 0 [] 33645533953 3 0 [] 33645547009 2 0 [] 33748845769 12 4454247506232949 [] 33787277569 4 1487 [] 33821306881 2 0 [] 33854137651 1 241 [] 33859849951 6 0 [] 33862339381 4 0 [1083594860188] 33866473471 10 7011 [1083727151070,69358537668607] 33900334511 5 7503 [] 33902484761 4 29385 [] 33906686843 3 0 [])))))
set_option maxRecDepth 8192 in
theorem t46ok : t46.valid = true := by decide +kernel
def t47 : RowTree := (middle 44353728253 5 0 [1419319304095] (middle 39940350847 12 0 [5112364908415] (middle 35748825229 7 757 [] (middle 34355150881 8 7651671 [] (bundle15 34074984991 6 287201 [272599879924,1090399519711] 34075049353 2 0 [] 34081391263 6 0 [] 34087567879 6 0 [272700543028] 34115409421 7 169846291399 [17467089623548] 34115416933 13 121611005431 [] 34119351649 6 3437 [4367277011068] 34119516847 9 8861549341987293 [] 34126449793 10 0 [] 34133245639 8 231355756621 [273065965110] 34172380819 12 1155618390523 [] 34219972561 5 341 [273759780487] 34222761961 5 485 [] 34229001721 7 44111 [] 34238879071 6 0 []) (bundle14 34355273761 9 731 [] 34489320601 3 0 [275914564807] 34493561857 1 0 [275948494855] 34495587967 6 999 [] 34495637461 6 5588077 [] 34498280413 2 0 [] 34499966959 5 80971 [4415995770751] 34514745973 11 0 [] 34695282641 5 1351 [] 35296118323 4 0 [] 35396226007 6 0 [] 35403346219 6 0 [1132907079004] 35682123289 2 0 [] 35734714483 14 0 [])) (middle 37220723059 3 453 [1191063137887] (bundle15 35748895933 6 637 [] 35748896767 5 442213 [4575858786174] 36811432873 5 0 [1177965851934] 36818015137 1 0 [] 36853353343 11 878661 [1179307306974] 36854069761 4 849 [] 36860089729 4 0 [294880717830] 36862711009 15 284659250104037107128017 [] 36862820737 4 0 [] 37103490883 2 0 [] 37107949897 5 0 [4749817586814] 37146386413 9 323 [] 37153079167 6 0 [] 37198404739 3 473945 [] 37216021453 3 0 []) (bundle14 37220777941 7 0 [] 37502246119 6 273521128025 [] 37502436163 4 0 [] 37506967693 9 0 [] 37507039219 12 18958642986379481 [76814416320508] 37508536771 4 493006807 [] 37513568209 5 2007 [] 38565666847 2 241139 [] 39384967123 5 0 [] 39387487903 3 0 [] 39396898333 5 2627 [] 39699816577 2 188905 [] 39705109223 6 3754239 [2541126990268] 39938340769 4 733 []))) (middle 41658123631 2 0 [] (middle 40998510163 9 3799 [] (bundle15 40019893813 15 3369307 [5245487521857534] 40021370953 12 64965 [] 40022260951 4 0 [320178087604] 40024924843 6 0 [] 40024931803 14 240855 [] 40085188249 4 1619 [] 40333590529 3 0 [] 40337396233 13 230053078339 [] 40401388297 4 0 [] 40403992339 3 0 [] 40656285517 5 4453 [] 40670803969 5 4041 [] 40677976937 1 0 [] 40683175889 4 731 [] 40796663521 5 4160113 []) (bundle14 41003203033 1 0 [] 41003435251 8 16333299 [] 41003437649 2 0 [] 41332215391 5 33375465 [] 41332215691 9 255 [] 41335125121 9 8497349191 [330681000967,21163584061948,84654336247807] 41393185171 3 108579177 [] 41409494017 1 0 [] 41653305301 3 0 [] 41657499571 10 948719 [] 41657506447 6 0 [] 41657708131 6 1123 [] 41657708143 6 0 [] 41657745389 6 261099 [])) (middle 42075550123 4 5103 [] (bundle15 41681495497 3 0 [333451963974] 41681825323 3 0 [1333818410335] 41719169011 3 0 [1335013408348] 41791035313 2 0 [] 41983569283 5 0 [] 41986088539 6 0 [] 41991154357 10 9565155 [] 41993051263 6 0 [1343777640414] 41993289049 10 26920029 [335946312388] 42003932161 6 849 [] 42003964033 3 0 [] 42008980099 6 849 [] 42010068733 11 5605 [] 42010148863 12 5816561 [] 42014787319 6 0 [336118298548]) (bundle14 42081120943 2 0 [] 42081130849 3 1879 [1346596187164] 42081331381 6 237 [] 42169903189 5 0 [] 42337938193 9 3167 [] 42345358753 9 329 [] 42345369481 4 879 [] 42405019651 5 1227 [] 42412477753 5 2261 [] 43626958189 4 26617 [] 43629696247 4 0 [] 43910931121 7 0 [351287448967,22482396733951] 44001013813 7 1253 [] 44333736961 2 0 [])))) (middle 52801567117 7 6753 [6758600590975] (middle 50459320367 4 55624559 [] (middle 46208829557 3 0 [] (bundle15 44388002893 10 501583 [1420416092574] 44702976649 11 763647 [91551696177150] 44711156491 5 6078793 [] 45349694107 4 0 [] 45430561951 5 583 [363444495607,1453777982431] 45499173373 5 0 [1455973547934] 45776556919 10 33638969786951 [1464849821407] 45793429501 4 0 [] 45793478641 9 1864156269 [366347829127] 45796216831 4 0 [366369734644] 45801807871 13 5342642891 [] 45809837407 6 7651777 [] 45839819353 4 0 [1466874219294] 45866548309 6 0 [366932386468] 46170533749 11 448349159 []) (bundle14 46297685587 4 1145 [] 48452050289 3 0 [] 48457887463 2 0 [] 48461216641 2 0 [] 48485868421 7 613 [] 48525487291 2 0 [] 48842428511 2 0 [] 48861377801 3 46705 [] 48867451421 5 0 [] 48867829601 5 0 [781885273614] 48870333839 4 0 [] 48871468543 9 0 [] 48935545609 3 39276755 [] 49009881733 4 0 [])) (middle 51348788221 6 760594939 [1643161223071] (bundle15 50459704831 8 3885517 [] 50459705311 8 27773 [403677642487] 50465467121 7 0 [] 50465480671 6 0 [1614895381468] 50609668603 3 3254209 [] 50864115061 8 1227 [] 50864209687 9 0 [] 50864250643 8 0 [1627656020574] 50870096881 7 0 [] 50917373233 4 3821 [] 50947625689 7 0 [] 50969452543 7 7233223541 [] 51341853049 6 0 [] 51342071311 6 449 [] 51342474751 9 56575195481 [6571836768124]) (bundle14 51354957163 9 0 [] 51362412547 9 68454460237 [] 51364466977 2 0 [] 51365106337 3 0 [] 51370639843 12 0 [26301767599614] 51371429677 13 601 [] 51371835391 21 3002285129685412956145 [410974683124,6733409208369151] 52611215689 6 0 [1683558902044] 52639944193 9 0 [] 52641654343 6 0 [] 52674614401 1 329 [] 52694286133 2 0 [] 52704424699 6 189655349079440453 [] 52794821131 1 0 []))) (middle 55230172873 11 0 [28277848510974] (middle 53773681609 4 30307 [] (bundle15 52801568707 3 0 [] 53101490311 9 0 [1699247689948,108751852156927] 53101532191 6 18794605 [] 53108178943 15 0 [] 53108276761 7 3285 [] 53154037637 4 0 [3401858408767] 53210726413 6 0 [] 53217221383 7 0 [] 53217221797 10 374471246273 [] 53217328663 8 355 [] 53322558973 6 0 [1706321887135] 53613068161 4 0 [] 53646827923 1 0 [] 53646880339 5 11981137105 [] 53690774593 5 0 []) (bundle14 53773730953 7 0 [] 53855561173 2 0 [] 54035191807 10 0 [] 54062387509 15 47194941200214889888349 [110719769618431] 54069194023 15 18673877 [7086957398982654] 54193637551 6 58307 [6936785606527] 54648356989 7 0 [27979958778364] 54658041223 8 0 [] 54667991131 3 0 [1749375716191] 55005559837 3 0 [] 55088392333 3 0 [] 55097632897 4 0 [440781063175] 55155512749 3 0 [] 55155512791 6 0 [])) (middle 55827705853 13 4183651 [] (bundle15 55286443543 6 237 [] 55290480673 6 0 [] 55293074593 6 0 [] 55297281121 13 145337042671395146892896728430583 [28312207933948] 55297597951 8 2342682235 [] 55378285849 1 0 [443026286791] 55381481083 4 355 [] 55391551891 3 0 [1772529660510] 55397929717 7 0 [] 55398208609 3 0 [443185668871] 55398367219 7 779997 [1772747751007] 55435253057 3 0 [] 55530074119 1 0 [] 55622092591 4 680739147 [] 55800860767 9 0 [7142510178175]) (bundle14 55834148863 9 973 [] 55977572449 4 0 [] 55987737259 1 5619 [] 56010076321 3 329 [] 56010112897 3 0 [] 56060061823 6 0 [] 56415523327 8 0 [] 56418534979 3 58861 [451348279828] 56428485523 3 2137 [] 56439472381 9 8035 [7224252464764] 56440260451 15 183722848839651 [7224353337727] 56443923469 5 0 [451551387751,1806205551007] 56447159401 5 2119 [] 56450505577 4 0 [])))))
set_option maxRecDepth 8192 in
theorem t47ok : t47.valid = true := by decide +kernel
def t45 : RowTree := middle 33911899393 1 0 [] t46 t47
theorem t45ok : t45.valid = true := validNode (by decide +kernel) t46ok t47ok
def t41 : RowTree := middle 20906992699 6 241 [669023766367] t42 t45
theorem t41ok : t41.valid = true := validNode (by decide +kernel) t42ok t45ok
def t33 : RowTree := middle 8183022721 5 87245522757703 [] t34 t41
theorem t33ok : t33.valid = true := validNode (by decide +kernel) t34ok t41ok
def t51 : RowTree := (middle 79399909663 5 0 [] (middle 67869218381 2 0 [1085907494095] (middle 64986545023 10 231 [] (middle 62288822599 2 0 [498310580788] (bundle15 56451137191 10 0 [7225745560447] 56546519749 2 0 [] 56992090651 6 591 [455936725207] 57494339573 3 0 [] 57624240769 1 0 [] 58533733589 4 0 [3746158949694] 59706346321 4 0 [] 59749393289 2 0 [] 59822420803 5 3207239 [] 60381192419 6 0 [] 61192826941 2 0 [489542615524] 61674251263 8 538827 [] 61694521001 3 0 [] 61702288127 6 0 [] 61806869401 4 27515 []) (bundle15 62292576211 2 0 [498340609684] 62686839659 6 257279 [] 62687019007 12 743 [8023938432895] 62793416513 3 0 [] 63269171731 4 0 [] 63283369861 14 975 [518417365901310] 63287370017 3 0 [] 63350643007 6 969 [] 63375706033 3 721 [] 64532385931 3 627 [] 64845089131 5 0 [8300171408767] 64853191477 7 241 [] 64933167091 2 3421 [] 64953253507 14 156510161259749 [] 64986537667 4 0 [])) (middle 65677778897 2 222179 [] (bundle15 65040512569 3 867 [] 65040515059 17 191249867255759585 [] 65141218691 4 0 [] 65452693507 4 0 [523621548055] 65459872033 4 961 [] 65459987497 7 0 [] 65464179817 10 733899 [] 65488065283 4 0 [] 65489881087 8 0 [8382704779135] 65490247681 5 1052563425 [] 65497620481 8 194547700715 [] 65497733923 9 1247 [2095927485534] 65531592661 3 1003 [] 65627894083 10 0 [2100092610655,33601481770494] 65657520169 5 231 []) (bundle14 65976882397 2 0 [527815059175] 66066464671 1 0 [] 66538630153 3 0 [2129236164895] 66555084961 6 0 [8519050875007] 66562754689 4 0 [] 67212803131 3 65149290225 [] 67271489489 1 0 [] 67283713921 2 0 [] 67366461643 2 0 [] 67603254529 5 29147733 [] 67662027001 6 132038887 [] 67702727053 2 0 [] 67812971507 4 0 [1085007544108] 67813419007 6 110461 []))) (middle 71497791859 4 3153 [] (middle 68718952447 20 110659 [] (bundle15 68136612343 3 228203 [] 68149969879 4 0 [545199759031] 68149969981 5 0 [545199759844] 68175238633 3 0 [] 68182084489 16 16506720105532736633 [] 68230801327 4 0 [545846410615] 68235819391 6 31815 [] 68257767967 7 0 [8736994299775] 68344897217 4 0 [] 68423909761 1 0 [] 68458003423 14 0 [35050497752574] 68458042027 5 0 [] 68706353251 8 3877851 [] 68710170691 15 29121 [2251494873202687] 68718821377 12 0 [140736146180094]) (bundle14 68988401533 1 0 [] 68991175549 2 192199 [] 68999540683 5 0 [] 69242169301 2 0 [] 69242169343 10 0 [] 69381995537 4 0 [] 69390432977 4 63796498401 [] 70587713347 3 0 [] 70804516051 3 95437 [] 70805312161 2 0 [566442497287] 70939215373 2 0 [] 71349741511 2 237 [] 71364159487 5 359889 [] 71364246091 5 0 [])) (middle 75004921459 7 0 [] (bundle15 72074898649 1 0 [] 72642345997 2 0 [] 73636038529 1 0 [] 73706693503 4 0 [] 73706780281 2 291455 [] 74216112127 9 0 [] 74279169451 1 0 [] 74300086699 2 0 [] 74305591681 10 66308329 [2377778933788] 74383247713 9 3575 [] 74402667649 2 2033 [] 74418869641 1 0 [] 74427951091 5 32635 [] 74432042863 3 633 [] 75004849933 15 18765297 []) (bundle14 75013375081 3 0 [600107000644] 75013500649 2 0 [] 75013863847 8 5593 [] 75026446723 1 0 [] 75027131989 2 0 [] 75027562333 5 127213 [] 78749270101 4 0 [] 78765511519 2 146687 [] 78789536323 5 0 [] 78789840103 4 0 [] 79293136921 4 0 [2537380381471] 79363621571 3 0 [] 79364115571 4 0 [] 79364199961 10 1779 [])))) (middle 87821862241 8 92083665147 [] (middle 82664750263 13 0 [] (middle 80679800713 3 0 [] (bundle15 79414177063 8 0 [] 79707477121 2 0 [] 79710059131 3 441801 [2550721892191] 79907531251 6 0 [2557041000028] 79910605729 2 0 [639284845831] 79917743641 6 0 [639341949124] 80033679241 2 0 [640269433924] 80039634943 5 0 [] 80043272833 2 0 [] 80049862201 12 1295075455 [] 80049864703 13 0 [] 80171374201 3 1889 [] 80293210597 2 0 [] 80667180931 3 1247 [] 80677317817 1 26869 []) (bundle14 80680123903 11 0 [41308223438335] 80711508463 4 0 [] 81109918133 4 0 [] 81326767831 7 4707 [] 81337090001 1 0 [] 81366221311 8 0 [] 81848747401 2 456787 [] 82003458421 2 0 [] 82006400081 4 32347 [] 82262798147 1 0 [] 82264813753 1 0 [] 82513257943 2 0 [] 82622699161 5 54415061 [] 82664511487 9 255 [661316091895,10581057470335])) (middle 83976170623 10 6112873 [] (bundle15 82818426337 2 0 [] 83314996661 1 0 [] 83314998953 2 0 [1333039983247] 83315416097 1 0 [] 83315653891 12 0 [666525231124,10664403698047] 83320106791 2 98163 [] 83330595721 11 271465 [42665265009151] 83353132777 2 341 [] 83353593643 2 0 [] 83576790047 1 0 [] 83617802161 4 591 [2675769669150] 83707189009 6 1021 [] 83707189087 5 0 [] 83971292443 4 0 [] 83971362361 5 4319 []) (bundle14 83981864521 5 60085097 [] 83981888233 2 0 [] 83986080001 12 13945816517 [] 83986578097 13 2911 [] 84007824259 1 743 [] 84029574637 5 16564453 [] 84161614699 3 1507 [] 84162241759 2 0 [] 84288088699 2 2895 [] 84447188933 7 0 [] 84690720031 8 7446134701649 [] 84824934097 6 0 [] 85042403717 2 3533 [] 87309805507 3 0 []))) (middle 96276825817 2 0 [] (middle 91608668149 4 9552379 [] (bundle15 87832249909 4 1487 [702657999270] 87962372767 6 0 [11259183714175] 87962374111 9 0 [703698992884,11259183886207] 87986206813 3 0 [] 87997267843 5 0 [] 87997284343 8 27223 [] 88008388681 1 0 [] 88013275093 5 0 [] 90898625113 2 0 [] 90963457819 4 358995 [] 91004818117 2 0 [728038544935] 91560037801 4 0 [] 91580257459 7 20064092841213 [] 91586842621 3 467 [] 91603031551 13 20513508798037 [750412034465791]) (bundle14 91619546497 3 0 [] 91620196363 4 292325 [] 91674581557 8 141015 [] 91675165339 4 11946674799 [] 91721375707 3 3391471 [] 91733096617 5 591 [11741836366975] 91733097937 5 0 [] 91733098483 1 0 [] 92313397303 7 0 [] 92324315263 14 4461 [2954378088414,756320790634495] 92324838049 14 530128268233966235297361 [2954394817564] 92341532629 8 13926157383 [47278864706047] 92341796821 12 0 [47278999972350] 92341796863 12 0 [])) (middle 100918640687 2 0 [] (bundle15 96915774799 3 0 [] 96915805279 1 0 [] 96915835801 4 0 [775326686407] 96972110153 4 0 [] 97058004751 4 0 [] 97670974591 6 5354743 [] 97685601731 4 0 [] 97735391993 2 0 [] 97760645341 2 0 [] 97870427041 2 0 [] 97870924933 3 0 [] 97883069341 5 0 [12529032875644] 99413230393 4 0 [] 99470532961 1 0 [] 99482918713 1 0 []) (bundle14 100919410621 9 0 [] 100930830337 3 0 [807446642695] 100931442641 6 0 [] 100931600383 18 1045969763821159 [3229811212254] 100931731409 9 0 [103354092962814] 101740062691 1 0 [] 101740431647 5 1097 [] 101882464129 2 0 [] 101895251251 2 0 [] 101920239517 2 731 [] 101938900897 5 29557 [815511207175] 102529240063 11 0 [] 102541560137 2 0 [] 102680656423 7 48997 [])))))
set_option maxRecDepth 8192 in
theorem t51ok : t51.valid = true := by decide +kernel
def t52 : RowTree := (middle 135166162489 2 0 [] (middle 113963530939 2 0 [] (middle 107547459769 8 61055 [860379678150] (middle 105357045511 2 0 [] (bundle15 102683608171 6 2037 [] 102683773891 4 349 [] 102692424577 2 0 [] 102693137143 8 0 [3286180388575] 102693339103 9 0 [] 102709305187 4 0 [] 102728884963 11 201598565095 [841555025616895] 102730016707 5 0 [] 102741573631 12 231 [] 102742950529 5 374089 [3287774416927] 102743670751 8 1026095953 [] 102743670781 10 206448393649737413 [52604759439868] 103057432741 3 1217 [] 103058112511 11 0 [3297859600348,844252057690110] 105349785889 3 0 []) (bundle14 105357244513 1 0 [] 105386603551 16 4087 [3372371313631,13813232900636671] 105402448573 3 145759 [] 105602200777 4 0 [] 106215827617 6 0 [] 106216345573 1 0 [] 106373101939 4 0 [] 106421564287 9 375547 [851372514294] 106434448891 1 0 [] 106645327769 3 0 [] 106688111309 6 8250561 [] 107030991829 2 449 [] 107268079609 8 61477307383 [] 107268642739 5 0 [858149141911])) (middle 110796523009 5 0 [] (bundle15 107602398811 2 0 [] 108070435873 2 0 [] 108125290663 4 0 [3460009301215] 109296661939 5 323 [] 109335982249 3 28111 [] 109725089791 7 14203601 [] 110130722843 2 241 [] 110182814737 3 0 [] 110573414407 11 7031 [] 110580750403 9 0 [] 110594534329 4 0 [] 110594672641 5 0 [] 110745457153 2 0 [] 110795859421 5 0 [3545467501471] 110795889139 10 0 [886367113108]) (bundle14 110897963791 1 3679 [] 111008384551 7 484570711 [] 111069565237 1 0 [] 111244255603 11 75645 [911312941899775] 111648489511 5 702925 [] 111654658153 1 0 [] 111655198759 5 1151322994815 [] 111655411699 10 1292519912791 [893243293591,228670283159548] 111668267671 10 112186354581863 [3573384565468] 111668296063 6 0 [3573385474014] 111955062553 2 0 [] 112831002631 8 0 [3610592084190] 112843302163 2 0 [] 113093039419 1 0 []))) (middle 126701535173 7 719371391 [] (middle 123340353527 2 0 [1973445656430] (bundle15 113963534257 13 74475 [233397318158334] 113967404119 7 0 [] 113983505299 2 29021 [] 113984181301 5 0 [14589975206524] 115897007971 1 603 [] 118515750943 1 0 [] 118516197341 1 0 [] 119667419803 5 0 [] 119797005007 4 449 [] 120614165257 5 0 [964913322055] 120617860963 4 0 [] 120625084081 3 0 [] 122425380839 3 0 [] 122440552249 2 2033 [] 122440565761 2 0 []) (bundle14 123348438601 1 0 [] 123355176293 3 0 [] 124394072263 3 0 [3980610312415] 124587556337 4 329 [] 125308192103 7 8033155578819 [] 125323966793 5 0 [] 125358016171 6 89064387281 [] 125513688403 1 0 [] 125540110303 7 375401 [64276536475135] 125711432219 2 0 [] 125947247593 1 0 [] 126546009481 3 255 [4049472303388] 126623545861 11 62522466889 [] 126677369009 4 0 [])) (middle 130996485247 8 0 [1047971881975,16767550111614] (bundle15 126751735729 2 0 [1014013885830] 128846271913 4 0 [] 129803172769 3 0 [4153701528607] 129956482657 7 1022474348891 [] 129956482723 4 331 [] 129972836701 4 6481 [] 129973075207 3 7663 [] 130904261953 2 0 [] 130912137667 3 74823 [] 130928619649 3 241 [] 130979749921 4 0 [4191351997471] 130979762047 10 241 [1047838096375] 130980487171 3 0 [4191375589470] 130991277601 5 357713 [] 130996127683 9 0 []) (bundle14 130996502467 9 961 [] 131304299353 1 0 [] 131392324993 1 0 [] 132029680441 2 0 [] 132053729791 6 0 [] 132155997727 7 1227 [] 133092508033 4 5871 [] 133093392739 9 3581 [] 133109380489 4 0 [] 133125445891 5 60350972253 [] 133126447171 3 24825 [] 134567253217 2 0 [] 134654359061 1 0 [] 134731697971 10 24694911 [])))) (middle 150054275029 3 0 [] (middle 137773927433 1 0 [] (middle 136532592871 3 3520249 [1092260742964] (bundle15 135227580073 5 3450215 [] 135324063913 3 329 [] 135585043661 5 0 [] 135602113967 6 778068975 [] 135602372561 4 0 [2169637960974] 135609940693 2 0 [] 135626747329 2 0 [] 135734685953 2 0 [] 136264906213 3 0 [] 136283366749 4 3035 [1090266933990] 136347525247 4 0 [1090780201975] 136364134561 15 585305 [279273747580924] 136477384069 8 205295 [69876420643324] 136504810447 1 0 [] 136531942111 8 869 []) (bundle14 136713737621 1 0 [] 136847949697 2 0 [] 136878541447 1 0 [] 136882591553 1 0 [] 136915920181 3 2769 [] 136916076613 4 0 [] 136958163301 1 0 [] 136982304769 2 0 [1095858438148] 137420996737 12 25435 [] 137421389857 10 0 [1099371118854] 137421905953 9 0 [] 137422045183 16 268123237239 [4397505445854] 137437511683 10 0 [4398000373855] 137437872127 15 0 [4503564193857534])) (middle 141645691171 4 0 [] (bundle15 137924705377 1 0 [] 137975036929 4 162263 [] 137975824351 6 0 [1103806594804] 137999739481 2 0 [1103997915844] 137999868043 4 0 [] 138016323979 7 0 [] 138033900673 2 0 [] 140467553671 2 0 [] 141184042297 10 2529 [] 141345367381 1 0 [] 141392412457 2 1015 [] 141612527137 4 0 [] 141613248523 3 0 [] 141616063801 7 3984146939 [72507424666111] 141616094929 3 1735 []) (bundle14 142710255493 3 0 [] 142717270273 1 0 [] 142995581569 2 241 [] 142995587059 9 0 [18303435143551,292854962296831] 144149797171 1 0 [] 148431056419 10 27205 [303986803546108] 148584874111 8 0 [1188678992884] 148593609121 5 237 [] 148837597339 3 763 [] 148855875571 3 0 [] 150009008521 6 0 [] 150009270619 5 359 [4800296659807] 150009572641 4 7899 [] 150009628327 3 325455 []))) (middle 163993154593 2 0 [] (middle 160479702767 3 0 [2567675244270] (bundle15 157487557897 2 0 [] 157498540141 2 0 [] 157558824769 2 0 [] 157579680193 4 1233 [] 157587556451 4 5714899 [] 158736820681 5 0 [] 158800486681 4 0 [] 159815062189 1 453 [] 159835030963 2 0 [] 159835487281 6 373 [] 160077605761 4 507 [] 160080033301 8 0 [5122561065628] 160099271359 8 131273247591 [20492706733951] 160099406521 5 0 [] 160154535553 7 455 []) (bundle14 160538553347 1 0 [] 160772569351 3 3390165 [5144722219230] 161360246881 1 60747 [] 161441685061 3 1867 [] 161604382663 2 0 [] 161605289983 9 6007 [] 162436024321 5 0 [] 162653502409 2 5375 [] 162712838899 2 0 [] 162732492403 1 0 [] 162901165561 1 3525 [] 163738386403 1 0 [] 163781792329 6 0 [] 163895253773 1 0 [])) (middle 166105732417 1 0 [] (bundle15 164012772761 3 0 [] 164012812241 2 0 [] 164013750737 1 0 [] 164525596247 2 80489 [] 164529627193 4 0 [] 165027812683 4 0 [5280890005855] 165298590613 1 0 [] 165298778221 4 0 [] 165299090443 4 0 [] 165308374361 1 0 [] 165328862803 10 231 [] 165329076211 9 3961549301 [5290530438751] 165329500531 6 7663 [] 165637853203 2 0 [] 165758990363 2 0 []) (bundle14 166629998287 4 0 [] 166630035533 3 0 [2666080568527] 166630674649 1 721 [] 166631307781 19 10273399 [1333050462247,21328807395967,5460174693367804] 166639895701 6 14206161 [21329906649727] 166660875847 6 0 [] 166706471641 4 0 [] 166726466521 1 0 [] 166726936009 9 41921 [] 167401211533 1 0 [] 167943385801 1 0 [] 167952741727 7 5882339 [] 167952980863 14 0 [] 167962636873 4 0 [])))))
set_option maxRecDepth 8192 in
theorem t52ok : t52.valid = true := by decide +kernel
def t50 : RowTree := middle 102680748031 9 484507261 [] t51 t52
theorem t50ok : t50.valid = true := validNode (by decide +kernel) t51ok t52ok
def t54 : RowTree := (middle 221190815641 7 961270686445 [7078106100510] (middle 200284822823 4 229 [] (middle 182009636191 4 2881 [] (middle 170224254917 7 0 [2723588078670] (bundle15 167972202553 9 0 [86001767707134] 168035079073 4 0 [] 168039310591 4 0 [] 168039310903 7 0 [86036127182335] 168325477039 2 0 [1346603816310] 168373483513 2 0 [] 168373485443 3 0 [] 168542580841 5 7141 [] 168576134851 2 0 [] 168679609867 2 0 [] 168719426413 3 0 [] 169210318369 2 0 [1353682546951] 169650722737 13 571001684199 [] 169651208113 13 8142601776243 [] 170223930299 3 0 []) (bundle15 173137178989 1 0 [] 174550670089 3 733 [5585621442847] 174561826093 4 0 [] 174613801471 3 0 [] 174764618683 6 0 [] 175972077943 1 0 [] 175994233021 5 4679 [] 175994563201 14 1777 [90109216358908,360436865435647] 175994568643 13 14215411 [] 176025204673 1 0 [] 177513526657 2 0 [1420108213254] 178866630913 3 141015 [] 178867142269 6 255 [] 180114080267 1 0 [] 181996693621 1 0 [])) (middle 193943473627 12 0 [24824764624254] (bundle15 183152524777 5 1753 [23443523171454] 183206057599 7 3206009 [] 183207184387 3 1227 [] 183217423777 7 0 [1465739390215] 183218114593 3 2497 [] 183239305987 3 4158073 [] 183240753109 11 30843191678193655 [] 183240753151 7 0 [1465926025204] 183466195831 3 355 [] 184616223361 6 53301002611 [] 184648581001 13 61475570241 [1477188648004,1512641175560190] 184660697131 2 0 [] 193831796761 2 32459 [] 193831862143 10 372553 [] 193943335921 8 9535791457 [1551546687367]) (bundle14 193953916337 3 0 [3103262661390] 193954105841 5 0 [3103265693454] 194105285491 3 0 [] 195446363681 4 0 [] 195470959133 3 0 [] 195485868349 1 0 [] 195505387277 3 0 [3128086196430] 195505946201 2 0 [] 195767072287 7 0 [25058185252734] 195790599133 2 0 [] 195790764427 1 27217 [] 197437726289 2 0 [] 198875363833 4 3067 [] 200261955457 4 0 []))) (middle 206116487167 15 8530380271 [422126565718015] (middle 205083068513 5 0 [13125316384828] (bundle15 200284876417 3 329 [] 200286404561 5 4679 [] 201524560009 4 879591 [] 201559881169 8 6886572375 [1612479049350,25799664789631] 201837789217 5 8822178147 [] 201838436399 5 0 [] 202071583537 2 991 [] 202100979401 2 975 [] 203455936531 5 0 [] 203456062531 5 0 [26042376003964] 203481551857 8 601 [] 203481841663 13 42705 [] 203764634761 1 0 [] 203765448577 3 0 [] 203780409043 3 0 []) (bundle14 205323893251 5 743 [] 205342440811 5 229 [] 205349064727 2 0 [] 205360561057 15 3023 [] 205368985057 8 225883 [] 205385056207 2 0 [] 205385062327 7 0 [] 205418662411 7 479 [] 205458055681 1 0 [] 205461013249 1 235 [] 205481530561 6 231 [] 205485705091 6 553701 [] 205487273983 20 1147 [] 206091064351 5 0 [])) (middle 214450637011 4 655309 [] (bundle15 209163444547 1 208865 [] 210121564489 9 229 [] 210121668607 10 29539 [] 210406753741 1 323 [] 210688128289 3 0 [1685505026308] 210806465923 1 0 [] 211179425257 3 130117 [] 212405926177 2 0 [] 212431437121 1 0 [] 212431452643 6 0 [6797806484575] 212432501203 3 0 [] 212868885619 8 74745241485683 [27247217359228] 212868890623 4 30425 [] 212869309951 9 0 [] 213290655773 3 7371 []) (bundle14 214452273139 3 1021 [] 214778796601 2 0 [] 215134011349 3 601 [] 215204759131 1 0 [] 216225484801 1 0 [] 217157107771 1 228929 [] 218593427483 2 0 [] 219190120081 7 307903298427 [] 219444442111 13 2342941161 [449422217443324,1797688869773311] 220385023981 3 0 [] 220920563713 7 0 [113111328621055] 221162555521 2 0 [] 221173603489 14 0 [28310221246588,113240884986367] 221189134339 7 17415813523435 [])))) (middle 261454135009 14 231 [] (middle 231751573493 2 0 [] (middle 223336591711 15 5045646785706959 [] (bundle15 221565150871 6 10274001 [] 221591761921 1 2651 [] 221591771647 10 0 [] 221593032937 4 7143 [] 221795850763 3 0 [] 222037986433 4 0 [7105215565855] 222119600851 1 79317 [] 222121149991 5 0 [1776969199927] 222148268761 3 55790743005 [] 222488511193 2 0 [] 222602754529 1 31353 [] 223037356553 1 0 [] 223079399917 1 568421 [] 223310823391 8 975 [] 223310823397 5 0 []) (bundle14 223897550263 2 0 [] 223910047513 3 0 [7165121520415] 224040131551 5 306271799291 [7169284209630] 224040305791 9 276469 [] 224240247283 2 0 [] 225662087809 7 365 [] 225685696441 4 0 [] 225685956049 2 0 [] 225686496697 1 0 [] 225701691349 3 0 [1805613530791] 225776121919 3 0 [1806208975348] 225802696321 1 0 [] 225804105997 4 28885 [] 226187804629 2 0 [])) (middle 251607370759 1 0 [2012858966071] (bundle15 236989505923 2 0 [] 238898986939 1 0 [] 238941105617 1 0 [] 239637431951 3 349 [] 245657632721 2 3017 [] 246680589413 1 0 [] 246697197521 3 2151 [] 246809153777 1 0 [] 248688786361 7 1537239887 [] 248689747513 2 0 [] 250615906133 3 887 [] 251058025483 7 5406069 [] 251267317771 14 480518211 [] 251377314491 1 0 [] 251423358917 6 497 []) (bundle14 251649215551 1 0 [2013193724407] 253133478817 4 751 [] 253164385291 1 627 [] 253241925631 6 0 [2025935405044] 257623217689 2 2881 [] 257703427129 8 272069 [32986038672508] 259380357031 6 4955 [8300171424990] 259794230263 3 0 [] 259946184577 3 359 [] 259946184643 4 881 [] 260115475867 1 0 [] 260162060287 7 5583 [] 260461199041 2 0 [2083689592327] 260632101277 4 0 [2085056810215]))) (middle 271171639121 2 0 [4338746225935] (middle 264105697789 6 241 [] (bundle15 261455386111 12 77949 [535460630755327] 261455619871 6 3388722649 [] 261456134143 12 0 [133865540681215] 261808024483 6 0 [] 261840986401 8 2122148050759 [] 261841495081 9 6160826863 [] 261858787327 8 1605 [] 261959000131 2 0 [] 261959524093 9 0 [] 261961015297 4 0 [] 261991981057 8 74097 [] 261992970751 12 0 [] 262512312497 3 340933 [] 262616895427 1 0 [] 262630020143 3 0 []) (bundle14 264265855867 2 371 [] 266017376257 1 0 [] 266153537953 1 0 [] 266185206811 5 96377 [] 266218701313 1 0 [] 266218828417 3 0 [] 266252370121 1 0 [2130018960967] 266281682977 1 46587 [] 267358213187 1 0 [] 270298325503 9 0 [8649546416095] 270727040569 2 991 [] 270847454473 1 0 [] 270932638093 2 0 [] 271171380527 3 0 [])) (middle 273379882817 1 0 [] (bundle15 271251827713 4 715 [] 271626631169 4 0 [] 272026968811 2 0 [] 272695050367 2 5319415 [] 272698981801 2 0 [] 272700542209 2 0 [] 272729642881 5 8153967 [] 272729643007 8 329 [] 272730423169 19 1780579287 [] 272901344953 2 0 [] 272923594099 3 62157517509 [] 272956911967 7 497 [2183655295734] 272956913209 4 0 [] 272956915711 11 455 [] 273063880219 4 0 []) (bundle14 273619358377 1 4072161 [] 273619358837 1 0 [] 273661445437 3 0 [] 273756984967 4 0 [] 273763315561 2 0 [] 273809784973 3 1145 [] 273843488761 1 0 [] 273964997281 2 2303 [] 274827034723 9 0 [] 274841862403 7 235 [] 274842181897 7 2261 [35179799282815] 274842255427 14 2923 [562876939114494,9006031025831934] 274842517603 10 1537309929 [] 274842779647 20 29177677 [])))))
set_option maxRecDepth 8192 in
theorem t54ok : t54.valid = true := by decide +kernel
def t55 : RowTree := (middle 400569753041 4 0 [6409116048655] (middle 337154932579 1 0 [] (middle 322816451941 1 0 [] (middle 300017444731 1 0 [] (bundle15 275951648701 7 241 [] 275987559319 3 0 [2207900474550] 275988326869 8 2633 [141306023356924] 275999347339 1 0 [] 276934867723 2 0 [] 283169807929 2 0 [] 285420510427 3 0 [] 285456637909 8 577408070765 [9134612413087] 285990601819 3 277953 [] 294826826743 10 0 [150951335292415] 294849442177 2 0 [] 296862550603 4 3406429 [] 296864448511 8 0 [37998649409407] 297223749631 9 3759573 [] 297224067457 9 3025 []) (bundle14 300017754931 1 355 [] 300053893537 2 7291 [] 300053953069 5 702299 [] 300055217257 4 26841 [] 315118391479 2 0 [] 315158144743 2 0 [] 317531777341 2 0 [2540254218727] 318839104417 2 0 [] 320158888393 2 0 [] 320198810539 8 383 [163941790995967] 321077106769 2 0 [2568616854151] 321152989181 1 0 [] 322714044337 1 0 [2581712354695] 322720495771 4 617321 [])) (middle 333264980857 6 4955 [] (bundle15 322885868251 1 1995 [] 323208749719 2 7891 [] 324430570157 1 0 [] 325309348099 12 11903695 [2602474784790] 325366608001 1 0 [] 327987771857 4 0 [] 327988084723 2 0 [] 330643948981 2 0 [] 330658152409 3 0 [] 330659001049 8 60040790357 [10581088033567] 331438871783 2 373 [] 333259944961 5 751 [] 333260051393 2 0 [5332160822287] 333261962921 1 0 [] 333262615561 9 0 [42657614791804]) (bundle14 333413485129 1 0 [] 333453554011 2 0 [] 334267065799 1 0 [2674136526391] 335886611419 1 649855 [] 335927137717 16 52408264573169 [] 335929535209 2 29037 [] 336078536359 7 7813941649993683 [] 336116295127 2 0 [] 336644773273 1 0 [] 336648957511 1 0 [] 336651482017 1 0 [] 336651616177 4 0 [2693212929415] 336746964523 5 42973 [] 337085247073 1 0 []))) (middle 366434148547 4 0 [] (middle 351988130359 2 0 [] (bundle15 337534500859 1 0 [] 337788755587 1 0 [] 338762955217 8 0 [2710103641735] 348849901243 7 79937 [] 349015329037 1 0 [] 349100172961 2 0 [] 349100856361 1 2645 [] 349238847427 2 0 [2793910779414] 349529252323 3 1377 [] 351287448481 3 2149 [] 351308958367 7 32622847 [] 351330989203 4 0 [] 351785564929 19 365 [] 351849491029 4 0 [] 351945834301 7 383 [45049066790527]) (bundle14 351988427521 4 0 [] 352050409303 1 0 [] 354830008483 8 3277 [] 357580554109 3 3327 [] 357642962377 1 627 [] 363378902527 2 0 [] 364050107467 1 0 [] 366212455351 8 126841 [46875194284924] 366368096701 9 577 [187580465510911] 366369923041 8 237 [46895350149247] 366411732991 5 0 [] 366414222847 13 423381 [] 366414352393 3 0 [] 366414921601 9 0 [2931319372804,46901109964927])) (middle 387663527567 3 0 [6202616441070] (bundle15 366434847553 8 30882673 [] 366478611931 4 47821 [] 366480283009 2 75727 [] 366481506301 7 577 [2931852050407] 366884088493 9 867 [] 366886198627 2 0 [] 366918035713 4 0 [11741377142815] 366932393941 4 0 [] 369297162001 7 148332468453735 [] 369297255553 14 0 [] 369300078463 14 0 [] 369321746389 3 27731 [] 369366460927 7 320741 [] 370449314491 1 0 [] 384004341001 1 0 []) (bundle14 388138626943 2 0 [] 388210254029 2 0 [] 388232018947 4 0 [3105856151575] 390665740051 2 0 [] 390714925297 2 0 [] 390874481953 2 0 [] 390914500271 3 489849 [] 390942687041 3 0 [] 391040361277 2 0 [] 391476483337 7 0 [] 391533957853 1 0 [] 391581525793 6 0 [] 391582318591 11 9683701 [] 400569645599 3 0 [])))) (middle 443186092417 2 0 [3545488739335] (middle 421612997761 2 0 [] (middle 410169376577 4 0 [] (bundle15 403119762337 12 60225 [] 403674808387 12 0 [51670375473535,826726007576575] 403676487821 1 0 [] 403677257681 4 601 [] 403725631489 10 210372508461813 [] 404280731803 2 0 [] 406912921313 4 235 [] 406960643977 6 0 [52090962429055] 406962579427 3 6058069 [] 406963879423 7 11188131477857 [] 406964128031 3 0 [] 407434506013 2 0 [] 407486807569 2 0 [] 407761860607 14 2119 [] 410168203073 2 0 [6562691249164]) (bundle14 410664581167 3 0 [3285316649334] 410688222817 1 371 [] 410720338627 5 633 [] 410722217023 5 0 [] 410732376217 3 0 [] 410770216471 4 3584767 [13144646927068] 410772048769 2 0 [] 410891027971 2 0 [] 412179769891 7 0 [] 412231663777 8 0 [] 420917540443 5 0 [] 421428985753 2 0 [] 421546950169 5 0 [] 421612206781 2 0 [])) (middle 429074778241 2 0 [] (bundle15 423249628789 1 355 [] 424785212041 1 0 [] 424798817803 3 255 [] 424811399107 3 0 [] 424811649763 4 190291 [] 424811922487 7 1629 [] 424811947363 5 813537 [] 424812257503 14 14383051 [] 424852300441 3 0 [] 424862970181 8 361051726827 [13595615045788] 425490882007 1 0 [] 425686257091 2 0 [] 425735283571 5 28755427 [] 426582032383 1 0 [] 428122951681 4 0 []) (bundle14 429175046017 2 0 [] 430130510239 3 0 [] 430189849087 8 229 [] 432553552171 2 179701 [] 433636643647 7 24556913 [] 434235307999 1 0 [] 434314215463 1 0 [] 436547380721 3 0 [] 437186855869 4 0 [3497494846948] 438892101631 7 0 [] 440785486291 2 0 [] 441841382161 5 0 [] 442267067521 7 25401998535540388059 [] 442344583561 3 1003 []))) (middle 502054760563 1 0 [] (middle 451605261571 2 0 [] (bundle15 443591621017 3 0 [] 443593067023 3 0 [] 444240950647 4 0 [] 444977022421 4 0 [3559816179367] 446353661953 1 0 [] 446616961453 1 0 [] 446620696681 7 1952790389365 [] 446675320831 9 1017310329 [3573402566647] 448024497523 1 0 [] 448080263167 13 266086138091 [] 451346721409 13 677421159 [57772380340351,14789729367130111] 451346726911 8 128234791490627529 [14443095261148] 451347927619 1 0 [] 451551987361 1 0 [] 451601329441 3 577 []) (bundle14 451659825109 1 1217 [] 455130022903 6 0 [14564160732895] 455133489793 10 0 [] 455934034741 1 961 [] 477794761013 1 0 [] 482347381387 2 0 [] 482960187569 2 0 [] 483048681667 2 0 [3864389453335] 493333781351 3 0 [] 494456864399 2 0 [] 494456870321 2 0 [] 497378215993 4 0 [] 497603462869 6 5737 [] 501294439829 5 0 [32082844149054])) (middle 523588115209 3 0 [16754819686687] (bundle15 502252250881 1 0 [] 506266957003 1 0 [] 506391111301 5 0 [4051128890407] 506483830441 3 0 [] 506483831071 8 28133 [64829930377087] 506712375473 3 0 [8107398007567] 507005976193 2 0 [] 517517448233 3 0 [] 519399361753 1 0 [] 520258619569 5 479 [4162068956548] 520324022959 2 0 [4162592183671] 520324113439 8 359 [] 522782956321 2 0 [4182263650564] 522874584361 2 255 [] 522908138041 4 0 [16733060417310]) (bundle14 523679884369 3 0 [] 523681473379 2 589 [] 523713447937 2 0 [] 523889066167 3 0 [] 523920548023 2 0 [] 523920990337 2 0 [] 523921547203 6 0 [] 523968202273 5 453 [] 523981871383 10 86577861114971 [] 523983462403 19 16071702299103 [] 523985940991 7 0 [] 528147939511 3 13713643 [] 528531711721 1 0 [] 531971835937 1 0 [4255774687494])))))
set_option maxRecDepth 8192 in
theorem t55ok : t55.valid = true := by decide +kernel
def t53 : RowTree := middle 275949469151 1 0 [] t54 t55
theorem t53ok : t53.valid = true := validNode (by decide +kernel) t54ok t55ok
def t49 : RowTree := middle 167963568859 7 0 [1343708550870] t50 t53
theorem t49ok : t49.valid = true := validNode (by decide +kernel) t50ok t53ok
def t58 : RowTree := (middle 775776870719 3 0 [] (middle 648979972037 1 0 [] (middle 552146713249 5 757 [] (middle 546857713621 1 0 [] (bundle15 532370548483 2 0 [] 532373602687 14 8795901609455 [] 538105836497 3 1907 [] 538171217407 3 0 [] 538171531217 1 0 [] 541865276059 1 0 [4334922208470] 542343272833 3 255 [] 542439500833 2 0 [] 542606112067 5 495 [] 545912757637 3 0 [4367302061095] 545913823933 8 0 [] 546062026753 2 0 [] 546131935219 9 0 [279619550832124] 546757647361 5 4059 [4374061178884] 546759760513 2 0 []) (bundle15 547244057531 4 0 [] 547519744591 1 0 [] 549650809627 12 7727993797615 [] 549683986633 8 323 [] 549684503041 8 5622099 [281438465556988] 549686607871 10 21739742459865 [] 549687132289 2 0 [4397497058310] 550994539133 4 455 [8815912626127] 551063909951 4 0 [] 551064960833 3 0 [] 551831325313 3 0 [] 551901718271 3 0 [8830427492334] 551903297279 3 0 [] 551908528279 2 0 [4415268226231] 551976653791 6 1230062589 [])) (middle 600216938737 1 0 [] (bundle15 553937002711 1 0 [4431496021684] 555021385861 3 438227 [] 555022729243 2 0 [] 565571194921 2 365 [] 565794703549 2 0 [] 566582770723 7 0 [] 589698884227 1 3471339 [] 593656420309 1 0 [] 594376704127 9 1783 [4755013633014] 594444733447 9 3357588719 [76088925881215] 595221335689 2 485 [] 600036820417 3 0 [4800294563334] 600038793961 1 0 [] 600107656003 1 0 [] 600112622209 4 0 []) (bundle14 607536544969 1 0 [] 630082733083 2 0 [] 630203582401 2 973 [] 630316289473 1 0 [] 630318702911 1 0 [] 630318720763 3 6121 [] 635236631191 1 0 [] 635395793341 2 371 [] 635395800961 11 10542827504190319 [5083166407687] 639260249521 1 31577 [] 640398835033 2 0 [] 640398909823 9 857 [] 641370993481 1 0 [] 646421157937 11 8483371659225 []))) (middle 680897019667 6 1377 [] (middle 666825886759 2 0 [] (bundle15 650618696197 9 65533 [] 650850728903 1 0 [] 650929049137 2 31435 [] 650930809007 1 0 [] 654954178441 1 0 [] 655074781321 6 17981561 [] 655976169043 4 0 [20991237409374] 656051072573 2 495 [] 656051248723 2 0 [] 660977467009 2 0 [] 661114715719 2 7125 [] 661233949723 2 0 [] 661235258359 2 0 [] 666441069601 2 357591 [] 666519991433 1 0 []) (bundle14 669038856931 1 0 [] 669604845991 1 0 [] 669657511993 3 0 [] 671775552673 3 0 [] 671811919873 2 0 [] 671854391881 6 0 [5374835135047] 672144282529 7 0 [] 672160458439 6 349 [] 672162381511 6 0 [5377299052087,21509196208351,86036784833407] 673297914943 3 631 [] 674802474919 1 0 [] 677525739433 6 601 [] 677525921791 12 992166173557119 [5550292351311868] 678479282413 1 0 [])) (middle 732739687807 3 0 [] (bundle15 686171398153 1 0 [] 692546411311 3 0 [5540371290487] 697612233823 2 0 [] 698477569987 7 32123 [] 699058502389 3 5588990833 [] 703889654443 2 0 [] 703976849539 6 643443177307 [] 704104775509 1 24819 [] 709341780577 1 737 [] 709659841663 3 4453 [] 709660535041 3 0 [5677284280324] 726886585213 2 0 [] 732695117731 2 0 [] 732735669181 1 0 [] 732736804831 6 1351 [93790311018367]) (bundle14 732823334911 2 30661 [] 732827921407 3 603 [] 732829843201 12 605328065481 [] 732871792129 1 0 [] 732872489653 6 0 [] 732959867011 13 39380863 [5863678936087,6004407230554110] 732963012601 8 0 [] 733437147193 5 751 [] 733864783483 3 0 [] 738598704391 12 125377331541 [23635158540510] 755772621199 2 64727 [] 770397912719 1 0 [] 775773894691 7 5883609 [] 775776749243 1 0 [])))) (middle 893244137473 4 18050903 [] (middle 842738343169 11 0 [6741906745348,26967626981407] (middle 814603105471 2 9642203 [] (bundle15 775776887107 2 237819 [] 775815422077 2 0 [] 781824772063 1 0 [] 781829762563 2 0 [] 781879397501 3 3745861 [] 781923204661 1 0 [] 782519916463 2 0 [] 783158662051 2 1619 [] 807450492931 3 0 [6459603943447,25838415773790] 813826578787 7 845 [104169802084734] 813827239123 6 16082021 [] 813921156883 7 869 [26045477020255] 813924382633 7 62187 [] 813926709247 13 18399969 [] 813929856833 1 0 []) (bundle14 814912540303 1 0 [] 815023687993 4 306369 [] 815061794689 1 0 [6520494357511] 815361916009 1 0 [] 821439562327 2 0 [] 821473324591 1 0 [6571786596724] 821543314051 2 589 [] 821674661887 7 4955 [] 821930972353 4 0 [] 821938705057 1 591 [] 824314959877 6 0 [105512314864255] 824464900087 7 323 [] 840384075961 4 1753 [] 842264389633 1 0 [])) (middle 865108746499 2 0 [] (bundle15 842853765121 9 24494309 [] 843092860801 1 751 [] 843224321281 1 0 [] 844821634651 1 0 [] 844825092541 2 0 [] 849622273993 3 0 [27187912767774] 849713987401 6 0 [6797711899207] 849729242371 1 371 [] 849730764097 1 0 [] 850529610883 2 0 [] 851368454131 3 111433 [6810947633047] 851470540999 5 9636168437 [] 852403350943 4 0 [] 853162623079 2 0 [] 860535462187 2 0 [6884283697494]) (bundle14 874527960703 2 0 [] 877672291261 8 3935 [] 877784465407 9 6276477 [] 883687311361 8 388075 [] 884583096703 7 4453 [] 884601241603 7 597 [] 884689391233 4 0 [] 885963649033 1 0 [] 888483663821 1 0 [] 892652830723 1 0 [] 892703672353 1 0 [] 892809500041 5 6751 [] 893232218983 5 0 [] 893240541499 2 0 []))) (middle 1039183380481 12 1265681482217 [133015472701567] (middle 903211296109 1 763 [] (bundle15 893344677901 3 845295 [] 893346141367 10 329 [114348306094975] 893346381811 10 47593 [7146771054487,1829573389948927] 893350641661 9 3285 [457395528530428] 895590142903 2 0 [] 896158984789 2 0 [] 896161802923 1 0 [] 896161808257 4 325107 [] 902538186679 1 28629 [] 902583256249 3 0 [] 902642028289 3 0 [] 902799877699 1 2261 [] 902853858763 2 0 [] 903102251971 1 0 [] 903103712611 1 0 [7224829700887]) (bundle14 903215953537 1 196461 [] 911706955099 18 51509497934761929581 [] 919902283921 5 2896247365 [29436873085470] 966099206143 8 0 [] 994755152953 8 3183166037 [] 994756429483 5 0 [] 995152577791 3 485 [] 1004469217303 1 0 [] 1004469223111 13 603 [] 1005509287877 6 720449 [] 1012409421871 2 0 [8099275374964] 1012655621917 1 0 [8101244975334] 1038797906263 2 0 [] 1038995181481 2 0 [])) (middle 1063941642307 10 18401015 [] (bundle15 1039594348483 6 0 [] 1040648208613 4 479 [] 1040648241139 7 969 [133202974865790] 1041845239609 2 5483 [] 1045749433633 1 0 [] 1045821543961 8 16631261 [] 1045824536089 8 33014089 [] 1047174148483 2 0 [] 1047435149311 6 231 [] 1047746551297 2 0 [] 1047840497923 18 0 [536494334936574] 1047841972483 1 0 [] 1047930189577 2 0 [] 1050844463057 1 0 [] 1063940137951 1 0 []) (bundle14 1064075593729 9 29949 [] 1064617198081 2 0 [] 1064746845763 2 0 [] 1075430132641 1 0 [] 1084686540163 2 0 [] 1084876932163 2 0 [] 1085013519361 1 0 [8680108154887] 1090310574583 5 857 [] 1090318879873 11 97217 [] 1090719859069 2 0 [8725758872548] 1091690218099 3 3023 [] 1091819040013 8 0 [34938209280415,559011348486655] 1091819070049 3 0 [] 1091825515261 2 2007 [])))))
set_option maxRecDepth 8192 in
theorem t58ok : t58.valid = true := by decide +kernel
def t59 : RowTree := (middle 1806421439497 5 1981529907327 [] (middle 1354814046211 3 1222734197 [] (middle 1200443358673 1 0 [] (middle 1104471871093 2 0 [] (bundle15 1093518358337 1 0 [] 1093715427199 2 0 [8749723417590] 1094780466391 1 0 [] 1095660897913 5 0 [] 1099301897731 12 100887347435 [2251370286553087] 1099364566081 5 329 [] 1099373216131 9 18151895 [8794985729044] 1099373740291 14 468895593 [36024278721855484] 1099376361463 12 0 [35180043566814] 1099500093463 7 0 [] 1099503239167 17 0 [] 1103397118729 1 0 [] 1103953307647 7 3933 [] 1103998946773 3 453 [] 1104358142089 1 0 []) (bundle14 1132903712131 4 3697103 [] 1141805416447 6 1519 [] 1141825759231 7 16409199133021 [] 1143510863443 5 0 [] 1143964696459 3 32347 [] 1179330226849 4 6381 [] 1179606752161 1 2633 [] 1188376828669 4 0 [38028058517404] 1189995089083 4 237 [] 1191062536063 8 4088389 [] 1200074164939 4 0 [] 1200074929723 6 0 [] 1200222441889 2 5712127 [] 1200222894637 1 0 [])) (middle 1322723990689 12 231 [] (bundle15 1270560691201 3 0 [40657942118431] 1270563721853 2 0 [] 1270628475139 6 460570967 [] 1280794168369 8 0 [10246353346948] 1280797667563 5 0 [] 1283847450481 1 2403 [] 1290879526543 1 0 [] 1301227003849 2 0 [] 1301228277379 3 0 [10409826219030,41639304876127] 1311952330753 6 0 [] 1311952338073 5 833369 [] 1312110804979 11 10044279 [] 1312112508317 1 0 [] 1320458445763 1 0 [] 1322632609687 6 0 []) (bundle14 1326071936569 5 0 [] 1333822226119 2 26333 [] 1343546037961 2 0 [] 1343547311233 3 0 [] 1343548542403 3 255 [] 1343717696641 2 979 [] 1343777617921 1 0 [] 1344045022081 1 3337559 [] 1344121720993 1 0 [] 1344280592521 6 5617 [] 1344324763021 6 42731 [] 1350125729437 1 0 [10801005835495] 1351690354477 1 343 [] 1351846555639 3 785927641 []))) (middle 1627851890569 5 0 [] (middle 1477189044223 10 0 [47270049415134] (bundle15 1355059516543 10 0 [] 1355062181257 7 715 [] 1398116976997 4 229 [] 1404980521729 4 241 [] 1405315978291 2 0 [] 1407945472093 2 0 [] 1407956368033 1 0 [] 1419318667903 4 0 [] 1419319677823 2 0 [] 1451200368067 6 4825 [] 1452589539127 1 0 [11620716313014] 1465473347551 3 0 [11723786780404] 1465655318527 1 0 [11725242548214] 1465742885251 1 12282729 [] 1465919734021 5 0 []) (bundle14 1550651980201 5 270415 [12405215841604] 1551553774153 6 371 [] 1551631330649 1 0 [] 1562673998881 1 0 [] 1562861979649 10 193182303626805697 [] 1562866343873 2 0 [] 1565838166801 1 591 [] 1591724253137 2 0 [25467588050188] 1614697866767 1 0 [] 1614710554111 7 0 [] 1616178397069 4 241 [] 1616572669253 1 0 [] 1627646968027 9 11411419755 [] 1627652381353 1 0 [])) (middle 1702951183231 8 0 [54494437863388] (bundle15 1629003253937 1 0 [] 1629948101833 1 0 [] 1642953459331 1 0 [] 1643564128417 3 110565 [] 1643597185123 3 763 [] 1643852195497 3 0 [] 1643885748133 8 47801459 [] 1671371742787 1 0 [] 1673307567007 2 0 [] 1685476686337 11 0 [13483813490694] 1685581319809 3 0 [] 1686237549481 1 0 [] 1686525937153 6 0 [] 1699247169091 2 601 [] 1702949659879 4 0 [54494389116124]) (bundle14 1702954532071 4 0 [13623636256564,54494545026268] 1748843504257 1 0 [] 1762605567593 1 0 [] 1767372937219 5 0 [] 1767379041481 7 44025 [] 1776961595587 1 0 [] 1777288628033 2 0 [] 1786486587379 12 202809262547 [] 1786687651879 1 0 [] 1786692337651 3 589 [] 1786692763621 6 2137 [] 1791179004343 1 0 [] 1791946197889 1 0 [] 1792321052671 4 0 [])))) (middle 2561136992839 2 97123 [] (middle 2166591386011 2 0 [] (middle 2077858782919 1 0 [] (bundle15 1806436401109 5 0 [] 1820301330853 1 0 [] 1820533980553 5 0 [] 1916762112091 3 0 [] 1932183210053 1 0 [] 1932198157349 3 0 [] 1973337167383 1 0 [] 1989512871481 5 0 [15916102971844] 1989517975871 2 0 [] 2005167719783 1 0 [] 2005984608223 7 22307659 [] 2008464200803 8 46181 [] 2008718685793 1 0 [] 2008938286279 1 1259 [] 2075308064281 1 0 []) (bundle14 2081040432913 2 0 [] 2081290527667 2 613 [] 2084518997921 2 127945 [] 2084626338511 2 26829 [] 2094478312963 3 0 [] 2094715405633 5 0 [] 2095927656451 1 0 [16767421251607] 2100482100547 3 0 [] 2128149157891 1 6369 [] 2128156294177 6 0 [272404005654654] 2129228041513 1 0 [] 2129750623369 1 0 [] 2162386604023 7 845 [] 2166318644113 2 0 [])) (middle 2283364083373 1 0 [] (bundle15 2167450168117 1 633 [] 2183655299071 5 0 [17469242392564,279507878281087] 2184511041739 1 0 [] 2187030605953 10 0 [] 2187033412483 4 0 [] 2187036325697 3 0 [] 2190747904627 2 25447 [] 2191321790323 5 0 [] 2198724937891 8 229 [] 2198745383689 18 235 [72048488732721148] 2198746432261 6 681967 [281439543329404] 2199001759777 9 0 [4503555604023295] 2199002152993 11 467 [] 2199006445567 12 25285 [] 2264758510879 1 0 []) (bundle14 2287929321613 3 0 [] 2287929387649 1 16738025 [] 2287929392359 6 0 [] 2374906929151 13 229 [] 2377188933631 14 16039781 [1217120734019071] 2381678748787 3 329 [] 2381820655003 3 0 [] 2400153285121 8 0 [] 2400427430281 1 4077 [] 2400431553013 10 0 [] 2400443637601 1 0 [19203549100807] 2400834203017 1 113377 [] 2519814207859 7 231 [] 2521265157151 2 0 []))) (middle 3255681229891 1 751 [] (middle 2688951516553 6 0 [] (bundle15 2561588336737 9 986726885 [20492706693894] 2565020321173 1 0 [] 2602471269889 2 0 [] 2603723235901 1 0 [] 2645263941619 1 18246857 [] 2645272008391 6 0 [84648704268510] 2645272011071 1 0 [] 2666092272643 2 0 [] 2678419384903 2 0 [] 2687419504489 5 77535705768701 [] 2687432830339 1 0 [21499462642708] 2687554557529 5 25983 [] 2688576766081 1 0 [] 2688641835007 8 0 [21509134680055] 2688930280879 1 145897 []) (bundle14 2710124331007 16 0 [88805354078437375] 2815905037369 7 0 [360435844783228] 2815912730563 7 53928899 [90109207378015] 2905179072751 5 1377 [] 2929921227931 5 15265211623 [] 2931307841533 4 0 [] 2931824788897 3 0 [] 2954378038921 11 20307387988447 [] 3103091875603 1 0 [] 3127304791753 1 0 [] 3131805671713 1 0 [] 3132258215851 3 0 [100232262907228] 3133580592673 3 0 [] 3232954222693 3 10302955 [])) (middle 3340818922249 4 0 [106906205511964] (bundle15 3255711014911 6 718667 [26045688119287,104182752477150] 3255719394943 7 5301119 [] 3258603175423 8 0 [] 3259914386563 2 0 [] 3260292383599 4 235 [] 3261497577451 3 449 [] 3262038740959 1 449 [] 3285772908577 3 27769 [] 3285858911809 1 0 [] 3286297439221 4 12173913 [] 3286697762923 3 0 [] 3287705223841 5 0 [105206567162910,420826268651647] 3287788057093 6 0 [] 3287797463557 7 323 [] 3297833653441 5 1068516969 []) (bundle14 3344685962281 3 7422189 [] 3346608041857 2 2303 [] 3365774707969 3 0 [] 3370953372673 14 0 [] 3398495316793 3 0 [] 3398918970883 1 0 [] 3398929743859 1 0 [] 3433374071257 2 0 [] 3442144179769 3 7385 [] 3469245327829 1 0 [] 3474231898213 2 0 [] 3506500593667 4 6635 [] 3511126767613 3 0 [112356056563614] 3539029313569 5 0 [28312234508550])))))
set_option maxRecDepth 8192 in
theorem t59ok : t59.valid = true := by decide +kernel
def t57 : RowTree := middle 1093516708993 2 0 [] t58 t59
theorem t57ok : t57.valid = true := validNode (by decide +kernel) t58ok t59ok
def t61 : RowTree := (middle 8382744756163 2 0 [] (middle 5290231658203 3 43562741 [] (middle 4366772403769 3 3569 [] (middle 4155722694169 2 0 [] (bundle15 3553921395403 2 0 [] 3554103486559 1 1147 [] 3572944211239 1 0 [] 3572949320551 9 0 [114334378257631] 3572956135411 3 15823876951 [] 3573405974527 9 37535357 [] 3573412757503 9 1365 [] 3610773765769 2 979 [] 3610773815287 7 0 [28886190522294] 3612177700867 6 0 [] 3640620023671 1 0 [] 3646936219951 2 29385 [] 4016415123943 1 0 [] 4018493986237 1 2671 [] 4155194893711 3 3155929 []) (bundle14 4159106231809 1 0 [] 4167380959897 6 1097 [] 4182261662083 2 0 [] 4188973416451 9 101035592957253 [2144754389222910] 4189229129731 3 6225 [] 4191359598691 5 744896855 [] 4191364375993 3 0 [] 4191375827011 3 3172569 [33531006616084] 4191879624703 9 81919 [] 4206036916561 4 0 [] 4209509921803 3 5965 [] 4229021525287 8 1003 [] 4258959241633 1 0 [] 4258964379931 9 241 [])) (middle 4763393976961 3 0 [152428607262748] (bundle15 4369022075053 1 0 [] 4369055455231 6 1538178037 [] 4374066852481 3 0 [] 4377710538799 1 0 [] 4397207525377 1 331 [] 4397470847137 8 0 [] 4397476016137 4 0 [] 4397484213313 5 404433 [] 4397999325283 7 0 [] 4414627457563 4 0 [] 4417084816033 1 0 [] 4431498837973 4 0 [] 4575295845913 1 0 [] 4575858785887 5 451943 [] 4717591074451 2 0 [37740728595604]) (bundle14 4764236514139 6 0 [] 4800901020019 11 19839673203016193943635 [39328981155995647] 5039623486489 1 0 [] 5042549766043 7 25085 [] 5082254887351 4 869 [] 5122546408003 4 0 [] 5123146838473 2 0 [] 5123181006169 3 0 [] 5123191338553 1 0 [] 5162537319757 3 0 [] 5163186717193 5 0 [] 5247772509031 6 449 [41982180072247] 5248433209357 6 975 [] 5249535737203 8 244349 []))) (middle 6573428636683 4 0 [] (middle 5637276367411 3 0 [] (bundle15 5290488371701 3 881 [] 5331541269763 1 0 [] 5332476659929 1 6215 [] 5373865256521 2 3679 [] 5374490298367 6 324593 [] 5374495350793 6 0 [] 5375136190009 4 0 [172004358080287] 5375151568441 4 0 [] 5376918150511 2 0 [] 5377299021823 8 2275 [] 5399021644903 3 0 [] 5447165444891 1 0 [] 5592468038131 2 0 [] 5628941039713 3 3828841 [] 5632129768021 1 28239 []) (bundle14 5812117459033 1 0 [] 5863657786123 1 0 [] 5867507449843 4 241 [] 5908754586529 8 64148707 [] 5908789635127 13 0 [193619218763841534] 5909828501461 4 369804919665 [] 6265317094411 1 0 [] 6408382574497 1 0 [] 6465908442883 1 0 [] 6510221398531 3 0 [] 6511400303929 6 140495 [208364809725727] 6511422029821 8 74219 [] 6572360644609 2 0 [] 6572594875381 3 0 [])) (middle 7107827224171 1 3630277 [] (bundle15 6573447443467 6 140495 [] 6575441899903 6 0 [] 6741906745351 7 0 [] 6745807291843 2 0 [] 6796995089473 1 0 [] 6811764327931 3 2053519957 [] 6811764327979 4 0 [] 6866800730371 2 1347 [] 6920856834931 2 0 [] 7021406369533 2 0 [] 7069456353313 5 0 [] 7076698522111 4 867 [] 7077515116681 2 260959 [] 7077555311647 15 204883 [] 7078016649481 4 0 []) (bundle14 7123271259301 3 0 [] 7145946349567 5 1257 [] 7146811947007 8 209023 [] 7164721448233 3 0 [] 7221533856583 3 231 [] 7221547628089 8 0 [231089524098847,924358096395388] 7221547630573 8 0 [] 7224817491547 2 235 [] 7897875953179 2 4319 [] 7958041221121 6 365 [63664329768967] 8036987972347 7 7413 [] 8116744267777 2 0 [64933954142214] 8378863489153 8 1295726461407 [] 8382680800957 2 0 [])))) (middle 13595680071493 4 141039 [] (middle 10581088044157 2 0 [] (middle 9035227273027 4 0 [] (bundle15 8383710199747 6 0 [1073114905567614] 8383775112703 9 1477 [] 8446055856673 4 0 [] 8665556332681 2 0 [] 8721478061431 4 0 [69771824491444] 8726191677757 3 0 [69809533422054] 8727306960769 2 0 [] 8734107094453 1 0 [] 8734552320103 5 0 [] 8794916266537 4 8027857 [] 8794951649443 6 0 [] 8795010891703 13 0 [4503045576551934] 8796067856383 9 4707 [] 8826116239873 2 0 [] 8829301287553 15 0 [72329636147634175]) (bundle14 9508683188479 3 0 [] 9511132776577 1 0 [] 9528517885951 5 86066907733 [] 9600618672769 2 0 [] 9601766379913 8 0 [] 10085060630983 2 0 [] 10164509774633 1 0 [] 10246304355733 2 0 [] 10270700976097 3 241 [] 10383679549937 1 0 [] 10408563674149 3 0 [] 10495545018061 5 2255 [] 10577800228843 1 0 [] 10581047220211 9 14929248847 [21669984706992124])) (middle 11829451665553 1 0 [] (bundle15 10750220992513 6 0 [] 10840414617601 7 5620685 [] 11263629675169 1 0 [] 11264259535999 1 0 [90114076287988] 11354568640771 7 0 [90836549126167,1453384786018687] 11723779088929 9 89506123 [] 11725254432223 6 343 [] 11725907955913 7 3990981 [] 11727384260611 5 1007248148088921 [] 11733568628767 2 96857 [] 11816148666367 4 0 [] 11817568699009 4 0 [] 11817602509441 14 130468135611353 [] 11818216983361 1 343419 [] 11818239524821 3 77521 []) (bundle14 12403724865793 1 0 [] 12527478389893 5 0 [] 12816765148867 2 65247 [] 12899897360521 2 0 [] 12899934267529 2 0 [] 12931816988389 4 716663 [] 13022737502377 2 93671 [] 13048179851137 1 0 [] 13144643988991 7 0 [] 13144704777121 2 0 [105157638216964] 13145264974837 5 0 [] 13149240313411 2 0 [] 13151085199393 9 0 [] 13191354314797 2 0 [105530834518375]))) (middle 17454563983741 1 0 [139636511869924] (middle 15923230612351 1 359 [] (bundle15 13595718969157 4 0 [] 13831241349991 5 1365 [110649930799927] 13832982718477 5 2151 [] 14155026660769 2 0 [] 14156036884993 3 1629 [] 14213961651061 2 0 [] 14215721775037 1 25191 [] 14291858623783 2 0 [] 14291892699019 5 237 [] 14293541978113 1 0 [] 14441318414023 4 26231 [] 14443053939157 1 0 [] 14451440426011 2 0 [] 15314539554463 1 0 [] 15916082442241 7 603 []) (bundle14 16487919356959 2 0 [] 16634429779969 3 78461 [] 16650324188797 4 0 [] 16650371858371 1 0 [] 16757756284201 3 0 [134062050273607] 16765393573783 1 0 [] 16765409034307 3 349 [] 16767390449923 1 0 [] 16767519817729 8 0 [8584970146677247] 17035987771651 7 7360611 [] 17224606117891 6 0 [] 17309130248713 1 0 [] 17354984725153 2 0 [] 17446342674433 4 0 [])) (middle 21159410584351 5 166352451671 [] (bundle15 17454609760129 6 88325385081 [2234190049296510] 17588825891683 3 0 [] 17588930746369 2 0 [] 17589798978907 2 652525 [] 17589836988961 3 1259 [] 17589987184801 4 0 [] 17590038552577 6 60155 [] 17592013553929 10 7356745 [36028443758446590] 17725961542411 1 0 [] 19203418869937 2 341 [] 20170199063989 2 7977951 [] 20317205735437 4 0 [] 20329019549221 1 0 [] 20458942496281 4 1753 [] 20523871827841 1 0 []) (bundle14 21162176088187 8 3291 [] 21163530262129 2 13761369 [] 21360051443713 1 0 [] 21496784541763 8 0 [] 21497899417633 3 0 [687932781364255] 21497961190969 1 0 [] 21499491010561 9 371 [44030957589628927] 21509031985153 1 0 [] 21678265335841 4 0 [173426122686724] 21788704629317 2 0 [348619274069070] 22351309526527 7 0 [] 22527304089727 13 3551 [] 22527304786243 5 0 [] 22709137281541 10 229 [])))))
set_option maxRecDepth 8192 in
theorem t61ok : t61.valid = true := by decide +kernel
def t62 : RowTree := (middle 93802035457657 4 0 [] (middle 40652752076617 1 2403 [] (middle 28886289901057 3 0 [] (middle 27666031824301 2 0 [] (bundle15 23450554985089 13 7551973376837 [] 23636524138453 2 0 [] 25068940683811 3 0 [200551525470484,802206101881948] 25656508386889 2 0 [] 25863643095247 2 349 [] 26042475286537 1 0 [] 26045449062907 2 0 [] 26045489214961 1 0 [] 26045654687743 6 0 [833460950007775] 26096883795841 13 471785310795821766274343618789611 [] 26969301314689 1 359031 [] 27190693174129 1 2033 [] 27317021213593 2 0 [] 27532150339129 2 0 [] 27532150341571 2 0 []) (bundle14 27679942404607 6 617443 [] 28085513307169 6 1601 [] 28089047643103 6 0 [] 28310195922049 1 365 [] 28310221246591 8 613 [] 28310276918401 6 1529 [226482215347204] 28431309199723 4 0 [] 28431397877389 6 829775 [909804732076444] 28583424192583 2 0 [] 28583553363121 1 0 [] 28583594564407 9 0 [] 28587076523743 6 47563 [] 28587083792371 3 0 [228696670338967] 28660481273401 1 329 [])) (middle 34904966439229 2 0 [] (bundle15 31577396643841 8 24895662620533 [1010476692602908] 31832164891993 3 0 [1018629276543774] 31832205595633 1 0 [] 31846461224623 5 61183 [] 32242695882913 2 0 [] 33204929036161 1 6629 [] 33253868175391 7 0 [] 33268859559811 1 365 [] 33300648377581 6 0 [] 33515777278729 1 0 [] 33530977976449 5 231 [] 33533766035233 2 0 [] 33534781186561 1 0 [] 33535007653891 4 48377 [] 33535104647167 6 0 []) (bundle14 34905033015169 12 27261 [71485507615066111] 34938209247877 2 5961 [] 35177827944451 1 0 [] 35177929621507 4 0 [] 35179606869571 2 0 [] 35179765728649 6 189291803318573661143 [] 35183993553691 2 0 [281471948429527] 35184036020737 1 0 [] 35184094183423 7 0 [] 35451990703741 2 81345 [] 36537701458243 1 0 [] 36606765485797 3 0 [] 36606796159519 2 0 [292854369276148] 38035022924929 2 0 []))) (middle 58256642930953 3 349 [] (middle 46909207107457 4 0 [] (bundle15 40985448210433 1 0 [] 42324243125233 1 0 [] 42324352134259 2 42949 [] 42324352176247 2 0 [] 42854676413431 4 8051 [] 42995716816963 2 0 [] 43001130024961 9 1632076570381677 [] 43356447965251 2 55619271 [] 44654803865761 7 944986139177419 [] 44676766745983 12 0 [] 45028643160841 2 0 [] 45049065742081 3 0 [1441570103746590] 45054479637379 1 0 [] 45397868136451 5 631 [1452731780366430] 46901109964801 7 331 []) (bundle14 47261754572803 1 0 [] 50122435298443 3 0 [1603917929550174] 52091257393321 4 1597899424501 [] 52193119821811 1 0 [] 52193518026751 7 24701 [417548144214007,6680770307424127] 52574006334979 1 0 [] 54175952478661 2 0 [] 54494114623387 4 7798727 [] 55366536939103 5 0 [] 56986305369289 1 0 [] 57164026613251 3 1011 [457312212906007] 57174604617727 8 70266861 [] 57321033618943 6 0 [] 57801953203711 3 0 [])) (middle 70368004933123 3 0 [] (bundle15 64829932961161 1 0 [] 67023172849921 4 869 [] 67031227543939 2 0 [] 69201133072969 1 5613 [] 69771824490817 2 0 [] 69806204108803 3 0 [] 69809932918273 1 0 [] 69818436895231 12 128172372178617335 [] 69868373878771 2 0 [] 69873479057407 7 0 [8943805319348094] 69876770470117 1 0 [] 69876970389733 1 0 [] 69904887283699 2 0 [] 69984979384993 1 0 [] 70359751589887 7 0 [9006048203505535]) (bundle14 70368052118593 1 0 [] 70368206127103 12 4716603841 [] 75997298783683 1 0 [] 76061869468681 3 733 [] 76813809624877 1 0 [] 84622401619801 1 0 [] 85429938948163 1 0 [] 85991843725441 3 0 [687934749803527] 86001767809033 2 0 [] 86025789505603 3 27391 [] 86036620247041 1 686969 [] 86723297312137 1 0 [693786378497094] 86723730472963 2 0 [] 90106333988353 1 0 [])))) (middle 440514405313429 1 0 [] (middle 167985946817503 4 0 [] (middle 126366362910721 2 0 [] (bundle15 94523238744439 3 5827167 [] 99298987491841 3 973 [] 100378729250329 6 33374549 [] 104169801036289 2 0 [833358408290311] 104387036053501 9 483 [213784649837570047] 105531641429503 8 0 [54032200411905534] 107027769582463 4 237 [] 107747705804929 11 541060432624902641 [] 107870507912449 4 0 [862964063299591] 112355554347649 4 0 [] 114334371442759 3 365 [] 114335141592139 3 383 [] 114348881084419 3 2137 [] 114348882132979 3 6739 [] 115609909327657 4 237 []) (bundle14 132925739074147 5 0 [17014494601490815] 132966236598439 6 9822683371 [1063729892787510] 134038290989443 2 0 [] 134123772469633 2 0 [] 134139359002657 3 30153 [] 138470497743871 4 0 [] 139636911374209 10 307669 [] 139736747750059 1 0 [1117893982000470] 140718695649577 6 2573296199 [] 147609392330023 3 0 [] 152436803426869 1 0 [1219494427414948] 152455995387943 1 0 [] 153609932662771 1 0 [] 163596516068179 7 45310945 [])) (middle 281472287641609 4 1011293 [] (bundle15 180217016233633 1 0 [] 187603008616321 2 0 [] 210348312234997 1 0 [1682786497879975] 214055539164799 2 0 [] 221467841031463 3 0 [7086970913006814] 223919879532583 1 0 [] 227450785390051 2 0 [1819606283120407] 229416438374443 5 0 [7341326027982175] 268278248992777 1 0 [2146225991942215] 279238133557153 2 0 [] 279244922395099 10 5649592884967446397685 [8935837516643164] 279273273430111 3 16117609 [] 279458199042919 3 0 [] 279493383137293 3 1507 [] 281436854432347 3 0 []) (bundle14 281472829095937 3 0 [] 281474439839743 11 0 [] 295218784660033 3 0 [] 301902994571137 2 0 [] 325075163310103 1 0 [] 327883585183753 1 0 [] 343965734011483 1 0 [] 344185790037889 9 5111 [] 413412674129929 2 0 [] 416679207290497 2 0 [] 416679544334083 1 0 [] 417496775776627 1 0 [3339974206213014] 420628164016009 4 1887444740451 [] 428111078329471 1 1003 []))) (middle 1217118339999967 1 4165 [] (middle 898849524579169 8 10381021 [] (bundle15 453823420202881 2 365 [] 457336954472437 2 0 [] 509518610472841 1 0 [] 562845750335521 1 1217 [] 562877475788833 4 0 [] 562879086198817 4 329 [] 562944433201441 3 0 [] 688289017462471 4 5619 [] 693786543914377 6 591 [] 750321861519427 1 1907 [] 750411832489183 1 0 [] 750416327866369 1 879 [] 756231350517793 1 0 [] 800690385838339 1 6905 [] 881080912407841 1 0 []) (bundle14 904890613798921 3 0 [] 914676770668531 2 0 [] 914679186278401 1 0 [] 916972086718843 2 0 [] 970881028976701 1 0 [] 1064115663122431 1 0 [] 1072494526480513 2 0 [] 1072500599595169 6 6111865 [] 1102174652479489 3 0 [] 1125756024913987 1 0 [] 1125887792669539 3 1117 [] 1125897758834689 4 589 [] 1130796468728449 7 341 [] 1156579674496537 4 0 [])) (middle 2251793370185731 8 169948510931 [] (bundle15 1365043673341951 7 8643061806803 [] 1387580928163873 5 0 [] 1500835518699007 7 3206106491 [] 1512459816397441 7 329 [] 1653663339921409 2 0 [] 1670187820322911 2 81145 [] 1682520706392961 2 0 [] 1682525520137089 2 78679 [] 1683348437402689 1 0 [13466787499221508] 1819606284179377 1 43889 [] 1849558013575201 2 0 [] 2127071578156663 5 0 [] 2129475016851583 1 0 [] 2243230090220929 2 229 [] 2243913518920321 1 0 []) (bundle14 2704309250967553 7 65277 [] 2860967619395329 1 0 [22887740955162628] 3365045708259331 1 0 [] 3619590129469441 6 777596129 [] 3728446259765137 4 29539 [] 5287103135125633 3 0 [169187300324020255] 5549651872664593 3 0 [] 6050566325136001 5 58727 [774472489617408124] 7182624164825089 5 0 [] 10590933888016219 5 583 [84727471104129750] 14913814193531521 4 125376062173 [] 38947786879993441 2 3285 [] 102566450426712193 1 0 [] 137280346708283521 1 0 [])))))
set_option maxRecDepth 8192 in
theorem t62ok : t62.valid = true := by decide +kernel
def t60 : RowTree := middle 22887905746813 1 0 [] t61 t62
theorem t60ok : t60.valid = true := validNode (by decide +kernel) t61ok t62ok
def t56 : RowTree := middle 3545495501197 1 0 [] t57 t60
theorem t56ok : t56.valid = true := validNode (by decide +kernel) t57ok t60ok
def t48 : RowTree := middle 532306060483 6 0 [] t49 t56
theorem t48ok : t48.valid = true := validNode (by decide +kernel) t49ok t56ok
def t32 : RowTree := middle 56450693389 6 63323 [] t33 t48
theorem t32ok : t32.valid = true := validNode (by decide +kernel) t33ok t48ok
def t0 : RowTree := middle 1676465011 8 93779 [] t1 t32
theorem t0ok : t0.valid = true := validNode (by decide +kernel) t1ok t32ok
def pool (w : ℕ) := t0.seek w
theorem pool_valid (w : ℕ) : (pool w).valid = true := t0.seek_valid w t0ok
structure Seal where
  N : ℕ
  t : ℕ
  O : List ℕ
  dead : Dead N t O

def cached (cs : List Seal) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)

theorem cached_sound (cs : List Seal) (N t : ℕ) (O : List ℕ) :
    cached cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn,ht⟩,ho⟩ := h
  simpa only [←hn,←ht,←ho] using c.dead

def pack {N t : ℕ} {O : List ℕ} (h : Dead N t O) : Seal := ⟨N,t,O,h⟩

end SeventeenCore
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
    simp only [collect,directGather_eq,directEntries_eq,directSweep_eq] <;> rfl
end SeventeenCore

/- Independent kernel evaluations of the finite subtrees. -/
namespace SeventeenCore
noncomputable def replayPool (w : ℕ) := directSeek w t0

theorem replayPool_valid (w : ℕ) : (replayPool w).valid = true := by
  unfold replayPool
  rw [directSeek_eq]
  exact pool_valid w

theorem verifyBranch {N t : ℕ} {O : List ℕ} (cs : List Seal)
    (yes : fasterOrdered replayPool (cached cs) 42 N t O = true) : Dead N t O := by
  rw [fasterOrdered_eq] at yes
  exact efficient_sound replayPool replayPool_valid (cached cs) (cached_sound cs) 42 N t O yes
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b0 : Dead 16382 57 [16381,823,127,47,11,61,157] := verifyBranch [] (by decide +kernel)
def g0 := pack b0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b1 : Dead 8192 56 [8191,157,61,11,47,127,823] := verifyBranch [g0] (by decide +kernel)
def g1 := pack b1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b2 : Dead 752 44 [751,127,11,61,103,157] := verifyBranch [] (by decide +kernel)
def g2 := pack b2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b3 : Dead 158 40 [157,103,61,11,47,127] := verifyBranch [g1,g2] (by decide +kernel)
def g3 := pack b3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b4 : Dead 15608 73 [15607,8191,1117,127,2503,12241] := verifyBranch [] (by decide +kernel)
def g4 := pack b4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b5 : Dead 1048574 106 [1048573,524221,131071,6121,43,13,127,313,487] := verifyBranch [] (by decide +kernel)
def g5 := pack b5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b6 : Dead 4194272 117 [4194271,524287,487,313,127,13,43,524221,783487] := verifyBranch [] (by decide +kernel)
def g6 := pack b6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b7 : Dead 524222 86 [524221,131071,6121,43,13,127,313,487] := verifyBranch [g5,g6] (by decide +kernel)
def g7 := pack b7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b8 : Dead 262112 85 [262111,487,313,127,13,43,6121,131071] := verifyBranch [g7] (by decide +kernel)
def g8 := pack b8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b9 : Dead 131072 80 [131071,6121,43,13,127,313,487,8191] := verifyBranch [g8] (by decide +kernel)
def g9 := pack b9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b10 : Dead 6122 50 [6121,43,13,127,313,487] := verifyBranch [g9] (by decide +kernel)
def g10 := pack b10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b11 : Dead 20024 67 [20023,487,127,13,43,1531,8191] := verifyBranch [] (by decide +kernel)
def g11 := pack b11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b12 : Dead 1532 48 [1531,43,13,127,313,487] := verifyBranch [g10,g11] (by decide +kernel)
def g12 := pack b12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b13 : Dead 263072 78 [263071,1951,127,1663,8191,20023] := verifyBranch [] (by decide +kernel)
def g13 := pack b13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b14 : Dead 20024 73 [20023,8191,1663,127,1951,8221] := verifyBranch [g13] (by decide +kernel)
def g14 := pack b14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b15 : Dead 9932 60 [9931,2503,127,61,43,8191] := verifyBranch [] (by decide +kernel)
def g15 := pack b15
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b16 : Dead 1073733344 136 [1073733343,1048573,2503,61,13,5503,1048447,397425151] := verifyBranch [] (by decide +kernel)
def g16 := pack b16
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b17 : Dead 33554168 122 [33554167,1048573,776221,2503,61,13,5503,1048447] := verifyBranch [g16] (by decide +kernel)
def g17 := pack b17
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b18 : Dead 1048574 114 [1048573,776221,2503,61,13,5503,131071,1048447] := verifyBranch [g17] (by decide +kernel)
def g18 := pack b18
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b19 : Dead 572312 108 [572311,388111,8191,2503,61,131071,524287] := verifyBranch [] (by decide +kernel)
def g19 := pack b19
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b20 : Dead 524288 105 [524287,131071,5503,13,61,2503,8191,388111] := verifyBranch [g18,g19] (by decide +kernel)
def g20 := pack b20
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b21 : Dead 63963008 133 [63963007,131071,5503,13,2503,388111,524287,2096893] := verifyBranch [] (by decide +kernel)
def g21 := pack b21
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b22 : Dead 1048448 125 [1048447,499711,131071,5503,13,2503,388111,524287] := verifyBranch [g21] (by decide +kernel)
def g22 := pack b22
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b23 : Dead 524288 118 [524287,388111,8191,2503,13,5503,131071,499711] := verifyBranch [g22] (by decide +kernel)
def g23 := pack b23
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b24 : Dead 1397762 108 [1397761,131071,13,61,191,2503,262111,1048573] := verifyBranch [] (by decide +kernel)
def g24 := pack b24
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b25 : Dead 524288 106 [524287,131071,5503,13,61,127,191,2503,262111] := verifyBranch [g24] (by decide +kernel)
def g25 := pack b25
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b26 : Dead 16777184 117 [16777183,2503,191,127,61,13,5503,524221,4194271] := verifyBranch [] (by decide +kernel)
def g26 := pack b26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b27 : Dead 4194272 112 [4194271,524221,5503,13,61,127,191,2503,524287] := verifyBranch [g26] (by decide +kernel)
def g27 := pack b27
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b28 : Dead 524222 88 [524221,131071,5503,13,61,127,191,2503] := verifyBranch [g27] (by decide +kernel)
def g28 := pack b28
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b29 : Dead 262112 87 [262111,2503,191,127,61,13,5503,131071] := verifyBranch [g25,g28] (by decide +kernel)
def g29 := pack b29
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b30 : Dead 131072 82 [131071,5503,13,61,127,191,2503,8191] := verifyBranch [g20,g23,g29] (by decide +kernel)
def g30 := pack b30
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b31 : Dead 2504 45 [2503,191,127,61,13,43] := verifyBranch [g15,g30] (by decide +kernel)
def g31 := pack b31
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b32 : Dead 524288 104 [524287,131071,16381,1951,13,107671,388111] := verifyBranch [] (by decide +kernel)
def g32 := pack b32
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b33 : Dead 1048574 115 [1048573,131071,313,43,13,262111,499423,776221] := verifyBranch [] (by decide +kernel)
def g33 := pack b33
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b34 : Dead 388112 89 [388111,131071,313,43,13,15607,262111] := verifyBranch [g33] (by decide +kernel)
def g34 := pack b34
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b35 : Dead 262112 85 [262111,15607,191,127,13,43,313,131071] := verifyBranch [g34] (by decide +kernel)
def g35 := pack b35
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b36 : Dead 107672 66 [107671,8191,13,127,191,15607] := verifyBranch [] (by decide +kernel)
def g36 := pack b36
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b37 : Dead 8192 60 [8191,313,43,13,127,191,1951] := verifyBranch [g32,g35,g36] (by decide +kernel)
def g37 := pack b37
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b38 : Dead 158 35 [157,43,13,3,61,127] := verifyBranch [g4,g12,g14,g31,g37] (by decide +kernel)
def g38 := pack b38
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b39 : Dead 3062 47 [3061,823,43,157,487] := verifyBranch [] (by decide +kernel)
def g39 := pack b39
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b40 : Dead 131072 92 [131071,20023,8191,43,823,15583,24571] := verifyBranch [] (by decide +kernel)
def g40 := pack b40
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b41 : Dead 2504 41 [2503,487,43,3,823] := verifyBranch [g40] (by decide +kernel)
def g41 := pack b41
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b42 : Dead 13184 64 [13183,8191,43,61,313,12241] := verifyBranch [] (by decide +kernel)
def g42 := pack b42
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b43 : Dead 6122 50 [6121,61,103,313,5503] := verifyBranch [] (by decide +kernel)
def g43 := pack b43
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b44 : Dead 8192 64 [8191,2503,61,103,1531,5503] := verifyBranch [] (by decide +kernel)
def g44 := pack b44
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b45 : Dead 131072 75 [131071,3061,103,61,43,2503,8191] := verifyBranch [] (by decide +kernel)
def g45 := pack b45
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b46 : Dead 131072 90 [131071,8191,1951,103,1531,5503,40063] := verifyBranch [] (by decide +kernel)
def g46 := pack b46
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b47 : Dead 1532 41 [1531,313,103,61,43] := verifyBranch [g42,g43,g44,g45,g46] (by decide +kernel)
def g47 := pack b47
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b48 : Dead 8192 46 [8191,257,103,61,313] := verifyBranch [] (by decide +kernel)
def g48 := pack b48
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b49 : Dead 158 31 [157,43,3,61,103] := verifyBranch [g39,g41,g47,g48] (by decide +kernel)
def g49 := pack b49
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b50 : Dead 524288 110 [524287,16381,12241,823,127,79,43,15607,131071] := verifyBranch [] (by decide +kernel)
def g50 := pack b50
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b51 : Dead 499424 96 [499423,16381,12241,823,127,79,43,131071] := verifyBranch [] (by decide +kernel)
def g51 := pack b51
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b52 : Dead 16382 74 [16381,12241,823,127,79,43,15607] := verifyBranch [g50,g51] (by decide +kernel)
def g52 := pack b52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b53 : Dead 6122 56 [6121,1951,823,127,79,43] := verifyBranch [g52] (by decide +kernel)
def g53 := pack b53
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b54 : Dead 524288 108 [524287,131071,12241,5503,823,127,79,499423] := verifyBranch [] (by decide +kernel)
def g54 := pack b54
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b55 : Dead 15608 67 [15607,79,127,823,5503,12241] := verifyBranch [g54] (by decide +kernel)
def g55 := pack b55
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b56 : Dead 1048448 125 [1048447,131071,13183,5503,61,127,631,97927,524287] := verifyBranch [] (by decide +kernel)
def g56 := pack b56
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b57 : Dead 13184 79 [13183,8191,5503,61,127,631,12241] := verifyBranch [g56] (by decide +kernel)
def g57 := pack b57
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b58 : Dead 12242 72 [12241,631,127,61,103,5503,8191] := verifyBranch [g57] (by decide +kernel)
def g58 := pack b58
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b59 : Dead 131072 100 [131071,16381,631,127,103,5503,15607,48991] := verifyBranch [] (by decide +kernel)
def g59 := pack b59
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b60 : Dead 524288 131 [524287,499423,131071,13183,5503,1531,127,631,524221] := verifyBranch [] (by decide +kernel)
def g60 := pack b60
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b61 : Dead 195968 108 [195967,15607,8191,631,127,5503,13183,131071] := verifyBranch [] (by decide +kernel)
def g61 := pack b61
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b62 : Dead 13184 81 [13183,5503,1531,127,631,1951,8191] := verifyBranch [g60,g61] (by decide +kernel)
def g62 := pack b62
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b63 : Dead 524288 104 [524287,8191,1951,631,127,43,103,3061,131071] := verifyBranch [] (by decide +kernel)
def g63 := pack b63
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b64 : Dead 210944 96 [210943,8191,1951,631,127,43,3061,131071] := verifyBranch [] (by decide +kernel)
def g64 := pack b64
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b65 : Dead 1952 54 [1951,631,127,43,103,1531] := verifyBranch [g59,g62,g63,g64] (by decide +kernel)
def g65 := pack b65
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b66 : Dead 8192 69 [8191,1531,103,79,127,487,5503] := verifyBranch [] (by decide +kernel)
def g66 := pack b66
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b67 : Dead 3062 50 [3061,487,127,79,43,103] := verifyBranch [] (by decide +kernel)
def g67 := pack b67
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b68 : Dead 384 44 [383,103,61,43,79,127] := verifyBranch [g53,g55,g58,g65,g66,g67] (by decide +kernel)
def g68 := pack b68
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b69 : Dead 8192 59 [8191,823,127,79,257,1951] := verifyBranch [] (by decide +kernel)
def g69 := pack b69
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b70 : Dead 1952 48 [1951,127,79,43,103,191] := verifyBranch [] (by decide +kernel)
def g70 := pack b70
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b71 : Dead 128 37 [127,79,43,3,61,103] := verifyBranch [g68,g69,g70] (by decide +kernel)
def g71 := pack b71
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b72 : Dead 524288 95 [524287,16381,5503,127,61,59,823,131071] := verifyBranch [] (by decide +kernel)
def g72 := pack b72
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b73 : Dead 262112 81 [262111,7933,127,47,13,5503,160183] := verifyBranch [] (by decide +kernel)
def g73 := pack b73
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b74 : Dead 524288 114 [524287,131071,5503,13,47,127,7933,20023,262111] := verifyBranch [] (by decide +kernel)
def g74 := pack b74
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b75 : Dead 524288 115 [524287,20023,7933,127,47,13,5503,131071,524221] := verifyBranch [] (by decide +kernel)
def g75 := pack b75
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b76 : Dead 262112 95 [262111,20023,7933,127,47,13,5503,131071] := verifyBranch [g74,g75] (by decide +kernel)
def g76 := pack b76
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b77 : Dead 524288 112 [524287,131071,8191,5503,13,47,127,7933,160183] := verifyBranch [] (by decide +kernel)
def g77 := pack b77
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b78 : Dead 160184 93 [160183,7933,127,47,13,5503,8191,131071] := verifyBranch [g77] (by decide +kernel)
def g78 := pack b78
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b79 : Dead 131072 90 [131071,8191,5503,13,47,127,7933,20023] := verifyBranch [g76,g78] (by decide +kernel)
def g79 := pack b79
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b80 : Dead 8192 70 [8191,5503,2503,13,47,127,7933] := verifyBranch [g73,g79] (by decide +kernel)
def g80 := pack b80
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b81 : Dead 524288 108 [524287,131071,3967,2503,43,47,52813,262111] := verifyBranch [] (by decide +kernel)
def g81 := pack b81
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b82 : Dead 8192 63 [8191,3301,47,43,2503,3967] := verifyBranch [g81] (by decide +kernel)
def g82 := pack b82
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b83 : Dead 3968 50 [3967,2503,43,47,3301] := verifyBranch [g82] (by decide +kernel)
def g83 := pack b83
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b84 : Dead 3302 43 [3301,47,31,43,2503] := verifyBranch [g83] (by decide +kernel)
def g84 := pack b84
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b85 : Dead 40064 74 [40063,7933,1663,43,47,127,8191] := verifyBranch [] (by decide +kernel)
def g85 := pack b85
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b86 : Dead 253952 92 [253951,8191,1663,43,47,127,2503,131071] := verifyBranch [] (by decide +kernel)
def g86 := pack b86
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b87 : Dead 131072 90 [131071,8191,1663,43,47,127,2503,63487] := verifyBranch [] (by decide +kernel)
def g87 := pack b87
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b88 : Dead 8192 62 [8191,1663,43,31,47,127,2503] := verifyBranch [g86,g87] (by decide +kernel)
def g88 := pack b88
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b89 : Dead 1664 46 [1663,43,31,47,127,313] := verifyBranch [g85,g88] (by decide +kernel)
def g89 := pack b89
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b90 : Dead 318008 77 [318007,8191,47,13,43,991,131071] := verifyBranch [] (by decide +kernel)
def g90 := pack b90
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b91 : Dead 524288 98 [524287,131071,991,43,13,47,127,313,262111] := verifyBranch [] (by decide +kernel)
def g91 := pack b91
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b92 : Dead 770048 113 [770047,524221,131071,991,43,13,127,313,524287] := verifyBranch [] (by decide +kernel)
def g92 := pack b92
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b93 : Dead 524288 99 [524287,313,127,47,13,43,991,131071,524221] := verifyBranch [g92] (by decide +kernel)
def g93 := pack b93
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b94 : Dead 131072 74 [131071,991,43,13,47,127,313,8191] := verifyBranch [g90,g91,g93] (by decide +kernel)
def g94 := pack b94
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b95 : Dead 8192 57 [8191,313,127,47,13,43,991] := verifyBranch [g94] (by decide +kernel)
def g95 := pack b95
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b96 : Dead 131072 64 [131071,43,13,47,127,313,7927] := verifyBranch [] (by decide +kernel)
def g96 := pack b96
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b97 : Dead 524288 92 [524287,131071,127,79,43,47,991,210943] := verifyBranch [] (by decide +kernel)
def g97 := pack b97
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b98 : Dead 131072 62 [131071,127,79,43,47,103,991] := verifyBranch [g97] (by decide +kernel)
def g98 := pack b98
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b99 : Dead 104 33 [103,47,31,43,79] := verifyBranch [g98] (by decide +kernel)
def g99 := pack b99
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b100 : Dead 752 37 [751,103,5,43,487] := verifyBranch [] (by decide +kernel)
def g100 := pack b100
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b101 : Dead 4194272 107 [4194271,6007,43,13,79,16381,499423,1048573] := verifyBranch [] (by decide +kernel)
def g101 := pack b101
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b102 : Dead 752 35 [751,61,43,13,79] := verifyBranch [g101] (by decide +kernel)
def g102 := pack b102
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b103 : Dead 8192 47 [8191,79,47,13,43,487] := verifyBranch [] (by decide +kernel)
def g103 := pack b103
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b104 : Dead 48 26 [47,31,5,13,43] := verifyBranch [g80,g84,g89,g95,g96,g99,g100,g102,g103] (by decide +kernel)
def g104 := pack b104
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b105 : Dead 44 22 [43,13,3,5,31] := verifyBranch [g38,g49,g71,g72,g104] (by decide +kernel)
def g105 := pack b105
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem b106 : Dead 32 20 [31,11,5,3,13] := verifyBranch [g3,g105] (by decide +kernel)
def g106 := pack b106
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
open Finset SeventeenCore in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro V pr ledger below
  by_contra! near
  apply b106 V
  obtain ⟨e,he⟩ := (ledger_iff _ _).mp ledger
  have hv : (∏ p ∈ V,(p+1)) ∣ 2^e*66495*(∏ p ∈ V,p) := by simpa only [Nat.mul_assoc] using he
  refine ⟨fun p hp => ⟨(pr p hp).1,by have := (pr p hp).2.1; omega⟩,?_,?_,?_,fun q h => (pr q h).2.1,⟨e,hv⟩,below,near⟩
  · exact (by decide : ∀ q ∈ [31,11,5,3,13], Nat.Prime q)
  · intro q h hV
    have small := (by decide : ∀ k ∈ [31,11,5,3,13], k<32) q h
    have := (pr q hV).2.1
    omega
  · intro q h hV
    change q ∈ insert 3 ({17,23,137,547}:Finset ℕ) at h
    rcases Finset.mem_insert.mp h with eq|bad
    · have := (pr q hV).2.1; omega
    · exact (pr q hV).2.2 bad
