import Erdos1052ElevenExchange
import ArothElevenInput

/-! Combining the explicit witness in @aroth01's published 77-node proof with the
finite binary-source exclusions. The imported proof is byte-for-byte the upstream file. -/
namespace ElevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem aroth_explicit_63 : ∀ n:ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) → n.factorization 11=2 →
    padicValNat 2 n%4=2 → padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 →
    7∣n → ¬13∣n → padicValNat 2 n ≤ 63 := by
  run_tac
    let .thmInfo info ← Lean.getConstInfo ``OMA.P_Erdos1052_z11_e2.step_proof
      | throwError "expected the upstream theorem"
    let term := info.value.consumeMData
    unless term.getAppFn.isConstOf ``Exists.intro do
      throwError "the upstream proof no longer exposes its explicit cutoff"
    let cert := term.getAppArgs.back!
    let goal ← Lean.Elab.Tactic.getMainGoal
    unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType cert) (← goal.getType) do
      throwError "the published cutoff differs from 63"
    goal.assign cert

/-- The full square case from the previously bounded branch is empty. -/
theorem no_eleven_square {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (e:n.factorization 11=2)
    (a4:padicValNat 2 n%4=2) (a20:padicValNat 2 n%20≠10) (a28:padicValNat 2 n%28≠14)
    (h7:7∣n) (h13:¬13∣n) : False := by
  obtain ⟨pp,b⟩ := actual_balance h unique
  rw [e] at b
  obtain ⟨child,_,_,_,_,_,root,_⟩ :=
    facts pp (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) b
  have p61 := root 61 (by decide) (by decide) (by decide) (by decide)
  have p31 := child 31 (by decide) (by decide) (by decide) 61 p61 (by decide)
  have outside : 13 ∉ simpleSet n := fun p=>h13 ((mem_simple h (by decide) (by decide) (by decide)).mp p)
  exact (not_lt_of_ge (aroth_explicit_63 n h unique e a4 a20 a28 h7 h13))
    (binary_above_63 pp b a4 a20 a28 p31 outside)
end ElevenTransfer

/- A finite exact test for a return of six copies of 11. We reuse @aroth01's
squarefree subproduct lemmas from the published eleven-square proof. -/
namespace ElevenTransfer.Six
open Finset
open OMA.P_Erdos1052_z11_e2 (subProds mem_subProds dvd_of_primes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def G : ℚ := 1+1/(11:ℚ)^8

structure Context (R : Finset ℕ) : Prop where
  prime : ∀ p∈R, p.Prime ∧ p≠2
  child : ∀ q, q.Prime → q≠2 → q≠11 → ∀ p∈R, q∣p+1 → q∈R
  simple : ∀ q, q.Prime → q≠2 → q≠11 → ∀ p∈R, ¬q*q∣p+1

/-- The remaining primes have excess z/g and at most b powers of 2 in their shifts. -/
structure State (R S : Finset ℕ) (g z : ℚ) (K : List ℕ) (lo b : ℕ) : Prop where
  ctx : Context R
  cover : R = K.toFinset ∪ S
  known : ∀ p∈K,p∈R
  low : ∀ p∈S,lo ≤ p
  bud : ∑ p∈S,(p+1).factorization 2 ≤ b
  gain : 1<g ∧ g ≤ G
  eqn : g*weight S=z

theorem cardinal {R S g z K lo b} (st:State R S g z K lo b) : S.card ≤ b := by
  have rs : S ⊆ R := fun p h=>st.cover ▸ mem_union_right _ h
  have cost (p) (h:p∈S) : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
      (Even.two_dvd (((st.ctx.prime p (rs h)).1.odd_of_ne_two (st.ctx.prime p (rs h)).2).add_odd odd_one))
  simpa using (Finset.sum_le_sum cost).trans st.bud

theorem min_le {R S g z K lo b} {H : ℕ} (st:State R S g z K lo b)
    (hi:G*(1+1/((H:ℚ)+1))^b < z) : ∃ p∈S, p ≤ H ∧ ∀ q∈S,p ≤ q := by
  have base : 1 ≤ 1+1/((H:ℚ)+1) := le_add_of_nonneg_right (by positivity)
  have existsSmall : ∃ q∈S, q ≤ H := by
    by_contra! none
    have each (q) (hq:q∈S) : 1+1/(q:ℚ) ≤ 1+1/((H:ℚ)+1) := by
      have x : (H:ℚ)+1 ≤ q := by exact_mod_cast (show H+1 ≤ q from none q hq)
      gcongr
    have pw : weight S ≤ (1+1/((H:ℚ)+1))^S.card := by
      unfold weight
      simpa only [Finset.prod_const] using (Finset.prod_le_prod
        (fun (q:ℕ) (_:q∈S)=>show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity) each)
    have pwt := pw.trans (pow_le_pow_right₀ base (cardinal st))
    exact (not_le_of_gt hi) (st.eqn ▸ mul_le_mul st.gain.2 pwt (le_trans (by decide) (weight_one S)) (by norm_num [G]))
  obtain ⟨q,hq,small⟩ := existsSmall
  let sn : S.Nonempty := ⟨q,hq⟩
  exact ⟨S.min' sn,S.min'_mem sn,(S.min'_le q hq).trans small,fun r hr=>S.min'_le r hr⟩

theorem eligible {R S g z K lo b H q} (st:State R S g z K lo b) (hq:q∈S) (qb:q ≤ H)
    (least:∀ p∈S,q ≤ p) :
    ∃ d∈subProds K, ∃ i∈List.range (b+1), ∃ j∈List.range (Nat.log 11 (H+1)+1),
      2^i*(11^j*d)-1=q := by
  have rs : S ⊆ R := fun p h=>st.cover ▸ mem_union_right _ h
  have qr := rs hq
  obtain ⟨i,u,hu,eqi⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
  have up : 0<u := Nat.pos_of_ne_zero (fun hz=>hu (hz ▸ dvd_zero 2))
  obtain ⟨j,d,hd,eqj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=u) up.ne' 11 (by decide)
  have divides : d∣q+1 := ⟨2^i*11^j,by rw [eqi,eqj];ring⟩
  have cop (v:ℕ) (vd:v∣d) : v≠2 ∧ v≠11 :=
    ⟨fun h=>hu (eqj ▸ dvd_mul_of_dvd_right (h ▸ vd) _),fun h=>hd (h ▸ vd)⟩
  have inK (v) (pv:v.Prime) (vd:v∣d) : v∈K := by
    obtain ⟨v2,v11⟩ := cop v vd
    have vq := vd.trans divides
    have mem := st.ctx.child v pv v2 v11 q qr vq
    rw [st.cover] at mem
    rcases mem_union.mp mem with hk|hs
    · exact List.mem_toFinset.mp hk
    · have t := two_mul_le pv v2 (st.ctx.prime q qr).1 (st.ctx.prime q qr).2 vq
      have := least v hs;have := pv.two_le;omega
  have dK : d∣K.prod := dvd_of_primes (fun p pp h=>by
    obtain ⟨p2,p11⟩ := cop p ((dvd_mul_right p p).trans h)
    exact st.ctx.simple p pp p2 p11 q qr (h.trans divides))
    (fun p pp h => List.dvd_prod (inK p pp h))
  have idv : 2^i∣q+1 := ⟨u,eqi⟩
  have icap := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp idv
  have iq : (q+1).factorization 2 ≤ ∑ p∈S,(p+1).factorization 2 :=
    Finset.single_le_sum (fun p _ => Nat.zero_le ((p+1).factorization 2)) hq
  have jd : 11^j∣q+1 := ⟨2^i*d,by rw [eqi,eqj];ring⟩
  have jp : 11^j ≤ H+1 := (Nat.le_of_dvd (by omega) jd).trans (Nat.add_le_add_right qb 1)
  exact ⟨d,mem_subProds K (fun p hp=>(st.ctx.prime p (st.known p hp)).1) d dK,i,
    List.mem_range.mpr (Nat.lt_succ_of_le (icap.trans (iq.trans st.bud))), j,
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) jp)),by rw [←eqj,←eqi];omega⟩

def valid (K L F : List ℕ) (lo b H : ℕ) : Bool :=
  (subProds K).all fun d=>(List.range (b+1)).all fun i=>(List.range (Nat.log 11 (H+1)+1)).all fun j=>
    let q := 2^i*(11^j*d)-1
    i==0 || q<lo || H<q || L.contains q || F.any (fun f=>1<f && f<q && q%f==0)

theorem descend {R S g z K lo b} {H : ℕ} {L F : List ℕ} (st:State R S g z K lo b)
    (hi:G*(1+1/((H:ℚ)+1))^b < z) (ch:valid K L F lo b H=true) :
    ∃ q∈L, State R (S.erase q) g (z/(1+1/(q:ℚ))) (q::K) (q+1) (b-(q+1).factorization 2) := by
  obtain ⟨q,hq,small,least⟩ := min_le st hi
  have qr : q∈R := st.cover ▸ mem_union_right _ hq
  have pp := st.ctx.prime q qr
  obtain ⟨d,dm,i,im,j,jm,eqn⟩ := eligible st hq small least
  simp only [valid,List.all_eq_true] at ch
  have tested := ch d dm i im j jm
  rw [eqn] at tested
  have nonzero : i≠0 := by
    -- Exclude the zero-valuation entry by parity only when the factor is odd.
    -- A subproduct of simple odd primes is odd.
    have oddD : ∀ (V:List ℕ), (∀ v∈V, Odd v) → ∀ x∈subProds V, Odd x := by
      intro V; induction V with
      | nil => intro _ x hx; have : x=1 := List.mem_singleton.mp hx;exact this ▸ odd_one
      | cons v V ih =>
        intro oddv x hx
        have vt : ∀ y∈V,Odd y := fun y hy=>oddv y (List.mem_cons_of_mem _ hy)
        rcases List.mem_append.mp hx with hx|hx
        · exact ih vt x hx
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact (oddv v List.mem_cons_self).mul (ih vt y hy)
    have od := oddD K (fun v hv=>(st.ctx.prime v (st.known v hv)).1.odd_of_ne_two (st.ctx.prime v (st.known v hv)).2) d dm
    intro z0
    rw [z0,pow_zero,one_mul] at eqn
    have val := ((by decide : Odd (11:ℕ)).pow (n:=j)).mul od
    have h := Nat.odd_iff.mp val
    have hqodd := Nat.odd_iff.mp (pp.1.odd_of_ne_two pp.2)
    omega
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem,List.any_eq_true,
    Bool.and_eq_true] at tested
  have inL : q∈L := by
    rcases tested with (((h|h)|h)|h) | ⟨f,_,⟨f1,fs⟩,fd⟩
    · exact (nonzero h).elim
    · exact (not_lt_of_ge (st.low q hq) h).elim
    · exact (not_lt_of_ge small h).elim
    · exact h
    · rcases (Nat.dvd_prime pp.1).mp (Nat.dvd_of_mod_eq_zero fd) with h|h <;> omega
  refine ⟨q,inL,st.ctx,?_,?_,?_,?_,st.gain,?_⟩
  · rw [st.cover,List.toFinset_cons,insert_union,←Finset.union_insert,Finset.insert_erase hq]
  · intro p hp; rcases List.mem_cons.mp hp with rfl|hp
    · exact qr
    · exact st.known p hp
  · intro p hp; have := least p (mem_of_mem_erase hp);have := ne_of_mem_erase hp;omega
  · have bud := st.bud;rw [←Finset.add_sum_erase S (fun p:ℕ=>(p+1).factorization 2) hq] at bud;omega
  · apply (eq_div_iff (by positivity : 1+1/(q:ℚ) ≠ 0)).mpr
    rw [←st.eqn];unfold weight;rw [←mul_prod_erase S _ hq];ring
theorem overweight {R S g z K lo b} (st:State R S g z K lo b) (h:z ≤ 1) : False := by
  have bigger := lt_mul_of_one_lt_left (lt_of_lt_of_le (by decide : (0:ℚ)<1) (weight_one S)) st.gain.1
  exact (not_lt_of_ge h) ((weight_one S).trans_lt (bigger.trans_eq st.eqn))
end ElevenTransfer.Six

/- Exact six-return certificate. Each branch is an exhaustive finite subproduct check. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
namespace ElevenTransfer.Six
open Finset

private theorem node2 {R S : Finset ℕ} {g : ℚ} (st:State R S g (14679168/19487171:ℚ) [3,7,43,127] 4 6) : False := by
  exact overweight st (by norm_num)

private theorem node3 {R S : Finset ℕ} {g : ℚ} (st:State R S g (17125696/19487171:ℚ) [7,7,43,127] 8 5) : False := by
  exact overweight st (by norm_num)

private theorem node4 {R S : Finset ℕ} {g : ℚ} (st:State R S g (18174208/19487171:ℚ) [13,7,43,127] 14 7) : False := by
  exact overweight st (by norm_num)

private theorem node5 {R S : Finset ℕ} {g : ℚ} (st:State R S g (18960592/19487171:ℚ) [31,7,43,127] 32 3) : False := by
  exact overweight st (by norm_num)

private theorem node6 {R S : Finset ℕ} {g : ℚ} (st:State R S g (210401408/214358881:ℚ) [43,7,43,127] 44 6) : False := by
  exact overweight st (by norm_num)

private theorem node7 {R S : Finset ℕ} {g : ℚ} (st:State R S g (19419316/19487171:ℚ) [127,7,43,127] 128 1) : False := by
  exact overweight st (by norm_num)

private theorem node8 {R S : Finset ℕ} {g : ℚ} (st:State R S g (19484848/19487171:ℚ) [223,7,43,127] 224 3) : False := by
  exact overweight st (by norm_num)

private theorem node10 {R S : Finset ℕ} {g : ℚ} (st:State R S g (25858752448/25937424601:ℚ) [307,241,7,43,127] 308 5) : False := by
  exact overweight st (by norm_num)

private theorem node11 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2354535296/2357947691:ℚ) [601,241,7,43,127] 602 6) : False := by
  exact overweight st (by norm_num)

private theorem node12 {R S : Finset ℕ} {g : ℚ} (st:State R S g (285078005408/285311670611:ℚ) [967,241,7,43,127] 968 4) : False := by
  exact overweight st (by norm_num)

private theorem node13 {R S : Finset ℕ} {g : ℚ} (st:State R S g (25921925296/25937424601:ℚ) [1231,241,7,43,127] 1232 3) : False := by
  exact overweight st (by norm_num)

private theorem node14 {R S : Finset ℕ} {g : ℚ} (st:State R S g (285204351104/285311670611:ℚ) [1693,241,7,43,127] 1694 6) : False := by
  exact overweight st (by norm_num)

private theorem node15 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2357126528/2357947691:ℚ) [1777,241,7,43,127] 1778 6) : False := by
  exact overweight st (by norm_num)

private theorem node16 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2357753984/2357947691:ℚ) [3373,241,7,43,127] 3374 6) : False := by
  exact overweight st (by norm_num)

private theorem node18 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138185476982/3138428376721:ℚ) [9631,5323,241,7,43,127] 9632 0) : False := by
  exact overweight st (by norm_num)

private theorem node19 {R S : Finset ℕ} {g : ℚ} (st:State R S g (379745858400338/379749833583241:ℚ) [27103,5323,241,7,43,127] 27104 0) : False := by
  exact overweight st (by norm_num)

private theorem node20 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138400994606/3138428376721:ℚ) [28447,5323,241,7,43,127] 28448 0) : False := by
  exact overweight st (by norm_num)

private theorem node22 {R S : Finset ℕ} {g : ℚ} (st:State R S g (379748262321616/379749833583241:ℚ) [74521,58321,5323,241,7,43,127] 74522 3) : False := by
  exact overweight st (by norm_num)

private theorem node23 {R S : Finset ℕ} {g : ℚ} (st:State R S g (91519455386551444/91519709893561081:ℚ) [82903,58321,5323,241,7,43,127] 82904 1) : False := by
  exact overweight st (by norm_num)

private theorem node25 {R S : Finset ℕ} {g : ℚ} (st:State R S g (81402412781519886779546/81402749386839761113321:ℚ) [204973,117127,58321,5323,241,7,43,127] 204974 0) : False := by
  exact overweight st (by norm_num)

private theorem node24 {R S : Finset ℕ} {g : ℚ} (st:State R S g (5559921447904252828/5559917313492231481:ℚ) [117127,58321,5323,241,7,43,127] 117128 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1353281) (L:=[204973]) (F:=[3,5,13,17,19,31,37,59,433,1093])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (5559921447904252828/5559917313492231481:ℚ)/(1+1/((204973:ℕ):ℚ))=(81402412781519886779546/81402749386839761113321:ℚ) := by norm_num
  have b : 1-(204973+1).factorization 2=0 := by decide +kernel
  rw [z,b] at child
  exact node25 child

private theorem node28 {R S : Finset ℕ} {g : ℚ} (st:State R S g (61158968017864615946/61159090448414546291:ℚ) [468421,234211,204973,58321,5323,241,7,43,127] 468422 0) : False := by
  exact overweight st (by norm_num)

private theorem node29 {R S : Finset ℕ} {g : ℚ} (st:State R S g (428113540885595888822/428113633138901824037:ℚ) [2869621,234211,204973,58321,5323,241,7,43,127] 2869622 0) : False := by
  exact overweight st (by norm_num)

private theorem node27 {R S : Finset ℕ} {g : ℚ} (st:State R S g (61159098581968312972/61159090448414546291:ℚ) [234211,204973,58321,5323,241,7,43,127] 234212 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=7792713) (L:=[468421,2869621]) (F:=[3,5,7,11,13,17,19,31,37,409,457,1093])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (61159098581968312972/61159090448414546291:ℚ)/(1+1/((468421:ℕ):ℚ))=(61158968017864615946/61159090448414546291:ℚ) := by norm_num
    have b : 1-(468421+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node28 child
  · have z : (61159098581968312972/61159090448414546291:ℚ)/(1+1/((2869621:ℕ):ℚ))=(428113540885595888822/428113633138901824037:ℚ) := by norm_num
    have b : 1-(2869621+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node29 child

private theorem node31 {R S : Finset ℕ} {g : ℚ} (st:State R S g (428113587076725798938/428113633138901824037:ℚ) [2869621,240283,204973,58321,5323,241,7,43,127] 2869622 0) : False := by
  exact overweight st (by norm_num)

private theorem node32 {R S : Finset ℕ} {g : ℚ} (st:State R S g (428113609000188072398/428113633138901824037:ℚ) [3363961,240283,204973,58321,5323,241,7,43,127] 3363962 0) : False := by
  exact overweight st (by norm_num)

private theorem node30 {R S : Finset ℕ} {g : ℚ} (st:State R S g (61159105180703456788/61159090448414546291:ℚ) [240283,204973,58321,5323,241,7,43,127] 240284 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=4233349) (L:=[2869621,3363961]) (F:=[3,5,7,11,17,19,31,37,457,1093])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (61159105180703456788/61159090448414546291:ℚ)/(1+1/((2869621:ℕ):ℚ))=(428113587076725798938/428113633138901824037:ℚ) := by norm_num
    have b : 1-(2869621+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node31 child
  · have z : (61159105180703456788/61159090448414546291:ℚ)/(1+1/((3363961:ℕ):ℚ))=(428113609000188072398/428113633138901824037:ℚ) := by norm_num
    have b : 1-(3363961+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node32 child

private theorem node33 {R S : Finset ℕ} {g : ℚ} (st:State R S g (4709254535062041550862/4709249964527920064407:ℚ) [291367,204973,58321,5323,241,7,43,127] 291368 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node34 {R S : Finset ℕ} {g : ℚ} (st:State R S g (38919461978735389262/38919421194445620367:ℚ) [298087,204973,58321,5323,241,7,43,127] 298088 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node35 {R S : Finset ℕ} {g : ℚ} (st:State R S g (5559929875153645946/5559917313492231481:ℚ) [466567,204973,58321,5323,241,7,43,127] 466568 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node36 {R S : Finset ℕ} {g : ℚ} (st:State R S g (7400271580163953789756/7400249944258160101211:ℚ) [676147,204973,58321,5323,241,7,43,127] 676148 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=342583) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node26 {R S : Finset ℕ} {g : ℚ} (st:State R S g (5559941791834155184/5559917313492231481:ℚ) [204973,58321,5323,241,7,43,127] 204974 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=682134) (L:=[234211,240283,291367,298087,466567,676147]) (F:=[3,5,7,11,13,19,31,37,79,211])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (5559941791834155184/5559917313492231481:ℚ)/(1+1/((234211:ℕ):ℚ))=(61159098581968312972/61159090448414546291:ℚ) := by norm_num
    have b : 3-(234211+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node27 child
  · have z : (5559941791834155184/5559917313492231481:ℚ)/(1+1/((240283:ℕ):ℚ))=(61159105180703456788/61159090448414546291:ℚ) := by norm_num
    have b : 3-(240283+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node30 child
  · have z : (5559941791834155184/5559917313492231481:ℚ)/(1+1/((291367:ℕ):ℚ))=(4709254535062041550862/4709249964527920064407:ℚ) := by norm_num
    have b : 3-(291367+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node33 child
  · have z : (5559941791834155184/5559917313492231481:ℚ)/(1+1/((298087:ℕ):ℚ))=(38919461978735389262/38919421194445620367:ℚ) := by norm_num
    have b : 3-(298087+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node34 child
  · have z : (5559941791834155184/5559917313492231481:ℚ)/(1+1/((466567:ℕ):ℚ))=(5559929875153645946/5559917313492231481:ℚ) := by norm_num
    have b : 3-(466567+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node35 child
  · have z : (5559941791834155184/5559917313492231481:ℚ)/(1+1/((676147:ℕ):ℚ))=(7400271580163953789756/7400249944258160101211:ℚ) := by norm_num
    have b : 3-(676147+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node36 child

private theorem node38 {R S : Finset ℕ} {g : ℚ} (st:State R S g (45949768917134222/45949729863572161:ℚ) [240283,234211,58321,5323,241,7,43,127] 240284 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node37 {R S : Finset ℕ} {g : ℚ} (st:State R S g (4177269104455496/4177248169415651:ℚ) [234211,58321,5323,241,7,43,127] 234212 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=399441) (L:=[240283]) (F:=[3])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (4177269104455496/4177248169415651:ℚ)/(1+1/((240283:ℕ):ℚ))=(45949768917134222/45949729863572161:ℚ) := by norm_num
  have b : 2-(240283+1).factorization 2=0 := by decide +kernel
  rw [z,b] at child
  exact node38 child

private theorem node39 {R S : Finset ℕ} {g : ℚ} (st:State R S g (4177269555160184/4177248169415651:ℚ) [240283,58321,5323,241,7,43,127] 240284 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=391015) (L:=[]) (F:=[3])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node40 {R S : Finset ℕ} {g : ℚ} (st:State R S g (45949998634571788/45949729863572161:ℚ) [291367,58321,5323,241,7,43,127] 291368 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=171099) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node41 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1006722761873070386/1006716808829171891:ℚ) [296911,58321,5323,241,7,43,127] 296912 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node42 {R S : Finset ℕ} {g : ℚ} (st:State R S g (379752084213388/379749833583241:ℚ) [298087,58321,5323,241,7,43,127] 298088 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=168864) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node21 {R S : Finset ℕ} {g : ℚ} (st:State R S g (379753358177312/379749833583241:ℚ) [58321,5323,241,7,43,127] 58322 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=431192) (L:=[74521,82903,117127,204973,234211,240283,291367,296911,298087]) (F:=[3,5,7,13,19,23,37,41,47,59,79,199])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((74521:ℕ):ℚ))=(379748262321616/379749833583241:ℚ) := by norm_num
    have b : 4-(74521+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node22 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((82903:ℕ):ℚ))=(91519455386551444/91519709893561081:ℚ) := by norm_num
    have b : 4-(82903+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node23 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((117127:ℕ):ℚ))=(5559921447904252828/5559917313492231481:ℚ) := by norm_num
    have b : 4-(117127+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node24 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((204973:ℕ):ℚ))=(5559941791834155184/5559917313492231481:ℚ) := by norm_num
    have b : 4-(204973+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node26 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((234211:ℕ):ℚ))=(4177269104455496/4177248169415651:ℚ) := by norm_num
    have b : 4-(234211+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node37 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((240283:ℕ):ℚ))=(4177269555160184/4177248169415651:ℚ) := by norm_num
    have b : 4-(240283+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node39 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((291367:ℕ):ℚ))=(45949998634571788/45949729863572161:ℚ) := by norm_num
    have b : 4-(291367+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node40 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((296911:ℕ):ℚ))=(1006722761873070386/1006716808829171891:ℚ) := by norm_num
    have b : 4-(296911+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node41 child
  · have z : (379753358177312/379749833583241:ℚ)/(1+1/((298087:ℕ):ℚ))=(379752084213388/379749833583241:ℚ) := by norm_num
    have b : 4-(298087+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node42 child

private theorem node45 {R S : Finset ℕ} {g : ℚ} (st:State R S g (321646844265222746/321648109045005127:ℚ) [204973,82903,74521,5323,241,7,43,127] 204974 0) : False := by
  exact overweight st (by norm_num)

private theorem node46 {R S : Finset ℕ} {g : ℚ} (st:State R S g (21968998373066/21968998637047:ℚ) [1043293,82903,74521,5323,241,7,43,127] 1043294 0) : False := by
  exact overweight st (by norm_num)

private theorem node44 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138431347204/3138428376721:ℚ) [82903,74521,5323,241,7,43,127] 82904 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1061772) (L:=[204973,1043293]) (F:=[3,5,13,19,31,37,59,103])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (3138431347204/3138428376721:ℚ)/(1+1/((204973:ℕ):ℚ))=(321646844265222746/321648109045005127:ℚ) := by norm_num
    have b : 1-(204973+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node45 child
  · have z : (3138431347204/3138428376721:ℚ)/(1+1/((1043293:ℕ):ℚ))=(21968998373066/21968998637047:ℚ) := by norm_num
    have b : 1-(1043293+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node46 child

private theorem node48 {R S : Finset ℕ} {g : ℚ} (st:State R S g (4709248044660424737182/4709249964527920064407:ℚ) [204973,117127,74521,5323,241,7,43,127] 204974 0) : False := by
  exact overweight st (by norm_num)

private theorem node47 {R S : Finset ℕ} {g : ℚ} (st:State R S g (45949935305239468/45949729863572161:ℚ) [117127,74521,5323,241,7,43,127] 117128 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=223897) (L:=[204973]) (F:=[3,13,59,103])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (45949935305239468/45949729863572161:ℚ)/(1+1/((204973:ℕ):ℚ))=(4709248044660424737182/4709249964527920064407:ℚ) := by norm_num
  have b : 1-(204973+1).factorization 2=0 := by decide +kernel
  rw [z,b] at child
  exact node48 child

private theorem node50 {R S : Finset ℕ} {g : ℚ} (st:State R S g (18833534433358025700652/18833461728912185201231:ℚ) [234211,204973,74521,5323,241,7,43,127] 234212 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=259355) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node51 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3538143239788517596/3538129199495056397:ℚ) [240283,204973,74521,5323,241,7,43,127] 240284 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=252295) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node52 {R S : Finset ℕ} {g : ℚ} (st:State R S g (272437228249871084954/272435948361119342569:ℚ) [291367,204973,74521,5323,241,7,43,127] 291368 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node53 {R S : Finset ℕ} {g : ℚ} (st:State R S g (11984987422957063944542/11984930191125936037147:ℚ) [298087,204973,74521,5323,241,7,43,127] 298088 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node49 {R S : Finset ℕ} {g : ℚ} (st:State R S g (321650724062627728/321648109045005127:ℚ) [204973,74521,5323,241,7,43,127] 204974 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=369215) (L:=[234211,240283,291367,298087]) (F:=[3,5,13,19,79])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · have z : (321650724062627728/321648109045005127:ℚ)/(1+1/((234211:ℕ):ℚ))=(18833534433358025700652/18833461728912185201231:ℚ) := by norm_num
    have b : 3-(234211+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node50 child
  · have z : (321650724062627728/321648109045005127:ℚ)/(1+1/((240283:ℕ):ℚ))=(3538143239788517596/3538129199495056397:ℚ) := by norm_num
    have b : 3-(240283+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node51 child
  · have z : (321650724062627728/321648109045005127:ℚ)/(1+1/((291367:ℕ):ℚ))=(272437228249871084954/272435948361119342569:ℚ) := by norm_num
    have b : 3-(291367+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node52 child
  · have z : (321650724062627728/321648109045005127:ℚ)/(1+1/((298087:ℕ):ℚ))=(11984987422957063944542/11984930191125936037147:ℚ) := by norm_num
    have b : 3-(298087+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node53 child

private theorem node54 {R S : Finset ℕ} {g : ℚ} (st:State R S g (183766002677016248/183764396742144713:ℚ) [234211,74521,5323,241,7,43,127] 234212 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=228980) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node55 {R S : Finset ℕ} {g : ℚ} (st:State R S g (34523017566104/34522712143931:ℚ) [240283,74521,5323,241,7,43,127] 240284 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=226186) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node56 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2658274292222596/2658248835082687:ℚ) [291367,74521,5323,241,7,43,127] 291368 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=104472) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node57 {R S : Finset ℕ} {g : ℚ} (st:State R S g (241661314779782/241658985007517:ℚ) [296911,74521,5323,241,7,43,127] 296912 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node58 {R S : Finset ℕ} {g : ℚ} (st:State R S g (116942108696824108/116940979745001181:ℚ) [298087,74521,5323,241,7,43,127] 298088 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=103634) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node43 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138469203872/3138428376721:ℚ) [74521,5323,241,7,43,127] 74522 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=307598) (L:=[82903,117127,204973,234211,240283,291367,296911,298087]) (F:=[3,5,13,19,47,59,79,103])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((82903:ℕ):ℚ))=(3138431347204/3138428376721:ℚ) := by norm_num
    have b : 4-(82903+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node44 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((117127:ℕ):ℚ))=(45949935305239468/45949729863572161:ℚ) := by norm_num
    have b : 4-(117127+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node47 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((204973:ℕ):ℚ))=(321650724062627728/321648109045005127:ℚ) := by norm_num
    have b : 4-(204973+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node49 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((234211:ℕ):ℚ))=(183766002677016248/183764396742144713:ℚ) := by norm_num
    have b : 4-(234211+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node54 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((240283:ℕ):ℚ))=(34523017566104/34522712143931:ℚ) := by norm_num
    have b : 4-(240283+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node55 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((291367:ℕ):ℚ))=(2658274292222596/2658248835082687:ℚ) := by norm_num
    have b : 4-(291367+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node56 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((296911:ℕ):ℚ))=(241661314779782/241658985007517:ℚ) := by norm_num
    have b : 4-(296911+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node57 child
  · have z : (3138469203872/3138428376721:ℚ)/(1+1/((298087:ℕ):ℚ))=(116942108696824108/116940979745001181:ℚ) := by norm_num
    have b : 4-(298087+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node58 child

private theorem node59 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138473461928/3138428376721:ℚ) [82903,5323,241,7,43,127] 82904 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=139269) (L:=[]) (F:=[3])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node60 {R S : Finset ℕ} {g : ℚ} (st:State R S g (45950551909086776/45949729863572161:ℚ) [117127,5323,241,7,43,127] 117128 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=111824) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node17 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138511319104/3138428376721:ℚ) [5323,241,7,43,127] 5324 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=189231) (L:=[9631,27103,28447,58321,74521,82903,117127]) (F:=[3,5,7,11,13,17,23,37,41,47,59,67,73,83,97,107,199])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((9631:ℕ):ℚ))=(3138185476982/3138428376721:ℚ) := by norm_num
    have b : 5-(9631+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node18 child
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((27103:ℕ):ℚ))=(379745858400338/379749833583241:ℚ) := by norm_num
    have b : 5-(27103+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node19 child
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((28447:ℕ):ℚ))=(3138400994606/3138428376721:ℚ) := by norm_num
    have b : 5-(28447+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node20 child
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((58321:ℕ):ℚ))=(379753358177312/379749833583241:ℚ) := by norm_num
    have b : 5-(58321+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node21 child
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((74521:ℕ):ℚ))=(3138469203872/3138428376721:ℚ) := by norm_num
    have b : 5-(74521+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node43 child
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((82903:ℕ):ℚ))=(3138473461928/3138428376721:ℚ) := by norm_num
    have b : 5-(82903+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node59 child
  · have z : (3138511319104/3138428376721:ℚ)/(1+1/((117127:ℕ):ℚ))=(45950551909086776/45949729863572161:ℚ) := by norm_num
    have b : 5-(117127+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node60 child

private theorem node61 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2358024494/2357947691:ℚ) [5503,241,7,43,127] 5504 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node62 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2358208136/2357947691:ℚ) [9631,241,7,43,127] 9632 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=18109) (L:=[]) (F:=[5,17,23,67])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node63 {R S : Finset ℕ} {g : ℚ} (st:State R S g (285362283224/285311670611:ℚ) [27103,241,7,43,127] 27104 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=11276) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node64 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2358370088/2357947691:ℚ) [28447,241,7,43,127] 28448 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=11166) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node65 {R S : Finset ℕ} {g : ℚ} (st:State R S g (25942125916/25937424601:ℚ) [30271,241,7,43,127] 30272 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=5518) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node9 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2358452992/2357947691:ℚ) [241,7,43,127] 242 7) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=32672) (L:=[307,601,967,1231,1693,1777,3373,5323,5503,9631,27103,28447,30271]) (F:=[3,5,7,11,13,17,19,23,29,31,37,41,67,73,109])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (2358452992/2357947691:ℚ)/(1+1/((307:ℕ):ℚ))=(25858752448/25937424601:ℚ) := by norm_num
    have b : 7-(307+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node10 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((601:ℕ):ℚ))=(2354535296/2357947691:ℚ) := by norm_num
    have b : 7-(601+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node11 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((967:ℕ):ℚ))=(285078005408/285311670611:ℚ) := by norm_num
    have b : 7-(967+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node12 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((1231:ℕ):ℚ))=(25921925296/25937424601:ℚ) := by norm_num
    have b : 7-(1231+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node13 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((1693:ℕ):ℚ))=(285204351104/285311670611:ℚ) := by norm_num
    have b : 7-(1693+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node14 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((1777:ℕ):ℚ))=(2357126528/2357947691:ℚ) := by norm_num
    have b : 7-(1777+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node15 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((3373:ℕ):ℚ))=(2357753984/2357947691:ℚ) := by norm_num
    have b : 7-(3373+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node16 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((5323:ℕ):ℚ))=(3138511319104/3138428376721:ℚ) := by norm_num
    have b : 7-(5323+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node17 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((5503:ℕ):ℚ))=(2358024494/2357947691:ℚ) := by norm_num
    have b : 7-(5503+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node61 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((9631:ℕ):ℚ))=(2358208136/2357947691:ℚ) := by norm_num
    have b : 7-(9631+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node62 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((27103:ℕ):ℚ))=(285362283224/285311670611:ℚ) := by norm_num
    have b : 7-(27103+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node63 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((28447:ℕ):ℚ))=(2358370088/2357947691:ℚ) := by norm_num
    have b : 7-(28447+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node64 child
  · have z : (2358452992/2357947691:ℚ)/(1+1/((30271:ℕ):ℚ))=(25942125916/25937424601:ℚ) := by norm_num
    have b : 7-(30271+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node65 child

private theorem node67 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1499672896/1500512167:ℚ) [601,307,7,43,127] 602 5) : False := by
  exact overweight st (by norm_num)

private theorem node68 {R S : Finset ℕ} {g : ℚ} (st:State R S g (214245952/214358881:ℚ) [613,307,7,43,127] 614 5) : False := by
  exact overweight st (by norm_num)

private theorem node70 {R S : Finset ℕ} {g : ℚ} (st:State R S g (21957554592296/21968998637047:ℚ) [1693,967,307,7,43,127] 1694 2) : False := by
  exact overweight st (by norm_num)

private theorem node71 {R S : Finset ℕ} {g : ℚ} (st:State R S g (181472457272/181561972207:ℚ) [1777,967,307,7,43,127] 1778 2) : False := by
  exact overweight st (by norm_num)

private theorem node72 {R S : Finset ℕ} {g : ℚ} (st:State R S g (25925813528/25937424601:ℚ) [1933,967,307,7,43,127] 1934 2) : False := by
  exact overweight st (by norm_num)

private theorem node73 {R S : Finset ℕ} {g : ℚ} (st:State R S g (181532333912/181561972207:ℚ) [4297,967,307,7,43,127] 4298 2) : False := by
  exact overweight st (by norm_num)

private theorem node74 {R S : Finset ℕ} {g : ℚ} (st:State R S g (34518624658828/34522712143931:ℚ) [5323,967,307,7,43,127] 5324 1) : False := by
  exact overweight st (by norm_num)

private theorem node75 {R S : Finset ℕ} {g : ℚ} (st:State R S g (181561167992/181561972207:ℚ) [13537,967,307,7,43,127] 13538 2) : False := by
  exact overweight st (by norm_num)

private theorem node76 {R S : Finset ℕ} {g : ℚ} (st:State R S g (181564018634/181561972207:ℚ) [17191,967,307,7,43,127] 17192 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node69 {R S : Finset ℕ} {g : ℚ} (st:State R S g (25939225744/25937424601:ℚ) [967,307,7,43,127] 968 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=43207) (L:=[1693,1777,1933,4297,5323,13537,17191]) (F:=[3,5,7,13,17,29,31,37,67,73,83,107,157])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (25939225744/25937424601:ℚ)/(1+1/((1693:ℕ):ℚ))=(21957554592296/21968998637047:ℚ) := by norm_num
    have b : 3-(1693+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node70 child
  · have z : (25939225744/25937424601:ℚ)/(1+1/((1777:ℕ):ℚ))=(181472457272/181561972207:ℚ) := by norm_num
    have b : 3-(1777+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node71 child
  · have z : (25939225744/25937424601:ℚ)/(1+1/((1933:ℕ):ℚ))=(25925813528/25937424601:ℚ) := by norm_num
    have b : 3-(1933+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node72 child
  · have z : (25939225744/25937424601:ℚ)/(1+1/((4297:ℕ):ℚ))=(181532333912/181561972207:ℚ) := by norm_num
    have b : 3-(4297+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node73 child
  · have z : (25939225744/25937424601:ℚ)/(1+1/((5323:ℕ):ℚ))=(34518624658828/34522712143931:ℚ) := by norm_num
    have b : 3-(5323+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node74 child
  · have z : (25939225744/25937424601:ℚ)/(1+1/((13537:ℕ):ℚ))=(181561167992/181561972207:ℚ) := by norm_num
    have b : 3-(13537+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node75 child
  · have z : (25939225744/25937424601:ℚ)/(1+1/((17191:ℕ):ℚ))=(181564018634/181561972207:ℚ) := by norm_num
    have b : 3-(17191+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node76 child

private theorem node78 {R S : Finset ℕ} {g : ℚ} (st:State R S g (13976085678964/13980271859939:ℚ) [1693,1231,307,7,43,127] 1694 1) : False := by
  exact overweight st (by norm_num)

private theorem node79 {R S : Finset ℕ} {g : ℚ} (st:State R S g (115508063548/115539436859:ℚ) [1777,1231,307,7,43,127] 1778 1) : False := by
  exact overweight st (by norm_num)

private theorem node80 {R S : Finset ℕ} {g : ℚ} (st:State R S g (115546175308/115539436859:ℚ) [4297,1231,307,7,43,127] 4298 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=17148) (L:=[]) (F:=[3,5,13,67])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node81 {R S : Finset ℕ} {g : ℚ} (st:State R S g (21971265230102/21968998637047:ℚ) [5323,1231,307,7,43,127] 5324 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node77 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16510437896/16505633837:ℚ) [1231,307,7,43,127] 1232 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=6873) (L:=[1693,1777,4297,5323]) (F:=[3,23,31,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · have z : (16510437896/16505633837:ℚ)/(1+1/((1693:ℕ):ℚ))=(13976085678964/13980271859939:ℚ) := by norm_num
    have b : 2-(1693+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node78 child
  · have z : (16510437896/16505633837:ℚ)/(1+1/((1777:ℕ):ℚ))=(115508063548/115539436859:ℚ) := by norm_num
    have b : 2-(1777+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node79 child
  · have z : (16510437896/16505633837:ℚ)/(1+1/((4297:ℕ):ℚ))=(115546175308/115539436859:ℚ) := by norm_num
    have b : 2-(4297+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node80 child
  · have z : (16510437896/16505633837:ℚ)/(1+1/((5323:ℕ):ℚ))=(21971265230102/21968998637047:ℚ) := by norm_num
    have b : 2-(5323+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node81 child

private theorem node83 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1270870197152/1270933805449:ℚ) [1777,1693,307,7,43,127] 1778 4) : False := by
  exact overweight st (by norm_num)

private theorem node85 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1691768527930904/1691612895052619:ℚ) [5323,4297,1693,307,7,43,127] 5324 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=21741) (L:=[]) (F:=[3,5,13,17,37,67])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node84 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1271289519392/1270933805449:ℚ) [4297,1693,307,7,43,127] 4298 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=14295) (L:=[5323]) (F:=[3,5,7,13,17,29,37,67])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (1271289519392/1270933805449:ℚ)/(1+1/((5323:ℕ):ℚ))=(1691768527930904/1691612895052619:ℚ) := by norm_num
  have b : 4-(5323+1).factorization 2=2 := by decide +kernel
  rw [z,b] at child
  exact node85 child

private theorem node86 {R S : Finset ℕ} {g : ℚ} (st:State R S g (241737462450448/241658985007517:ℚ) [5323,1693,307,7,43,127] 5324 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=9241) (L:=[]) (F:=[3,5,13,37])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node87 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1271453357774/1270933805449:ℚ) [9631,1693,307,7,43,127] 9632 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node82 {R S : Finset ℕ} {g : ℚ} (st:State R S g (181655053504/181561972207:ℚ) [1693,307,7,43,127] 1694 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=9757) (L:=[1777,4297,5323,9631]) (F:=[3,5,7,13,17,29,31,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · have z : (181655053504/181561972207:ℚ)/(1+1/((1777:ℕ):ℚ))=(1270870197152/1270933805449:ℚ) := by norm_num
    have b : 5-(1777+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node83 child
  · have z : (181655053504/181561972207:ℚ)/(1+1/((4297:ℕ):ℚ))=(1271289519392/1270933805449:ℚ) := by norm_num
    have b : 5-(4297+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node84 child
  · have z : (181655053504/181561972207:ℚ)/(1+1/((5323:ℕ):ℚ))=(241737462450448/241658985007517:ℚ) := by norm_num
    have b : 5-(5323+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node86 child
  · have z : (181655053504/181561972207:ℚ)/(1+1/((9631:ℕ):ℚ))=(1271453357774/1270933805449:ℚ) := by norm_num
    have b : 5-(9631+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node87 child

private theorem node90 {R S : Finset ℕ} {g : ℚ} (st:State R S g (13981948245128/13980271859939:ℚ) [5323,4297,1777,307,7,43,127] 5324 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=16681) (L:=[]) (F:=[3,5,13,17,37,67])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node89 {R S : Finset ℕ} {g : ℚ} (st:State R S g (10506818144/10503585169:ℚ) [4297,1777,307,7,43,127] 4298 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=12999) (L:=[5323]) (F:=[3,5,7,13,37,67])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (10506818144/10503585169:ℚ)/(1+1/((5323:ℕ):ℚ))=(13981948245128/13980271859939:ℚ) := by norm_num
  have b : 4-(5323+1).factorization 2=2 := by decide +kernel
  rw [z,b] at child
  exact node90 child

private theorem node91 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1997886018736/1997181694277:ℚ) [5323,1777,307,7,43,127] 5324 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=8509) (L:=[]) (F:=[3,5,13,37])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node88 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1501323328/1500512167:ℚ) [1777,307,7,43,127] 1778 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=9254) (L:=[4297,5323]) (F:=[3,5,7,11,13,17,29,31,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (1501323328/1500512167:ℚ)/(1+1/((4297:ℕ):ℚ))=(10506818144/10503585169:ℚ) := by norm_num
    have b : 5-(4297+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node89 child
  · have z : (1501323328/1500512167:ℚ)/(1+1/((5323:ℕ):ℚ))=(1997886018736/1997181694277:ℚ) := by norm_num
    have b : 5-(5323+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node91 child

private theorem node93 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1998545219056/1997181694277:ℚ) [5323,4297,307,7,43,127] 5324 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=4397) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node92 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1501818688/1500512167:ℚ) [4297,307,7,43,127] 4298 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=5747) (L:=[5323]) (F:=[3,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (1501818688/1500512167:ℚ)/(1+1/((5323:ℕ):ℚ))=(1998545219056/1997181694277:ℚ) := by norm_num
  have b : 5-(5323+1).factorization 2=3 := by decide +kernel
  rw [z,b] at child
  exact node93 child

private theorem node94 {R S : Finset ℕ} {g : ℚ} (st:State R S g (285572903072/285311670611:ℚ) [5323,307,7,43,127] 5324 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=4372) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node66 {R S : Finset ℕ} {g : ℚ} (st:State R S g (214595456/214358881:ℚ) [307,7,43,127] 308 6) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=5442) (L:=[601,613,967,1231,1693,1777,4297,5323]) (F:=[3,5,7,13,17,19,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (214595456/214358881:ℚ)/(1+1/((601:ℕ):ℚ))=(1499672896/1500512167:ℚ) := by norm_num
    have b : 6-(601+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node67 child
  · have z : (214595456/214358881:ℚ)/(1+1/((613:ℕ):ℚ))=(214245952/214358881:ℚ) := by norm_num
    have b : 6-(613+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node68 child
  · have z : (214595456/214358881:ℚ)/(1+1/((967:ℕ):ℚ))=(25939225744/25937424601:ℚ) := by norm_num
    have b : 6-(967+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node69 child
  · have z : (214595456/214358881:ℚ)/(1+1/((1231:ℕ):ℚ))=(16510437896/16505633837:ℚ) := by norm_num
    have b : 6-(1231+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node77 child
  · have z : (214595456/214358881:ℚ)/(1+1/((1693:ℕ):ℚ))=(181655053504/181561972207:ℚ) := by norm_num
    have b : 6-(1693+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node82 child
  · have z : (214595456/214358881:ℚ)/(1+1/((1777:ℕ):ℚ))=(1501323328/1500512167:ℚ) := by norm_num
    have b : 6-(1777+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node88 child
  · have z : (214595456/214358881:ℚ)/(1+1/((4297:ℕ):ℚ))=(1501818688/1500512167:ℚ) := by norm_num
    have b : 6-(4297+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node92 child
  · have z : (214595456/214358881:ℚ)/(1+1/((5323:ℕ):ℚ))=(285572903072/285311670611:ℚ) := by norm_num
    have b : 6-(5323+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node94 child

private theorem node99 {R S : Finset ℕ} {g : ℚ} (st:State R S g (13975709304748/13980271859939:ℚ) [1777,1693,1201,967,601,7,43,127] 1778 1) : False := by
  exact overweight st (by norm_num)

private theorem node100 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1996620527452/1997181694277:ℚ) [1933,1693,1201,967,601,7,43,127] 1934 1) : False := by
  exact overweight st (by norm_num)

private theorem node101 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2658377315673902/2658248835082687:ℚ) [5323,1693,1201,967,601,7,43,127] 5324 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node98 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1997653440296/1997181694277:ℚ) [1693,1201,967,601,7,43,127] 1694 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=8469) (L:=[1777,1933,5323]) (F:=[3,5,7,31,37,47])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · have z : (1997653440296/1997181694277:ℚ)/(1+1/((1777:ℕ):ℚ))=(13975709304748/13980271859939:ℚ) := by norm_num
    have b : 2-(1777+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node99 child
  · have z : (1997653440296/1997181694277:ℚ)/(1+1/((1933:ℕ):ℚ))=(1996620527452/1997181694277:ℚ) := by norm_num
    have b : 2-(1933+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node100 child
  · have z : (1997653440296/1997181694277:ℚ)/(1+1/((5323:ℕ):ℚ))=(2658377315673902/2658248835082687:ℚ) := by norm_num
    have b : 2-(5323+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node101 child

private theorem node103 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16501456564/16505633837:ℚ) [1933,1777,1201,967,601,7,43,127] 1934 1) : False := by
  exact overweight st (by norm_num)

private theorem node104 {R S : Finset ℕ} {g : ℚ} (st:State R S g (21970673546714/21968998637047:ℚ) [5323,1777,1201,967,601,7,43,127] 5324 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node102 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16509993272/16505633837:ℚ) [1777,1201,967,601,7,43,127] 1778 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=7574) (L:=[1933,5323]) (F:=[3,7,11,31,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (16509993272/16505633837:ℚ)/(1+1/((1933:ℕ):ℚ))=(16501456564/16505633837:ℚ) := by norm_num
    have b : 2-(1933+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node103 child
  · have z : (16509993272/16505633837:ℚ)/(1+1/((5323:ℕ):ℚ))=(21970673546714/21968998637047:ℚ) := by norm_num
    have b : 2-(5323+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node104 child

private theorem node106 {R S : Finset ℕ} {g : ℚ} (st:State R S g (3138810120386/3138428376721:ℚ) [5323,1933,1201,967,601,7,43,127] 5324 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node105 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2358677528/2357947691:ℚ) [1933,1201,967,601,7,43,127] 1934 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=6463) (L:=[5323]) (F:=[3,5,7,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (2358677528/2357947691:ℚ)/(1+1/((5323:ℕ):ℚ))=(3138810120386/3138428376721:ℚ) := by norm_num
  have b : 2-(5323+1).factorization 2=0 := by decide +kernel
  rw [z,b] at child
  exact node106 child

private theorem node97 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2359897744/2357947691:ℚ) [1201,967,601,7,43,127] 1202 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3630) (L:=[1693,1777,1933]) (F:=[3,7,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · have z : (2359897744/2357947691:ℚ)/(1+1/((1693:ℕ):ℚ))=(1997653440296/1997181694277:ℚ) := by norm_num
    have b : 3-(1693+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node98 child
  · have z : (2359897744/2357947691:ℚ)/(1+1/((1777:ℕ):ℚ))=(16509993272/16505633837:ℚ) := by norm_num
    have b : 3-(1777+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node102 child
  · have z : (2359897744/2357947691:ℚ)/(1+1/((1933:ℕ):ℚ))=(2358677528/2357947691:ℚ) := by norm_num
    have b : 3-(1933+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node105 child

private theorem node107 {R S : Finset ℕ} {g : ℚ} (st:State R S g (181715810558/181561972207:ℚ) [1231,967,601,7,43,127] 1232 0) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=0) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node110 {R S : Finset ℕ} {g : ℚ} (st:State R S g (13980113691652/13980271859939:ℚ) [1933,1777,1693,967,601,7,43,127] 1934 1) : False := by
  exact overweight st (by norm_num)

private theorem node109 {R S : Finset ℕ} {g : ℚ} (st:State R S g (13987346031896/13980271859939:ℚ) [1777,1693,967,601,7,43,127] 1778 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3954) (L:=[1933]) (F:=[3,5,11,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (13987346031896/13980271859939:ℚ)/(1+1/((1933:ℕ):ℚ))=(13980113691652/13980271859939:ℚ) := by norm_num
  have b : 2-(1933+1).factorization 2=1 := by decide +kernel
  rw [z,b] at child
  exact node110 child

private theorem node111 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1998282992504/1997181694277:ℚ) [1933,1693,967,601,7,43,127] 1934 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3628) (L:=[]) (F:=[3,5])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node108 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1999316765392/1997181694277:ℚ) [1693,967,601,7,43,127] 1694 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2809) (L:=[1777,1933]) (F:=[3,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (1999316765392/1997181694277:ℚ)/(1+1/((1777:ℕ):ℚ))=(13987346031896/13980271859939:ℚ) := by norm_num
    have b : 3-(1777+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node109 child
  · have z : (1999316765392/1997181694277:ℚ)/(1+1/((1933:ℕ):ℚ))=(1998282992504/1997181694277:ℚ) := by norm_num
    have b : 3-(1933+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node111 child

private theorem node113 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16515196328/16505633837:ℚ) [1933,1777,967,601,7,43,127] 1934 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3454) (L:=[]) (F:=[3])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node112 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16523740144/16505633837:ℚ) [1777,967,601,7,43,127] 1778 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2737) (L:=[1933]) (F:=[3,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (16523740144/16505633837:ℚ)/(1+1/((1933:ℕ):ℚ))=(16515196328/16505633837:ℚ) := by norm_num
  have b : 3-(1933+1).factorization 2=2 := by decide +kernel
  rw [z,b] at child
  exact node113 child

private theorem node114 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2360641456/2357947691:ℚ) [1933,967,601,7,43,127] 1934 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2629) (L:=[]) (F:=[3,29])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node96 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2361862688/2357947691:ℚ) [967,601,7,43,127] 968 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2413) (L:=[1201,1231,1693,1777,1933]) (F:=[3,5,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · have z : (2361862688/2357947691:ℚ)/(1+1/((1201:ℕ):ℚ))=(2359897744/2357947691:ℚ) := by norm_num
    have b : 4-(1201+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node97 child
  · have z : (2361862688/2357947691:ℚ)/(1+1/((1231:ℕ):ℚ))=(181715810558/181561972207:ℚ) := by norm_num
    have b : 4-(1231+1).factorization 2=0 := by decide +kernel
    rw [z,b] at child
    exact node107 child
  · have z : (2361862688/2357947691:ℚ)/(1+1/((1693:ℕ):ℚ))=(1999316765392/1997181694277:ℚ) := by norm_num
    have b : 4-(1693+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node108 child
  · have z : (2361862688/2357947691:ℚ)/(1+1/((1777:ℕ):ℚ))=(16523740144/16505633837:ℚ) := by norm_num
    have b : 4-(1777+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node112 child
  · have z : (2361862688/2357947691:ℚ)/(1+1/((1933:ℕ):ℚ))=(2360641456/2357947691:ℚ) := by norm_num
    have b : 4-(1933+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node114 child

private theorem node118 {R S : Finset ℕ} {g : ℚ} (st:State R S g (8895604009382/8896536638143:ℚ) [1777,1693,1231,1201,601,7,43,127] 1778 0) : False := by
  exact overweight st (by norm_num)

private theorem node117 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1271515710964/1270933805449:ℚ) [1693,1231,1201,601,7,43,127] 1694 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2185) (L:=[1777]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (1271515710964/1270933805449:ℚ)/(1+1/((1777:ℕ):ℚ))=(8895604009382/8896536638143:ℚ) := by norm_num
  have b : 1-(1777+1).factorization 2=0 := by decide +kernel
  rw [z,b] at child
  exact node118 child

private theorem node119 {R S : Finset ℕ} {g : ℚ} (st:State R S g (10508687548/10503585169:ℚ) [1777,1231,1201,601,7,43,127] 1778 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2059) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node116 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1502085896/1500512167:ℚ) [1231,1201,601,7,43,127] 1232 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1908) (L:=[1693,1777]) (F:=[31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have z : (1502085896/1500512167:ℚ)/(1+1/((1693:ℕ):ℚ))=(1271515710964/1270933805449:ℚ) := by norm_num
    have b : 2-(1693+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node117 child
  · have z : (1502085896/1500512167:ℚ)/(1+1/((1777:ℕ):ℚ))=(10508687548/10503585169:ℚ) := by norm_num
    have b : 2-(1777+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node119 child

private theorem node122 {R S : Finset ℕ} {g : ℚ} (st:State R S g (153862876172024/153782990459329:ℚ) [5323,1777,1693,1201,601,7,43,127] 5324 2) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3852) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node121 {R S : Finset ℕ} {g : ℚ} (st:State R S g (115621173152/115539436859:ℚ) [1777,1693,1201,601,7,43,127] 1778 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=5658) (L:=[5323]) (F:=[3,5,7,11,29,31,37])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (115621173152/115539436859:ℚ)/(1+1/((5323:ℕ):ℚ))=(153862876172024/153782990459329:ℚ) := by norm_num
  have b : 4-(5323+1).factorization 2=2 := by decide +kernel
  rw [z,b] at child
  exact node122 child

private theorem node120 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16526605504/16505633837:ℚ) [1693,1201,601,7,43,127] 1694 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3940) (L:=[1777]) (F:=[3,5,7,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (16526605504/16505633837:ℚ)/(1+1/((1777:ℕ):ℚ))=(115621173152/115539436859:ℚ) := by norm_num
  have b : 5-(1777+1).factorization 2=4 := by decide +kernel
  rw [z,b] at child
  exact node121 child

private theorem node123 {R S : Finset ℕ} {g : ℚ} (st:State R S g (136587328/136410197:ℚ) [1777,1201,601,7,43,127] 1778 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3855) (L:=[]) (F:=[3,7,11,29,31])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node115 {R S : Finset ℕ} {g : ℚ} (st:State R S g (19523456/19487171:ℚ) [1201,601,7,43,127] 1202 6) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3228) (L:=[1231,1693,1777]) (F:=[3,5,7,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · have z : (19523456/19487171:ℚ)/(1+1/((1231:ℕ):ℚ))=(1502085896/1500512167:ℚ) := by norm_num
    have b : 6-(1231+1).factorization 2=2 := by decide +kernel
    rw [z,b] at child
    exact node116 child
  · have z : (19523456/19487171:ℚ)/(1+1/((1693:ℕ):ℚ))=(16526605504/16505633837:ℚ) := by norm_num
    have b : 6-(1693+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node120 child
  · have z : (19523456/19487171:ℚ)/(1+1/((1777:ℕ):ℚ))=(136587328/136410197:ℚ) := by norm_num
    have b : 6-(1777+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node123 child

private theorem node124 {R S : Finset ℕ} {g : ℚ} (st:State R S g (1503336592/1500512167:ℚ) [1231,601,7,43,127] 1232 3) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1596) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node126 {R S : Finset ℕ} {g : ℚ} (st:State R S g (115717443904/115539436859:ℚ) [1777,1693,601,7,43,127] 1778 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=3250) (L:=[]) (F:=[3,29,31])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node125 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16540366208/16505633837:ℚ) [1693,601,7,43,127] 1694 6) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2857) (L:=[1777]) (F:=[3,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (16540366208/16505633837:ℚ)/(1+1/((1777:ℕ):ℚ))=(115717443904/115539436859:ℚ) := by norm_num
  have b : 6-(1777+1).factorization 2=5 := by decide +kernel
  rw [z,b] at child
  exact node126 child

private theorem node127 {R S : Finset ℕ} {g : ℚ} (st:State R S g (136701056/136410197:ℚ) [1777,601,7,43,127] 1778 6) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2819) (L:=[]) (F:=[3,29,31])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node95 {R S : Finset ℕ} {g : ℚ} (st:State R S g (19539712/19487171:ℚ) [601,7,43,127] 602 7) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=2603) (L:=[967,1201,1231,1693,1777]) (F:=[3,5,19,29,31])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · have z : (19539712/19487171:ℚ)/(1+1/((967:ℕ):ℚ))=(2361862688/2357947691:ℚ) := by norm_num
    have b : 7-(967+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node96 child
  · have z : (19539712/19487171:ℚ)/(1+1/((1201:ℕ):ℚ))=(19523456/19487171:ℚ) := by norm_num
    have b : 7-(1201+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node115 child
  · have z : (19539712/19487171:ℚ)/(1+1/((1231:ℕ):ℚ))=(1503336592/1500512167:ℚ) := by norm_num
    have b : 7-(1231+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node124 child
  · have z : (19539712/19487171:ℚ)/(1+1/((1693:ℕ):ℚ))=(16540366208/16505633837:ℚ) := by norm_num
    have b : 7-(1693+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node125 child
  · have z : (19539712/19487171:ℚ)/(1+1/((1777:ℕ):ℚ))=(136701056/136410197:ℚ) := by norm_num
    have b : 7-(1777+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node127 child

private theorem node129 {R S : Finset ℕ} {g : ℚ} (st:State R S g (26002595188/25937424601:ℚ) [1231,967,7,43,127] 1232 1) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=398) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node128 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2365792576/2357947691:ℚ) [967,7,43,127] 968 5) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1507) (L:=[1231]) (F:=[3,5])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (2365792576/2357947691:ℚ)/(1+1/((1231:ℕ):ℚ))=(26002595188/25937424601:ℚ) := by norm_num
  have b : 5-(1231+1).factorization 2=1 := by decide +kernel
  rw [z,b] at child
  exact node129 child

private theorem node130 {R S : Finset ℕ} {g : ℚ} (st:State R S g (215119712/214358881:ℚ) [1231,7,43,127] 1232 4) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1130) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node132 {R S : Finset ℕ} {g : ℚ} (st:State R S g (16558569344/16505633837:ℚ) [1777,1693,7,43,127] 1778 6) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1876) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

private theorem node131 {R S : Finset ℕ} {g : ℚ} (st:State R S g (2366841088/2357947691:ℚ) [1693,7,43,127] 1694 7) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1862) (L:=[1777]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  have z : (2366841088/2357947691:ℚ)/(1+1/((1777:ℕ):ℚ))=(16558569344/16505633837:ℚ) := by norm_num
  have b : 7-(1777+1).factorization 2=6 := by decide +kernel
  rw [z,b] at child
  exact node132 child

private theorem node133 {R S : Finset ℕ} {g : ℚ} (st:State R S g (19561216/19487171:ℚ) [1777,7,43,127] 1778 7) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1849) (L:=[]) (F:=[])
    (by norm_num [G]) (by decide +kernel)
  exact List.not_mem_nil hq

theorem root {R S : Finset ℕ} {g : ℚ} (st:State R S g (19572224/19487171:ℚ) [7,43,127] 2 8) : False := by
  obtain ⟨q,hq,child⟩ := descend st (H:=1840) (L:=[3,7,13,31,43,127,223,241,307,601,967,1231,1693,1777]) (F:=[3,5,7,11,19])
    (by norm_num [G]) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z : (19572224/19487171:ℚ)/(1+1/((3:ℕ):ℚ))=(14679168/19487171:ℚ) := by norm_num
    have b : 8-(3+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node2 child
  · have z : (19572224/19487171:ℚ)/(1+1/((7:ℕ):ℚ))=(17125696/19487171:ℚ) := by norm_num
    have b : 8-(7+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node3 child
  · have z : (19572224/19487171:ℚ)/(1+1/((13:ℕ):ℚ))=(18174208/19487171:ℚ) := by norm_num
    have b : 8-(13+1).factorization 2=7 := by decide +kernel
    rw [z,b] at child
    exact node4 child
  · have z : (19572224/19487171:ℚ)/(1+1/((31:ℕ):ℚ))=(18960592/19487171:ℚ) := by norm_num
    have b : 8-(31+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node5 child
  · have z : (19572224/19487171:ℚ)/(1+1/((43:ℕ):ℚ))=(210401408/214358881:ℚ) := by norm_num
    have b : 8-(43+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node6 child
  · have z : (19572224/19487171:ℚ)/(1+1/((127:ℕ):ℚ))=(19419316/19487171:ℚ) := by norm_num
    have b : 8-(127+1).factorization 2=1 := by decide +kernel
    rw [z,b] at child
    exact node7 child
  · have z : (19572224/19487171:ℚ)/(1+1/((223:ℕ):ℚ))=(19484848/19487171:ℚ) := by norm_num
    have b : 8-(223+1).factorization 2=3 := by decide +kernel
    rw [z,b] at child
    exact node8 child
  · have z : (19572224/19487171:ℚ)/(1+1/((241:ℕ):ℚ))=(2358452992/2357947691:ℚ) := by norm_num
    have b : 8-(241+1).factorization 2=7 := by decide +kernel
    rw [z,b] at child
    exact node9 child
  · have z : (19572224/19487171:ℚ)/(1+1/((307:ℕ):ℚ))=(214595456/214358881:ℚ) := by norm_num
    have b : 8-(307+1).factorization 2=6 := by decide +kernel
    rw [z,b] at child
    exact node66 child
  · have z : (19572224/19487171:ℚ)/(1+1/((601:ℕ):ℚ))=(19539712/19487171:ℚ) := by norm_num
    have b : 8-(601+1).factorization 2=7 := by decide +kernel
    rw [z,b] at child
    exact node95 child
  · have z : (19572224/19487171:ℚ)/(1+1/((967:ℕ):ℚ))=(2365792576/2357947691:ℚ) := by norm_num
    have b : 8-(967+1).factorization 2=5 := by decide +kernel
    rw [z,b] at child
    exact node128 child
  · have z : (19572224/19487171:ℚ)/(1+1/((1231:ℕ):ℚ))=(215119712/214358881:ℚ) := by norm_num
    have b : 8-(1231+1).factorization 2=4 := by decide +kernel
    rw [z,b] at child
    exact node130 child
  · have z : (19572224/19487171:ℚ)/(1+1/((1693:ℕ):ℚ))=(2366841088/2357947691:ℚ) := by norm_num
    have b : 8-(1693+1).factorization 2=7 := by decide +kernel
    rw [z,b] at child
    exact node131 child
  · have z : (19572224/19487171:ℚ)/(1+1/((1777:ℕ):ℚ))=(19561216/19487171:ℚ) := by norm_num
    have b : 8-(1777+1).factorization 2=7 := by decide +kernel
    rw [z,b] at child
    exact node133 child

end ElevenTransfer.Six

/- Exclusion of six transferred factors of eleven and the uniform lower bound of fifteen. -/
namespace ElevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one)

private theorem sixmask : ∀ U∈core.powerset,
    (31∈U ↔ 61∈U) → weight U < (2:ℚ)^21/11^6 →
    ((2:ℚ)^21/11^6)*(8/5*weight (core\U)) < 2 →
    U=({7,43,127}:Finset ℕ) := by decide +kernel

theorem Cut.no_six {a e P} (s : Cut a e P) (pr:∀ q∈P,q.Prime ∧ q≠2)
    (bal:(2^a+1)*(11^e+1)*(∏ q∈P,(q+1))=2^(a+1)*11^e*(∏ q∈P,q))
    (hc:core⊆P) (ev:Even e) (six:s.c=6) : False := by
  let K : List ℕ := [7,43,127]
  let S := s.R \ K.toFinset
  have rt : s.t=21 := by rw [s.logarithm,six];decide
  have m := s.small_mask pr hc (six ▸ (by decide : 6<15))
  have out : 61∉s.R := (m.resolve_left (fun h=>by omega)).2
  have er : e%4≠2 := fun h=>out (s.seed61 pr h)
  have e8 : 8 ≤ e := by have ce:=s.cle;obtain ⟨k,hk⟩:=ev;omega
  have edge := s.same_side pr (q:=31) (p:=61) (by decide) (by decide) (by decide) (hc (by decide)) (by decide)
  have ss := s.window hc (by decide)
  rw [rt,six] at ss
  have mask := sixmask (core ∩ s.R) (mem_powerset.mpr inter_subset_left)
    (by simpa [core] using edge) ss.1 ss.2
  have kf : K.toFinset=({7,43,127}:Finset ℕ) := by decide
  have sub : K.toFinset⊆s.R := by rw [kf,←mask];exact inter_subset_right
  have all : K.toFinset ∪ S = s.R := Finset.union_sdiff_of_subset sub
  have dis : Disjoint K.toFinset S := Finset.disjoint_sdiff
  have rs : s.R⊆P := fun q h=>s.cover ▸ mem_union_right _ h
  have big := s.budget pr (Subset.rfl : s.R⊆s.R)
  rw [rt,←all,Finset.sum_union dis] at big
  have spent : ∑ q∈K.toFinset,(q+1).factorization 2=12 := by decide +kernel
  have bud : ∑ q∈S,(q+1).factorization 2 ≤ 8 := by omega
  have eqn := s.oddRatio
  rw [rt,six,←all] at eqn
  have wk : weight (K.toFinset ∪ S)=weight K.toFinset * weight S := by unfold weight;rw [prod_union dis]
  have wK : weight K.toFinset = (8/7)*(44/43)*(128/127) := by decide +kernel
  rw [wk,wK] at eqn
  have ratio : gain 11 e * weight S = 19572224/19487171 := by linarith
  have gbound : gain 11 e ≤ Six.G := by
    change 1+1/(11:ℚ)^e ≤ 1+1/(11:ℚ)^8
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤11) e8)) 1
  have simple := (facts pr (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) bal).2.2.2.2.2.1
  apply Six.root (S:=S) (R:=s.R) (g:=gain 11 e)
  refine ⟨⟨fun p hp=>pr p (rs hp),?_,?_⟩,all.symm,fun q hq=>sub (List.mem_toFinset.mpr hq),
    fun p hp=>(pr p (rs (mem_sdiff.mp hp).1)).1.two_le,bud,⟨gain_gt (by decide) _,gbound⟩,ratio⟩
  · intro q pq q2 q11 p hp dv
    exact (s.same_side pr pq q2 q11 (rs hp) dv).mpr hp
  · intro q pq q2 q11 p hp dv
    exact simple q pq q2 (by simpa using q11) p (rs hp) dv

/-- Every candidate in the reviewed branch transfers at least fifteen copies of eleven
from the binary source. The total exponent is even and hence at least sixteen. -/
theorem actual_fifteen {n : ℕ} (h:Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (h4:padicValNat 2 n%4=2) (h20:padicValNat 2 n%20≠10) (h28:padicValNat 2 n%28≠14)
    (no13:¬13∣n) (ev:Even (n.factorization 11)) (given : ∀ q∈core,q∣n) :
    ∃ s : Cut (padicValNat 2 n) (n.factorization 11) (simpleSet n),
      15 ≤ s.c ∧ 16 ≤ n.factorization 11 ∧ s.t=Nat.log 2 (11^s.c)+1 ∧
      11^n.factorization 11 ≤ componentCap s.t (11^s.c) := by
  obtain ⟨s,ht,_,cap,restr,_⟩ := actual_transfer h unique h4 given
  obtain ⟨pr,bal⟩ := actual_balance h unique
  have finite : ∀ q∈core,q.Prime ∧ q≠2 ∧ q≠11 := by decide +kernel
  have hc : core⊆simpleSet n := fun q hq=>(mem_simple h (finite q hq).1 (finite q hq).2.1 (finite q hq).2.2).mpr (given q hq)
  have lb : 15 ≤ s.c := by
    rcases restr with v|v|v
    · exact (no_eleven_square h unique v.2.1 h4 h20 h28 (given 7 (by decide)) no13).elim
    · exact (s.no_six pr bal hc ev v.1).elim
    · exact v
  have e16 : 16 ≤ n.factorization 11 := by
    have e15 := lb.trans s.cle
    obtain ⟨k,hk⟩ := ev
    omega
  exact ⟨s,lb,e16,ht,cap⟩

end ElevenTransfer
