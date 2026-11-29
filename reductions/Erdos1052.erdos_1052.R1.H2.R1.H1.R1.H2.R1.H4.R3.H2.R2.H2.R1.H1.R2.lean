import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1
/-!
# Exchange of factors between the two sources in the repeated-eleven case

Assign every simple prime, in decreasing order, to the source that supplies it. The
packet from `11^e+1` returns powers of two and eleven. If `c` is the exponent of eleven
supplied from the binary side, the odd packet has reduced ratio `2^t / 11^c` and at
most `t` components, with `2^t < 2 * 11^c`. In particular a bounded transfer bounds
the entire odd packet, including `e`. The hypotheses ask for a uniform transfer bound
and for a binary bound with the odd source fixed.

The source partition refines the merged `SourcePartition.split_sources` by retaining
both the partition and disjointness. The minimum-component argument is due to
@RickyDash in the merged Erdős 1052 reduction ending `H3.R1.H1.R1.H1.R1.H1.R2`.
The fixed-factor-count finiteness results of Subbarao–Warren (1966) and Tang–Yang
(2016) are relevant background. The source balance is the project's unitary-divisor
identity. AlfredMelson's reduction #64834 splits this branch by the exponent of eleven.
-/
namespace ElevenExchange
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem split {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A C : Finset ℕ, Disjoint A C ∧ A ∪ C = T ∧ ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,∅,by simp,by simp,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have lower := two_mul_le pq (pr q hq).2 (pr p hp).1 (pr p hp).2 dv
      have := pq.two_le
      omega
    have qr : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have source : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qr)).resolve_right unspent
    have peel (c b : ℕ) (eqn : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A C : Finset ℕ, Disjoint A C ∧ A ∪ C = T ∧ ∃ j k : ℕ, j*k=M ∧
        (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := eqn
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,C,dis,cover,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have qout : q ∉ A ∪ C := by rw [cover]; exact Finset.notMem_erase q T
      have qa : q ∉ A := fun h => qout (Finset.mem_union_left _ h)
      have qc : q ∉ C := fun h => qout (Finset.mem_union_right _ h)
      refine ⟨insert q A,C, Finset.disjoint_insert_left.mpr ⟨qc,dis⟩,?_,j,k,cost,?_,right⟩
      · rw [Finset.insert_union,cover]; exact Finset.insert_erase hq
      · rw [Finset.prod_insert qa,Finset.prod_insert qa]; linear_combination q*left
    rcases pq.dvd_mul.mp source with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X; exact peel c Y bal
    · subst Y
      obtain ⟨C,A,dis,cover,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,C,dis.symm,(Finset.union_comm A C).trans cover,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩

theorem divisor_shape {a e j : ℕ} (h : j ∣ 2^a * 11^e) :
    ∃ t ≤ a, ∃ u ≤ e, j=2^t*11^u := by
  obtain ⟨m,n,hm,hn,rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨t,ht,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hn
  exact ⟨t,ht,u,hu,rfl⟩

theorem raw_packet {a e : ℕ} (P:Finset ℕ) (pr:∀ p∈P,p.Prime ∧ p≠2)
  (bal : (2^a+1)*(11^e+1)*(∏ p∈P,(p+1))=2^(a+1)*11^e*(∏ p∈P,p)) :
  ∃ R ⊆ P, ∃ c ≤ e, ∃ t ≤ 4*c+1, 1+R.card≤t ∧
    (11^e+1)*(∏ p∈R,(p+1))=(2^t*11^(e-c))*(∏ p∈R,p) := by
  obtain ⟨B,R,_,cover,j,k,fac,be,re⟩ := split P pr bal
  have rs : R⊆P := fun q h => cover ▸ mem_union_right _ h
  have positive (q) (h:q∈B) := (pr q (cover ▸ mem_union_left _ h)).1.pos
  have kd : k∣2^(a+1)*11^e := ⟨j,by rw [←fac,Nat.mul_comm j k]⟩
  obtain ⟨t,_,u,hu,rfl⟩ := divisor_shape kd
  let c := e-u
  have ec : e-c=u := by dsimp [c];omega
  have ce : c+u=e := by dsimp [c];omega
  have next : (∏ q∈B,q) ≤ ∏ q∈B,(q+1) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have large : 2^a<j := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏ q∈B,q)
    calc 2^a*(∏ q∈B,q) < (2^a+1)*(∏ q∈B,q) := Nat.mul_lt_mul_of_pos_right (by omega) (Finset.prod_pos positive)
         _ ≤ (2^a+1)*(∏ q∈B,(q+1)) := Nat.mul_le_mul_left _ next
         _ = _ := be
  have tcut : 2^t < 2*11^c := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^a*11^u)
    calc 2^t*(2^a*11^u) = 2^a*(2^t*11^u) := by ring
         _ < j*(2^t*11^u) := Nat.mul_lt_mul_of_pos_right large (by positivity)
         _ = 2^(a+1)*11^e := fac
         _ = _ := by rw [pow_succ,←ce,pow_add (11:ℕ)]; ring
  have ub : t≤4*c+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have h11 := Nat.pow_le_pow_left (by decide : 11≤2^4) c
    rw [←pow_mul] at h11; rw [pow_succ];omega
  have cop : Nat.Coprime 2 (11^u * ∏ p∈R,p) :=
    ((by decide : Nat.Coprime 2 11).pow_right _).mul_right (Nat.Coprime.prod_right
      (fun q h=> Nat.coprime_two_left.mpr ((pr q (rs h)).1.odd_of_ne_two (pr q (rs h)).2)))
  have div : 2^R.card ∣ ∏ q∈R,(q+1) := by
    simpa only [Finset.prod_const] using (Finset.prod_dvd_prod_of_dvd (fun _ : ℕ=>2) (fun q:ℕ=>q+1) (s:=R)
      (fun q h => Even.two_dvd (((pr q (rs h)).1.odd_of_ne_two (pr q (rs h)).2).add_odd odd_one)))
  have div0 : 2∣11^e+1 := Even.two_dvd ((show Odd (11^e:ℕ) from (by decide : Odd (11:ℕ)).pow).add_odd odd_one)
  have total : 2^(1+R.card)∣2^t*(11^u*∏ q∈R,q) := by
    rw [←mul_assoc,←re,pow_add,pow_one]; exact mul_dvd_mul div0 div
  have pure := ((cop.pow_left _).dvd_mul_right).mp total
  refine ⟨R,rs,c,by dsimp [c];omega,t,ub,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (by positivity) pure),?_⟩
  rwa [ec]
/-- Bound the excess in a tail whose elements are all at least x. -/
theorem tail_bound (xs : List ℕ) (x : ℕ) (hx : 0 < x) (hm : ∀ y ∈ xs, x ≤ y) :
    (xs.map (fun y : ℕ => y+1)).prod ≤ 2^xs.length * xs.prod ∧
    x * (xs.map (fun y : ℕ => y+1)).prod ≤ (x + 2^xs.length) * xs.prod := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hxy : x ≤ y := hm y (by simp)
    have hy : 0 < y := by omega
    obtain ⟨h₁,h₂⟩ := ih (fun z hz => hm z (by simp [hz]))
    change (y+1)*(ys.map (fun y : ℕ => y+1)).prod ≤ 2^(ys.length+1)*(y*ys.prod) ∧
      x*((y+1)*(ys.map (fun y : ℕ => y+1)).prod) ≤ (x+2^(ys.length+1))*(y*ys.prod)
    constructor
    · calc
        (y+1)*(ys.map (fun y : ℕ => y+1)).prod ≤ (2*y)*(2^ys.length*ys.prod) := Nat.mul_le_mul (by omega) h₁
        _ = _ := by ring
    · calc
        x*((y+1)*(ys.map (fun y : ℕ => y+1)).prod) = y*(x*(ys.map (fun y : ℕ => y+1)).prod) + x*(ys.map (fun y : ℕ => y+1)).prod := by ring
        _ ≤ y*((x+2^ys.length)*ys.prod) + y*(2^ys.length*ys.prod) :=
          Nat.add_le_add (Nat.mul_le_mul_left y h₂) (Nat.mul_le_mul hxy h₁)
        _ = _ := by ring

private theorem prod_le_bumped (xs : List ℕ) : xs.prod ≤ (xs.map (fun y : ℕ => y+1)).prod := by
  induction xs with
  | nil => simp
  | cons y ys ih => exact Nat.mul_le_mul (by omega : y ≤ y+1) ih

/-- The minimum component is at most u times 2 to the number of remaining
components when their product ratio is the rational number v/u. -/
theorem head_bound {x : ℕ} {xs : List ℕ} {u v : ℕ} (hu : 0 < u) (hx : 0 < x)
    (hm : ∀ y ∈ xs, x ≤ y)
    (eqn : u*((x::xs).map (fun y : ℕ => y+1)).prod = v*(x::xs).prod) : x ≤ u*2^(x::xs).length := by
  let L := x::xs
  have hpos : 0 < xs.prod := List.prod_pos (fun z hz => by have := hm z hz; omega)
  have hlpos : 0 < L.prod := Nat.mul_pos hx hpos
  have hlt : L.prod < (L.map (fun y : ℕ => y+1)).prod := by
    calc
      L.prod = x*xs.prod := rfl
      _ < (x+1)*xs.prod := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ ≤ (L.map (fun y : ℕ => y+1)).prod := Nat.mul_le_mul_left _ (prod_le_bumped xs)
  have huv : u < v := by
    have hh := Nat.mul_lt_mul_of_pos_left hlt hu
    change u*(L.map (fun y : ℕ => y+1)).prod = v*L.prod at eqn
    rw [eqn] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have htail : ∀ y ∈ L, x ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact hm _ hy
  have hh := Nat.mul_le_mul_left u (tail_bound L x hx htail).2
  have hbound : x*v ≤ (x+2^L.length)*u := by
    refine Nat.le_of_mul_le_mul_right (c := L.prod) ?_ hlpos
    calc
      x*v*L.prod = u*(x*(L.map (fun y : ℕ => y+1)).prod) := by
        change u*(L.map (fun y : ℕ => y+1)).prod = v*L.prod at eqn
        calc _ = x*(v*L.prod) := by ring
             _ = _ := by rw [← eqn]; ring
      _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hstep := Nat.mul_le_mul_left x (show u+1 ≤ v by omega)
  have hfinal : x*u+x ≤ x*u+u*2^L.length := by
    calc _ = x*(u+1) := by ring
         _ ≤ x*v := hstep
         _ ≤ (x+2^L.length)*u := hbound
         _ = _ := by ring
  exact Nat.le_of_add_le_add_left hfinal


/-- For a fixed length bound, a rational product ratio controls the components
uniformly over all numerator values u up to b. -/
theorem sorted_cap (r b : ℕ) : ∃ B, ∀ (xs : List ℕ) (u v : ℕ),
    xs.length ≤ r → (∀ x ∈ xs, 0 < x) → xs.Pairwise (· ≤ ·) →
    0 < u → u ≤ b → u*(xs.map (fun y => y+1)).prod = v*xs.prod →
    ∀ z ∈ xs, z ≤ B := by
  induction r generalizing b with
  | zero =>
    refine ⟨0, ?_⟩
    intro xs u v hl hp ho hu hub he
    have hz : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz]
  | succ r ih =>
    obtain ⟨B, hb⟩ := ih (b*(b*2^(r+1)+1))
    refine ⟨max (b*2^(r+1)) B, ?_⟩
    intro xs u v hlen hpos hord hu hub hbal
    cases xs with
    | nil => simp
    | cons x tail =>
      have hp : 0 < x := hpos x (by simp)
      have ho := List.pairwise_cons.mp hord
      have hmin := head_bound hu hp ho.1 hbal
      have hmax : x ≤ b*2^(r+1) :=
        hmin.trans (Nat.mul_le_mul hub (Nat.pow_le_pow_right (by decide) hlen))
      have htail : ∀ y ∈ tail, y ≤ B := by
        apply hb tail (u*(x+1)) (v*x)
        · simp only [List.length_cons] at hlen; omega
        · exact fun y hy => hpos y (List.mem_cons_of_mem _ hy)
        · exact ho.2
        · exact Nat.mul_pos hu (by omega)
        · exact Nat.mul_le_mul hub (by omega)
        · change u*((x+1)*(tail.map (fun y => y+1)).prod) = v*(x*tail.prod) at hbal
          simpa only [mul_assoc] using hbal
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_max_of_le_left hmax
      · exact le_max_of_le_right (htail _ hz)


end ElevenExchange

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H1_R2
open Finset

/-- A bound on powers of eleven transferred from the binary source. A packet on the
odd side contains the repeated component and a subset of the simple odd primes. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    ¬3∣1+11^n.factorization 11 → 3∣n → 5∣n → 7∣n → ¬13∣n → Even (n.factorization 11) →
    31∣n → 43∣n → 61∣n → 127∣n → let e := n.factorization 11
    ∀ R ⊆ (n.primeFactors.erase 2).erase 11, ∀ c ≤ e, ∀ t : ℕ,
      (11^e+1)*(∏ p∈R,(p+1))=(2^t*11^(e-c))*(∏ p∈R,p) → c≤C

/-- With the odd prime power fixed, bound the binary exponents of the normalized
simple-prime equations. Its two sources and its forced simple primes are explicit. -/
def H2 : Prop := ∀ e : ℕ, 2≤e → Even e → ¬3∣1+11^e → ∃ A : ℕ,
    ∀ a : ℕ, a%20≠10 → a%28≠14 → a%4=2 → ∀ P : Finset ℕ,
    (∀ p∈P,p.Prime ∧ p≠2 ∧ p≠11) → ({3,5,7,31,43,61,127} : Finset ℕ) ⊆ P → 13∉P →
    (2^a+1)*(11^e+1)*(∏ p∈P,(p+1))=2^(a+1)*11^e*(∏ p∈P,p) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1.H1 := by
  classical
  rintro ⟨C,hC⟩ h2
  obtain ⟨E,cap⟩ := ElevenExchange.sorted_cap (4*C+1) (11^C)
  have fixed (e : ℕ) : ∃ A : ℕ, ∀ a : ℕ, ∀ P:Finset ℕ, 2≤e → Even e → ¬3∣1+11^e →
      a%20≠10 → a%28≠14 → a%4=2 → (∀ p∈P,p.Prime ∧ p≠2 ∧ p≠11) →
      ({3,5,7,31,43,61,127}:Finset ℕ) ⊆ P → 13∉P →
      (2^a+1)*(11^e+1)*(∏ p∈P,(p+1))=2^(a+1)*11^e*(∏ p∈P,p) → a≤A := by
    by_cases h : 2≤e ∧ Even e ∧ ¬3∣1+11^e
    · obtain ⟨A,hA⟩ := h2 e h.1 h.2.1 h.2.2
      exact ⟨A,fun a P _ _ _ h20 h28 h4 => hA a h20 h28 h4 P⟩
    · exact ⟨0,fun _ _ h1 h2 h3 => False.elim (h ⟨h1,h2,h3⟩)⟩
  let A (e : ℕ) := (fixed e).choose
  have applyA (e : ℕ) := (fixed e).choose_spec
  refine ⟨(Finset.range (E+1)).sup A,?_⟩
  intro n unitary unique h20 h28 h4 no3 d3 d5 d7 no13 even d31 d43 d61 d127
  let e := n.factorization 11
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).erase 11
  have z : Nat.Prime 11 := by decide
  obtain ⟨dz,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated unitary.2.ne' unique
  have pf := Nat.mem_primeFactors.mpr ⟨z,dz,unitary.2.ne'⟩
  obtain ⟨pp,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one unitary pf (by decide) simple
  have rewriteP : (n.primeFactors.erase 2).filter (fun p=>p∉({11}:Finset ℕ))=P := by ext x; simp [P,and_comm]
  rw [rewriteP] at pp bal
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+11^e)*(∏ p∈P,(p+1))=2^(a+1)*11^e*(∏ p∈P,p) at bal
  rw [Nat.add_comm 1 (11^e)] at bal
  have e2 : 2≤e := (z.pow_dvd_iff_le_factorization unitary.2.ne').mp ((unique 11).mpr rfl).2.2
  obtain ⟨R,rs,c,ce,t,tb,card,oddEq⟩ := ElevenExchange.raw_packet P pp bal
  have cC := hC n unitary unique h20 h28 h4 no3 d3 d5 d7 no13 even d31 d43 d61 d127 R rs c ce t oddEq
  have rpos (q) (hq:q∈R) := (pp q (rs hq)).1.pos
  let xs : List ℕ := 11^e :: R.toList
  let ys := xs.mergeSort (fun x y=>decide (x≤y))
  have perm : ys.Perm xs := List.mergeSort_perm xs _
  have sorted : ys.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) xs
  have len : xs.length≤4*C+1 := by
    simpa only [xs,List.length_cons,Finset.length_toList,Nat.add_comm 1] using
      card.trans (tb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 cC) 1))
  have xpos : ∀ x∈xs,0<x := by
    intro x hx; simp only [xs,List.mem_cons,mem_toList] at hx; rcases hx with rfl|hx
    · positivity
    · exact rpos _ hx
  have eqn : 11^c*(ys.map (fun v=>v+1)).prod=2^t*ys.prod := by
    rw [(perm.map (fun v=>v+1)).prod_eq,perm.prod_eq]
    simp only [xs,List.map_cons,List.prod_cons,Finset.prod_map_toList,Finset.prod_toList]
    rw [oddEq]
    have powers : 11^c*11^(e-c)=11^e := by rw [←pow_add,Nat.add_sub_of_le ce]
    linear_combination (2^t*(∏ p∈R,p))*powers
  have bounded := cap ys (11^c) (2^t) (perm.length_eq.le.trans len)
    (fun x hx=>xpos x (perm.mem_iff.mp hx)) sorted (by positivity)
    (Nat.pow_le_pow_right (by decide) cC) eqn (11^e) (perm.mem_iff.mpr (by simp [xs]))
  have eE : e≤E := (Nat.lt_pow_self (by decide : 1<11)).le.trans bounded
  have ordinary (q) (hq:q∈P) : q.Prime ∧ q≠2 ∧ q≠11 := ⟨(pp q hq).1,(pp q hq).2,ne_of_mem_erase hq⟩
  have member {q : ℕ} (pr:q.Prime) (h2:q≠2) (h11:q≠11) (h:q∣n) : q∈P :=
    mem_erase.mpr ⟨h11,mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,h,unitary.2.ne'⟩⟩⟩
  have hc : ({3,5,7,31,43,61,127} : Finset ℕ) ⊆ P := by
    intro q h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | exact member (q:=3) (by decide) (by decide) (by decide) d3
      | exact member (q:=5) (by decide) (by decide) (by decide) d5
      | exact member (q:=7) (by decide) (by decide) (by decide) d7
      | exact member (q:=31) (by decide) (by decide) (by decide) d31
      | exact member (q:=43) (by decide) (by decide) (by decide) d43
      | exact member (q:=61) (by decide) (by decide) (by decide) d61
      | exact member (q:=127) (by decide) (by decide) (by decide) d127
  have absent : 13∉P := fun h=>no13 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase h)))
  exact (applyA e a P e2 even no3 h20 h28 h4 ordinary hc absent bal).trans
    (Finset.le_sup (f:=A) (Finset.mem_range.mpr (Nat.lt_succ_of_le eE)))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H1_R2
