import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Every cut of the prime-power factors of a unitary perfect number carries a
factor in each direction. The directed graph is strongly connected. -/
namespace UnitaryPerfectCuts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

def unitPart (n : ℕ) (S : Finset ℕ) := ∏ p∈S,p^n.factorization p
def unitSum (n : ℕ) (S : Finset ℕ) := ∏ p∈S,(1+p^n.factorization p)

theorem proper_interval {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) {S T:Finset ℕ}
    (dis:Disjoint S T) (all:S∪T=n.primeFactors) (sn:S.Nonempty) (tn:T.Nonempty) :
    unitPart n S < unitSum n S ∧ unitSum n S < 2*unitPart n S := by
  have up {V :Finset ℕ} (sub:V⊆n.primeFactors) (nv:V.Nonempty) : unitPart n V < unitSum n V := by
    obtain ⟨r,hr⟩ := nv
    apply Finset.prod_lt_prod
    · intro q hq; exact pow_pos (Nat.prime_of_mem_primeFactors (sub hq)).pos _
    · intro q _;omega
    · exact ⟨r,hr,by omega⟩
  have s := up (fun q hq=>all ▸ mem_union_left T hq) sn
  have t := up (fun q hq=>all ▸ mem_union_right S hq) tn
  have ps : unitPart n S * unitPart n T = n := by
    unfold unitPart;rw [←prod_union dis,all,prod_primeFactors_pow_self hn.2.ne']
  have ss : unitSum n S * unitSum n T = 2*n := by
    unfold unitSum;rw [←prod_union dis,all,prod_eq_two_mul hn]
  refine ⟨s,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=unitPart n T)
  calc unitSum n S * unitPart n T < unitSum n S * unitSum n T := Nat.mul_lt_mul_of_pos_left t (by omega)
       _ = _ := ss
       _ = 2*(unitPart n S*unitPart n T) := congrArg (fun x:ℕ=>2*x) ps.symm
       _ = _ := by ring

theorem mutual_factor {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) {S T:Finset ℕ}
    (dis:Disjoint S T) (all:S∪T=n.primeFactors) (sn:S.Nonempty) (tn:T.Nonempty) :
    ¬ Nat.Coprime (unitPart n S) (unitSum n T) := by
  obtain ⟨lo,hi⟩ := proper_interval hn dis all sn tn
  have ps : unitPart n S * unitPart n T = n := by
    unfold unitPart;rw [←prod_union dis,all,prod_primeFactors_pow_self hn.2.ne']
  have ss : unitSum n S * unitSum n T = 2*n := by
    unfold unitSum;rw [←prod_union dis,all,prod_eq_two_mul hn]
  have hits : unitPart n S ∣ unitSum n S*unitSum n T := by
    rw [ss]
    exact dvd_mul_of_dvd_right (show unitPart n S∣n from ⟨unitPart n T,ps.symm⟩) 2
  intro co
  obtain ⟨k,hk⟩ := co.dvd_mul_right.mp hits
  have kl : 1<k := by by_contra! bad;have := Nat.mul_le_mul_left (unitPart n S) bad;omega
  have := Nat.mul_le_mul_left (unitPart n S) (show 2≤k by omega)
  omega

theorem crosses {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) {S T:Finset ℕ}
    (dis:Disjoint S T) (all:S∪T=n.primeFactors) (sn:S.Nonempty) (tn:T.Nonempty) :
    ∃ p∈T, ∃ q∈S, q∣1+p^n.factorization p := by
  by_contra! no
  apply mutual_factor hn dis all sn tn
  unfold unitPart unitSum
  apply Nat.Coprime.prod_left
  intro q hq
  have prime := Nat.prime_of_mem_primeFactors (all ▸ mem_union_left T hq)
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_right
  intro p hp
  exact prime.coprime_iff_not_dvd.mpr (no p hp q hq)

/-- A step from `p` to `q` means that the `p`-component supplies the prime `q`. -/
def Supplies (n p q : ℕ) := p∈n.primeFactors ∧ q∈n.primeFactors ∧ q∣1+p^n.factorization p

theorem strongly_connected {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) {p q : ℕ}
    (p0:p∈n.primeFactors) (q0:q∈n.primeFactors) : Relation.ReflTransGen (Supplies n) p q := by
  classical
  let R := n.primeFactors.filter (Relation.ReflTransGen (Supplies n) p)
  let T := n.primeFactors \ R
  have sub : R ⊆ n.primeFactors := filter_subset ..
  have dis : Disjoint T R := Finset.sdiff_disjoint
  have all : T ∪ R = n.primeFactors := Finset.sdiff_union_of_subset sub
  have rp : p∈R := mem_filter.mpr ⟨p0,Relation.ReflTransGen.refl⟩
  by_contra nq
  have tq : q∈T := mem_sdiff.mpr ⟨q0, fun h=>nq (mem_filter.mp h).2⟩
  obtain ⟨x,hx,y,hy,edge⟩ := crosses hn dis all ⟨q,tq⟩ ⟨p,rp⟩
  have ys := mem_sdiff.mp hy
  have path := (mem_filter.mp hx).2.tail (show Supplies n x y from ⟨sub hx,ys.1,edge⟩)
  exact ys.2 (mem_filter.mpr ⟨ys.1,path⟩)
end UnitaryPerfectCuts
