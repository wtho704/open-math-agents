import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1

/-! Splitting simple odd factors between two sources. The descending-prime induction refines
`SourcePartition.split_sources` in the merged Erdős 1052 reductions, recording disjointness
and exhaustion. The cut inequalities below keep the actual factors on both sides. -/
namespace ElevenTransfer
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

/-- Weight of the simple odd prime factors of a packet. -/
def weight (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 + 1 / (p:ℚ))

theorem weight_mono {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p hp; positivity
  · intro p hp hn; exact le_add_of_nonneg_right (by positivity)

theorem weight_one (S : Finset ℕ) : 1 ≤ weight S := by
  simpa [weight] using (weight_mono (Finset.empty_subset S))

theorem prime_in_packet {X j : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (bal : X*(∏ p ∈ S,(p+1)) = j*(∏ p ∈ S,p)) {q : ℕ} (pq : q.Prime) (nj : ¬q∣j)
    (dv : q ∣ X*(∏ p ∈ S,(p+1))) : q∈S := by
  have dv' := (pq.dvd_mul.mp (bal ▸ dv)).resolve_left nj
  obtain ⟨p,hp',hit⟩ := pq.prime.exists_mem_finset_dvd dv'
  exact (Nat.prime_dvd_prime_iff_eq pq (hp p hp')).mp hit ▸ hp'

theorem weight_eq {X j : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, 0<p)
    (bal : X*(∏ p ∈ S,(p+1)) = j*(∏ p ∈ S,p)) : (X:ℚ)*weight S=j := by
  have pos : 0 < ∏ p ∈ S,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
  have bx := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at bx
  have wr : weight S = (∏ p ∈ S,((p:ℚ)+1))/(∏ p ∈ S,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]; unfold weight
    refine Finset.prod_congr rfl fun p h => ?_
    have hp' : (0:ℚ)<p := by exact_mod_cast hp p h
    field_simp
  rw [wr]
  field_simp [pos.ne']
  linear_combination bx

theorem divisor_shape {a e j : ℕ} (h : j ∣ 2^a * 11^e) :
    ∃ t ≤ a, ∃ u ≤ e, j=2^t*11^u := by
  obtain ⟨m,n,hm,hn,rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨t,ht,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hn
  exact ⟨t,ht,u,hu,rfl⟩

end ElevenTransfer

/- Exact exchange between the two sources and its binary budget. -/
namespace ElevenTransfer
open Finset

def gain (q k : ℕ) : ℚ := 1 + 1 / (q:ℚ)^k

theorem gain_gt {q : ℕ} (hq : 0<q) (k : ℕ) : 1 < gain q k := by
  have hp : (0:ℚ)<q := by exact_mod_cast hq
  unfold gain; exact lt_add_of_pos_right _ (by positivity)

structure Cut (a e : ℕ) (P : Finset ℕ) where
  B : Finset ℕ
  R : Finset ℕ
  t : ℕ
  c : ℕ
  disjoint : Disjoint B R
  cover : B ∪ R = P
  cle : c ≤ e
  five : 5 ∈ B
  three : 3 ∈ B
  binary : ∃ j, j∣2^(a+1)*11^e ∧ (2^a+1)*(∏ p∈B,(p+1))=j*(∏ p∈B,p)
  packet : (11^e+1)*(∏ p ∈ R,(p+1))=(2^t*11^(e-c))*(∏ p ∈ R,p)
  oddRatio : gain 11 e * weight R = (2:ℚ)^t/11^c
  binaryRatio : (gain 2 a * weight B)*((2:ℚ)^t/11^c)=2

theorem make_cut {a e : ℕ} (P : Finset ℕ) (pr : ∀ q∈P,q.Prime ∧ q≠2)
    (h5 : 5∣2^a+1)
    (bal : (2^a+1)*(11^e+1)*(∏ q∈P,(q+1))=2^(a+1)*11^e*(∏ q∈P,q)) : Nonempty (Cut a e P) := by
  obtain ⟨B,R,dis,cover,j,k,fac,be,re⟩ := split P pr bal
  have bp (q) (hq:q∈B) := pr q (cover ▸ mem_union_left R hq)
  have rp (q) (hq:q∈R) := pr q (cover ▸ mem_union_right B hq)
  have jd : j∣2^(a+1)*11^e := ⟨k,fac.symm⟩
  have kd : k∣2^(a+1)*11^e := ⟨j,by rw [← fac, Nat.mul_comm j k]⟩
  obtain ⟨t,_,u,hu,rfl⟩ := divisor_shape kd
  let c := e-u
  have ec : e-c=u := by dsimp [c]; omega
  have ce : c+u=e := by dsimp [c]; omega
  have notj (q:ℕ) (pq:q.Prime) (n2:q≠2) (n11:q≠11) : ¬q∣j := by
    intro d
    rcases pq.dvd_mul.mp (d.trans jd) with h|h
    · exact n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h))
    · exact n11 ((Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 11)).mp (pq.dvd_of_dvd_pow h))
  have f5 : 5∈B := prime_in_packet (fun q h => (bp q h).1) be (by decide) (notj _ (by decide) (by decide) (by decide)) (dvd_mul_of_dvd_left h5 _)
  have f3 : 3∈B := prime_in_packet (fun q h => (bp q h).1) be (by decide) (notj _ (by decide) (by decide) (by decide)) (dvd_mul_of_dvd_right ((by decide : 3∣5+1).trans (dvd_prod_of_mem (fun p : ℕ => p+1) f5)) _)
  have reQ := weight_eq (fun q h => (rp q h).1.pos) re
  push_cast at reQ
  have beQ := weight_eq (fun q h => (bp q h).1.pos) be
  push_cast at beQ
  have facQ := congrArg (Nat.cast : ℕ → ℚ) fac
  push_cast at facQ
  have oddRatio : gain 11 e * weight R = (2:ℚ)^t/11^c := by
    apply (eq_div_iff (by positivity : (11:ℚ)^c≠0)).mpr
    apply mul_right_cancel₀ (by positivity : (11:ℚ)^u ≠ 0)
    calc gain 11 e * weight R * 11^c * 11^u = (gain 11 e * 11^e) * weight R := by
           rw [←ce,pow_add (11:ℚ)]; ring
         _ = (11^e+1)*weight R := by unfold gain; push_cast; field_simp
         _ = _ := reQ
  refine ⟨⟨B,R,t,c,dis,cover,by dsimp [c]; omega,f5,f3,⟨j,jd,be⟩,by rwa [ec],oddRatio,?_⟩⟩
  have cancelled : (j:ℚ)*2^t=2*(2:ℚ)^a*11^c := by
    apply mul_right_cancel₀ (by positivity : (11:ℚ)^u ≠ 0)
    rw [mul_assoc (j:ℚ),facQ,pow_succ,←ce,pow_add (11:ℚ)];ring
  unfold gain
  field_simp
  linear_combination (2:ℚ)^t * beQ + cancelled

/-- A subset of the odd-source packet must pay for its shifted primes in powers of two. -/
theorem Cut.budget {a e P} (s : Cut a e P) (pr : ∀ q∈P,q.Prime ∧ q≠2) {U : Finset ℕ}
    (sub : U ⊆ s.R) : 1 + ∑ q∈U,(q+1).factorization 2 ≤ s.t := by
  have prR (q) (hq:q∈s.R) := pr q (s.cover ▸ mem_union_right s.B hq)
  have one : 2∣11^e+1 := Even.two_dvd ((show Odd (11^e : ℕ) from (by decide : Odd (11:ℕ)).pow).add_odd odd_one)
  have dd : 2^(∑ q∈U,(q+1).factorization 2) ∣ ∏ q∈s.R,(q+1) := by
    rw [← Finset.prod_pow_eq_pow_sum U (fun q : ℕ => (q+1).factorization 2) 2]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr le_rfl).trans (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) sub)
  have all : 2^(1+∑ q∈U,(q+1).factorization 2)∣2^s.t*(11^(e-s.c)*∏ q∈s.R,q) := by
    rw [←mul_assoc,←s.packet,pow_add,pow_one]; exact mul_dvd_mul one dd
  have co : Nat.Coprime 2 (11^(e-s.c)*∏ q∈s.R,q) :=
    ((by decide : Nat.Coprime 2 11).pow_right _).mul_right (Nat.Coprime.prod_right (fun q h => Nat.coprime_two_left.mpr ((prR q h).1.odd_of_ne_two (prR q h).2)))
  have pure := ((co.pow_left _).dvd_mul_right).mp all
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (by positivity) pure)

theorem Cut.card_budget {a e P} (s : Cut a e P) (pr : ∀ q∈P,q.Prime ∧ q≠2) :
    1+s.R.card ≤ s.t := by
  have one (q) (h:q∈s.R) : 1 ≤ (q+1).factorization 2 := by
    have pq := pr q (s.cover ▸ mem_union_right s.B h)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (Even.two_dvd ((pq.1.odd_of_ne_two pq.2).add_odd odd_one))
  have hx := Finset.sum_le_sum one
  simpa using (Nat.add_le_add_left hx 1).trans (s.budget pr (Subset.rfl))

end ElevenTransfer

/- A logarithmic window for the exponent returned to the prime 11. -/
namespace ElevenTransfer
open Finset

theorem Cut.window {a e P} (s : Cut a e P) {F : Finset ℕ} (hf:F⊆P) (dns:Disjoint F {3,5}) :
    let U := F ∩ s.R
    weight U < (2:ℚ)^s.t/11^s.c ∧
      ((2:ℚ)^s.t/11^s.c) * (8/5 * weight (F \ U)) < 2 := by
  dsimp only
  have rwle := weight_mono (Finset.inter_subset_right (s₂:=s.R) (s₁:=F))
  have wrpos : 0 < weight s.R := lt_of_lt_of_le (by decide : (0:ℚ)<1) (weight_one s.R)
  have rpos : 0 < (2:ℚ)^s.t/11^s.c := by positivity
  have gainR := gain_gt (by decide : 0<11) e
  constructor
  · exact rwle.trans_lt ((lt_mul_of_one_lt_left wrpos gainR).trans_eq s.oddRatio)
  have db : F \ (F ∩ s.R) ⊆ s.B := by
    intro q hq
    obtain ⟨inf,out⟩ := mem_sdiff.mp hq
    have outR : q∉s.R := fun h => out (mem_inter.mpr ⟨inf,h⟩)
    exact (mem_union.mp (s.cover.symm ▸ hf inf)).resolve_right outR
  have core : ({3,5}:Finset ℕ) ⊆ s.B := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> first | exact s.three | exact s.five
  have dis : Disjoint ({3,5}:Finset ℕ) (F \ (F ∩ s.R)) := dns.symm.mono_right sdiff_subset
  have le := weight_mono (union_subset core db)
  unfold weight at le
  rw [prod_union dis] at le
  have eval : (∏ p ∈ ({3,5}:Finset ℕ), (1 + 1/(p:ℚ)))=8/5 := by norm_num [Finset.prod_insert]
  rw [eval] at le
  have gw := gain_gt (by decide : 0<2) a
  have wbp : 0 < weight s.B := lt_of_lt_of_le (by decide : (0:ℚ)<1) (weight_one s.B)
  have lt' := lt_mul_of_one_lt_left wbp gw
  calc _ ≤ ((2:ℚ)^s.t/11^s.c)*weight s.B := mul_le_mul_of_nonneg_left le rpos.le
       _ < _ := mul_lt_mul_of_pos_left lt' rpos
       _ = 2 := (mul_comm _ _).trans s.binaryRatio

theorem Cut.dyadic {a e P} (s : Cut a e P) :
    11^s.c < 2^s.t ∧ 4 * 2^s.t < 5 * 11^s.c := by
  have w := s.window (F:=∅) (empty_subset _) (by simp)
  simp [weight] at w
  have pos : 0<(11:ℚ)^s.c := by positivity
  have h1 : (11:ℚ)^s.c < 2^s.t := by simpa using (lt_div_iff₀ pos).mp w.1
  have h2 : (2:ℚ)^s.t/11^s.c < 5/4 := by linarith [w.2]
  have hh := (div_lt_iff₀ pos).mp h2
  constructor
  · exact_mod_cast h1
  · exact_mod_cast (show 4*(2:ℚ)^s.t < 5*11^s.c by linarith)

theorem Cut.logarithm {a e P} (s : Cut a e P) : s.t = Nat.log 2 (11^s.c)+1 := by
  obtain ⟨h₁,h₂⟩ := s.dyadic
  have h3 : 2^s.t < 2*11^s.c := by omega
  have htt : ∀ k : ℕ, 2^k ≤ 11^s.c ↔ k < s.t := by
    intro k
    constructor
    · intro h; by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0<2) hn
      omega
    · intro h
      have hc := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_succ] at hc
      omega
  have npos : 11^s.c≠0 := by positivity
  have hA := (htt _).mp (Nat.pow_log_le_self 2 npos)
  have hB := Nat.lt_pow_succ_log_self (by decide : 1<2) (11^s.c)
  by_contra! hn
  have hs : Nat.log 2 (11^s.c)+1 < s.t := by omega
  exact (not_le.mpr hB) ((htt _).mpr hs)

theorem Cut.t_le {a e P} (s : Cut a e P) : s.t ≤ 4*s.c+1 := by
  have h := s.dyadic.2
  have h11 : 11^s.c ≤ (2^4)^s.c := Nat.pow_le_pow_left (by decide) _
  rw [←pow_mul] at h11
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_succ];omega

end ElevenTransfer

/- An effective bound for all components of an odd packet, uniform in the return exponent.
The minimum-component estimate is the merged integer argument in Erdős 1052,
R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2. -/
namespace ElevenTransfer
open Finset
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


/-- A computable upper bound for components in a product of rational factors `(x+1)/x`. -/
def componentCap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => max (b*2^(k+1)) (componentCap k (b*(b*2^(k+1)+1)))

theorem effective_cap (r b : ℕ) (xs : List ℕ) (u v : ℕ)
    (hlen : xs.length ≤ r) (hp : ∀ x ∈ xs, 0<x) (ho : xs.Pairwise (·≤·))
    (hu : 0<u) (hub : u≤b) (he : u*(xs.map (fun y => y+1)).prod=v*xs.prod) :
    ∀ x∈xs,x≤componentCap r b := by
  induction r generalizing b xs u v with
  | zero => have := List.length_eq_zero_iff.mp (by omega : xs.length=0); subst xs; simp
  | succ r ih =>
    cases xs with
    | nil => simp
    | cons x ts =>
      have positive := hp x (by simp)
      have order := List.pairwise_cons.mp ho
      have lim := (head_bound hu positive order.1 he).trans
        (Nat.mul_le_mul hub (Nat.pow_le_pow_right (by decide : 0<2) hlen))
      have tail : ∀ y∈ts,y≤componentCap r (b*(b*2^(r+1)+1)) := by
        apply ih _ ts (u*(x+1)) (v*x)
        · simp only [List.length_cons] at hlen; omega
        · exact fun y h => hp y (List.mem_cons_of_mem _ h)
        · exact order.2
        · positivity
        · exact Nat.mul_le_mul hub (by omega)
        · change u*((x+1)*(ts.map (fun y => y+1)).prod)=v*(x*ts.prod) at he
          simpa only [mul_assoc] using he
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact le_max_of_le_left lim
      · exact le_max_of_le_right (tail _ hy)

theorem Cut.odd_component_cap {a e P} (s : Cut a e P) (pr : ∀ p∈P,p.Prime ∧ p≠2)
    {L D : ℕ} (length : s.t ≤ L) (denom : 11^s.c ≤ D) :
    11^e ≤ componentCap L D ∧ ∀ q∈s.R,q≤componentCap L D := by
  let xs : List ℕ := 11^e :: s.R.toList
  let ys := xs.mergeSort (fun x y => decide (x≤y))
  have perm : ys.Perm xs := List.mergeSort_perm xs _
  have sorted : ys.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) xs
  have len : xs.length ≤ L := by simpa [xs, Nat.add_comm] using (s.card_budget pr).trans length
  have pos : ∀ x∈xs,0<x := by
    intro x h; simp only [xs,List.mem_cons,mem_toList] at h
    rcases h with rfl | h
    · positivity
    · exact (pr x (s.cover ▸ mem_union_right _ h)).1.pos
  have eqn : 11^s.c*(ys.map (fun n=>n+1)).prod=2^s.t*ys.prod := by
    rw [(perm.map (fun y=>y+1)).prod_eq,perm.prod_eq]
    simp only [xs,List.map_cons,List.prod_cons,Finset.prod_map_toList,Finset.prod_toList]
    have cc := congrArg (fun z : ℕ => 11^s.c*z) s.packet
    have poweq : 11^s.c * 11^(e-s.c) = 11^e := by rw [←pow_add];congr 1;have := s.cle;omega
    change 11^s.c*((11^e+1)*(∏ p∈s.R,(p+1))) = _ at cc
    rw [cc];linear_combination (2^s.t*(∏ p∈s.R,p))*poweq
  have cap := effective_cap L D ys (11^s.c) (2^s.t) (perm.length_eq.le.trans len)
    (fun y h=>pos y (perm.mem_iff.mp h)) sorted (by positivity) denom eqn
  exact ⟨cap _ (perm.mem_iff.mpr (by simp [xs])), fun q h=>cap _ (perm.mem_iff.mpr (by simp [xs,h]))⟩
end ElevenTransfer

/- Exact restrictions imposed by the seven compulsory simple prime factors. -/
namespace ElevenTransfer
open Finset

theorem ordinary_not_dvd {p t u : ℕ} (pp:p.Prime) (n2:p≠2) (n11:p≠11) : ¬p∣2^t*11^u := by
  intro d; rcases pp.dvd_mul.mp d with h | h
  · exact n2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))
  · exact n11 ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 11)).mp (pp.dvd_of_dvd_pow h))

theorem Cut.same_side {a e P} (s : Cut a e P) (pr : ∀ q∈P,q.Prime ∧ q≠2)
    {q p : ℕ} (pq:q.Prime) (n2:q≠2) (n11:q≠11) (hp:p∈P) (edge:q∣p+1) : q∈s.R ↔ p∈s.R := by
  have rp (r) (h:r∈s.R) := (pr r (s.cover ▸ mem_union_right _ h)).1
  have bp (r) (h:r∈s.B) := (pr r (s.cover ▸ mem_union_left _ h)).1
  constructor
  · intro hq; by_contra out
    have pB := (mem_union.mp (s.cover.symm ▸ hp)).resolve_right out
    obtain ⟨j,dj,eqn⟩ := s.binary
    have notj : ¬q∣j := fun h => ordinary_not_dvd pq n2 n11 (h.trans dj)
    have qB := prime_in_packet bp eqn pq notj (dvd_mul_of_dvd_right (edge.trans (dvd_prod_of_mem (fun v:ℕ=>v+1) pB)) _)
    exact Finset.disjoint_left.mp s.disjoint qB hq
  · intro pR; exact prime_in_packet rp s.packet pq (ordinary_not_dvd pq n2 n11)
      (dvd_mul_of_dvd_right (edge.trans (dvd_prod_of_mem (fun v:ℕ=>v+1) pR)) _)

theorem Cut.seed61 {a e P} (s : Cut a e P) (pr : ∀ q∈P,q.Prime ∧ q≠2)
    (h:e%4=2) : 61∈s.R := by
  have div : 61∣1+11^e := (by decide : 61∣1+11^2).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=11) (e0:=2) h)
  have rp (r) (hh:r∈s.R) := (pr r (s.cover ▸ mem_union_right _ hh)).1
  exact prime_in_packet rp s.packet (by decide) (ordinary_not_dvd (by decide) (by decide) (by decide))
    (dvd_mul_of_dvd_left (by simpa [Nat.add_comm] using div) _)

def core : Finset ℕ := {7,31,43,61,127}

/- With both compulsory packets treated exactly, only two small return exponents survive
before the 2-adic budget of the component containing 61 is imposed. -/
set_option maxHeartbeats 900000 in
private theorem table : ∀ z : Fin 15, ∀ U∈core.powerset,
    let c := z.val
    let t := Nat.log 2 (11^c)+1
    let x : ℚ := 2^t / 11^c
    (31∈U ↔ 61∈U) → weight U<x → x*(8/5*weight (core\U))<2 →
    (c=2 ∧ 61∈U) ∨ (c=6 ∧ 61∉U) := by decide +kernel

theorem Cut.small_mask {a e P} (s : Cut a e P) (pr : ∀ q∈P,q.Prime ∧ q≠2) (hc:core⊆P)
    (h:s.c<15) : (s.c=2 ∧ 61∈s.R) ∨ (s.c=6 ∧ 61∉s.R) := by
  let U := core ∩ s.R
  have h61 : 61∈U ↔ 61∈s.R := by simp [U,core]
  have h31 : 31∈U ↔ 31∈s.R := by simp [U,core]
  have edge := s.same_side pr (q:=31) (p:=61) (by decide) (by decide) (by decide) (hc (by decide)) (by decide)
  have window := s.window hc (by decide)
  rw [s.logarithm] at window
  obtain (⟨v, f⟩|⟨v,f⟩) := table ⟨_,h⟩ U (mem_powerset.mpr inter_subset_left) (h31.trans (edge.trans h61.symm)) window.1 window.2
  · exact Or.inl ⟨v,h61.mp f⟩
  · exact Or.inr ⟨v,fun k=>f (h61.mpr k)⟩

theorem Cut.two_exact {a e P} (s : Cut a e P) (pr : ∀ q∈P,q.Prime ∧ q≠2)
    (hc:core⊆P) (h:s.c=2) : e=2 ∧ s.R={31,61} := by
  have small := s.small_mask pr hc (by omega)
  have r61 : 61∈s.R := (small.resolve_right (by omega)).2
  have r31 := (s.same_side pr (q:=31) (p:=61) (by decide) (by decide) (by decide) (hc (by decide)) (by decide)).mpr r61
  have ht : s.t=7 := by rw [s.logarithm,h]; decide
  have all : s.R={31,61} := by
    apply Finset.Subset.antisymm
    · intro q hq; by_contra out
      have q31 : q≠31 := fun hh=>out (hh ▸ mem_insert_self _ _)
      have q61 : q≠61 := by intro hh; subst q; exact out (by decide)
      have sub : ({q,31,61}:Finset ℕ) ⊆ s.R := by
        intro p hp; simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl|rfl <;> assumption
      have bud := s.budget pr sub
      have cp := pr q (s.cover ▸ mem_union_right _ hq)
      have vq := (Nat.prime_two.dvd_iff_one_le_factorization (n:=q+1) (by omega)).mp
        (Even.two_dvd ((cp.1.odd_of_ne_two cp.2).add_odd odd_one))
      have qout : q∉({31,61}:Finset ℕ) := out
      rw [Finset.sum_insert qout,Finset.sum_pair (by decide : (31:ℕ)≠61)] at bud
      have f31 : (31+1:ℕ).factorization 2=5 := by decide +kernel
      have f61 : (61+1:ℕ).factorization 2=1 := by decide +kernel
      omega
    · intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl|rfl <;> assumption
  have eqn := s.packet
  rw [all,h,ht] at eqn
  norm_num [Finset.prod_insert] at eqn
  have ee : e=e-2+2 := by have := s.cle;omega
  have poweq : 11^e=121*11^(e-2) := by rw [ee,pow_add];norm_num;ring
  have one : 11^(e-2)=1 := by omega
  have hsmall : e-2=0 := by by_contra! hh;have := Nat.pow_le_pow_right (by decide : 0<11) (show 1≤e-2 by omega);omega
  exact ⟨by omega,all⟩

end ElevenTransfer

/- Small binary exponents, with explicit witnesses of repeated supply. Several shift chains also occur in @ChristFollower873461’s odd-index sieve for other repeated primes. -/
namespace ElevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1600000 in
theorem binary_above_63 {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(11^e+1)*(∏ p∈P,(p+1))=2^(a+1)*11^e*(∏ p∈P,p))
    (h4:a%4=2) (h20:a%20≠10) (h28:a%28≠14) (p31:31∈P) (no13:13∉P) : 63<a := by
  obtain ⟨child,seed,unique,saturated,_,_,_,_⟩ :=
    facts pr (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) bal
  have f := five_dvd_two_pow_add_one h4
  have p5 := seed 5 (by decide) (by decide) (by decide) f
  have no5 := saturated 5 (by decide) (by decide) (by decide) f
  have no3 (p) (hp:p∈P) (hit:3∣p+1) : p=5 := unique 3 (by decide) (by decide) (by decide) p hp 5 p5 hit (by decide)
  have hpow : 2^5 ∣ 2^(a+1)*(11^e*∏ p∈P,p) := by
    rw [←mul_assoc,←bal]
    exact dvd_mul_of_dvd_right ((show 2^5∣31+1 by decide).trans (dvd_prod_of_mem (fun q:ℕ=>q+1) p31)) _
  have cop : Nat.Coprime 2 (11^e*∏ p∈P,p) := ((by decide : Nat.Coprime 2 11).pow_right _).mul_right
    (Nat.Coprime.prod_right (fun p h=>Nat.coprime_two_left.mpr ((pr p h).1.odd_of_ne_two (pr p h).2)))
  have lo : 5≤a+1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (by positivity)
    (((cop.pow_left 5).dvd_mul_right).mp hpow))
  by_contra! bound
  have cases64 : ∀ i : Fin 64, 5 ≤ i.val+1 → i.val%4=2 → i.val%20≠10 → i.val%28≠14 →
    i.val=6 ∨ i.val=18 ∨ i.val=22 ∨ i.val=26 ∨ i.val=34 ∨ i.val=38 ∨ i.val=46 ∨ i.val=54 ∨ i.val=58 ∨ i.val=62 := by decide
  rcases cases64 ⟨a,Nat.lt_succ_of_le bound⟩ lo h4 h20 h28 with h|h|h|h|h|h|h|h|h|h
  all_goals change a=_ at h; subst a
  · exact no13 (seed 13 (by decide) (by decide) (by decide) (by decide))
  · exact no13 (seed 13 (by decide) (by decide) (by decide) (by decide))
  · have p397 := seed 397 (by norm_num) (by decide) (by decide) (by decide)
    have p199 := child 199 (by norm_num) (by decide) (by decide) 397 p397 (by decide)
    exact no5 199 p199 (by decide)
  · exact (by decide : 53≠5) (no3 53 (seed 53 (by norm_num) (by decide) (by decide) (by decide)) (by decide))
  · exact (by decide : 137≠5) (no3 137 (seed 137 (by norm_num) (by decide) (by decide) (by decide)) (by decide))
  · exact no5 229 (seed 229 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · exact (by decide : 1013≠5) (no3 1013 (seed 1013 (by norm_num) (by decide) (by decide) (by decide)) (by decide))
  · exact no13 (seed 13 (by decide) (by decide) (by decide) (by decide))
  · exact no5 107367629 (seed 107367629 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · exact (by decide : 8681≠5) (no3 8681 (seed 8681 (by norm_num) (by decide) (by decide) (by decide)) (by decide))
end ElevenTransfer

namespace ElevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def simpleSet (n : ℕ) := (n.primeFactors.erase 2).erase 11

theorem actual_balance {n : ℕ} (h:Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) :
    (∀ p∈simpleSet n,p.Prime ∧ p≠2) ∧
    (2^padicValNat 2 n+1)*(11^n.factorization 11+1)*(∏ p∈simpleSet n,(p+1))=
    2^(padicValNat 2 n+1)*11^n.factorization 11*(∏ p∈simpleSet n,p) := by
  obtain ⟨dz,sp⟩ := simple_of_unique_repeated h.2.ne' unique
  have pf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11),dz,h.2.ne'⟩
  obtain ⟨pp,b⟩ := kernel_balance_one h pf (by decide) sp
  have eqS : (n.primeFactors.erase 2).filter (fun p=>p∉({11}:Finset ℕ))=simpleSet n := by
    ext x; simp [simpleSet,and_comm]
  rw [eqS] at pp b
  rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1 (11^n.factorization 11)] at b
  exact ⟨pp,b⟩

theorem mem_simple {n p:ℕ} (h:Erdos1052.IsUnitaryPerfect n) (pp:p.Prime) (p2:p≠2) (p11:p≠11) :
    p∈simpleSet n ↔ p∣n := by
  constructor
  · exact fun hp=>Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hp))
  · exact fun hd=>mem_erase.mpr ⟨p11,mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,hd,h.2.ne'⟩⟩⟩

/-- A cut of the two sources of an actual unitary perfect number, and the restrictions
on its transfer in the reviewed branch. The exponent congruences on a modulo 20 and 28,
and the absence of 13, are unnecessary for this part. -/
theorem actual_transfer {n : ℕ} (h:Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (h4:padicValNat 2 n%4=2)
    (given : ∀ q∈core,q∣n) :
    ∃ s : Cut (padicValNat 2 n) (n.factorization 11) (simpleSet n),
      s.t = Nat.log 2 (11^s.c)+1 ∧ 1+s.R.card ≤ s.t ∧
      (11^n.factorization 11 ≤ componentCap s.t (11^s.c)) ∧
      ((s.c=2 ∧ n.factorization 11=2 ∧ s.R={31,61}) ∨
       (s.c=6 ∧ 61∉s.R) ∨ 15 ≤ s.c) ∧
      (n.factorization 11%4=2 → n.factorization 11≠2 → 15 ≤ s.c) := by
  obtain ⟨pr,bal⟩ := actual_balance h unique
  obtain ⟨s⟩ := make_cut _ pr (five_dvd_two_pow_add_one h4) bal
  have facts : ∀ q∈core,q.Prime ∧ q≠2 ∧ q≠11 := by decide +kernel
  have co : core⊆simpleSet n := fun q hq=>(mem_simple h (facts q hq).1 (facts q hq).2.1 (facts q hq).2.2).mpr (given q hq)
  refine ⟨s,s.logarithm,s.card_budget pr,(s.odd_component_cap pr le_rfl le_rfl).1,?_,?_⟩
  · by_cases lim : s.c < 15
    · rcases s.small_mask pr co lim with v | v
      · exact Or.inl ⟨v.1,s.two_exact pr co v.1⟩
      · exact Or.inr (Or.inl v)
    · exact Or.inr (Or.inr (Nat.le_of_not_gt lim))
  · intro r n2
    by_contra! small
    rcases s.small_mask pr co small with hit|hit
    · exact n2 (s.two_exact pr co hit.1).1
    · exact hit.2 (s.seed61 pr r)

end ElevenTransfer
