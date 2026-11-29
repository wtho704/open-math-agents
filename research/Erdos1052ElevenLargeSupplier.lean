import Erdos1052ElevenSourceSieve
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H1_R1

/-! The binary packet's complete eleven-adic ledger. -/
namespace ElevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one)
theorem eleven_not_binary {a:ℕ} (even:Even a) : ¬11∣2^a+1 := by
  obtain ⟨k,rfl⟩ := even
  rw [pow_add]
  let u := 2^k
  change ¬11∣u*u+1
  have sq : ∀ i:Fin 11,(i.val*i.val+1)%11≠0 := by decide
  intro dv
  have bad := Nat.mod_eq_zero_of_dvd dv
  rw [Nat.add_mod,Nat.mul_mod] at bad
  exact sq ⟨u%11,Nat.mod_lt _ (by decide)⟩ (by simpa only [Nat.add_mod,Nat.mod_mod] using bad)

theorem Cut.binary_ledger {a e P} (s:Cut a e P) (pr:∀ p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (bal:(2^a+1)*(11^e+1)*(∏ q∈P,(q+1))=2^(a+1)*11^e*(∏ q∈P,q))
    (even:Even a) (ep:0<e) : ∑ p∈s.B,(p+1).factorization 11 = s.c := by
  have z : Nat.Prime 11 := by decide
  have pos (V:Finset ℕ) (v:V⊆P) : (∏ q∈V,q)≠0 := (Finset.prod_pos (fun q h=>(pr q (v h)).1.pos)).ne'
  have vp (V:Finset ℕ) (v:V⊆P) : (∏ q∈V,q).factorization 11=0 := by
    rw [Nat.factorization_prod_apply (fun q h=>(pr q (v h)).1.ne_zero)]
    exact sum_eq_zero (fun q h=>Nat.factorization_eq_zero_of_not_dvd
      (fun dv=>(pr q (v h)).2.2 ((Nat.prime_dvd_prime_iff_eq z (pr q (v h)).1).mp dv).symm))
  have vz (k:ℕ) : (11^k).factorization 11=k := by simp [z.factorization_pow]
  have vtwo (k:ℕ) : (2^k).factorization 11=0 := by simp [Nat.prime_two.factorization_pow]
  have vb := Nat.factorization_eq_zero_of_not_dvd (eleven_not_binary even)
  have dv : 11∣11^e := dvd_pow_self _ ep.ne'
  have vo : (11^e+1).factorization 11=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d=>(by decide : ¬(11:ℕ)∣1) ((Nat.dvd_add_iff_right dv).mpr d))
  have fxy (x y:ℕ) (hx:x≠0) (hy:y≠0) : (x*y).factorization 11=x.factorization 11+y.factorization 11 := by
    rw [Nat.factorization_mul hx hy,Finsupp.add_apply]
  have shift (V:Finset ℕ) : (∏ p∈V,(p+1)).factorization 11=∑ p∈V,(p+1).factorization 11 :=
    Nat.factorization_prod_apply (fun p _=>Nat.succ_ne_zero p)
  have sp (V:Finset ℕ) : (∏ p∈V,(p+1))≠0 := (Finset.prod_pos (fun p _=>Nat.succ_pos p)).ne'
  have rs : s.R⊆P := fun q h=>s.cover ▸ mem_union_right _ h
  have all := congrArg (fun v:ℕ=>v.factorization 11) bal
  have red := congrArg (fun v:ℕ=>v.factorization 11) s.packet
  try dsimp only at all red
  rw [fxy _ _ (by positivity) (sp _),fxy _ _ (by positivity) (by positivity),shift,vb,vo,
    fxy _ _ (by positivity) (pos _ Subset.rfl),fxy _ _ (by positivity) (by positivity),vtwo,vz,vp _ Subset.rfl] at all
  rw [fxy _ _ (by positivity) (sp _),shift,vo,fxy _ _ (by positivity) (pos _ rs),
    fxy _ _ (by positivity) (by positivity),vtwo,vz,vp _ rs] at red
  rw [←s.cover,sum_union s.disjoint] at all
  have ce := s.cle
  omega

/-- The merged exponent dichotomy turns sixteen into eighteen, or into at least 512
on the highly divisible branch. -/
theorem actual_exponent_range {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (even:Even (n.factorization 11)) (five:5∣n) (lower:16 ≤ n.factorization 11) :
    (18 ≤ n.factorization 11 ∧ n.factorization 11%4=2) ∨
    (512 ≤ n.factorization 11 ∧ 512∣n.factorization 11) := by
  rcases No13ElevenCompletion.physical_exponent_dichotomy_512 h unique even five with low|hi
  · exact Or.inl ⟨by omega,low⟩
  · exact Or.inr ⟨Nat.le_of_dvd (by omega) hi,hi⟩

end ElevenTransfer

/- Finite certificate for the least possible large binary supplier. -/
namespace ElevenTransfer.Charged
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one)
structure Rules (P:Finset ℕ) : Prop where
  prime : ∀ p∈P,p.Prime ∧ p≠2
  not13 : 13∉P
  child : ∀ q,q.Prime → q≠2 → q≠11 → ∀ p∈P,q∣p+1 → q∈P
  unique : ∀ q,q.Prime → q≠2 → q≠11 → ∀ p∈P,∀ r∈P,q∣p+1 → q∣r+1 → p=r
  square : ∀ q,q.Prime → q≠2 → q≠11 → ∀ p∈P,¬q*q∣p+1
  no5 : ∀ p∈P,¬5∣p+1
  three : ∀ p∈P,3∣p+1 → p=5
  thirtyone : ∀ p∈P,31∣p+1 → p=61

theorem rules {P:Finset ℕ} {a e:ℕ} (pr:∀ q∈P,q.Prime ∧ q≠2)
    (bal:(2^a+1)*(11^e+1)*(∏ q∈P,(q+1))=2^(a+1)*11^e*(∏ q∈P,q))
    (h4:a%4=2) (no13:13∉P) (p61:61∈P) : Rules P := by
  obtain ⟨ch,root,uniq,sat,_,sq,_,_⟩ := facts pr (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) bal
  have five := five_dvd_two_pow_add_one h4
  have p5 := root 5 (by decide) (by decide) (by decide) five
  refine ⟨pr,no13,fun q pq q2 q11=>ch q pq q2 (by simpa using q11),
    fun q pq q2 q11=>uniq q pq q2 (by simpa using q11),fun q pq q2 q11=>sq q pq q2 (by simpa using q11),
    sat 5 (by decide) (by decide) (by decide) five,?_,?_⟩
  · exact fun p hp h=>uniq 3 (by decide) (by decide) (by decide) p hp 5 p5 h (by decide)
  · exact fun p hp h=>uniq 31 (by decide) (by decide) (by decide) p hp 61 p61 h (by decide)

theorem residue {P} (C:Rules P) {p:ℕ} (hp:p∈P) (pay:11∣p+1) : p%66=43 := by
  have pp := (C.prime p hp).1
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (C.prime p hp).2)
  have n3 : ¬3∣p := fun dv=>by have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv;omega
  have nnext : ¬3∣p+1 := fun dv=>by have eq := C.three p hp dv;omega
  have eq3 : p%3=1 := by omega
  have e11 : p%11=10 := by omega
  have crt : ∀ i:Fin 66,i.val%2=1 → i.val%3=1 → i.val%11=10 → i.val=43 := by decide
  exact crt ⟨_,Nat.mod_lt p (by decide)⟩ (by simpa only [Nat.mod_mod_of_dvd p (by decide : 2∣66)] using odd)
    (by simpa only [Nat.mod_mod_of_dvd p (by decide : 3∣66)] using eq3)
    (by simpa only [Nat.mod_mod_of_dvd p (by decide : 11∣66)] using e11)
end ElevenTransfer.Charged

/- The finite donor signatures below 58321, with a closure witness for every excluded prime. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace ElevenTransfer.Charged
open Finset
private theorem not109 {P} (C:Rules P) : 109∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not17 {P} (C:Rules P) : 17∉P := fun hp=>(by decide : 17≠5) (C.three _ hp (by decide))
private theorem not373 {P} (C:Rules P) : 373∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not439 {P} (C:Rules P) : 439∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not13 {P} (C:Rules P) : 13∉P := C.not13
private theorem not571 {P} (C:Rules P) : 571∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not769 {P} (C:Rules P) : 769∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not47 {P} (C:Rules P) : 47∉P := fun hp=>(by decide : 47≠5) (C.three _ hp (by decide))
private theorem not1033 {P} (C:Rules P) : 1033∉P := fun hp=>not47 C (C.child 47 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not59 {P} (C:Rules P) : 59∉P := fun hp=>(by decide : 59≠5) (C.three _ hp (by decide))
private theorem not1297 {P} (C:Rules P) : 1297∉P := fun hp=>not59 C (C.child 59 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1429 {P} (C:Rules P) : 1429∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not19 {P} (C:Rules P) : 19∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not37 {P} (C:Rules P) : 37∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1627 {P} (C:Rules P) : 1627∉P := fun hp=>not37 C (C.child 37 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1759 {P} (C:Rules P) : 1759∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not2089 {P} (C:Rules P) : 2089∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not101 {P} (C:Rules P) : 101∉P := fun hp=>(by decide : 101≠5) (C.three _ hp (by decide))
private theorem not2221 {P} (C:Rules P) : 2221∉P := fun hp=>not101 C (C.child 101 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2287 {P} (C:Rules P) : 2287∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not29 {P} (C:Rules P) : 29∉P := fun hp=>(by decide : 29≠5) (C.three _ hp (by decide))
private theorem not2551 {P} (C:Rules P) : 2551∉P := fun hp=>not29 C (C.child 29 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2617 {P} (C:Rules P) : 2617∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2749 {P} (C:Rules P) : 2749∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not3079 {P} (C:Rules P) : 3079∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not3343 {P} (C:Rules P) : 3343∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not23 {P} (C:Rules P) : 23∉P := fun hp=>(by decide : 23≠5) (C.three _ hp (by decide))
private theorem not3541 {P} (C:Rules P) : 3541∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not41 {P} (C:Rules P) : 41∉P := fun hp=>(by decide : 41≠5) (C.three _ hp (by decide))
private theorem not3607 {P} (C:Rules P) : 3607∉P := fun hp=>not41 C (C.child 41 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not167 {P} (C:Rules P) : 167∉P := fun hp=>(by decide : 167≠5) (C.three _ hp (by decide))
private theorem not3673 {P} (C:Rules P) : 3673∉P := fun hp=>not167 C (C.child 167 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not3739 {P} (C:Rules P) : 3739∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not4003 {P} (C:Rules P) : 4003∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not191 {P} (C:Rules P) : 191∉P := fun hp=>(by decide : 191≠5) (C.three _ hp (by decide))
private theorem not4201 {P} (C:Rules P) : 4201∉P := fun hp=>not191 C (C.child 191 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not4597 {P} (C:Rules P) : 4597∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not53 {P} (C:Rules P) : 53∉P := fun hp=>(by decide : 53≠5) (C.three _ hp (by decide))
private theorem not4663 {P} (C:Rules P) : 4663∉P := fun hp=>not53 C (C.child 53 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not4729 {P} (C:Rules P) : 4729∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not4861 {P} (C:Rules P) : 4861∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not227 {P} (C:Rules P) : 227∉P := fun hp=>(by decide : 227≠5) (C.three _ hp (by decide))
private theorem not4993 {P} (C:Rules P) : 4993∉P := fun hp=>not227 C (C.child 227 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not5059 {P} (C:Rules P) : 5059∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not251 {P} (C:Rules P) : 251∉P := fun hp=>(by decide : 251≠5) (C.three _ hp (by decide))
private theorem not5521 {P} (C:Rules P) : 5521∉P := fun hp=>not251 C (C.child 251 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not257 {P} (C:Rules P) : 257∉P := fun hp=>(by decide : 257≠5) (C.three _ hp (by decide))
private theorem not5653 {P} (C:Rules P) : 5653∉P := fun hp=>not257 C (C.child 257 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not5851 {P} (C:Rules P) : 5851∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not71 {P} (C:Rules P) : 71∉P := fun hp=>(by decide : 71≠5) (C.three _ hp (by decide))
private theorem not6247 {P} (C:Rules P) : 6247∉P := fun hp=>not71 C (C.child 71 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not6379 {P} (C:Rules P) : 6379∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not6577 {P} (C:Rules P) : 6577∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not6709 {P} (C:Rules P) : 6709∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not311 {P} (C:Rules P) : 311∉P := fun hp=>(by decide : 311≠5) (C.three _ hp (by decide))
private theorem not6841 {P} (C:Rules P) : 6841∉P := fun hp=>not311 C (C.child 311 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not79 {P} (C:Rules P) : 79∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not157 {P} (C:Rules P) : 157∉P := fun hp=>not79 C (C.child 79 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not6907 {P} (C:Rules P) : 6907∉P := fun hp=>not157 C (C.child 157 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not7039 {P} (C:Rules P) : 7039∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not7237 {P} (C:Rules P) : 7237∉P := fun hp=>not47 C (C.child 47 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not7369 {P} (C:Rules P) : 7369∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not7699 {P} (C:Rules P) : 7699∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not181 {P} (C:Rules P) : 181∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not7963 {P} (C:Rules P) : 7963∉P := fun hp=>not181 C (C.child 181 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not8161 {P} (C:Rules P) : 8161∉P := fun hp=>not53 C (C.child 53 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not8293 {P} (C:Rules P) : 8293∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not8623 {P} (C:Rules P) : 8623∉P := fun hp=>C.square 7 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not8689 {P} (C:Rules P) : 8689∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not401 {P} (C:Rules P) : 401∉P := fun hp=>(by decide : 401≠5) (C.three _ hp (by decide))
private theorem not8821 {P} (C:Rules P) : 8821∉P := fun hp=>not401 C (C.child 401 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not8887 {P} (C:Rules P) : 8887∉P := fun hp=>not101 C (C.child 101 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not9151 {P} (C:Rules P) : 9151∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not211 {P} (C:Rules P) : 211∉P := fun hp=>not53 C (C.child 53 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not9283 {P} (C:Rules P) : 9283∉P := fun hp=>not211 C (C.child 211 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not9349 {P} (C:Rules P) : 9349∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not9547 {P} (C:Rules P) : 9547∉P := fun hp=>(by decide : 9547≠61) (C.thirtyone _ hp (by decide))
private theorem not9613 {P} (C:Rules P) : 9613∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not9679 {P} (C:Rules P) : 9679∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not10009 {P} (C:Rules P) : 10009∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not461 {P} (C:Rules P) : 461∉P := fun hp=>(by decide : 461≠5) (C.three _ hp (by decide))
private theorem not10141 {P} (C:Rules P) : 10141∉P := fun hp=>not461 C (C.child 461 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not467 {P} (C:Rules P) : 467∉P := fun hp=>(by decide : 467≠5) (C.three _ hp (by decide))
private theorem not10273 {P} (C:Rules P) : 10273∉P := fun hp=>not467 C (C.child 467 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not10867 {P} (C:Rules P) : 10867∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not11131 {P} (C:Rules P) : 11131∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not509 {P} (C:Rules P) : 509∉P := fun hp=>(by decide : 509≠5) (C.three _ hp (by decide))
private theorem not11197 {P} (C:Rules P) : 11197∉P := fun hp=>not509 C (C.child 509 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not11329 {P} (C:Rules P) : 11329∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not131 {P} (C:Rules P) : 131∉P := fun hp=>(by decide : 131≠5) (C.three _ hp (by decide))
private theorem not11527 {P} (C:Rules P) : 11527∉P := fun hp=>not131 C (C.child 131 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not11593 {P} (C:Rules P) : 11593∉P := fun hp=>(by decide : 11593≠61) (C.thirtyone _ hp (by decide))
private theorem not271 {P} (C:Rules P) : 271∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not11923 {P} (C:Rules P) : 11923∉P := fun hp=>not271 C (C.child 271 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not557 {P} (C:Rules P) : 557∉P := fun hp=>(by decide : 557≠5) (C.three _ hp (by decide))
private theorem not12253 {P} (C:Rules P) : 12253∉P := fun hp=>not557 C (C.child 557 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not283 {P} (C:Rules P) : 283∉P := fun hp=>not71 C (C.child 71 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not12451 {P} (C:Rules P) : 12451∉P := fun hp=>not283 C (C.child 283 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not569 {P} (C:Rules P) : 569∉P := fun hp=>(by decide : 569≠5) (C.three _ hp (by decide))
private theorem not12517 {P} (C:Rules P) : 12517∉P := fun hp=>not569 C (C.child 569 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not12583 {P} (C:Rules P) : 12583∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not83 {P} (C:Rules P) : 83∉P := fun hp=>(by decide : 83≠5) (C.three _ hp (by decide))
private theorem not12781 {P} (C:Rules P) : 12781∉P := fun hp=>not83 C (C.child 83 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not12979 {P} (C:Rules P) : 12979∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not599 {P} (C:Rules P) : 599∉P := fun hp=>(by decide : 599≠5) (C.three _ hp (by decide))
private theorem not13177 {P} (C:Rules P) : 13177∉P := fun hp=>not599 C (C.child 599 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not13309 {P} (C:Rules P) : 13309∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not13441 {P} (C:Rules P) : 13441∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not13903 {P} (C:Rules P) : 13903∉P := fun hp=>not79 C (C.child 79 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not14431 {P} (C:Rules P) : 14431∉P := fun hp=>not41 C (C.child 41 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not331 {P} (C:Rules P) : 331∉P := fun hp=>not83 C (C.child 83 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not14563 {P} (C:Rules P) : 14563∉P := fun hp=>not331 C (C.child 331 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not14629 {P} (C:Rules P) : 14629∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not337 {P} (C:Rules P) : 337∉P := fun hp=>C.square 13 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not14827 {P} (C:Rules P) : 14827∉P := fun hp=>not337 C (C.child 337 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not15091 {P} (C:Rules P) : 15091∉P := fun hp=>C.square 7 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not15289 {P} (C:Rules P) : 15289∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not15619 {P} (C:Rules P) : 15619∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not719 {P} (C:Rules P) : 719∉P := fun hp=>(by decide : 719≠5) (C.three _ hp (by decide))
private theorem not15817 {P} (C:Rules P) : 15817∉P := fun hp=>not719 C (C.child 719 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not16411 {P} (C:Rules P) : 16411∉P := fun hp=>not373 C (C.child 373 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not107 {P} (C:Rules P) : 107∉P := fun hp=>(by decide : 107≠5) (C.three _ hp (by decide))
private theorem not16477 {P} (C:Rules P) : 16477∉P := fun hp=>not107 C (C.child 107 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not761 {P} (C:Rules P) : 761∉P := fun hp=>(by decide : 761≠5) (C.three _ hp (by decide))
private theorem not16741 {P} (C:Rules P) : 16741∉P := fun hp=>not761 C (C.child 761 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not17137 {P} (C:Rules P) : 17137∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not17203 {P} (C:Rules P) : 17203∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not113 {P} (C:Rules P) : 113∉P := fun hp=>(by decide : 113≠5) (C.three _ hp (by decide))
private theorem not17401 {P} (C:Rules P) : 17401∉P := fun hp=>not113 C (C.child 113 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not199 {P} (C:Rules P) : 199∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not397 {P} (C:Rules P) : 397∉P := fun hp=>not199 C (C.child 199 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not17467 {P} (C:Rules P) : 17467∉P := fun hp=>not397 C (C.child 397 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not17599 {P} (C:Rules P) : 17599∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not17863 {P} (C:Rules P) : 17863∉P := fun hp=>not29 C (C.child 29 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not17929 {P} (C:Rules P) : 17929∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not821 {P} (C:Rules P) : 821∉P := fun hp=>(by decide : 821≠5) (C.three _ hp (by decide))
private theorem not18061 {P} (C:Rules P) : 18061∉P := fun hp=>not821 C (C.child 821 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not103 {P} (C:Rules P) : 103∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not18127 {P} (C:Rules P) : 18127∉P := fun hp=>not103 C (C.child 103 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not839 {P} (C:Rules P) : 839∉P := fun hp=>(by decide : 839≠5) (C.three _ hp (by decide))
private theorem not18457 {P} (C:Rules P) : 18457∉P := fun hp=>not839 C (C.child 839 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not421 {P} (C:Rules P) : 421∉P := fun hp=>not211 C (C.child 211 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not18523 {P} (C:Rules P) : 18523∉P := fun hp=>not421 C (C.child 421 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not18919 {P} (C:Rules P) : 18919∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not433 {P} (C:Rules P) : 433∉P := fun hp=>(by decide : 433≠61) (C.thirtyone _ hp (by decide))
private theorem not19051 {P} (C:Rules P) : 19051∉P := fun hp=>not433 C (C.child 433 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not19183 {P} (C:Rules P) : 19183∉P := fun hp=>not109 C (C.child 109 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not19249 {P} (C:Rules P) : 19249∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not881 {P} (C:Rules P) : 881∉P := fun hp=>(by decide : 881≠5) (C.three _ hp (by decide))
private theorem not19381 {P} (C:Rules P) : 19381∉P := fun hp=>not881 C (C.child 881 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not19447 {P} (C:Rules P) : 19447∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not19777 {P} (C:Rules P) : 19777∉P := fun hp=>(by decide : 19777≠61) (C.thirtyone _ hp (by decide))
private theorem not19843 {P} (C:Rules P) : 19843∉P := fun hp=>not41 C (C.child 41 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not229 {P} (C:Rules P) : 229∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not457 {P} (C:Rules P) : 457∉P := fun hp=>not229 C (C.child 229 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not20107 {P} (C:Rules P) : 20107∉P := fun hp=>not457 C (C.child 457 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not20173 {P} (C:Rules P) : 20173∉P := fun hp=>not131 C (C.child 131 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not20899 {P} (C:Rules P) : 20899∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not239 {P} (C:Rules P) : 239∉P := fun hp=>(by decide : 239≠5) (C.three _ hp (by decide))
private theorem not21031 {P} (C:Rules P) : 21031∉P := fun hp=>not239 C (C.child 239 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not21163 {P} (C:Rules P) : 21163∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not977 {P} (C:Rules P) : 977∉P := fun hp=>(by decide : 977≠5) (C.three _ hp (by decide))
private theorem not21493 {P} (C:Rules P) : 21493∉P := fun hp=>not977 C (C.child 977 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not21559 {P} (C:Rules P) : 21559∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not21757 {P} (C:Rules P) : 21757∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not22153 {P} (C:Rules P) : 22153∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not73 {P} (C:Rules P) : 73∉P := fun hp=>not37 C (C.child 37 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not22483 {P} (C:Rules P) : 22483∉P := fun hp=>not73 C (C.child 73 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not22549 {P} (C:Rules P) : 22549∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not523 {P} (C:Rules P) : 523∉P := fun hp=>not131 C (C.child 131 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not23011 {P} (C:Rules P) : 23011∉P := fun hp=>not523 C (C.child 523 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not263 {P} (C:Rules P) : 263∉P := fun hp=>(by decide : 263≠5) (C.three _ hp (by decide))
private theorem not23143 {P} (C:Rules P) : 23143∉P := fun hp=>not263 C (C.child 263 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not23209 {P} (C:Rules P) : 23209∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not97 {P} (C:Rules P) : 97∉P := fun hp=>C.square 7 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not23473 {P} (C:Rules P) : 23473∉P := fun hp=>not97 C (C.child 97 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not23539 {P} (C:Rules P) : 23539∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not269 {P} (C:Rules P) : 269∉P := fun hp=>(by decide : 269≠5) (C.three _ hp (by decide))
private theorem not23671 {P} (C:Rules P) : 23671∉P := fun hp=>not269 C (C.child 269 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not23869 {P} (C:Rules P) : 23869∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1091 {P} (C:Rules P) : 1091∉P := fun hp=>(by decide : 1091≠5) (C.three _ hp (by decide))
private theorem not24001 {P} (C:Rules P) : 24001∉P := fun hp=>not1091 C (C.child 1091 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1097 {P} (C:Rules P) : 1097∉P := fun hp=>(by decide : 1097≠5) (C.three _ hp (by decide))
private theorem not24133 {P} (C:Rules P) : 24133∉P := fun hp=>not1097 C (C.child 1097 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not24793 {P} (C:Rules P) : 24793∉P := fun hp=>C.square 7 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not24859 {P} (C:Rules P) : 24859∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not25057 {P} (C:Rules P) : 25057∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not25189 {P} (C:Rules P) : 25189∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1151 {P} (C:Rules P) : 1151∉P := fun hp=>(by decide : 1151≠5) (C.three _ hp (by decide))
private theorem not25321 {P} (C:Rules P) : 25321∉P := fun hp=>not1151 C (C.child 1151 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not25453 {P} (C:Rules P) : 25453∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not25717 {P} (C:Rules P) : 25717∉P := fun hp=>not167 C (C.child 167 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not25849 {P} (C:Rules P) : 25849∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1181 {P} (C:Rules P) : 1181∉P := fun hp=>(by decide : 1181≠5) (C.three _ hp (by decide))
private theorem not25981 {P} (C:Rules P) : 25981∉P := fun hp=>not1181 C (C.child 1181 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1187 {P} (C:Rules P) : 1187∉P := fun hp=>(by decide : 1187≠5) (C.three _ hp (by decide))
private theorem not26113 {P} (C:Rules P) : 26113∉P := fun hp=>not1187 C (C.child 1187 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not173 {P} (C:Rules P) : 173∉P := fun hp=>(by decide : 173≠5) (C.three _ hp (by decide))
private theorem not26641 {P} (C:Rules P) : 26641∉P := fun hp=>not173 C (C.child 173 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not26839 {P} (C:Rules P) : 26839∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not27367 {P} (C:Rules P) : 27367∉P := fun hp=>not311 C (C.child 311 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not27631 {P} (C:Rules P) : 27631∉P := fun hp=>not157 C (C.child 157 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1259 {P} (C:Rules P) : 1259∉P := fun hp=>(by decide : 1259≠5) (C.three _ hp (by decide))
private theorem not27697 {P} (C:Rules P) : 27697∉P := fun hp=>not1259 C (C.child 1259 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not631 {P} (C:Rules P) : 631∉P := fun hp=>not79 C (C.child 79 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not27763 {P} (C:Rules P) : 27763∉P := fun hp=>not631 C (C.child 631 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not27961 {P} (C:Rules P) : 27961∉P := fun hp=>(by decide : 27961≠61) (C.thirtyone _ hp (by decide))
private theorem not28027 {P} (C:Rules P) : 28027∉P := fun hp=>C.square 7 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not1301 {P} (C:Rules P) : 1301∉P := fun hp=>(by decide : 1301≠5) (C.three _ hp (by decide))
private theorem not28621 {P} (C:Rules P) : 28621∉P := fun hp=>not1301 C (C.child 1301 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not163 {P} (C:Rules P) : 163∉P := fun hp=>not41 C (C.child 41 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not28687 {P} (C:Rules P) : 28687∉P := fun hp=>not163 C (C.child 163 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1307 {P} (C:Rules P) : 1307∉P := fun hp=>(by decide : 1307≠5) (C.three _ hp (by decide))
private theorem not28753 {P} (C:Rules P) : 28753∉P := fun hp=>not1307 C (C.child 1307 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1319 {P} (C:Rules P) : 1319∉P := fun hp=>(by decide : 1319≠5) (C.three _ hp (by decide))
private theorem not29017 {P} (C:Rules P) : 29017∉P := fun hp=>not1319 C (C.child 1319 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not29347 {P} (C:Rules P) : 29347∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not673 {P} (C:Rules P) : 673∉P := fun hp=>not337 C (C.child 337 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not29611 {P} (C:Rules P) : 29611∉P := fun hp=>not673 C (C.child 673 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not30139 {P} (C:Rules P) : 30139∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not691 {P} (C:Rules P) : 691∉P := fun hp=>not173 C (C.child 173 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not30403 {P} (C:Rules P) : 30403∉P := fun hp=>not691 C (C.child 691 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not30469 {P} (C:Rules P) : 30469∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not30931 {P} (C:Rules P) : 30931∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not353 {P} (C:Rules P) : 353∉P := fun hp=>(by decide : 353≠5) (C.three _ hp (by decide))
private theorem not31063 {P} (C:Rules P) : 31063∉P := fun hp=>not353 C (C.child 353 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not89 {P} (C:Rules P) : 89∉P := fun hp=>(by decide : 89≠5) (C.three _ hp (by decide))
private theorem not31327 {P} (C:Rules P) : 31327∉P := fun hp=>not89 C (C.child 89 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1427 {P} (C:Rules P) : 1427∉P := fun hp=>(by decide : 1427≠5) (C.three _ hp (by decide))
private theorem not31393 {P} (C:Rules P) : 31393∉P := fun hp=>not1427 C (C.child 1427 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1439 {P} (C:Rules P) : 1439∉P := fun hp=>(by decide : 1439≠5) (C.three _ hp (by decide))
private theorem not31657 {P} (C:Rules P) : 31657∉P := fun hp=>not1439 C (C.child 1439 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not31723 {P} (C:Rules P) : 31723∉P := fun hp=>not103 C (C.child 103 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not32119 {P} (C:Rules P) : 32119∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not367 {P} (C:Rules P) : 367∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not733 {P} (C:Rules P) : 733∉P := fun hp=>not367 C (C.child 367 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not32251 {P} (C:Rules P) : 32251∉P := fun hp=>not733 C (C.child 733 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not32647 {P} (C:Rules P) : 32647∉P := fun hp=>not53 C (C.child 53 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1487 {P} (C:Rules P) : 1487∉P := fun hp=>(by decide : 1487≠5) (C.three _ hp (by decide))
private theorem not32713 {P} (C:Rules P) : 32713∉P := fun hp=>not1487 C (C.child 1487 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not32779 {P} (C:Rules P) : 32779∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not32911 {P} (C:Rules P) : 32911∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not139 {P} (C:Rules P) : 139∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not33637 {P} (C:Rules P) : 33637∉P := fun hp=>not139 C (C.child 139 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not383 {P} (C:Rules P) : 383∉P := fun hp=>(by decide : 383≠5) (C.three _ hp (by decide))
private theorem not33703 {P} (C:Rules P) : 33703∉P := fun hp=>not383 C (C.child 383 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not33769 {P} (C:Rules P) : 33769∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not193 {P} (C:Rules P) : 193∉P := fun hp=>not97 C (C.child 97 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not33967 {P} (C:Rules P) : 33967∉P := fun hp=>not193 C (C.child 193 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not34033 {P} (C:Rules P) : 34033∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not389 {P} (C:Rules P) : 389∉P := fun hp=>(by decide : 389≠5) (C.three _ hp (by decide))
private theorem not34231 {P} (C:Rules P) : 34231∉P := fun hp=>not389 C (C.child 389 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1559 {P} (C:Rules P) : 1559∉P := fun hp=>(by decide : 1559≠5) (C.three _ hp (by decide))
private theorem not34297 {P} (C:Rules P) : 34297∉P := fun hp=>not1559 C (C.child 1559 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not34429 {P} (C:Rules P) : 34429∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not34693 {P} (C:Rules P) : 34693∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not34759 {P} (C:Rules P) : 34759∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not35023 {P} (C:Rules P) : 35023∉P := fun hp=>not199 C (C.child 199 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not35089 {P} (C:Rules P) : 35089∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1601 {P} (C:Rules P) : 1601∉P := fun hp=>(by decide : 1601≠5) (C.three _ hp (by decide))
private theorem not35221 {P} (C:Rules P) : 35221∉P := fun hp=>not1601 C (C.child 1601 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1607 {P} (C:Rules P) : 1607∉P := fun hp=>(by decide : 1607≠5) (C.three _ hp (by decide))
private theorem not35353 {P} (C:Rules P) : 35353∉P := fun hp=>not1607 C (C.child 1607 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not35419 {P} (C:Rules P) : 35419∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1619 {P} (C:Rules P) : 1619∉P := fun hp=>(by decide : 1619≠5) (C.three _ hp (by decide))
private theorem not35617 {P} (C:Rules P) : 35617∉P := fun hp=>not1619 C (C.child 1619 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1637 {P} (C:Rules P) : 1637∉P := fun hp=>(by decide : 1637≠5) (C.three _ hp (by decide))
private theorem not36013 {P} (C:Rules P) : 36013∉P := fun hp=>not1637 C (C.child 1637 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not36277 {P} (C:Rules P) : 36277∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not36343 {P} (C:Rules P) : 36343∉P := fun hp=>not59 C (C.child 59 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not151 {P} (C:Rules P) : 151∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not36541 {P} (C:Rules P) : 36541∉P := fun hp=>not151 C (C.child 151 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not36607 {P} (C:Rules P) : 36607∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not36739 {P} (C:Rules P) : 36739∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not419 {P} (C:Rules P) : 419∉P := fun hp=>(by decide : 419≠5) (C.three _ hp (by decide))
private theorem not36871 {P} (C:Rules P) : 36871∉P := fun hp=>not419 C (C.child 419 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not37003 {P} (C:Rules P) : 37003∉P := fun hp=>C.square 29 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not37201 {P} (C:Rules P) : 37201∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not37663 {P} (C:Rules P) : 37663∉P := fun hp=>not107 C (C.child 107 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1721 {P} (C:Rules P) : 1721∉P := fun hp=>(by decide : 1721≠5) (C.three _ hp (by decide))
private theorem not37861 {P} (C:Rules P) : 37861∉P := fun hp=>not1721 C (C.child 1721 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not37993 {P} (C:Rules P) : 37993∉P := fun hp=>not157 C (C.child 157 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not38653 {P} (C:Rules P) : 38653∉P := fun hp=>not251 C (C.child 251 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not883 {P} (C:Rules P) : 883∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not38851 {P} (C:Rules P) : 38851∉P := fun hp=>not883 C (C.child 883 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not38917 {P} (C:Rules P) : 38917∉P := fun hp=>not29 C (C.child 29 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not39181 {P} (C:Rules P) : 39181∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1787 {P} (C:Rules P) : 1787∉P := fun hp=>(by decide : 1787≠5) (C.three _ hp (by decide))
private theorem not39313 {P} (C:Rules P) : 39313∉P := fun hp=>not1787 C (C.child 1787 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not449 {P} (C:Rules P) : 449∉P := fun hp=>(by decide : 449≠5) (C.three _ hp (by decide))
private theorem not39511 {P} (C:Rules P) : 39511∉P := fun hp=>not449 C (C.child 449 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not39709 {P} (C:Rules P) : 39709∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1811 {P} (C:Rules P) : 1811∉P := fun hp=>(by decide : 1811≠5) (C.three _ hp (by decide))
private theorem not39841 {P} (C:Rules P) : 39841∉P := fun hp=>not1811 C (C.child 1811 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not40039 {P} (C:Rules P) : 40039∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not40237 {P} (C:Rules P) : 40237∉P := fun hp=>(by decide : 40237≠61) (C.thirtyone _ hp (by decide))
private theorem not40699 {P} (C:Rules P) : 40699∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not40897 {P} (C:Rules P) : 40897∉P := fun hp=>C.square 13 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not1871 {P} (C:Rules P) : 1871∉P := fun hp=>(by decide : 1871≠5) (C.three _ hp (by decide))
private theorem not41161 {P} (C:Rules P) : 41161∉P := fun hp=>not1871 C (C.child 1871 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not67 {P} (C:Rules P) : 67∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not937 {P} (C:Rules P) : 937∉P := fun hp=>not67 C (C.child 67 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not41227 {P} (C:Rules P) : 41227∉P := fun hp=>not937 C (C.child 937 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not41491 {P} (C:Rules P) : 41491∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not41887 {P} (C:Rules P) : 41887∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1907 {P} (C:Rules P) : 1907∉P := fun hp=>(by decide : 1907≠5) (C.three _ hp (by decide))
private theorem not41953 {P} (C:Rules P) : 41953∉P := fun hp=>not1907 C (C.child 1907 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not42019 {P} (C:Rules P) : 42019∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not42283 {P} (C:Rules P) : 42283∉P := fun hp=>(by decide : 42283≠61) (C.thirtyone _ hp (by decide))
private theorem not42349 {P} (C:Rules P) : 42349∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not491 {P} (C:Rules P) : 491∉P := fun hp=>(by decide : 491≠5) (C.three _ hp (by decide))
private theorem not43207 {P} (C:Rules P) : 43207∉P := fun hp=>not491 C (C.child 491 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not43669 {P} (C:Rules P) : 43669∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not43801 {P} (C:Rules P) : 43801∉P := fun hp=>not181 C (C.child 181 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not499 {P} (C:Rules P) : 499∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not997 {P} (C:Rules P) : 997∉P := fun hp=>not499 C (C.child 499 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not43867 {P} (C:Rules P) : 43867∉P := fun hp=>not997 C (C.child 997 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1997 {P} (C:Rules P) : 1997∉P := fun hp=>(by decide : 1997≠5) (C.three _ hp (by decide))
private theorem not43933 {P} (C:Rules P) : 43933∉P := fun hp=>not1997 C (C.child 1997 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not44131 {P} (C:Rules P) : 44131∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not503 {P} (C:Rules P) : 503∉P := fun hp=>(by decide : 503≠5) (C.three _ hp (by decide))
private theorem not44263 {P} (C:Rules P) : 44263∉P := fun hp=>not503 C (C.child 503 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not293 {P} (C:Rules P) : 293∉P := fun hp=>(by decide : 293≠5) (C.three _ hp (by decide))
private theorem not45121 {P} (C:Rules P) : 45121∉P := fun hp=>not293 C (C.child 293 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not45319 {P} (C:Rules P) : 45319∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not45979 {P} (C:Rules P) : 45979∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not46309 {P} (C:Rules P) : 46309∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not2111 {P} (C:Rules P) : 2111∉P := fun hp=>(by decide : 2111≠5) (C.three _ hp (by decide))
private theorem not46441 {P} (C:Rules P) : 46441∉P := fun hp=>not2111 C (C.child 2111 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not46507 {P} (C:Rules P) : 46507∉P := fun hp=>not151 C (C.child 151 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not46573 {P} (C:Rules P) : 46573∉P := fun hp=>not29 C (C.child 29 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not46639 {P} (C:Rules P) : 46639∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not1063 {P} (C:Rules P) : 1063∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not46771 {P} (C:Rules P) : 46771∉P := fun hp=>not1063 C (C.child 1063 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not47431 {P} (C:Rules P) : 47431∉P := fun hp=>C.square 7 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not47497 {P} (C:Rules P) : 47497∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not47563 {P} (C:Rules P) : 47563∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not47629 {P} (C:Rules P) : 47629∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not137 {P} (C:Rules P) : 137∉P := fun hp=>(by decide : 137≠5) (C.three _ hp (by decide))
private theorem not547 {P} (C:Rules P) : 547∉P := fun hp=>not137 C (C.child 137 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1093 {P} (C:Rules P) : 1093∉P := fun hp=>not547 C (C.child 547 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not48091 {P} (C:Rules P) : 48091∉P := fun hp=>not1093 C (C.child 1093 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not48157 {P} (C:Rules P) : 48157∉P := fun hp=>not199 C (C.child 199 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not48487 {P} (C:Rules P) : 48487∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not48619 {P} (C:Rules P) : 48619∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not277 {P} (C:Rules P) : 277∉P := fun hp=>not139 C (C.child 139 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not48751 {P} (C:Rules P) : 48751∉P := fun hp=>not277 C (C.child 277 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not317 {P} (C:Rules P) : 317∉P := fun hp=>(by decide : 317≠5) (C.three _ hp (by decide))
private theorem not48817 {P} (C:Rules P) : 48817∉P := fun hp=>not317 C (C.child 317 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not48883 {P} (C:Rules P) : 48883∉P := fun hp=>not101 C (C.child 101 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49081 {P} (C:Rules P) : 49081∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49279 {P} (C:Rules P) : 49279∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not281 {P} (C:Rules P) : 281∉P := fun hp=>(by decide : 281≠5) (C.three _ hp (by decide))
private theorem not1123 {P} (C:Rules P) : 1123∉P := fun hp=>not281 C (C.child 281 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49411 {P} (C:Rules P) : 49411∉P := fun hp=>not1123 C (C.child 1123 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49477 {P} (C:Rules P) : 49477∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49741 {P} (C:Rules P) : 49741∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49807 {P} (C:Rules P) : 49807∉P := fun hp=>not283 C (C.child 283 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not49939 {P} (C:Rules P) : 49939∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not50599 {P} (C:Rules P) : 50599∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not50929 {P} (C:Rules P) : 50929∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not51061 {P} (C:Rules P) : 51061∉P := fun hp=>not211 C (C.child 211 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not51193 {P} (C:Rules P) : 51193∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2351 {P} (C:Rules P) : 2351∉P := fun hp=>(by decide : 2351≠5) (C.three _ hp (by decide))
private theorem not51721 {P} (C:Rules P) : 51721∉P := fun hp=>not2351 C (C.child 2351 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not51787 {P} (C:Rules P) : 51787∉P := fun hp=>not107 C (C.child 107 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2357 {P} (C:Rules P) : 2357∉P := fun hp=>(by decide : 2357≠5) (C.three _ hp (by decide))
private theorem not51853 {P} (C:Rules P) : 51853∉P := fun hp=>not2357 C (C.child 2357 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not52051 {P} (C:Rules P) : 52051∉P := fun hp=>C.square 13 (by norm_num) (by decide) (by decide) _ hp (by decide)
private theorem not593 {P} (C:Rules P) : 593∉P := fun hp=>(by decide : 593≠5) (C.three _ hp (by decide))
private theorem not52183 {P} (C:Rules P) : 52183∉P := fun hp=>not593 C (C.child 593 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not52249 {P} (C:Rules P) : 52249∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not52579 {P} (C:Rules P) : 52579∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not52711 {P} (C:Rules P) : 52711∉P := fun hp=>not599 C (C.child 599 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2417 {P} (C:Rules P) : 2417∉P := fun hp=>(by decide : 2417≠5) (C.three _ hp (by decide))
private theorem not53173 {P} (C:Rules P) : 53173∉P := fun hp=>not2417 C (C.child 2417 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not53239 {P} (C:Rules P) : 53239∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not347 {P} (C:Rules P) : 347∉P := fun hp=>(by decide : 347≠5) (C.three _ hp (by decide))
private theorem not53437 {P} (C:Rules P) : 53437∉P := fun hp=>not347 C (C.child 347 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not53503 {P} (C:Rules P) : 53503∉P := fun hp=>not19 C (C.child 19 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not53569 {P} (C:Rules P) : 53569∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not53899 {P} (C:Rules P) : 53899∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not54361 {P} (C:Rules P) : 54361∉P := fun hp=>not353 C (C.child 353 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2477 {P} (C:Rules P) : 2477∉P := fun hp=>(by decide : 2477≠5) (C.three _ hp (by decide))
private theorem not54493 {P} (C:Rules P) : 54493∉P := fun hp=>not2477 C (C.child 2477 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not54559 {P} (C:Rules P) : 54559∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not55021 {P} (C:Rules P) : 55021∉P := fun hp=>not41 C (C.child 41 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not55219 {P} (C:Rules P) : 55219∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not55351 {P} (C:Rules P) : 55351∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2531 {P} (C:Rules P) : 2531∉P := fun hp=>(by decide : 2531≠5) (C.three _ hp (by decide))
private theorem not55681 {P} (C:Rules P) : 55681∉P := fun hp=>not2531 C (C.child 2531 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not55813 {P} (C:Rules P) : 55813∉P := fun hp=>not59 C (C.child 59 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not56209 {P} (C:Rules P) : 56209∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not56473 {P} (C:Rules P) : 56473∉P := fun hp=>not17 C (C.child 17 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not56671 {P} (C:Rules P) : 56671∉P := fun hp=>not23 C (C.child 23 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2579 {P} (C:Rules P) : 2579∉P := fun hp=>(by decide : 2579≠5) (C.three _ hp (by decide))
private theorem not56737 {P} (C:Rules P) : 56737∉P := fun hp=>not2579 C (C.child 2579 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not1303 {P} (C:Rules P) : 1303∉P := fun hp=>not163 C (C.child 163 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not57331 {P} (C:Rules P) : 57331∉P := fun hp=>not1303 C (C.child 1303 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not2609 {P} (C:Rules P) : 2609∉P := fun hp=>(by decide : 2609≠5) (C.three _ hp (by decide))
private theorem not57397 {P} (C:Rules P) : 57397∉P := fun hp=>not2609 C (C.child 2609 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not57529 {P} (C:Rules P) : 57529∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not57727 {P} (C:Rules P) : 57727∉P := fun hp=>not41 C (C.child 41 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not57793 {P} (C:Rules P) : 57793∉P := fun hp=>not37 C (C.child 37 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not57859 {P} (C:Rules P) : 57859∉P := fun hp=>C.no5 _ hp (by decide)
private theorem not659 {P} (C:Rules P) : 659∉P := fun hp=>(by decide : 659≠5) (C.three _ hp (by decide))
private theorem not57991 {P} (C:Rules P) : 57991∉P := fun hp=>not659 C (C.child 659 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not58057 {P} (C:Rules P) : 58057∉P := fun hp=>not13 C (C.child 13 (by norm_num) (by decide) (by decide) _ hp (by decide))
private theorem not58189 {P} (C:Rules P) : 58189∉P := fun hp=>C.no5 _ hp (by decide)

def free : Finset ℕ := {43,241,967,5323,9811,30271,54163}
private def Allowed (p:ℕ) : Prop := p∈free ∨ (7∣p+1 ∧ (p+1).factorization 11 ≤ 2) ∨
    (61∣p+1 ∧ (p+1).factorization 11 ≤ 1)
private instance (p:ℕ) : Decidable (Allowed p) := by unfold Allowed;infer_instance
private theorem composite {p f:ℕ} (pr:p.Prime) (f1:1<f) (fp:f<p) (dv:p%f=0) : False := by
  rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero dv) with h|h <;> omega
private theorem block0 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*0+j.val)+43 ∈ P)
    (small:66*(16*0+j.val)+43<58321) : Allowed (66*(16*0+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*0+j.val)+43; p<58321 → p=43 ∨ p=109 ∨ p=241 ∨ p=307 ∨ p=373 ∨ p=439 ∨ p=571 ∨ p=769 ∨ p=967 ∨ p=1033 ∨ (∃ f∈([5,7,17,19]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|v|v|v|bad
  · rw [v]; decide +kernel
  · exact (not109 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · rw [v]; decide +kernel
  · exact (not373 C (v ▸ hp)).elim
  · exact (not439 C (v ▸ hp)).elim
  · exact (not571 C (v ▸ hp)).elim
  · exact (not769 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not1033 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block1 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*1+j.val)+43 ∈ P)
    (small:66*(16*1+j.val)+43<58321) : Allowed (66*(16*1+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*1+j.val)+43; p<58321 → p=1231 ∨ p=1297 ∨ p=1429 ∨ p=1627 ∨ p=1693 ∨ p=1759 ∨ p=2089 ∨ (∃ f∈([5,7,19,29,31]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · rw [v]; decide +kernel
  · exact (not1297 C (v ▸ hp)).elim
  · exact (not1429 C (v ▸ hp)).elim
  · exact (not1627 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not1759 C (v ▸ hp)).elim
  · exact (not2089 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block2 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*2+j.val)+43 ∈ P)
    (small:66*(16*2+j.val)+43<58321) : Allowed (66*(16*2+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*2+j.val)+43; p<58321 → p=2221 ∨ p=2287 ∨ p=2551 ∨ p=2617 ∨ p=2683 ∨ p=2749 ∨ p=3079 ∨ (∃ f∈([5,7,13,23,41,43]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not2221 C (v ▸ hp)).elim
  · exact (not2287 C (v ▸ hp)).elim
  · exact (not2551 C (v ▸ hp)).elim
  · exact (not2617 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not2749 C (v ▸ hp)).elim
  · exact (not3079 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block3 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*3+j.val)+43 ∈ P)
    (small:66*(16*3+j.val)+43<58321) : Allowed (66*(16*3+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*3+j.val)+43; p<58321 → p=3343 ∨ p=3541 ∨ p=3607 ∨ p=3673 ∨ p=3739 ∨ p=4003 ∨ p=4201 ∨ (∃ f∈([5,7,13,29,31]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not3343 C (v ▸ hp)).elim
  · exact (not3541 C (v ▸ hp)).elim
  · exact (not3607 C (v ▸ hp)).elim
  · exact (not3673 C (v ▸ hp)).elim
  · exact (not3739 C (v ▸ hp)).elim
  · exact (not4003 C (v ▸ hp)).elim
  · exact (not4201 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block4 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*4+j.val)+43 ∈ P)
    (small:66*(16*4+j.val)+43<58321) : Allowed (66*(16*4+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*4+j.val)+43; p<58321 → p=4597 ∨ p=4663 ∨ p=4729 ∨ p=4861 ∨ p=4993 ∨ p=5059 ∨ (∃ f∈([5,7,13,17,23,29,53]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not4597 C (v ▸ hp)).elim
  · exact (not4663 C (v ▸ hp)).elim
  · exact (not4729 C (v ▸ hp)).elim
  · exact (not4861 C (v ▸ hp)).elim
  · exact (not4993 C (v ▸ hp)).elim
  · exact (not5059 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block5 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*5+j.val)+43 ∈ P)
    (small:66*(16*5+j.val)+43<58321) : Allowed (66*(16*5+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*5+j.val)+43; p<58321 → p=5323 ∨ p=5521 ∨ p=5653 ∨ p=5851 ∨ p=6247 ∨ (∃ f∈([5,7,17,23,31,37,59,61]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · rw [v]; decide +kernel
  · exact (not5521 C (v ▸ hp)).elim
  · exact (not5653 C (v ▸ hp)).elim
  · exact (not5851 C (v ▸ hp)).elim
  · exact (not6247 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block6 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*6+j.val)+43 ∈ P)
    (small:66*(16*6+j.val)+43<58321) : Allowed (66*(16*6+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*6+j.val)+43; p<58321 → p=6379 ∨ p=6577 ∨ p=6709 ∨ p=6841 ∨ p=6907 ∨ p=7039 ∨ p=7237 ∨ p=7369 ∨ (∃ f∈([5,7,17,19,67,71]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|v|bad
  · exact (not6379 C (v ▸ hp)).elim
  · exact (not6577 C (v ▸ hp)).elim
  · exact (not6709 C (v ▸ hp)).elim
  · exact (not6841 C (v ▸ hp)).elim
  · exact (not6907 C (v ▸ hp)).elim
  · exact (not7039 C (v ▸ hp)).elim
  · exact (not7237 C (v ▸ hp)).elim
  · exact (not7369 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block7 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*7+j.val)+43 ∈ P)
    (small:66*(16*7+j.val)+43<58321) : Allowed (66*(16*7+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*7+j.val)+43; p<58321 → p=7699 ∨ p=7963 ∨ p=8161 ∨ p=8293 ∨ (∃ f∈([5,7,13,17,19,41,53]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not7699 C (v ▸ hp)).elim
  · exact (not7963 C (v ▸ hp)).elim
  · exact (not8161 C (v ▸ hp)).elim
  · exact (not8293 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block8 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*8+j.val)+43 ∈ P)
    (small:66*(16*8+j.val)+43<58321) : Allowed (66*(16*8+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*8+j.val)+43; p<58321 → p=8623 ∨ p=8689 ∨ p=8821 ∨ p=8887 ∨ p=9151 ∨ p=9283 ∨ p=9349 ∨ (∃ f∈([5,7,13,19,29,43]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not8623 C (v ▸ hp)).elim
  · exact (not8689 C (v ▸ hp)).elim
  · exact (not8821 C (v ▸ hp)).elim
  · exact (not8887 C (v ▸ hp)).elim
  · exact (not9151 C (v ▸ hp)).elim
  · exact (not9283 C (v ▸ hp)).elim
  · exact (not9349 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block9 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*9+j.val)+43 ∈ P)
    (small:66*(16*9+j.val)+43<58321) : Allowed (66*(16*9+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*9+j.val)+43; p<58321 → p=9547 ∨ p=9613 ∨ p=9679 ∨ p=9811 ∨ p=10009 ∨ p=10141 ∨ p=10273 ∨ (∃ f∈([5,7,37,41,59,61]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not9547 C (v ▸ hp)).elim
  · exact (not9613 C (v ▸ hp)).elim
  · exact (not9679 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not10009 C (v ▸ hp)).elim
  · exact (not10141 C (v ▸ hp)).elim
  · exact (not10273 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block10 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*10+j.val)+43 ∈ P)
    (small:66*(16*10+j.val)+43<58321) : Allowed (66*(16*10+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*10+j.val)+43; p<58321 → p=10867 ∨ p=11131 ∨ p=11197 ∨ p=11329 ∨ p=11527 ∨ p=11593 ∨ (∃ f∈([5,7,13,17,23,47,73]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not10867 C (v ▸ hp)).elim
  · exact (not11131 C (v ▸ hp)).elim
  · exact (not11197 C (v ▸ hp)).elim
  · exact (not11329 C (v ▸ hp)).elim
  · exact (not11527 C (v ▸ hp)).elim
  · exact (not11593 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block11 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*11+j.val)+43 ∈ P)
    (small:66*(16*11+j.val)+43<58321) : Allowed (66*(16*11+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*11+j.val)+43; p<58321 → p=11923 ∨ p=12253 ∨ p=12451 ∨ p=12517 ∨ p=12583 ∨ (∃ f∈([5,7,13,17,19,71,89,97]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not11923 C (v ▸ hp)).elim
  · exact (not12253 C (v ▸ hp)).elim
  · exact (not12451 C (v ▸ hp)).elim
  · exact (not12517 C (v ▸ hp)).elim
  · exact (not12583 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block12 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*12+j.val)+43 ∈ P)
    (small:66*(16*12+j.val)+43<58321) : Allowed (66*(16*12+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*12+j.val)+43; p<58321 → p=12781 ∨ p=12979 ∨ p=13177 ∨ p=13309 ∨ p=13441 ∨ (∃ f∈([5,7,13,17,23,29,37]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not12781 C (v ▸ hp)).elim
  · exact (not12979 C (v ▸ hp)).elim
  · exact (not13177 C (v ▸ hp)).elim
  · exact (not13309 C (v ▸ hp)).elim
  · exact (not13441 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block13 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*13+j.val)+43 ∈ P)
    (small:66*(16*13+j.val)+43<58321) : Allowed (66*(16*13+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*13+j.val)+43; p<58321 → p=13903 ∨ p=14431 ∨ p=14563 ∨ p=14629 ∨ (∃ f∈([5,7,29,31,43,47,59,61,79,101]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not13903 C (v ▸ hp)).elim
  · exact (not14431 C (v ▸ hp)).elim
  · exact (not14563 C (v ▸ hp)).elim
  · exact (not14629 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block14 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*14+j.val)+43 ∈ P)
    (small:66*(16*14+j.val)+43<58321) : Allowed (66*(16*14+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*14+j.val)+43; p<58321 → p=14827 ∨ p=15091 ∨ p=15289 ∨ p=15619 ∨ p=15817 ∨ (∃ f∈([5,7,13,17,19,23,53,103]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not14827 C (v ▸ hp)).elim
  · exact (not15091 C (v ▸ hp)).elim
  · exact (not15289 C (v ▸ hp)).elim
  · exact (not15619 C (v ▸ hp)).elim
  · exact (not15817 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block15 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*15+j.val)+43 ∈ P)
    (small:66*(16*15+j.val)+43<58321) : Allowed (66*(16*15+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*15+j.val)+43; p<58321 → p=16411 ∨ p=16477 ∨ p=16741 ∨ (∃ f∈([5,7,13,17,31,41,47,67,71,73]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|bad
  · exact (not16411 C (v ▸ hp)).elim
  · exact (not16477 C (v ▸ hp)).elim
  · exact (not16741 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block16 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*16+j.val)+43 ∈ P)
    (small:66*(16*16+j.val)+43<58321) : Allowed (66*(16*16+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*16+j.val)+43; p<58321 → p=17137 ∨ p=17203 ∨ p=17401 ∨ p=17467 ∨ p=17599 ∨ p=17863 ∨ p=17929 ∨ (∃ f∈([5,7,13,43,89]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not17137 C (v ▸ hp)).elim
  · exact (not17203 C (v ▸ hp)).elim
  · exact (not17401 C (v ▸ hp)).elim
  · exact (not17467 C (v ▸ hp)).elim
  · exact (not17599 C (v ▸ hp)).elim
  · exact (not17863 C (v ▸ hp)).elim
  · exact (not17929 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block17 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*17+j.val)+43 ∈ P)
    (small:66*(16*17+j.val)+43<58321) : Allowed (66*(16*17+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*17+j.val)+43; p<58321 → p=18061 ∨ p=18127 ∨ p=18457 ∨ p=18523 ∨ p=18787 ∨ p=18919 ∨ (∃ f∈([5,7,17,19,29,53,97]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not18061 C (v ▸ hp)).elim
  · exact (not18127 C (v ▸ hp)).elim
  · exact (not18457 C (v ▸ hp)).elim
  · exact (not18523 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not18919 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block18 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*18+j.val)+43 ∈ P)
    (small:66*(16*18+j.val)+43<58321) : Allowed (66*(16*18+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*18+j.val)+43; p<58321 → p=19051 ∨ p=19183 ∨ p=19249 ∨ p=19381 ∨ p=19447 ∨ p=19777 ∨ p=19843 ∨ (∃ f∈([5,7,13,23,43]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not19051 C (v ▸ hp)).elim
  · exact (not19183 C (v ▸ hp)).elim
  · exact (not19249 C (v ▸ hp)).elim
  · exact (not19381 C (v ▸ hp)).elim
  · exact (not19447 C (v ▸ hp)).elim
  · exact (not19777 C (v ▸ hp)).elim
  · exact (not19843 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block19 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*19+j.val)+43 ∈ P)
    (small:66*(16*19+j.val)+43<58321) : Allowed (66*(16*19+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*19+j.val)+43; p<58321 → p=20107 ∨ p=20173 ∨ p=20899 ∨ p=21031 ∨ (∃ f∈([5,7,13,17,19,37,67,83,107,127]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not20107 C (v ▸ hp)).elim
  · exact (not20173 C (v ▸ hp)).elim
  · exact (not20899 C (v ▸ hp)).elim
  · exact (not21031 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block20 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*20+j.val)+43 ∈ P)
    (small:66*(16*20+j.val)+43<58321) : Allowed (66*(16*20+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*20+j.val)+43; p<58321 → p=21163 ∨ p=21493 ∨ p=21559 ∨ p=21757 ∨ p=22153 ∨ (∃ f∈([5,7,13,19,41,109,139]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not21163 C (v ▸ hp)).elim
  · exact (not21493 C (v ▸ hp)).elim
  · exact (not21559 C (v ▸ hp)).elim
  · exact (not21757 C (v ▸ hp)).elim
  · exact (not22153 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block21 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*21+j.val)+43 ∈ P)
    (small:66*(16*21+j.val)+43<58321) : Allowed (66*(16*21+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*21+j.val)+43; p<58321 → p=22483 ∨ p=22549 ∨ p=23011 ∨ p=23143 ∨ p=23209 ∨ (∃ f∈([5,7,17,23,29,37,47,137]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not22483 C (v ▸ hp)).elim
  · exact (not22549 C (v ▸ hp)).elim
  · exact (not23011 C (v ▸ hp)).elim
  · exact (not23143 C (v ▸ hp)).elim
  · exact (not23209 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block22 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*22+j.val)+43 ∈ P)
    (small:66*(16*22+j.val)+43<58321) : Allowed (66*(16*22+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*22+j.val)+43; p<58321 → p=23473 ∨ p=23539 ∨ p=23671 ∨ p=23869 ∨ p=24001 ∨ p=24133 ∨ (∃ f∈([5,7,13,17,41,89]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not23473 C (v ▸ hp)).elim
  · exact (not23539 C (v ▸ hp)).elim
  · exact (not23671 C (v ▸ hp)).elim
  · exact (not23869 C (v ▸ hp)).elim
  · exact (not24001 C (v ▸ hp)).elim
  · exact (not24133 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block23 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*23+j.val)+43 ∈ P)
    (small:66*(16*23+j.val)+43<58321) : Allowed (66*(16*23+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*23+j.val)+43; p<58321 → p=24793 ∨ p=24859 ∨ p=25057 ∨ p=25189 ∨ p=25321 ∨ (∃ f∈([5,7,17,19,29,31,67,79]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not24793 C (v ▸ hp)).elim
  · exact (not24859 C (v ▸ hp)).elim
  · exact (not25057 C (v ▸ hp)).elim
  · exact (not25189 C (v ▸ hp)).elim
  · exact (not25321 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block24 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*24+j.val)+43 ∈ P)
    (small:66*(16*24+j.val)+43<58321) : Allowed (66*(16*24+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*24+j.val)+43; p<58321 → p=25453 ∨ p=25717 ∨ p=25849 ∨ p=25981 ∨ p=26113 ∨ (∃ f∈([5,7,13,19,47,53,83,113]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not25453 C (v ▸ hp)).elim
  · exact (not25717 C (v ▸ hp)).elim
  · exact (not25849 C (v ▸ hp)).elim
  · exact (not25981 C (v ▸ hp)).elim
  · exact (not26113 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block25 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*25+j.val)+43 ∈ P)
    (small:66*(16*25+j.val)+43<58321) : Allowed (66*(16*25+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*25+j.val)+43; p<58321 → p=26641 ∨ p=26839 ∨ p=27103 ∨ p=27367 ∨ (∃ f∈([5,7,17,19,23,31,41,101]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not26641 C (v ▸ hp)).elim
  · exact (not26839 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not27367 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block26 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*26+j.val)+43 ∈ P)
    (small:66*(16*26+j.val)+43<58321) : Allowed (66*(16*26+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*26+j.val)+43; p<58321 → p=27631 ∨ p=27697 ∨ p=27763 ∨ p=27961 ∨ p=28027 ∨ (∃ f∈([5,7,13,17,19,29,31,43,107]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not27631 C (v ▸ hp)).elim
  · exact (not27697 C (v ▸ hp)).elim
  · exact (not27763 C (v ▸ hp)).elim
  · exact (not27961 C (v ▸ hp)).elim
  · exact (not28027 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block27 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*27+j.val)+43 ∈ P)
    (small:66*(16*27+j.val)+43<58321) : Allowed (66*(16*27+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*27+j.val)+43; p<58321 → p=28621 ∨ p=28687 ∨ p=28753 ∨ p=29017 ∨ p=29347 ∨ (∃ f∈([5,7,13,41,67,103,127]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not28621 C (v ▸ hp)).elim
  · exact (not28687 C (v ▸ hp)).elim
  · exact (not28753 C (v ▸ hp)).elim
  · exact (not29017 C (v ▸ hp)).elim
  · exact (not29347 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block28 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*28+j.val)+43 ∈ P)
    (small:66*(16*28+j.val)+43<58321) : Allowed (66*(16*28+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*28+j.val)+43; p<58321 → p=29611 ∨ p=30139 ∨ p=30271 ∨ p=30403 ∨ p=30469 ∨ (∃ f∈([5,7,13,17,23,37,59,71,79]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not29611 C (v ▸ hp)).elim
  · exact (not30139 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not30403 C (v ▸ hp)).elim
  · exact (not30469 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block29 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*29+j.val)+43 ∈ P)
    (small:66*(16*29+j.val)+43<58321) : Allowed (66*(16*29+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*29+j.val)+43; p<58321 → p=30931 ∨ p=31063 ∨ p=31327 ∨ p=31393 ∨ p=31657 ∨ (∃ f∈([5,7,19,43,73,139,163]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not30931 C (v ▸ hp)).elim
  · exact (not31063 C (v ▸ hp)).elim
  · exact (not31327 C (v ▸ hp)).elim
  · exact (not31393 C (v ▸ hp)).elim
  · exact (not31657 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block30 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*30+j.val)+43 ∈ P)
    (small:66*(16*30+j.val)+43<58321) : Allowed (66*(16*30+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*30+j.val)+43; p<58321 → p=31723 ∨ p=32119 ∨ p=32251 ∨ p=32647 ∨ p=32713 ∨ (∃ f∈([5,7,13,17,29,31,37,83,137]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not31723 C (v ▸ hp)).elim
  · exact (not32119 C (v ▸ hp)).elim
  · exact (not32251 C (v ▸ hp)).elim
  · exact (not32647 C (v ▸ hp)).elim
  · exact (not32713 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block31 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*31+j.val)+43 ∈ P)
    (small:66*(16*31+j.val)+43<58321) : Allowed (66*(16*31+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*31+j.val)+43; p<58321 → p=32779 ∨ p=32911 ∨ p=33637 ∨ p=33703 ∨ p=33769 ∨ (∃ f∈([5,7,13,19,23,59,113,173]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not32779 C (v ▸ hp)).elim
  · exact (not32911 C (v ▸ hp)).elim
  · exact (not33637 C (v ▸ hp)).elim
  · exact (not33703 C (v ▸ hp)).elim
  · exact (not33769 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block32 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*32+j.val)+43 ∈ P)
    (small:66*(16*32+j.val)+43<58321) : Allowed (66*(16*32+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*32+j.val)+43; p<58321 → p=33967 ∨ p=34033 ∨ p=34231 ∨ p=34297 ∨ p=34429 ∨ p=34693 ∨ p=34759 ∨ (∃ f∈([5,7,13,17,31]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not33967 C (v ▸ hp)).elim
  · exact (not34033 C (v ▸ hp)).elim
  · exact (not34231 C (v ▸ hp)).elim
  · exact (not34297 C (v ▸ hp)).elim
  · exact (not34429 C (v ▸ hp)).elim
  · exact (not34693 C (v ▸ hp)).elim
  · exact (not34759 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block33 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*33+j.val)+43 ∈ P)
    (small:66*(16*33+j.val)+43<58321) : Allowed (66*(16*33+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*33+j.val)+43; p<58321 → p=35023 ∨ p=35089 ∨ p=35221 ∨ p=35353 ∨ p=35419 ∨ p=35617 ∨ (∃ f∈([5,7,13,17,23,53,73]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not35023 C (v ▸ hp)).elim
  · exact (not35089 C (v ▸ hp)).elim
  · exact (not35221 C (v ▸ hp)).elim
  · exact (not35353 C (v ▸ hp)).elim
  · exact (not35419 C (v ▸ hp)).elim
  · exact (not35617 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block34 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*34+j.val)+43 ∈ P)
    (small:66*(16*34+j.val)+43<58321) : Allowed (66*(16*34+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*34+j.val)+43; p<58321 → p=36013 ∨ p=36277 ∨ p=36343 ∨ p=36541 ∨ p=36607 ∨ p=36739 ∨ p=36871 ∨ (∃ f∈([5,7,23,43,103,109]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not36013 C (v ▸ hp)).elim
  · exact (not36277 C (v ▸ hp)).elim
  · exact (not36343 C (v ▸ hp)).elim
  · exact (not36541 C (v ▸ hp)).elim
  · exact (not36607 C (v ▸ hp)).elim
  · exact (not36739 C (v ▸ hp)).elim
  · exact (not36871 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block35 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*35+j.val)+43 ∈ P)
    (small:66*(16*35+j.val)+43<58321) : Allowed (66*(16*35+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*35+j.val)+43; p<58321 → p=37003 ∨ p=37201 ∨ p=37663 ∨ p=37861 ∨ p=37993 ∨ (∃ f∈([5,7,13,17,19,29,37,83,149]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not37003 C (v ▸ hp)).elim
  · exact (not37201 C (v ▸ hp)).elim
  · exact (not37663 C (v ▸ hp)).elim
  · exact (not37861 C (v ▸ hp)).elim
  · exact (not37993 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block36 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*36+j.val)+43 ∈ P)
    (small:66*(16*36+j.val)+43<58321) : Allowed (66*(16*36+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*36+j.val)+43; p<58321 → p=38653 ∨ p=38851 ∨ p=38917 ∨ (∃ f∈([5,7,13,17,19,31,47,67,181]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|bad
  · exact (not38653 C (v ▸ hp)).elim
  · exact (not38851 C (v ▸ hp)).elim
  · exact (not38917 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block37 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*37+j.val)+43 ∈ P)
    (small:66*(16*37+j.val)+43<58321) : Allowed (66*(16*37+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*37+j.val)+43; p<58321 → p=39181 ∨ p=39313 ∨ p=39511 ∨ p=39709 ∨ p=39841 ∨ p=40039 ∨ (∃ f∈([5,7,13,19,29,53,71]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not39181 C (v ▸ hp)).elim
  · exact (not39313 C (v ▸ hp)).elim
  · exact (not39511 C (v ▸ hp)).elim
  · exact (not39709 C (v ▸ hp)).elim
  · exact (not39841 C (v ▸ hp)).elim
  · exact (not40039 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block38 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*38+j.val)+43 ∈ P)
    (small:66*(16*38+j.val)+43<58321) : Allowed (66*(16*38+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*38+j.val)+43; p<58321 → p=40237 ∨ p=40699 ∨ p=40897 ∨ p=41161 ∨ (∃ f∈([5,7,13,17,41,89,101,113,179]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not40237 C (v ▸ hp)).elim
  · exact (not40699 C (v ▸ hp)).elim
  · exact (not40897 C (v ▸ hp)).elim
  · exact (not41161 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block39 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*39+j.val)+43 ∈ P)
    (small:66*(16*39+j.val)+43<58321) : Allowed (66*(16*39+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*39+j.val)+43; p<58321 → p=41227 ∨ p=41491 ∨ p=41887 ∨ p=41953 ∨ p=42019 ∨ (∃ f∈([5,7,13,29,47,59,61,107]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not41227 C (v ▸ hp)).elim
  · exact (not41491 C (v ▸ hp)).elim
  · exact (not41887 C (v ▸ hp)).elim
  · exact (not41953 C (v ▸ hp)).elim
  · exact (not42019 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block40 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*40+j.val)+43 ∈ P)
    (small:66*(16*40+j.val)+43<58321) : Allowed (66*(16*40+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*40+j.val)+43; p<58321 → p=42283 ∨ p=42349 ∨ p=42943 ∨ p=43207 ∨ (∃ f∈([5,7,23,31,41,43,53,109,157]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not42283 C (v ▸ hp)).elim
  · exact (not42349 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not43207 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block41 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*41+j.val)+43 ∈ P)
    (small:66*(16*41+j.val)+43<58321) : Allowed (66*(16*41+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*41+j.val)+43; p<58321 → p=43669 ∨ p=43801 ∨ p=43867 ∨ p=43933 ∨ p=44131 ∨ p=44263 ∨ (∃ f∈([5,7,13,19,23,29,97,193]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not43669 C (v ▸ hp)).elim
  · exact (not43801 C (v ▸ hp)).elim
  · exact (not43867 C (v ▸ hp)).elim
  · exact (not43933 C (v ▸ hp)).elim
  · exact (not44131 C (v ▸ hp)).elim
  · exact (not44263 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block42 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*42+j.val)+43 ∈ P)
    (small:66*(16*42+j.val)+43<58321) : Allowed (66*(16*42+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*42+j.val)+43; p<58321 → p=45121 ∨ p=45319 ∨ (∃ f∈([5,7,13,17,19,31,47,73,167,173]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|bad
  · exact (not45121 C (v ▸ hp)).elim
  · exact (not45319 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block43 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*43+j.val)+43 ∈ P)
    (small:66*(16*43+j.val)+43<58321) : Allowed (66*(16*43+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*43+j.val)+43; p<58321 → p=45979 ∨ p=46309 ∨ p=46441 ∨ (∃ f∈([5,7,13,17,19,23,61,79,131,191]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|bad
  · exact (not45979 C (v ▸ hp)).elim
  · exact (not46309 C (v ▸ hp)).elim
  · exact (not46441 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block44 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*44+j.val)+43 ∈ P)
    (small:66*(16*44+j.val)+43<58321) : Allowed (66*(16*44+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*44+j.val)+43; p<58321 → p=46507 ∨ p=46573 ∨ p=46639 ∨ p=46771 ∨ p=47431 ∨ p=47497 ∨ (∃ f∈([5,7,13,17,19,101,149]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|bad
  · exact (not46507 C (v ▸ hp)).elim
  · exact (not46573 C (v ▸ hp)).elim
  · exact (not46639 C (v ▸ hp)).elim
  · exact (not46771 C (v ▸ hp)).elim
  · exact (not47431 C (v ▸ hp)).elim
  · exact (not47497 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block45 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*45+j.val)+43 ∈ P)
    (small:66*(16*45+j.val)+43<58321) : Allowed (66*(16*45+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*45+j.val)+43; p<58321 → p=47563 ∨ p=47629 ∨ p=48091 ∨ p=48157 ∨ p=48487 ∨ (∃ f∈([5,7,13,23,41,43,47,199]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not47563 C (v ▸ hp)).elim
  · exact (not47629 C (v ▸ hp)).elim
  · exact (not48091 C (v ▸ hp)).elim
  · exact (not48157 C (v ▸ hp)).elim
  · exact (not48487 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block46 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*46+j.val)+43 ∈ P)
    (small:66*(16*46+j.val)+43<58321) : Allowed (66*(16*46+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*46+j.val)+43; p<58321 → p=48619 ∨ p=48751 ∨ p=48817 ∨ p=48883 ∨ p=49081 ∨ p=49279 ∨ p=49411 ∨ p=49477 ∨ (∃ f∈([5,7,13,29,31]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|v|bad
  · exact (not48619 C (v ▸ hp)).elim
  · exact (not48751 C (v ▸ hp)).elim
  · exact (not48817 C (v ▸ hp)).elim
  · exact (not48883 C (v ▸ hp)).elim
  · exact (not49081 C (v ▸ hp)).elim
  · exact (not49279 C (v ▸ hp)).elim
  · exact (not49411 C (v ▸ hp)).elim
  · exact (not49477 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block47 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*47+j.val)+43 ∈ P)
    (small:66*(16*47+j.val)+43<58321) : Allowed (66*(16*47+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*47+j.val)+43; p<58321 → p=49741 ∨ p=49807 ∨ p=49939 ∨ p=50599 ∨ (∃ f∈([5,7,13,17,53,61,109,181]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not49741 C (v ▸ hp)).elim
  · exact (not49807 C (v ▸ hp)).elim
  · exact (not49939 C (v ▸ hp)).elim
  · exact (not50599 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block48 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*48+j.val)+43 ∈ P)
    (small:66*(16*48+j.val)+43<58321) : Allowed (66*(16*48+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*48+j.val)+43; p<58321 → p=50929 ∨ p=51061 ∨ p=51193 ∨ p=51721 ∨ (∃ f∈([5,7,13,17,19,23,29,67,79,97]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not50929 C (v ▸ hp)).elim
  · exact (not51061 C (v ▸ hp)).elim
  · exact (not51193 C (v ▸ hp)).elim
  · exact (not51721 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block49 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*49+j.val)+43 ∈ P)
    (small:66*(16*49+j.val)+43<58321) : Allowed (66*(16*49+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*49+j.val)+43; p<58321 → p=51787 ∨ p=51853 ∨ p=52051 ∨ p=52183 ∨ p=52249 ∨ p=52579 ∨ p=52711 ∨ (∃ f∈([5,7,13,17,89,179]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|bad
  · exact (not51787 C (v ▸ hp)).elim
  · exact (not51853 C (v ▸ hp)).elim
  · exact (not52051 C (v ▸ hp)).elim
  · exact (not52183 C (v ▸ hp)).elim
  · exact (not52249 C (v ▸ hp)).elim
  · exact (not52579 C (v ▸ hp)).elim
  · exact (not52711 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block50 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*50+j.val)+43 ∈ P)
    (small:66*(16*50+j.val)+43<58321) : Allowed (66*(16*50+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*50+j.val)+43; p<58321 → p=53173 ∨ p=53239 ∨ p=53437 ∨ p=53503 ∨ p=53569 ∨ (∃ f∈([5,7,13,19,23,29,83,157]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not53173 C (v ▸ hp)).elim
  · exact (not53239 C (v ▸ hp)).elim
  · exact (not53437 C (v ▸ hp)).elim
  · exact (not53503 C (v ▸ hp)).elim
  · exact (not53569 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block51 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*51+j.val)+43 ∈ P)
    (small:66*(16*51+j.val)+43<58321) : Allowed (66*(16*51+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*51+j.val)+43; p<58321 → p=53899 ∨ p=54163 ∨ p=54361 ∨ p=54493 ∨ p=54559 ∨ (∃ f∈([5,7,17,37,47,71,73,131]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not53899 C (v ▸ hp)).elim
  · rw [v]; decide +kernel
  · exact (not54361 C (v ▸ hp)).elim
  · exact (not54493 C (v ▸ hp)).elim
  · exact (not54559 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block52 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*52+j.val)+43 ∈ P)
    (small:66*(16*52+j.val)+43<58321) : Allowed (66*(16*52+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*52+j.val)+43; p<58321 → p=55021 ∨ p=55219 ∨ p=55351 ∨ p=55681 ∨ p=55813 ∨ (∃ f∈([5,7,13,17,31,107,113,151]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|bad
  · exact (not55021 C (v ▸ hp)).elim
  · exact (not55219 C (v ▸ hp)).elim
  · exact (not55351 C (v ▸ hp)).elim
  · exact (not55681 C (v ▸ hp)).elim
  · exact (not55813 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block53 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*53+j.val)+43 ∈ P)
    (small:66*(16*53+j.val)+43<58321) : Allowed (66*(16*53+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*53+j.val)+43; p<58321 → p=56209 ∨ p=56473 ∨ p=56671 ∨ p=56737 ∨ (∃ f∈([5,7,13,23,29,43,79,103]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|bad
  · exact (not56209 C (v ▸ hp)).elim
  · exact (not56473 C (v ▸ hp)).elim
  · exact (not56671 C (v ▸ hp)).elim
  · exact (not56737 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block54 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*54+j.val)+43 ∈ P)
    (small:66*(16*54+j.val)+43<58321) : Allowed (66*(16*54+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*54+j.val)+43; p<58321 → p=57331 ∨ p=57397 ∨ p=57529 ∨ p=57727 ∨ p=57793 ∨ p=57859 ∨ p=57991 ∨ p=58057 ∨ (∃ f∈([5,7,19,23,47,149]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|v|v|v|v|v|v|v|bad
  · exact (not57331 C (v ▸ hp)).elim
  · exact (not57397 C (v ▸ hp)).elim
  · exact (not57529 C (v ▸ hp)).elim
  · exact (not57727 C (v ▸ hp)).elim
  · exact (not57793 C (v ▸ hp)).elim
  · exact (not57859 C (v ▸ hp)).elim
  · exact (not57991 C (v ▸ hp)).elim
  · exact (not58057 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
private theorem block55 {P} (C:Rules P) (j:Fin 16) (hp:66*(16*55+j.val)+43 ∈ P)
    (small:66*(16*55+j.val)+43<58321) : Allowed (66*(16*55+j.val)+43) := by
  have table : ∀ j:Fin 16, let p:=66*(16*55+j.val)+43; p<58321 → p=58189 ∨ (∃ f∈([5,13]:List ℕ),1<f ∧ f<p ∧ p%f=0) := by decide +kernel
  have pass := table j small
  rcases pass with v|bad
  · exact (not58189 C (v ▸ hp)).elim
  · obtain ⟨f,_,f1,fp,fd⟩ := bad
    exact (composite (C.prime _ hp).1 f1 fp fd).elim
theorem classification {P} (C:Rules P) {p:ℕ} (hp:p∈P) (pay:11∣p+1) (small:p<58321) :
    p∈free ∨ (7∣p+1 ∧ (p+1).factorization 11 ≤ 2) ∨ (61∣p+1 ∧ (p+1).factorization 11 ≤ 1) := by
  have r := residue C hp pay
  let k := p/66
  let i : Fin 56 := ⟨k/16,by dsimp [k];omega⟩
  let j : Fin 16 := ⟨k%16,Nat.mod_lt _ (by decide)⟩
  have eqn : 66*(16*i.val+j.val)+43=p := by dsimp [i,j,k];omega
  have dispatch (part:Fin 56) (offs:Fin 16) :
      66*(16*part.val+offs.val)+43∈P → 66*(16*part.val+offs.val)+43<58321 → Allowed (66*(16*part.val+offs.val)+43) := by
    fin_cases part
    · exact block0 C offs
    · exact block1 C offs
    · exact block2 C offs
    · exact block3 C offs
    · exact block4 C offs
    · exact block5 C offs
    · exact block6 C offs
    · exact block7 C offs
    · exact block8 C offs
    · exact block9 C offs
    · exact block10 C offs
    · exact block11 C offs
    · exact block12 C offs
    · exact block13 C offs
    · exact block14 C offs
    · exact block15 C offs
    · exact block16 C offs
    · exact block17 C offs
    · exact block18 C offs
    · exact block19 C offs
    · exact block20 C offs
    · exact block21 C offs
    · exact block22 C offs
    · exact block23 C offs
    · exact block24 C offs
    · exact block25 C offs
    · exact block26 C offs
    · exact block27 C offs
    · exact block28 C offs
    · exact block29 C offs
    · exact block30 C offs
    · exact block31 C offs
    · exact block32 C offs
    · exact block33 C offs
    · exact block34 C offs
    · exact block35 C offs
    · exact block36 C offs
    · exact block37 C offs
    · exact block38 C offs
    · exact block39 C offs
    · exact block40 C offs
    · exact block41 C offs
    · exact block42 C offs
    · exact block43 C offs
    · exact block44 C offs
    · exact block45 C offs
    · exact block46 C offs
    · exact block47 C offs
    · exact block48 C offs
    · exact block49 C offs
    · exact block50 C offs
    · exact block51 C offs
    · exact block52 C offs
    · exact block53 C offs
    · exact block54 C offs
    · exact block55 C offs
  have atp:=dispatch i j
  rw [eqn] at atp
  exact atp hp small
end ElevenTransfer.Charged

/- At least one simple prime from the binary source returning to eleven is at least 58321. -/
namespace ElevenTransfer.Charged
open Finset

private theorem group_cap {P V:Finset ℕ} (C:Rules P) (sub:V⊆P) {q:ℕ} (pq:q.Prime) (q2:q≠2) (q11:q≠11) (k:ℕ) :
    ∑ p∈V,(if q∣p+1 then k else 0) ≤ k := by
  let W := V.filter (fun p=>q∣p+1)
  have card : W.card ≤ 1 := Finset.card_le_one.mpr (fun p hp r hr=>
    C.unique q pq q2 q11 p (sub (mem_filter.mp hp).1) r (sub (mem_filter.mp hr).1)
      (mem_filter.mp hp).2 (mem_filter.mp hr).2)
  calc (∑ p∈V,(if q∣p+1 then k else 0)) = W.card*k := by rw [←Finset.sum_filter];simp [W]
       _ ≤ k := by simpa using Nat.mul_le_mul_right k card

theorem large_supplier {P V:Finset ℕ} (C:Rules P) (sub:V⊆P)
    (many:15 ≤ ∑ p∈V,(p+1).factorization 11) : ∃ p∈V,58321 ≤ p ∧ p%66=43 ∧ 11∣p+1 := by
  by_contra! no
  have bound (p) (hp:p∈V) : (p+1).factorization 11 ≤
      (if p∈free then (p+1).factorization 11 else 0) +
      (if 7∣p+1 then 2 else 0) + (if 61∣p+1 then 1 else 0) := by
    by_cases pay : 11∣p+1
    · have sm : p<58321 := by by_contra! big;exact no p hp big (residue C (sub hp) pay) pay
      rcases classification C (sub hp) pay sm with hf|⟨h7,cost⟩|⟨h61,cost⟩
      · rw [if_pos hf];omega
      · rw [if_pos h7];omega
      · rw [if_pos h61];omega
    · rw [Nat.factorization_eq_zero_of_not_dvd pay];omega
  have sum := Finset.sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib] at sum
  have once7 := group_cap C sub (q:=7) (by decide) (by decide) (by decide) 2
  have once61 := group_cap C sub (q:=61) (by decide) (by decide) (by decide) 1
  have base : ∑ p∈V,(if p∈free then (p+1).factorization 11 else 0) ≤ 11 := by
    rw [←Finset.sum_filter]
    have inc : V.filter (fun p=>p∈free) ⊆ free := fun p h=>(mem_filter.mp h).2
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=>(p+1).factorization 11) inc
      (fun p _ _=>Nat.zero_le _)
    exact le.trans (by decide +kernel)
  omega

/-- Both the cross-source valuation and the large binary-prime witness for the
original repeated-eleven family. The two previous bounds do not presuppose this witness. -/
theorem physical_supplier {n:ℕ} (h:Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (h4:padicValNat 2 n%4=2) (h20:padicValNat 2 n%20≠10) (h28:padicValNat 2 n%28≠14)
    (no13:¬13∣n) (ev:Even (n.factorization 11)) (given:∀ p∈core,p∣n) :
    ∃ s : Cut (padicValNat 2 n) (n.factorization 11) (simpleSet n), 15 ≤ s.c ∧
      (∑ q∈s.B,(q+1).factorization 11)=s.c ∧
      ∃ p∈s.B,p∣n ∧ 58321 ≤ p ∧ p%66=43 ∧ 11∣p+1 := by
  obtain ⟨s,lb,e16,_,_⟩ := actual_fifteen h unique h4 h20 h28 no13 ev given
  obtain ⟨pr,bal⟩ := actual_balance h unique
  have pp (p) (hp:p∈simpleSet n) : p.Prime ∧ p≠2 ∧ p≠11 := ⟨(pr p hp).1,(pr p hp).2,ne_of_mem_erase hp⟩
  have led := s.binary_ledger pp bal (Nat.even_iff.mpr (by omega)) (by omega)
  have p61 := (mem_simple h (p:=61) (by decide) (by decide) (by decide)).mpr (given 61 (by decide))
  have ex13 : 13∉simpleSet n := fun hx=>no13 ((mem_simple h (by decide) (by decide) (by decide)).mp hx)
  have sub : s.B ⊆ simpleSet n := fun p hp=>s.cover ▸ mem_union_left _ hp
  obtain ⟨p,hp,large,res,div⟩ := large_supplier (rules pr bal h4 ex13 p61) sub (led.symm ▸ lb)
  have mem := pp p (sub hp)
  exact ⟨s,lb,led,p,hp,(mem_simple h mem.1 mem.2.1 mem.2.2).mp (sub hp),large,res,div⟩

end ElevenTransfer.Charged
