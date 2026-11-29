import BarkerDescent

namespace Barker065026

theorem split_factors (is : List ℕ) (nonunit : ∀ i∈is,2 ≤ i) :
    ∃ (B : ℕ) (l : Factors),0<B ∧ B ≤ 2^(16*is.length) ∧ l.length ≤ is.length ∧
      (l.length=is.length ∨ 2 ≤ B) ∧ (is.map b).prod=B*termsProduct l := by
  induction is with
  | nil => exact ⟨1,[],by decide,by decide,by decide,Or.inl rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨B,l,bp,bb,rl,fix,pr⟩ := ih (fun j h => nonunit j (.tail _ h))
    have lo := nonunit i (.head ..)
    have vb : 2 ≤ b i := lo.trans strict_b.le_apply
    by_cases small : i ≤ 16
    · have high : b i ≤ 2^16 := (strict_b.monotone small).trans (by decide)
      refine ⟨b i*B,l,Nat.mul_pos (by omega) bp,?_,by simpa using rl.trans (Nat.le_succ _),
        Or.inr (vb.trans (Nat.le_mul_of_pos_right _ bp)),?_⟩
      · simp only [List.length_cons,Nat.mul_add,pow_add,Nat.mul_one]
        rw [Nat.mul_comm (2^(16*is.length))]
        exact Nat.mul_le_mul high bb
      · simp [pr,Nat.mul_assoc]
    · let k := (i-17)/2
      obtain ⟨e,eq⟩ : ∃ e : Bool,b i=value e k := by
        rcases (show i=17+2*k ∨ i=18+2*k by dsimp [k]; omega) with h|h
        · exact ⟨false,(congrArg b h).trans (bx k)⟩
        · exact ⟨true,(congrArg b h).trans (byval k)⟩
      refine ⟨B,(e,k)::l,bp,bb.trans (Nat.pow_le_pow_right (by decide) (by simp)),
        Nat.succ_le_succ rl,fix.imp (fun h => by simp [h]) id,?_⟩
      change b i*(is.map b).prod=B*(value e k*termsProduct l)
      rw [pr,eq]; ring

/-- Any multiplicative collision of d≥2 proposed nonunit terms occurs at an
index at most 18 + 2(48d+32)130^d. The factors may be repeated. -/
theorem effective_index (is : List ℕ) (d : ℕ) (len : is.length=d) (hd : 2 ≤ d)
    (nonunit : ∀ i∈is,2 ≤ i) (n : ℕ) (collision : (is.map b).prod=b n) :
    n ≤ 18+2*(48*d+32)*130^d := by
  by_cases small : n<17
  · omega
  obtain ⟨B,l,bp,bb,rle,fix,pr⟩ := split_factors is nonunit
  rw [len] at bb rle fix
  have relevant : l.length=1 → 2 ≤ B := by intro h; rcases fix with eq|eq; omega; exact eq
  let k := (n-17)/2
  obtain ⟨e,out⟩ : ∃ e : Bool,b n=value e k := by
    rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
    · exact ⟨false,(congrArg b h).trans (bx k)⟩
    · exact ⟨true,(congrArg b h).trans (byval k)⟩
  have kbound := effective_tail roots l B (16*d) d e k rle relevant bp bb (pr.symm.trans (collision.trans out))
  have bound : k ≤ (48*d+32)*130^d := by
    rw [show 16*d+32*(d+1)=48*d+32 by omega] at kbound
    exact kbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) rle))
  rw [Nat.mul_assoc 2]
  have le : n ≤ 18+2*k := by dsimp [k]; omega
  omega

/-- A simpler logarithmic lower bound on the number of factors at a hit. -/
theorem logarithmic_factor_bound (is : List ℕ) (hd : 2 ≤ is.length)
    (nonunit : ∀ i∈is,2 ≤ i) (n : ℕ) (collision : (is.map b).prod=b n) :
    n ≤ 2^(9*is.length+7) := by
  let d := is.length
  have b := effective_index is d rfl hd nonunit n collision
  have poly : 2*(48*d+32) ≤ 96*2^d := by have h := Nat.lt_two_pow_self (n:=d); omega
  have exp : 130^d ≤ (2^8)^d := Nat.pow_le_pow_left (by decide) d
  have combine := Nat.mul_le_mul poly exp
  rw [← pow_mul,Nat.mul_assoc 96,← pow_add] at combine
  rw [show d+8*d=9*d by omega] at combine
  change n ≤ 2^(9*d+7)
  rw [pow_add]; norm_num
  have pos := Nat.two_pow_pos (9*d)
  omega

end Barker065026
