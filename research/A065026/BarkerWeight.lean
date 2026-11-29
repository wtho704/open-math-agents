import BarkerWeightBounds

namespace Barker065026

noncomputable def weight (g : Roots) (v : ℕ) : ℝ := (v:ℝ)/g.L^(3*v.factorization 2)

def strongIndex (n : ℕ) : Prop :=
  n∈([4,5,6,7,8,10,11,13,14]:List ℕ) ∨ 18 ≤ n ∧ (n%6=1 ∨ n%6=2)

theorem weight_mul (g : Roots) {a b : ℕ} (ha : a≠0) (hb : b≠0) :
    weight g (a*b)=weight g a*weight g b := by
  simp only [weight,Nat.factorization_mul ha hb,Finsupp.add_apply,Nat.mul_add,pow_add,Nat.cast_mul]
  ring

private theorem eval18 : b 18=17704 := by decide
private theorem eval19 : b 19=43112 := by decide
private theorem eval20 : b 20=54568 := by decide
private theorem eval21 : b 21=133088 := by decide
private theorem eval22 : b 22=168496 := by decide
private theorem eval23 : b 23=410720 := by decide
private theorem eval24 : b 24=519856 := by decide
private theorem eval25 : b 25=1267568 := by decide
private theorem eval26 : b 26=1604560 := by decide
private theorem eval27 : b 27=3911840 := by decide

theorem tail_weights (g : Roots) (r : Fin 6) (k : ℕ) :
    weight g (b (18+r.val+6*k)) < (if r.val=1 ∨ r.val=2 then 9/4 else 3/4) ∧
    ((r.val=1 ∨ r.val=2) → 3/2 < weight g (b (18+r.val+6*k))) := by
  let c : ℝ := if r.val=1 ∨ r.val=2 then 9/4 else 3/4
  let n := 18+r.val
  let e := 3*liftLevel r
  have above : ∀ t,(b (n+2*t):ℝ)<c*g.L^(e+t) := by
    apply bound_above _ _ _ (by dsimp [n]; omega) _ (by dsimp [c]; split <;> norm_num)
    change (b (18+r.val):ℝ)<c*(77/25)^e ∧
      (b (18+r.val+2):ℝ)-(b (18+r.val):ℝ)<c*(77/25)^e*(77/25-1) ∧
      (b (18+r.val+4):ℝ)-(b (18+r.val+2):ℝ)<c*(77/25)^(e+1)*(77/25-1)
    fin_cases r <;> norm_num [c,e,liftLevel,List.getD,eval18,eval19,eval20,eval21,eval22,eval23,eval24,eval25,eval26,eval27]
  have below (s : r.val=1 ∨ r.val=2) : ∀ t,(3/2)*g.L^(e+t)<(b (n+2*t):ℝ) := by
    apply bound_below _ _ _ (by dsimp [n]; omega) _ (by norm_num)
    fin_cases r <;> norm_num at s <;> norm_num [n,e,liftLevel,List.getD,eval18,eval19,eval20,eval21,eval22,eval23,eval24,eval25,eval26,eval27]
  have val:=valuation_classes r k
  have lp : 1<g.L := by linarith [g.large.1]
  have pp : 0<g.L := by linarith
  have j : n+2*(3*k)=18+r.val+6*k := by dsimp [n]; omega
  have ej : e+3*k=3*(liftLevel r+k) := by dsimp [e]; omega
  have upper:=above (3*k)
  rw [j,ej] at upper
  refine ⟨?_,?_⟩
  · change weight g (b (18+r.val+6*k))<c
    rw [weight,div_lt_iff₀ (pow_pos pp _)]
    have xp := pow_le_pow_right₀ lp.le (Nat.mul_le_mul_left 3 val.1)
    exact upper.trans_le (mul_le_mul_of_nonneg_left xp (by dsimp [c]; split <;> norm_num))
  · intro good
    have lower:=below good (3*k)
    rw [j,ej] at lower
    rw [weight,lt_div_iff₀ (pow_pos pp _),val.2 (by omega)]
    exact lower

def middleIndex (n : ℕ) : Prop := n=12 ∨ 18 ≤ n ∧ n%6=0

theorem middle_lower (g : Roots) (n : ℕ) (hm : middleIndex n) : 2/3<weight g (b n) := by
  have lp : 0<g.L := by linarith [g.large.1]
  rcases hm with rfl|⟨lo,mod⟩
  · rw [weight,lt_div_iff₀ (pow_pos lp _),show (b 12).factorization 2=2 by decide +kernel,show b 12=628 by decide]
    have bound:=pow_le_pow_left₀ lp.le (narrow_root g).2.le 6
    norm_num at bound ⊢; linarith
  let k:=(n-18)/6
  have idx : n=18+(0:Fin 6).val+6*k := by dsimp [k]; omega
  have low : ∀ t,(2/3)*g.L^(9+t)<(b (18+2*t):ℝ) := by
    apply bound_below _ _ _ (by decide) _ (by norm_num)
    norm_num [eval18,eval20,eval22]
  have q:=low (3*k)
  have val:=(valuation_classes (0:Fin 6) k).2 (by decide)
  rw [idx,weight,lt_div_iff₀ (pow_pos lp _),val]
  change 2/3*g.L^(3*(3+k))<(b (18+6*k):ℝ)
  simpa only [show 3*(3+k)=9+3*k by omega,show 2*(3*k)=6*k by omega] using q

theorem small_weight (g : Roots) (n : ℕ) (hn : 2 ≤ n) (noStrong : ¬strongIndex n)
    (noMiddle : ¬middleIndex n) : weight g (b n)<1/4 := by
  have lp : 0<g.L := by linarith [g.large.1]
  by_cases small : n<18
  · have table : ∀ j : Fin 18,2 ≤ j.val → j.val∉([4,5,6,7,8,10,11,12,13,14]:List ℕ) →
      (b j.val:ℚ)<(1/4:ℚ)*(77/25)^(3*(b j.val).factorization 2) := by decide +kernel
    have excluded : n∉([4,5,6,7,8,10,11,12,13,14]:List ℕ) := by
      simp only [strongIndex,middleIndex,List.mem_cons,List.not_mem_nil] at noStrong noMiddle ⊢
      tauto
    have q:=table ⟨n,small⟩ hn excluded
    have h:=(Rat.cast_lt (K:=ℝ)).mpr q
    push_cast at h
    rw [weight,div_lt_iff₀ (pow_pos lp _)]
    apply lt_of_lt_of_le h; gcongr <;> linarith [(narrow_root g).1]
  let r : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
  let k := (n-18)/6
  have big : 18 ≤ n := by omega
  have far : 3 ≤ r.val := by
    have a : n%6≠0 := fun h => noMiddle (.inr ⟨big,h⟩)
    have b : n%6≠1 := fun h => noStrong (.inr ⟨big,.inl h⟩)
    have c : n%6≠2 := fun h => noStrong (.inr ⟨big,.inr h⟩)
    dsimp [r]; omega
  have idx : n=18+r.val+6*k := by dsimp [k,r]; omega
  have certify (v : Fin 6) (fv : 3 ≤ v.val) : ∀ t,(b (18+v.val+2*t):ℝ)<(1/4)*g.L^(3*liftLevel v+t) := by
    apply bound_above _ _ _ (by omega) _ (by norm_num)
    fin_cases v <;> norm_num at fv <;> norm_num [liftLevel,List.getD,eval18,eval19,eval20,eval21,eval22,eval23,eval24,eval25,eval26,eval27]
  have q:=certify r far (3*k)
  rw [show 18+r.val+2*(3*k)=n by omega,←Nat.mul_add] at q
  have val:=(valuation_classes r k).1
  rw [←idx] at val
  rw [weight,div_lt_iff₀ (pow_pos lp _)]
  apply lt_of_lt_of_le q
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [g.large.1]) (Nat.mul_le_mul_left 3 val)) (by norm_num)

theorem weight_classes (g : Roots) (n : ℕ) (hn : 2 ≤ n) :
    (strongIndex n → 3/2<weight g (b n)) ∧ (¬strongIndex n → weight g (b n)<3/4) := by
  by_cases small : n<18
  · let smallStrong (i : ℕ) : Bool := [4,5,6,7,8,10,11,13,14].contains i
    have table : ∀ i : Fin 18,2 ≤ i.val →
        (smallStrong i.val=true → (3/2:ℚ)*(309/100)^(3*(b i.val).factorization 2)<(b i.val:ℚ)) ∧
        (smallStrong i.val=false → (b i.val:ℚ)<(3/4:ℚ)*(77/25)^(3*(b i.val).factorization 2)) := by decide +kernel
    have row:=table ⟨n,small⟩ hn
    have eq : strongIndex n ↔ smallStrong n=true := by simp [strongIndex,smallStrong,show ¬18 ≤ n by omega]
    have lp : 0<g.L := by linarith [g.large.1]
    obtain ⟨lo,hi⟩:=narrow_root g
    constructor
    · intro s
      have q:=row.1 (eq.mp s)
      have h : (3/2:ℝ)*(309/100)^(3*(b n).factorization 2)<(b n:ℝ) := by
        have lift:= (Rat.cast_lt (K:=ℝ)).mpr q
        push_cast at lift
        exact lift
      rw [weight,lt_div_iff₀ (pow_pos lp _)]
      apply lt_of_le_of_lt _ h; gcongr
    · intro s
      have sf : smallStrong n=false := by cases h : smallStrong n <;> simp_all
      have q:=row.2 sf
      have h : (b n:ℝ)<(3/4:ℝ)*(77/25)^(3*(b n).factorization 2) := by
        have lift:= (Rat.cast_lt (K:=ℝ)).mpr q
        push_cast at lift
        exact lift
      rw [weight,div_lt_iff₀ (pow_pos lp _)]
      apply lt_of_lt_of_le h; gcongr
  let r : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
  let k := (n-18)/6
  have e : n=18+r.val+6*k := by dsimp [r,k]; omega
  have noSmall : n∉([4,5,6,7,8,10,11,13,14]:List ℕ) := by
    intro h
    have finite : ∀ x∈([4,5,6,7,8,10,11,13,14]:List ℕ),x ≤ 14 := by decide
    have max:=finite n h
    omega
  have eq : strongIndex n ↔ r.val=1 ∨ r.val=2 := by simp [strongIndex,noSmall,show 18 ≤ n by omega,r]
  have val:=tail_weights g r k
  rw [←e] at val
  constructor
  · exact fun h => val.2 (eq.mp h)
  · intro h
    have neg := fun a => h (eq.mpr a)
    simpa only [if_neg neg] using val.1

theorem weight_tail_upper (g : Roots) (n : ℕ) (hn : 17 ≤ n) : weight g (b n)<9/4 := by
  by_cases small : n=17
  · subst n
    have q:=(weight_classes g 17 (by decide)).2 (by unfold strongIndex; decide : ¬strongIndex 17)
    linarith
  let r : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
  let k := (n-18)/6
  have e : n=18+r.val+6*k := by dsimp [r,k]; omega
  have q:=(tail_weights g r k).1
  rw [←e] at q
  split at q <;> linarith

end Barker065026
