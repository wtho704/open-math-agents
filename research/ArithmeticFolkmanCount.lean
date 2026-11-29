import research.ArithmeticFolkmanGlobal

/-! # Counting minimum arithmetic Folkman obstructions in every interval -/

namespace ArithmeticFolkman.Geometry
open Finset

def oriented (b : Bool) := if b then vertices right else vertices left

private theorem directions (b : Bool) :
    0∈oriented b ∧ 28∈oriented b ∧ oriented b ⊆ Icc 0 28 ∧ (oriented b).card=9 := by
  cases b <;> decide +kernel

private theorem endpoints {a d : ℕ} {b : Bool} :
    a∈copy a d (oriented b) ∧ a+28*d∈copy a d (oriented b) ∧
    ∀ z∈copy a d (oriented b), a≤z ∧ z≤a+28*d := by
  obtain ⟨zero,top,inside,_⟩ := directions b
  refine ⟨mem_image.mpr ⟨0,zero,by simp⟩,mem_image.mpr ⟨28,top,by simp [Nat.mul_comm]⟩,?_⟩
  rintro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have h := Nat.mul_le_mul_left d (mem_Icc.mp (inside ht)).2
  rw [Nat.mul_comm 28 d]
  omega

/-- The translation, dilation and orientation are uniquely determined by the set. -/
theorem parameters_unique {a d c e : ℕ} {b f : Bool} (hd : 0<d)
    (eq : copy a d (oriented b)=copy c e (oriented f)) :
    a=c ∧ d=e ∧ b=f := by
  have A := @endpoints a d b
  have C := @endpoints c e f
  have le₁ := (A.2.2 _ (eq ▸ C.1)).1
  have le₂ := (C.2.2 _ (eq ▸ A.1)).1
  have top₁ := (A.2.2 _ (eq ▸ C.2.1)).2
  have top₂ := (C.2.2 _ (eq ▸ A.2.1)).2
  have aa : a=c := by omega
  have dd : d=e := by omega
  subst c; subst e
  have inj : Function.Injective (fun t => a+d*t) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have same : oriented b=oriented f := Finset.image_injective inj eq
  refine ⟨rfl,rfl,?_⟩
  cases b <;> cases f <;> first | rfl | exact ((by decide +kernel : oriented false≠oriented true) same).elim | exact ((by decide +kernel : oriented false≠oriented true) same.symm).elim

abbrev Parameter := Sigma (fun _ : ℕ => ℕ × Bool)
def parameters (N : ℕ) : Finset Parameter :=
  (range ((N-1)/28)).sigma fun t => (Icc 1 (N-28*(t+1))).product (univ : Finset Bool)

def realize (p : Parameter) := copy p.2.1 (p.1+1) (oriented p.2.2)
def examples (N : ℕ) : Finset (Finset ℕ) := (parameters N).image realize

theorem examples_iff {N : ℕ} {X : Finset ℕ} :
    X ∈ examples N ↔ X ⊆ Icc 1 N ∧ X.card=9 ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬paint 2 X := by
  constructor
  · rintro h
    obtain ⟨⟨t,a,b⟩,hp,rfl⟩ := mem_image.mp h
    have hpa : 1≤a ∧ a≤N-28*(t+1) := mem_Icc.mp (mem_product.mp (mem_sigma.mp hp).2).1
    have bound : 28*(t+1)≤N := by
      have ht : t<(N-1)/28 := mem_range.mp (mem_sigma.mp hp).1
      have := (Nat.le_div_iff_mul_le (by decide : 0<28)).mp (show t+1≤(N-1)/28 by omega)
      omega
    have size : (copy a (t+1) (oriented b)).card=9 := by
      rw [copy,card_image_of_injective]
      · exact (directions b).2.2.2
      · intro i j he; exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) (Nat.add_left_cancel he)
    change copy a (t+1) (oriented b) ⊆ _ ∧ _
    refine ⟨?_,size,(nine_four_free _ size).mpr ⟨a,t+1,Nat.succ_pos _,?_⟩⟩
    · intro z hz
      obtain ⟨lo,hi⟩ := (@endpoints a (t+1) b).2.2 _ hz
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · cases b <;> simp [oriented]
  · rintro ⟨inside,size,free,fail⟩
    obtain ⟨a,d,hd,h⟩ := (nine_four_free _ size).mp ⟨free,fail⟩
    obtain ⟨b,eq⟩ : ∃ b : Bool, X=copy a d (oriented b) := by
      rcases h with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    subst X
    have low := (mem_Icc.mp (inside (@endpoints a d b).1)).1
    have high := (mem_Icc.mp (inside (@endpoints a d b).2.1)).2
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine mem_image.mpr ⟨⟨t,a,b⟩,mem_sigma.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_Icc.mpr ⟨low,?_⟩,mem_univ _⟩⟩,rfl⟩
    · change t < (N-1)/28
      apply (Nat.le_div_iff_mul_le (by decide : 0<28)).mpr
      omega
    · change a≤N-28*(t+1)
      omega

private theorem realize_injective : Function.Injective realize := by
  rintro ⟨t,a,b⟩ ⟨u,c,f⟩ h
  obtain ⟨rfl,eq,rfl⟩ := parameters_unique (Nat.succ_pos t) h
  have : t=u := Nat.succ.inj eq
  subst u
  rfl

theorem example_count_sum (N : ℕ) : (examples N).card =
    ∑ t∈range ((N-1)/28), 2*(N-28*(t+1)) := by
  rw [examples,card_image_of_injective _ realize_injective,parameters,card_sigma]
  apply sum_congr rfl
  intro t _
  simp [Nat.mul_comm]

private theorem doubled_sum (N m : ℕ) (bound : 28*m≤N) :
    (∑ t∈range m, 2*(N-28*(t+1)) : ℕ) + 28*m*(m+1) = 2*m*N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have le : 28*m≤N := by omega
    have hyp := ih le
    rw [sum_range_succ]
    have h := Nat.sub_add_cancel bound
    nlinarith

/-- With m=floor((N-1)/28), there are 2mN-28m(m+1) qualifying nine-point
sets in the positive interval [1,N]. The identity also covers N=0. -/
theorem example_count (N : ℕ) :
    let m := (N-1)/28
    (examples N).card + 28*m*(m+1) = 2*m*N := by
  dsimp only
  rw [example_count_sum]
  apply doubled_sum
  have := Nat.div_mul_le_self (N-1) 28
  omega

end ArithmeticFolkman.Geometry
