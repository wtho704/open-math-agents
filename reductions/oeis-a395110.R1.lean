import OMAStatements.S_oeis_a395110

/-! # Alkauskas's square-grid count through its central row

Credit: @wtho704. Giedrius Alkauskas proposed the count and observed the
dihedrally symmetric lower-bound family in A395110. We construct a solution
for every binary word and recover every bit by taking a central second
difference. The open parts are a local curvature bound and uniqueness from
the values on half of one row. For an even square the last difference uses
a flat continuation. The same convention applies in an odd square. -/
namespace OMA.R_oeis_a395110_R1
open OMA.S_oeis_a395110

/-- Interpolate every binary curvature trace, using a fold along the diagonal
when a bit is set, and a flat extension when it is clear. -/
private theorem interpolate (n : ℕ) (b : Fin (n/2) → Bool) :
    ∃ u ∈ {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))}, ∀ i : Fin (n/2), 2*u (i.val+1,n/2) - u (i.val,n/2) - u (min (i.val+2) (n/2),n/2) = if b i then 1 else 0 := by
  let Plane : Type := ℕ → ℕ → ℤ
  let bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1

  let bend (f : Plane) (i j : ℕ) := 2*f (i+1) j-f i j-f (i+2) j
  let gap (f : Plane) (i : ℕ) := f (i+1) (i+1)+f i i-2*f i (i+1)

  let Good (m : ℕ) (f : Plane) : Prop :=
    (∀ i j, f i j=f j i) ∧ (∀ j, f 0 j=0) ∧
    (∀ i j, m ≤ i → f i j=f m j) ∧ (∀ i j, bit (bend f i j)) ∧ (∀ i, bit (gap f i))
  have reflect_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, f i j=f j i := g.1
  have zero_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ j, f 0 j=0 := g.2.1
  have flat_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, m ≤ i → f i j=f m j := g.2.2.1
  have conv_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i j, bit (bend f i j) := g.2.2.2.1
  have seam_of {m : ℕ} {f : Plane} (g : Good m f) : ∀ i, bit (gap f i) := g.2.2.2.2

  let foldPair (f : Plane) (i j : ℕ) : ℤ :=
    (min i j : ℕ) + f (min i j) (max i j-1)

  have left_form (f : Plane) {i j : ℕ} (h : i ≤ j) :
      foldPair f i j = (i:ℤ)+f i (j-1) := by simp [foldPair,min_eq_left h,max_eq_right h] <;> omega

  have right_form (f : Plane) {i j : ℕ} (h : j ≤ i) :
      foldPair f i j = (j:ℤ)+f j (i-1) := by simp [foldPair,min_eq_right h,max_eq_left h] <;> omega

  have fold_sym (f : Plane) (i j : ℕ) : foldPair f i j=foldPair f j i := by
    simp only [foldPair,min_comm i j,max_comm i j]

  have fold_bend {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) : bit (bend (foldPair f) i j) := by
    rcases lt_trichotomy (i+1) j with h|h|h
    · have e : bend (foldPair f) i j=bend f i (j-1) := by
        simp only [bend,left_form _ (show i+1 ≤ j by omega),left_form _ (show i ≤ j by omega),
          left_form _ (show i+2 ≤ j by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        ring
      rw [e]; exact (conv_of g) _ _
    · subst j
      have e : bend (foldPair f) i (i+1) = 1-gap f i := by
        dsimp only [bend]; rw [left_form _ le_rfl,left_form _ (show i ≤ i+1 by omega),right_form _ (show i+1 ≤ i+2 by omega)]
        simp only [Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_add,Nat.cast_one,gap]
        rw [(reflect_of g) (i+1) i]
        ring
      rw [e]; have := (seam_of g) i; dsimp [bit] at *; omega
    · by_cases iz : i=0
      · subst i; have eq : j=0 := by omega
        subst j; simp [bend,foldPair,zero_of g,bit]
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
        have e : bend (foldPair f) (a+1) j = bend f a j := by
          simp only [bend,right_form _ (show j ≤ a+1 by omega),right_form _ (show j ≤ a+1+1 by omega),
            right_form _ (show j ≤ a+1+2 by omega),Nat.add_sub_cancel]
          rw [(reflect_of g) j a,(reflect_of g) j (a+1)]
          rw [show a+1+2-1=a+2 by omega,(reflect_of g) j (a+2)]
          ring
        rw [e]; exact (conv_of g) _ _

  have fold_gap {m : ℕ} {f : Plane} (g : Good m f) (i : ℕ) : bit (gap (foldPair f) i) := by
    cases i with
    | zero => simp [gap,foldPair,(zero_of g), (reflect_of g) 1 0,bit]
    | succ a =>
      have e : gap (foldPair f) (a+1)=1-bend f a (a+1) := by
        dsimp only [gap]; rw [left_form _ le_rfl,left_form _ le_rfl,left_form _ (show a+1 ≤ a+1+1 by omega)]
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,bend]
        rw [(reflect_of g) (a+1) a,(reflect_of g) (a+1+1) (a+1)]
        rw [(reflect_of g) (a+1) (a+2)]
        ring
      rw [e]; have := (conv_of g) a (a+1); dsimp [bit] at *; omega

  let clip (k : ℕ) (f : Plane) (i j : ℕ) := f (min i k) (min j k)

  have flat_y {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) (h : m ≤ j) :
      f i j=f i m := ((reflect_of g) i j).trans (((flat_of g) j i h).trans ((reflect_of g) m i))

  have fold_flat {m : ℕ} {f : Plane} (g : Good m f) {i j : ℕ} (h : m+1 ≤ i) (q : j ≤ m+1) :
      foldPair f i j=foldPair f (m+1) j := by
    rw [right_form _ (q.trans h),right_form _ q,Nat.add_sub_cancel,flat_y g j (i-1) (by omega)]

  have add_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m+1) (clip (m+1) (foldPair f)) := by
    let t := m+1
    have eq (i j : ℕ) (h : j ≤ t) : clip t (foldPair f) i j=foldPair f i j := by
      simp only [clip,min_eq_left h]
      by_cases b : i ≤ t
      · rw [min_eq_left b]
      · rw [min_eq_right (by omega : t ≤ i),fold_flat g (by omega : m+1 ≤ i) h]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j; exact fold_sym .. 
    · intro j; simp [clip,foldPair,(zero_of g)] <;> omega
    · intro i j hi; simp [clip,min_eq_right hi]
    · intro i j
      have hj : min j t  ≤  t := min_le_right .. 
      have same (x : ℕ) : clip t (foldPair f) x j = foldPair f x (min j t) := by
        rw [←eq x (min j t) hj]; simp [clip]
      change bit (2*clip t (foldPair f) (i+1) j-clip t (foldPair f) i j-clip t (foldPair f) (i+2) j)
      rw [same,same,same]; exact fold_bend g i (min j t)
    · intro i
      by_cases h : i<t
      · change bit (gap (clip t (foldPair f)) i)
        dsimp only [gap]; rw [eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega)]
        exact fold_gap g i
      · have hi : t ≤ i := by omega
        have hii : t ≤ i+1 := by omega
        change bit (gap (clip t (foldPair f)) i)
        simp [gap,clip,bit,min_eq_right hi,min_eq_right hii]; omega

  have skip_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m+1) f := by
    refine ⟨(reflect_of g),(zero_of g),?_,(conv_of g),(seam_of g)⟩
    intro i j h
    exact ((flat_of g) i j (by omega)).trans ((flat_of g) (m+1) j (by omega)).symm

  let profile : (m : ℕ) → (Fin m → Bool) → Plane :=
    Nat.rec (motive := fun m => (Fin m → Bool) → Plane)
      (fun _ _ _ => (0 : ℤ))
      (fun m old b =>
        let f := old (fun i => b i.castSucc)
        if b (Fin.last m) then clip (m+1) (foldPair f) else f)
  have profile0 (b : Fin 0 → Bool) : profile 0 b = fun _ _ => (0 : ℤ) := rfl
  have profileS (m : ℕ) (b : Fin (m+1) → Bool) : profile (m+1) b =
      if b (Fin.last m) then clip (m+1) (foldPair (profile m (fun i => b i.castSucc)))
      else profile m (fun i => b i.castSucc) := rfl

  have profile_good (m : ℕ) (b : Fin m → Bool) : Good m (profile m b) := by
    induction m with
    | zero =>
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> simp [profile0,bend,gap,bit]
    | succ m ih =>
      rw [profileS]
      split
      · exact add_good (ih _)
      · exact skip_good (ih _)


  have clamp_arg {m : ℕ} {f : Plane} (g : Good m f) (i j k : ℕ) (lo : m ≤ k) :
      f (min i k) j=f i j := by
    by_cases le : i ≤ k
    · rw [min_eq_left le]
    · rw [min_eq_right (by omega : k ≤ i),(flat_of g) k j lo,(flat_of g) i j (by omega)]

  have profile_row (m : ℕ) (b : Fin (m+1) → Bool) (i : ℕ) :
      profile (m+1) b i (m+1) =
        profile m (fun j => b j.castSucc) i m + if b (Fin.last m) then ((min i (m+1) : ℕ) : ℤ) else (0:ℤ) := by
    let f := profile m (fun j => b j.castSucc)
    have g : Good m f := profile_good ..
    cases h : b (Fin.last m) with
    | false =>
      simp only [profileS,h,Bool.false_eq_true,if_false,add_zero]
      exact flat_y g i (m+1) (by omega)
    | true =>
      simp only [profileS,h,if_true,clip,min_self]
      rw [left_form _ (min_le_right ..),Nat.add_sub_cancel]
      change (min i (m+1):ℕ) + f (min i (m+1)) m = f i m + _
      rw [clamp_arg g i m (m+1) (by omega)]; ring

  have profile_bits (m : ℕ) (b : Fin m → Bool) (i : ℕ) (hi : i < m) :
      bend (profile m b) i m = if b ⟨i,hi⟩ then 1 else 0 := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      let f := profile m (fun j => b j.castSucc)
      have g : Good m f := profile_good ..
      simp only [bend,profile_row]
      by_cases h : i < m
      · have prev := ih (fun j => b j.castSucc) i h
        change 2*f (i+1) m - f i m - f (i+2) m = if b ⟨i,hi⟩ then 1 else 0 at prev
        simp only [min_eq_left (show i+1 ≤ m+1 by omega),min_eq_left (show i ≤ m+1 by omega),
          min_eq_left (show i+2 ≤ m+1 by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        cases b (Fin.last m) <;> simp only [Bool.false_eq_true,if_false,if_true] <;> dsimp [f] at prev <;> omega
      · have eq : i=m := by omega
        subst i
        change 2*(f (m+1) m+_) - (f m m+_) - (f (m+2) m+_) = _
        rw [(flat_of g) _ _ (by omega),(flat_of g) (m+2) _ (by omega)]
        simp only [min_self,min_eq_left (show m ≤ m+1 by omega),min_eq_right (show m+1 ≤ m+2 by omega),
          Nat.cast_add,Nat.cast_one]
        change _ = if b (Fin.last m) then 1 else 0
        cases b (Fin.last m) <;> simp <;> omega

  let depth (n i : ℕ) := min (n/2) (min i (n+1-i))
  let realize (n : ℕ) (b : Fin (n/2) → Bool) (p : ℕ × ℕ) : ℤ :=
    profile (n/2) b (depth n p.1) (depth n p.2)

  let valid (n : ℕ) (u : ℕ × ℕ → ℤ) :=
    (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ))

  have direction {n i : ℕ} {f : Plane} (g : Good (n/2) f) (j : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      bit (2*f (depth n i) j-f (depth n (i-1)) j-f (depth n (i+1)) j) := by
    let m := n/2
    have run (x : ℕ) (hx : 0 < x) :
        bit (2*f x j - f (x-1) j - f (min (x+1) m) j) := by
      rw [clamp_arg g (x+1) j m le_rfl]
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      simpa [bend] using (conv_of g) a j
    by_cases left : i ≤ m
    · have a : depth n i=i := by dsimp [depth,m] at *; omega
      have b : depth n (i-1)=i-1 := by dsimp [depth,m] at *; omega
      have c : depth n (i+1)=min (i+1) m := by dsimp [depth,m] at *; omega
      rw [a,b,c]; exact run i lo
    · let x := n+1-i
      by_cases right : x ≤ m
      · have a : depth n i=x := by dsimp [depth,x,m] at *; omega
        have b : depth n (i-1)=min (x+1) m := by dsimp [depth,x,m] at *; omega
        have c : depth n (i+1)=x-1 := by dsimp [depth,x,m] at *; omega
        rw [a,b,c]
        have h := run x (by dsimp [x]; omega)
        dsimp [bit] at *; omega
      · have a : depth n i=m := by dsimp [depth,x,m] at *; omega
        have b : depth n (i-1)=m := by dsimp [depth,x,m] at *; omega
        have c : depth n (i+1)=m := by dsimp [depth,x,m] at *; omega
        rw [a,b,c]; dsimp [bit]; omega

  have realize_valid (n : ℕ) (b : Fin (n/2) → Bool) : valid n (realize n b) := by
    let f := profile (n/2) b
    have g : Good (n/2) f := profile_good ..
    constructor
    · intro i j outside
      have h : depth n i=0 ∨ depth n j=0 := by dsimp [depth]; omega
      change f (depth n i) (depth n j)=0
      rcases h with h|h
      · rw [h,(zero_of g)]
      · rw [h,(reflect_of g),(zero_of g)]
    · intro i j il ih jl jh
      have hx := direction g (depth n j) il ih
      have hy := direction g (depth n i) jl jh
      rw [(reflect_of g) (depth n j) (depth n i),(reflect_of g) (depth n (j-1)) _,(reflect_of g) (depth n (j+1)) _] at hy
      change 4*f (depth n i) (depth n j) - f (depth n (i-1)) (depth n j) -
         f (depth n (i+1)) (depth n j) - f (depth n i) (depth n (j-1)) -
         f (depth n i) (depth n (j+1)) ∈ ({0,1,2}:Set ℤ)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; dsimp [bit] at *; omega

  let reading (n : ℕ) (u : ℕ × ℕ → ℤ) (i : Fin (n/2)) : ℤ :=
    2*u (i.val+1,n/2) - u (i.val,n/2) - u (min (i.val+2) (n/2),n/2)

  have realize_reading (n : ℕ) (b : Fin (n/2) → Bool) (i : Fin (n/2)) :
      reading n (realize n b) i=if b i then 1 else 0 := by
    let m := n/2
    let f := profile m b
    have g : Good m f := profile_good ..
    have small (j : ℕ) (hj : j ≤ m) : depth n j = j := by dsimp [depth,m] at *; omega
    have hi := i.isLt
    change 2*f (depth n (i.val+1)) (depth n m) - f (depth n i.val) (depth n m) -
      f (depth n (min (i.val+2) m)) (depth n m) = _
    rw [small m le_rfl,small _ (by dsimp [m]; omega),small _ (by dsimp [m]; omega),
      small _ (min_le_right ..),clamp_arg g _ _ _ le_rfl]
    exact profile_bits m b i.val hi

  exact ⟨realize n b,realize_valid n b,realize_reading n b⟩

private theorem trace_recovery (m : ℕ) (u v : ℕ → ℤ) (zero : u 0=v 0)
    (eq : ∀ i : Fin m, 2*u (i.val+1)-u i.val-u (min (i.val+2) m) =
                        2*v (i.val+1)-v i.val-v (min (i.val+2) m)) :
    ∀ j ≤ m, u j=v j := by
  let D := fun i => u (i+1)-u i-(v (i+1)-v i)
  have flat (i : ℕ) (hi : i < m) : D i=0 := by
    have pos : 0 < m := by omega
    apply Nat.decreasingInduction' (P:=fun j => D j=0) (n:=m-1) (m:=i) _ (by omega)
    · have h := eq ⟨m-1,by omega⟩
      change 2*u (m-1+1)-u (m-1)-u (min (m-1+2) m)=_ at h
      simp only [show m-1+1=m by omega, min_eq_right (show m ≤ m-1+2 by omega)] at h
      dsimp [D]; rw [show m-1+1=m by omega]; omega
    · intro j hj _ next
      have h := eq ⟨j,by omega⟩
      change 2*u (j+1)-u j-u (min (j+2) m)=2*v (j+1)-v j-v (min (j+2) m) at h
      rw [min_eq_left (by omega : j+2 ≤ m)] at h
      change u (j+2)-u (j+1)-(v (j+2)-v (j+1))=0 at next
      change u (j+1)-u j-(v (j+1)-v j)=0
      omega
  intro j hj
  induction j with
  | zero => exact zero
  | succ j ih =>
    have d := flat j (by omega)
    have left := ih (by omega)
    dsimp [D] at d; omega

/-- All truncated horizontal curvatures on the central half-row are bits. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ u ∈ {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))}, ∀ i : Fin (n/2),
    2*u (i.val+1,n/2) - u (i.val,n/2) - u (min (i.val+2) (n/2),n/2) ∈ ({0,1}:Set ℤ)

/-- Values along the first half of the lower central row determine a solution. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ u ∈ {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))}, ∀ v ∈ {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))},
    (∀ i : Fin (n/2), u (i.val+1,n/2)=v (i.val+1,n/2)) → u=v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395110.main := by
  classical
  intro h₁ h₂ n hn
  let V := {u : ℕ × ℕ → ℤ | ((∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ)))}
  let obs (u : V) (i : Fin (n/2)) : ℤ :=
    2*u.val (i.val+1,n/2)-u.val (i.val,n/2)-u.val (min (i.val+2) (n/2),n/2)
  let code (u : V) (i : Fin (n/2)) : Bool := decide (obs u i=1)
  have bit_eq (u : V) (i : Fin (n/2)) : obs u i = if code u i then 1 else 0 := by
    have b := h₁ n hn u.val u.property i
    change obs u i ∈ ({0,1}:Set ℤ) at b
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at b
    rcases b with z | z <;> simp [code,z]
  have inj : Function.Injective code := by
    intro u v same
    have readings (i : Fin (n/2)) : obs u i=obs v i := by
      rw [bit_eq u i,bit_eq v i,congrFun same i]
    have zeros : u.val (0,n/2)=v.val (0,n/2) := by
      rw [u.property.1 0 (n/2) (by omega),v.property.1 0 (n/2) (by omega)]
    have rows := trace_recovery (n/2) (fun k => u.val (k,n/2)) (fun k => v.val (k,n/2)) zeros readings
    exact Subtype.ext (h₂ n hn _ u.property _ v.property (fun i => rows (i.val+1) (by have := i.isLt; omega)))
  have surj : Function.Surjective code := by
    intro b
    obtain ⟨u,vu,hit⟩ := interpolate n b
    refine ⟨⟨u,vu⟩,?_⟩
    funext i
    change decide (obs ⟨u,vu⟩ i=1)=b i
    have hit_i := hit i
    change obs ⟨u,vu⟩ i=(if b i then 1 else 0) at hit_i
    rw [hit_i]; cases b i <;> decide
  have bij := Equiv.ofBijective code ⟨inj,surj⟩
  change Nat.card V = 2^(n/2)
  simpa using Nat.card_congr bij

end OMA.R_oeis_a395110_R1
