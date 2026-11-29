import Mathlib.Tactic

/-! Folded square profiles for the integer Dirichlet problem of Giedrius Alkauskas. -/
namespace GridProfile

abbrev Plane := ℕ → ℕ → ℤ
def bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1

def bend (f : Plane) (i j : ℕ) := 2*f (i+1) j-f i j-f (i+2) j
def gap (f : Plane) (i : ℕ) := f (i+1) (i+1)+f i i-2*f i (i+1)

structure Good (m : ℕ) (f : Plane) : Prop where
  sym : ∀ i j, f i j=f j i
  base : ∀ j, f 0 j=0
  flat : ∀ i j, m ≤ i → f i j=f m j
  conv : ∀ i j, bit (bend f i j)
  seam : ∀ i, bit (gap f i)

def foldPair (f : Plane) (i j : ℕ) : ℤ :=
  (min i j : ℕ) + f (min i j) (max i j-1)

theorem left_form (f : Plane) {i j : ℕ} (h : i ≤ j) :
    foldPair f i j = (i:ℤ)+f i (j-1) := by simp [foldPair,min_eq_left h,max_eq_right h]

theorem right_form (f : Plane) {i j : ℕ} (h : j ≤ i) :
    foldPair f i j = (j:ℤ)+f j (i-1) := by simp [foldPair,min_eq_right h,max_eq_left h]

theorem fold_sym (f : Plane) (i j : ℕ) : foldPair f i j=foldPair f j i := by
  simp only [foldPair,min_comm i j,max_comm i j]

theorem fold_bend {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) : bit (bend (foldPair f) i j) := by
  rcases lt_trichotomy (i+1) j with h|h|h
  · have e : bend (foldPair f) i j=bend f i (j-1) := by
      simp only [bend,left_form _ (show i+1 ≤ j by omega),left_form _ (show i ≤ j by omega),
        left_form _ (show i+2 ≤ j by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    rw [e]; exact g.conv ..
  · subst j
    have e : bend (foldPair f) i (i+1) = 1-gap f i := by
      rw [bend,left_form _ le_rfl,left_form _ (show i ≤ i+1 by omega),right_form _ (show i+1 ≤ i+2 by omega)]
      simp only [Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_add,Nat.cast_one,gap]
      rw [g.sym (i+1) i]
      ring
    rw [e]; have := g.seam i; unfold bit at *; omega
  · by_cases iz : i=0
    · subst i; have eq : j=0 := by omega
      subst j; simp [bend,foldPair,g.base,bit]
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
      have e : bend (foldPair f) (a+1) j = bend f a j := by
        simp only [bend,right_form _ (show j ≤ a+1 by omega),right_form _ (show j ≤ a+1+1 by omega),
          right_form _ (show j ≤ a+1+2 by omega),Nat.add_sub_cancel]
        rw [g.sym j a,g.sym j (a+1)]
        rw [show a+1+2-1=a+2 by omega,g.sym j (a+2)]
        ring
      rw [e]; exact g.conv ..

theorem fold_gap {m : ℕ} {f : Plane} (g : Good m f) (i : ℕ) : bit (gap (foldPair f) i) := by
  cases i with
  | zero => simp [gap,foldPair,g.base, g.sym 1 0,bit]
  | succ a =>
    have e : gap (foldPair f) (a+1)=1-bend f a (a+1) := by
      rw [gap,left_form _ le_rfl,left_form _ le_rfl,left_form _ (show a+1 ≤ a+1+1 by omega)]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,bend]
      rw [g.sym (a+1) a,g.sym (a+1+1) (a+1)]
      rw [g.sym (a+1) (a+2)]
      ring
    rw [e]; have := g.conv a (a+1); unfold bit at *; omega

def clip (k : ℕ) (f : Plane) (i j : ℕ) := f (min i k) (min j k)

theorem flat_y {m : ℕ} {f : Plane} (g : Good m f) (i j : ℕ) (h : m ≤ j) :
    f i j=f i m := (g.sym i j).trans ((g.flat j i h).trans (g.sym m i))

theorem fold_flat {m : ℕ} {f : Plane} (g : Good m f) {i j : ℕ} (h : m+1 ≤ i) (q : j ≤ m+1) :
    foldPair f i j=foldPair f (m+1) j := by
  rw [right_form _ (q.trans h),right_form _ q,Nat.add_sub_cancel,flat_y g j (i-1) (by omega)]

theorem add_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m+1) (clip (m+1) (foldPair f)) := by
  let t := m+1
  have eq (i j : ℕ) (h : j ≤ t) : clip t (foldPair f) i j=foldPair f i j := by
    simp only [clip,min_eq_left h]
    by_cases b : i ≤ t
    · rw [min_eq_left b]
    · rw [min_eq_right (by omega : t ≤ i),fold_flat g (by omega : m+1 ≤ i) h]
  constructor
  · intro i j; exact fold_sym .. 
  · intro j; simp [clip,foldPair,g.base]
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
      unfold gap; rw [eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega)]
      exact fold_gap g i
    · have hi : t ≤ i := by omega
      have hii : t ≤ i+1 := by omega
      change bit (gap (clip t (foldPair f)) i)
      simp [gap,clip,bit,min_eq_right hi,min_eq_right hii]; omega

theorem skip_good {m : ℕ} {f : Plane} (g : Good m f) : Good (m+1) f where
  sym := g.sym
  base := g.base
  flat := fun i j h => (g.flat i j (by omega)).trans (g.flat (m+1) j (by omega)).symm
  conv := g.conv
  seam := g.seam

def profile : (m : ℕ) → (Fin m → Bool) → Plane
  | 0,_ => fun _ _ => 0
  | m+1,b =>
    let f := profile m (fun i => b i.castSucc)
    if b (Fin.last m) then clip (m+1) (foldPair f) else f

theorem profile_good (m : ℕ) (b : Fin m → Bool) : Good m (profile m b) := by
  induction m with
  | zero =>
    constructor <;> intros <;> simp [profile,bend,gap,bit]
  | succ m ih =>
    rw [profile]
    split
    · exact add_good (ih _)
    · exact skip_good (ih _)

end GridProfile
