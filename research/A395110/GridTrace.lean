import GridProfile
import OMAStatements.S_oeis_a395110

/-! Trace interpolation and realization on the reviewed Dirichlet square. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem clamp_arg {m : ℕ} {f : Plane} (g : Good m f) (i j k : ℕ) (lo : m ≤ k) :
    f (min i k) j=f i j := by
  by_cases le : i ≤ k
  · rw [min_eq_left le]
  · rw [min_eq_right (by omega : k ≤ i),g.flat k j lo,g.flat i j (by omega)]

theorem profile_row (m : ℕ) (b : Fin (m+1) → Bool) (i : ℕ) :
    profile (m+1) b i (m+1) =
      profile m (fun j => b j.castSucc) i m + if b (Fin.last m) then ((min i (m+1) : ℕ) : ℤ) else (0:ℤ) := by
  let f := profile m (fun j => b j.castSucc)
  have g : Good m f := profile_good ..
  cases h : b (Fin.last m) with
  | false =>
    simp only [profile,h,Bool.false_eq_true,if_false,add_zero]
    exact flat_y g i (m+1) (by omega)
  | true =>
    simp only [profile,h,if_true,clip,min_self]
    rw [left_form _ (min_le_right ..),Nat.add_sub_cancel]
    change (min i (m+1):ℕ) + f (min i (m+1)) m = f i m + _
    rw [clamp_arg g i m (m+1) (by omega)]; ring

theorem profile_bits (m : ℕ) (b : Fin m → Bool) (i : ℕ) (hi : i < m) :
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
      rw [g.flat _ _ (by omega),g.flat (m+2) _ (by omega)]
      simp only [min_self,min_eq_left (show m ≤ m+1 by omega),min_eq_right (show m+1 ≤ m+2 by omega),
        Nat.cast_add,Nat.cast_one]
      change _ = if b (Fin.last m) then 1 else 0
      cases b (Fin.last m) <;> simp <;> omega

def depth (n i : ℕ) := min (n/2) (min i (n+1-i))
def realize (n : ℕ) (b : Fin (n/2) → Bool) (p : ℕ × ℕ) : ℤ :=
  profile (n/2) b (depth n p.1) (depth n p.2)

def valid (n : ℕ) (u : ℕ × ℕ → ℤ) :=
  (∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → u (i,j)=0) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap u i j ∈ ({0,1,2}:Set ℤ))

theorem direction {n i : ℕ} {f : Plane} (g : Good (n/2) f) (j : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
    bit (2*f (depth n i) j-f (depth n (i-1)) j-f (depth n (i+1)) j) := by
  let m := n/2
  have run (x : ℕ) (hx : 0 < x) :
      bit (2*f x j - f (x-1) j - f (min (x+1) m) j) := by
    rw [clamp_arg g (x+1) j m le_rfl]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    simpa [bend] using g.conv a j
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
      unfold bit at *; omega
    · have a : depth n i=m := by dsimp [depth,x,m] at *; omega
      have b : depth n (i-1)=m := by dsimp [depth,x,m] at *; omega
      have c : depth n (i+1)=m := by dsimp [depth,x,m] at *; omega
      rw [a,b,c]; unfold bit; omega

theorem realize_valid (n : ℕ) (b : Fin (n/2) → Bool) : valid n (realize n b) := by
  let f := profile (n/2) b
  have g : Good (n/2) f := profile_good ..
  constructor
  · intro i j outside
    have h : depth n i=0 ∨ depth n j=0 := by dsimp [depth]; omega
    change f (depth n i) (depth n j)=0
    rcases h with h|h
    · rw [h,g.base]
    · rw [h,g.sym,g.base]
  · intro i j il ih jl jh
    have hx := direction g (depth n j) il ih
    have hy := direction g (depth n i) jl jh
    rw [g.sym (depth n j) (depth n i),g.sym (depth n (j-1)) _,g.sym (depth n (j+1)) _] at hy
    change 4*f (depth n i) (depth n j) - f (depth n (i-1)) (depth n j) -
       f (depth n (i+1)) (depth n j) - f (depth n i) (depth n (j-1)) -
       f (depth n i) (depth n (j+1)) ∈ ({0,1,2}:Set ℤ)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; unfold bit at *; omega

def reading (n : ℕ) (u : ℕ × ℕ → ℤ) (i : Fin (n/2)) : ℤ :=
  2*u (i.val+1,n/2) - u (i.val,n/2) - u (min (i.val+2) (n/2),n/2)

theorem realize_reading (n : ℕ) (b : Fin (n/2) → Bool) (i : Fin (n/2)) :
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

end GridProfile
#print axioms GridProfile.realize_valid
#print axioms GridProfile.realize_reading
