import GridCornerGrowth

/-! A discrete barrier gives an upper harmonic sum for a Dirichlet corner. -/
namespace GridCorner
open GridProfile OMA.S_oeis_a395110 Finset

def tent (a i : ℕ) : ℤ := (min a i:ℕ)
def tile (a : ℕ) (p : ℕ × ℕ) : ℤ := tent a p.1*tent a p.2

theorem tent_curvature (a i : ℕ) (pos : 1 ≤ i) :
    2*tent a i-tent a (i-1)-tent a (i+1) = if i=a then 1 else 0 := by
  dsimp [tent]; split <;> omega

theorem tile_lap (a i j : ℕ) (ip : 1 ≤ i) (jp : 1 ≤ j) :
    lap (tile a) i j=(if i=a then tent a j else 0)+(if j=a then tent a i else 0) := by
  calc
    _ = (2*tent a i-tent a (i-1)-tent a (i+1))*tent a j+
         (2*tent a j-tent a (j-1)-tent a (j+1))*tent a i := by simp only [lap,tile]; ring
    _ = _ := by rw [tent_curvature a i ip,tent_curvature a j jp]; split_ifs <;> ring

def scaled (n : ℕ) (p : ℕ × ℕ) : ℤ := ∑ z ∈ range n, ((n.factorial/(z+1):ℕ):ℤ)*tile (z+1) p

theorem scaled_nonneg (n : ℕ) (p : ℕ × ℕ) : 0 ≤ scaled n p := by
  apply sum_nonneg; intro i _; dsimp [tile,tent]; positivity

theorem scaled_lap (n i j : ℕ) (ip : 1 ≤ i) (iu : i ≤ n) (jp : 1 ≤ j) (ju : j ≤ n) :
    (n.factorial:ℤ) ≤ lap (scaled n) i j := by
  have eq : lap (scaled n) i j=
      ∑ z ∈ range n, ((n.factorial/(z+1):ℕ):ℤ)*lap (tile (z+1)) i j := by
    dsimp only [lap,scaled]; rw [Finset.mul_sum]
    simp only [←Finset.sum_sub_distrib]; apply sum_congr rfl; intro z _; ring
  rw [eq]
  let a := min i j
  have ah : 1 ≤ a := by dsimp [a]; omega
  have an : a ≤ n := by dsimp [a]; omega
  have div : a ∣ n.factorial := Nat.dvd_factorial ah an
  have factor : ((n.factorial/(a):ℕ):ℤ)*(a:ℤ)=(n.factorial:ℤ) := by exact_mod_cast Nat.div_mul_cancel div
  have pos (b : ℕ) : 0 ≤ lap (tile b) i j := by rw [tile_lap b i j ip jp]; dsimp [tent]; split_ifs <;> positivity
  have amount : (a:ℤ) ≤ lap (tile a) i j := by
    rw [tile_lap a i j ip jp]; dsimp [tent,a]; split_ifs <;> omega
  have term := single_le_sum (f:=fun z => ((n.factorial/(z+1):ℕ):ℤ)*lap (tile (z+1)) i j)
      (fun z _ => mul_nonneg (Nat.cast_nonneg _) (pos _))
      (show a-1∈range n from mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ah] at term
  rw [←factor]; exact (mul_le_mul_of_nonneg_left amount (Nat.cast_nonneg _)).trans term

theorem scaled_comparison {n : ℕ} {f : Field} (v : rectK n n 3 f) (i j : ℕ)
    (iu : i ≤ n+1) (ju : j ≤ n+1) : (n.factorial:ℤ)*f (i,j) ≤ 3*scaled n (i,j) := by
  have m := maximum n n (fun p => (n.factorial:ℤ)*f p-3*scaled n p)
    (by intro a b _ _ out; rw [v.1 a b out]; have := scaled_nonneg n (a,b); omega)
    (by intro a b site
        obtain ⟨il,ih,jl,jh⟩ := site
        have low := scaled_lap n a b il ih jl jh
        have high := (v.2 a b ⟨il,ih,jl,jh⟩).2
        have times := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℤ) n.factorial)
        change (n.factorial:ℤ)*lap f a b ≤ (n.factorial:ℤ)*3 at times
        calc
          _ = (n.factorial:ℤ)*lap f a b-3*lap (scaled n) a b := by dsimp only [lap]; ring
          _ ≤ (n.factorial:ℤ)*3-3*(n.factorial:ℤ) := sub_le_sub times (mul_le_mul_of_nonneg_left low (by decide))
          _ = 0 := by ring)
    i j iu ju
  omega

def harmonic (n : ℕ) : ℚ := ∑ z ∈ range n, (1:ℚ)/((z+1:ℕ):ℚ)

theorem corner_upper {n : ℕ} {f : Field} (v : rectK n n 3 f) : (f (1,1):ℚ) ≤ 3*harmonic n := by
  have b := scaled_comparison v 1 1 (by omega) (by omega)
  have at_one : scaled n (1,1)=∑ z ∈ range n, ((n.factorial/(z+1):ℕ):ℤ) := by simp [scaled,tile,tent]
  rw [at_one] at b
  have q : (n.factorial:ℚ)*(f (1,1):ℚ) ≤ 3*∑ z ∈ range n, ((n.factorial/(z+1):ℕ):ℚ) := by
    have raw := (Int.cast_le (R:=ℚ)).mpr b
    push_cast at raw
    exact raw
  have convert' : ∑ z ∈ range n, ((n.factorial/(z+1):ℕ):ℚ)=(n.factorial:ℚ)*harmonic n := by
    dsimp [harmonic]; rw [mul_sum]; apply sum_congr rfl
    intro z hz
    have div := Nat.dvd_factorial (show 0 < z+1 by omega) (show z+1 ≤ n by have := mem_range.mp hz; omega)
    rw [Nat.cast_div div (by positivity : ((z+1:ℕ):ℚ)≠0)]; ring
  rw [convert',show 3*((n.factorial:ℚ)*harmonic n)=n.factorial*(3*harmonic n) by ring] at q
  exact le_of_mul_le_mul_left q (by exact_mod_cast Nat.factorial_pos n)

theorem harmonic_pow (k : ℕ) : harmonic (2^k) ≤ (k:ℚ)+1 := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    let m := 2^k
    have mp : 0 < m := by dsimp [m]; positivity
    have mpos : 0 < (m:ℚ) := by exact_mod_cast mp
    have block : ∑ z ∈ range m, (1:ℚ)/((m+z+1:ℕ):ℚ) ≤ 1 := by
      calc
        _ ≤ ∑ _z ∈ range m, (1:ℚ)/(m:ℚ) := by
          apply sum_le_sum; intro z _; apply one_div_le_one_div_of_le mpos; exact_mod_cast (by omega : m ≤ m+z+1)
        _ = 1 := by simp [ne_of_gt mpos]
    have eq : harmonic (2^(k+1))=harmonic m+∑ z ∈ range m, (1:ℚ)/((m+z+1:ℕ):ℚ) := by
      dsimp only [harmonic]; rw [show 2^(k+1)=m+m by dsimp [m]; rw [pow_succ]; omega,Finset.sum_range_add]
    rw [eq]; change harmonic m ≤ _ at ih
    exact (add_le_add ih block).trans_eq (by push_cast; ring)

theorem harmonic_increasing {m n : ℕ} (le : m ≤ n) : harmonic m ≤ harmonic n := by
  apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
  intros; positivity

/-- On each whole scale from 4^k through 4^(k+1), the greatest admissible
corner lies between k and 6k+9. -/
theorem logarithmic_corner (k n : ℕ) (lower : 4^k ≤ n) (upper : n ≤ 4^(k+1)) :
    ∃ f : Field, rectK n n 3 f ∧ (k:ℤ) ≤ f (1,1) ∧
      ∀ g, rectK n n 3 g → g (1,1) ≤ f (1,1) ∧ f (1,1) ≤ 6*(k:ℤ)+9 := by
  obtain ⟨f,valid,dominates⟩ := greatest_field n n
  obtain ⟨z,zb,zl⟩ := corner_lower k n lower
  have sub {g : Field} (v : rectK n n 3 g) : Sub n n g := ⟨v.1,fun i j p => (v.2 i j p).2⟩
  refine ⟨f,valid,zl.trans (dominates z (sub zb) (1,1)),?_⟩
  intro g ok; refine ⟨dominates g (sub ok) (1,1),?_⟩
  have eq : 4^(k+1)=2^(2*(k+1)) := by rw [pow_mul]; norm_num
  have h := harmonic_increasing (upper.trans (le_of_eq eq))
  have a := harmonic_pow (2*(k+1))
  have fmax := corner_upper valid
  have target : (f (1,1):ℚ) ≤ 6*(k:ℚ)+9 := by push_cast at a; linarith
  exact_mod_cast target

end GridCorner
#print axioms GridCorner.corner_upper
#print axioms GridCorner.logarithmic_corner
