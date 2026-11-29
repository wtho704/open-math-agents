import GridBox
import GridSpectrum

/-! Horizontal oscillation disappears a polynomial distance from the two ends. -/
namespace GridProfile
open OMA.S_oeis_a395110 Finset

/-- The column window runs from a to a+d+1, inclusive. -/
noncomputable def peak (f : ℕ × ℕ → ℤ) (a d i : ℕ) :=
  rowMax d (fun p => f (p.1,a+p.2)) i

theorem below_peak (f : ℕ × ℕ → ℤ) (a d i j : ℕ) (jl : a ≤ j) (ju : j ≤ a+d+1) :
    f (i,j) ≤ peak f a d i := by
  have h := le_rowMax (w:=d) (fun p => f (p.1,a+p.2)) i (j:=j-a) (by omega)
  simpa only [peak,Nat.add_sub_of_le jl] using h

theorem hit_peak (f : ℕ × ℕ → ℤ) (a d i : ℕ) :
    ∃ j, (a ≤ j ∧ j ≤ a+d+1) ∧ f (i,j)=peak f a d i := by
  obtain ⟨k,ku,eq⟩ := row_realized d (fun p => f (p.1,a+p.2)) i
  exact ⟨a+k,⟨by omega,by omega⟩,eq⟩

theorem peak_widen (f : ℕ × ℕ → ℤ) (a d i : ℕ) : peak f (a+1) d i ≤ peak f a (d+2) i := by
  obtain ⟨j,⟨jl,ju⟩,eq⟩ := hit_peak f (a+1) d i
  rw [←eq]; exact below_peak _ _ _ _ _ (by omega) (by omega)

noncomputable def osc (f : ℕ × ℕ → ℤ) (a d i : ℕ) := peak f a d i + peak (-f) a d i
noncomputable def energy (h : ℕ) (f : ℕ × ℕ → ℤ) (a d : ℕ) := ∑ i ∈ range (h+2), osc f a d i

theorem osc_nonneg (f : ℕ × ℕ → ℤ) (a d i : ℕ) : 0 ≤ osc f a d i := by
  have h := below_peak f a d i a le_rfl (by omega)
  have l := below_peak (-f) a d i a le_rfl (by omega)
  simp only [Pi.neg_apply] at l
  dsimp [osc]; omega

theorem osc_widen (f : ℕ × ℕ → ℤ) (a d i : ℕ) : osc f (a+1) d i ≤ osc f a (d+2) i :=
  add_le_add (peak_widen ..) (peak_widen ..)

theorem peak_drop (f : ℕ × ℕ → ℤ) (K : ℤ) (a d i : ℕ)
    (upper : ∀ j, a+1 ≤ j → j ≤ a+1+d+1 → lap f i j ≤ K)
    (same : peak f (a+1) d i=peak f a (d+2) i)
    (miss : ∃ j, (a+1 ≤ j ∧ j ≤ a+1+d+1) ∧ f (i,j)<peak f (a+1) d i) :
    2*peak f a (d+2) i-peak f a (d+2) (i-1)-peak f a (d+2) (i+1) ≤ K-1 := by
  let M := peak f a (d+2)
  by_contra! bad
  have flat (j : ℕ) (jl : a+1 ≤ j) (ju : j ≤ a+1+d+1) (eq : f (i,j)=M i) :
      f (i,j-1)=M i ∧ f (i,j+1)=M i := by
    have x := below_peak f a (d+2) (i-1) j (by omega) (by omega)
    have y := below_peak f a (d+2) (i+1) j (by omega) (by omega)
    have l := below_peak f a (d+2) i (j-1) (by omega) (by omega)
    have r := below_peak f a (d+2) i (j+1) (by omega) (by omega)
    have b := upper j jl ju; dsimp only [M] at eq ⊢; unfold lap at b; omega
  have walk (j : ℕ) (jl : a+1 ≤ j) (ju : j ≤ a+1+d+1) : f (i,j)=M i ↔ f (i,a+1)=M i :=
    walk_iff (a+1) (a+1+d+1) _ (by
      intro k kl ku; constructor
      · intro e; simpa using (flat (k+1) (by omega) (by omega) e).1
      · intro e; exact (flat k kl (by omega) e).2) j jl ju
  obtain ⟨k,⟨kl,ku⟩,eq⟩ := hit_peak f (a+1) d i
  obtain ⟨j,⟨jl,ju⟩,lt⟩ := miss
  have val := (walk j jl ju).mpr ((walk k kl ku).mp (eq.trans same))
  dsimp only [M] at val; omega

theorem peak_miss {f : ℕ × ℕ → ℤ} {a d i : ℕ} (non : 0 < osc f a d i) :
    ∃ j, (a ≤ j ∧ j ≤ a+d+1) ∧ f (i,j) < peak f a d i := by
  obtain ⟨j,jb,eq⟩ := hit_peak (-f) a d i
  refine ⟨j,jb,?_⟩
  dsimp only [osc] at non; simp only [Pi.neg_apply] at eq; omega

/-- Dirichlet sides and interior Laplacian bounds; the two ends are unrestricted. -/
def slab (h w : ℕ) (f : ℕ × ℕ → ℤ) :=
  (∀ i j, i=0 ∨ i=h+1 → f (i,j)=0) ∧
  (∀ i j, inside h w i j → 0 ≤ lap f i j ∧ lap f i j ≤ 2)

theorem slab_of_rect {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f) : slab h w f :=
  ⟨fun i j hi => v.1 i j (by dsimp [inside]; omega),v.2⟩

theorem osc_edge {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : slab h w f) (a d i : ℕ)
    (edge : i=0 ∨ i=h+1) : osc f a d i=0 := by
  have z (j : ℕ) : f (i,j)=0 := v.1 i j edge
  obtain ⟨s,_,sH⟩ := hit_peak f a d i
  obtain ⟨t,_,tH⟩ := hit_peak (-f) a d i
  simp only [Pi.neg_apply,z] at sH tH
  dsimp only [osc]; omega

theorem energy_drop {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : slab h w f) (a d : ℕ)
    (right : a+d+2 ≤ w) (pos : 0 < energy h f (a+1) d) :
    energy h f (a+1) d < energy h f a (d+2) := by
  classical
  by_contra! bad
  have all_eq (i : ℕ) (ih : i ≤ h+1) : osc f (a+1) d i=osc f a (d+2) i := by
    let gains (i : ℕ) := osc f a (d+2) i-osc f (a+1) d i
    have gn (j : ℕ) : 0 ≤ gains j := sub_nonneg.mpr (osc_widen ..)
    have term := Finset.single_le_sum (f:=gains) (fun j _ => gn j)
      (show i∈range (h+2) from mem_range.mpr (by omega))
    dsimp only [gains] at term
    rw [Finset.sum_sub_distrib] at term
    change osc f a (d+2) i-osc f (a+1) d i ≤ energy h f a (d+2)-energy h f (a+1) d at term
    have := osc_widen f a d i; omega
  let S := osc f a (d+2)
  have convex (i : ℕ) (il : 1 ≤ i) (iu : i ≤ h) : 2*S i-S (i-1)-S (i+1) ≤ 0 := by
    have eq := all_eq i (by omega)
    have u := peak_widen f a d i; have l := peak_widen (-f) a d i
    by_cases zero : osc f (a+1) d i=0
    · have sL := osc_nonneg f a (d+2) (i-1); have sR := osc_nonneg f a (d+2) (i+1)
      dsimp only [S]; omega
    have nz := osc_nonneg f (a+1) d i
    have positive : 0 < osc f (a+1) d i := by omega
    have negpos : 0 < osc (-f) (a+1) d i := by simpa [osc,add_comm] using positive
    dsimp only [osc] at eq
    have up := peak_drop f 2 a d i (fun j jl ju => (v.2 i j ⟨il,iu,by omega,by omega⟩).2)
      (by omega) (peak_miss positive)
    have lo := peak_drop (-f) 0 a d i (by
      intro j jl ju; have b := (v.2 i j ⟨il,iu,by omega,by omega⟩).1
      dsimp [lap] at b ⊢; omega) (by omega) (peak_miss negpos)
    dsimp only [S,osc]; omega
  have non := single_exception h 0 S (osc_edge v a (d+2) 0 (Or.inl rfl)) (osc_edge v a (d+2) (h+1) (Or.inr rfl))
    (fun i il iu => by have q := convex i il iu; split <;> omega)
  have false_energy : energy h f (a+1) d ≤ 0 := Finset.sum_nonpos (by
    intro i hi; have qi := mem_range.mp hi
    rw [all_eq i (by omega)]; exact non i (by omega))
  omega

noncomputable def budget (h : ℕ) : ℕ := ∑ i ∈ range (h+2), (ridge h i).toNat

theorem energy_bound {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f) (a d : ℕ)
    (last : a+d+1 ≤ w+1) : energy h f a d ≤ (budget h:ℤ) := by
  dsimp only [energy,budget]; push_cast
  apply Finset.sum_le_sum
  intro i hi; have iH := mem_range.mp hi
  obtain ⟨j,⟨jl,ju⟩,eq⟩ := hit_peak f a d i
  obtain ⟨k,⟨kl,ku⟩,en⟩ := hit_peak (-f) a d i
  have b := sharp_row_bound v i j (by omega) (by omega)
  have n := everywhere_nonnegative v i k
  simp only [Pi.neg_apply] at en; dsimp only [osc]; omega

theorem pay_for_difference {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : slab h w f) (a k i : ℕ)
    (ih : i ≤ h+1) (last : a+2*k+1 ≤ w)
    (diff : f (i,a+k)≠f (i,a+k+1)) : (k:ℤ) < energy h f a (2*k) := by
  induction k generalizing a with
  | zero =>
    have p : 0 < osc f a 0 i := by
      have a₁ := below_peak f a 0 i a le_rfl (by omega)
      have a₂ := below_peak f a 0 i (a+1) (by omega) (by omega)
      have b₁ := below_peak (-f) a 0 i a le_rfl (by omega)
      have b₂ := below_peak (-f) a 0 i (a+1) (by omega) (by omega)
      simp only [Pi.neg_apply] at b₁ b₂
      simp at diff; dsimp only [osc]; omega
    have term := Finset.single_le_sum (f:=osc f a 0) (fun j _ => osc_nonneg f a 0 j)
      (show i∈range (h+2) from mem_range.mpr (by omega))
    change 0 < ∑ j ∈ range (h+2), osc f a 0 j
    omega
  | succ k ind =>
    have step := ind (a+1) (by omega) (by simpa only [show a+1+k=a+(k+1) by omega] using diff)
    have inc := energy_drop v a (2*k) (by omega) (by have := Nat.cast_nonneg (α:=ℤ) k; omega)
    rw [show 2*(k+1)=2*k+2 by omega]; push_cast; omega

theorem middle_columns_equal {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (j : ℕ) (jl : budget h ≤ j) (ju : j+budget h+1 ≤ w) (i : ℕ) : f (i,j)=f (i,j+1) := by
  by_contra diff
  have ih : i ≤ h+1 := by
    by_contra! bad
    rw [v.1 i j (by dsimp [inside]; omega),v.1 i (j+1) (by dsimp [inside]; omega)] at diff
    exact diff rfl
  have p := pay_for_difference (slab_of_rect v) (j-budget h) (budget h) i ih (by omega) (by simpa [Nat.sub_add_cancel jl] using diff)
  have b := energy_bound v (j-budget h) (2*budget h) (by omega)
  omega

end GridProfile
#print axioms GridProfile.energy_drop
#print axioms GridProfile.middle_columns_equal
