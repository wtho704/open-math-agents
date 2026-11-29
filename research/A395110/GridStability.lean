import GridOscillation

/-! An actual bijection when one more column is inserted into a sufficiently long strip. -/
namespace GridProfile
open OMA.S_oeis_a395110 Finset

theorem budget_cubic (h : ℕ) : 2*((budget h:ℕ):ℤ) ≤ (h+2:ℤ)*((h/2:ℕ):ℤ)*(((h/2:ℕ):ℤ)+1) := by
  let m : ℤ := (h/2:ℕ)
  have term (i : ℕ) : 2*(((ridge h i).toNat:ℕ):ℤ) ≤ m*(m+1) := by
    have r := ridge_max h i
    have nz : 0 ≤ ridge h i := allrow_nonneg (h/2) (depth h i)
    have t := ridge_mid h
    rw [Int.toNat_of_nonneg nz]; dsimp only [m]; omega
  dsimp only [budget]; push_cast
  rw [Finset.mul_sum]
  calc ∑ i ∈ range (h+2), 2*((ridge h i).toNat:ℤ) ≤ ∑ _i ∈ range (h+2), m*(m+1) :=
         sum_le_sum (fun i _ => term i)
       _ = _ := by simp [m]; ring

def repeatColumn (c : ℕ) (f : ℕ × ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  f (p.1,if p.2 ≤ c then p.2 else p.2-1)

def omitColumn (c : ℕ) (f : ℕ × ℕ → ℤ) (p : ℕ × ℕ) : ℤ :=
  f (p.1,if p.2 < c then p.2 else p.2+1)

theorem repeat_valid {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f) (c : ℕ)
    (cl : 1 ≤ c) (cw : c < w) (eq : ∀ i, f (i,c-1)=f (i,c) ∧ f (i,c)=f (i,c+1)) :
    rectvalid h (w+1) (repeatColumn c f) := by
  let phi (j : ℕ) := if j≤c then j else j-1
  have dom (j : ℕ) : (1 ≤ phi j ∧ phi j ≤ w) ↔ (1 ≤ j ∧ j ≤ w+1) := by dsimp [phi]; split <;> omega
  refine ⟨?_,?_⟩
  · intro i j no; apply v.1; dsimp [inside] at *; have := dom j
    change ¬(1 ≤ i ∧ i ≤ h ∧ 1 ≤ phi j ∧ phi j ≤ w); tauto
  · intro i j ⟨il,iu,jl,ju⟩
    have oj := (dom j).mpr ⟨jl,ju⟩
    have b := v.2 i (phi j) ⟨il,iu,oj.1,oj.2⟩
    have left : f (i,phi (j-1))=f (i,phi j-1) := by
      by_cases event : j=c+1
      · subst j; simpa [phi] using (eq i).1.symm
      · have e : phi (j-1)=phi j-1 := by dsimp [phi]; split_ifs <;> omega
        rw [e]
    have right : f (i,phi (j+1))=f (i,phi j+1) := by
      by_cases event : j=c
      · subst j; simpa [phi] using (eq i).2
      · have e : phi (j+1)=phi j+1 := by dsimp [phi]; split_ifs <;> omega
        rw [e]
    change 0 ≤ 4*f (i,phi j)-f (i-1,phi j)-f (i+1,phi j)-f (i,phi (j-1))-f (i,phi (j+1)) ∧
      4*f (i,phi j)-f (i-1,phi j)-f (i+1,phi j)-f (i,phi (j-1))-f (i,phi (j+1)) ≤ 2
    rw [left,right]; exact b

theorem omit_valid {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h (w+1) f) (c : ℕ)
    (cl : 1 ≤ c) (cw : c ≤ w) (eq : ∀ i, f (i,c-1)=f (i,c) ∧ f (i,c)=f (i,c+1)) :
    rectvalid h w (omitColumn c f) := by
  let phi (j : ℕ) := if j<c then j else j+1
  have dom (j : ℕ) : (1 ≤ phi j ∧ phi j ≤ w+1) ↔ (1 ≤ j ∧ j ≤ w) := by dsimp [phi]; split <;> omega
  refine ⟨?_,?_⟩
  · intro i j no; apply v.1; dsimp [inside] at *; have := dom j
    change ¬(1 ≤ i ∧ i ≤ h ∧ 1 ≤ phi j ∧ phi j ≤ w+1); tauto
  · intro i j ⟨il,iu,jl,ju⟩
    have oj := (dom j).mpr ⟨jl,ju⟩
    have b := v.2 i (phi j) ⟨il,iu,oj.1,oj.2⟩
    have left : f (i,phi (j-1))=f (i,phi j-1) := by
      by_cases event : j=c
      · subst j
        simpa [phi,show c-1 < c by omega] using (eq i).1
      · have e : phi (j-1)=phi j-1 := by dsimp [phi]; split_ifs <;> omega
        rw [e]
    have right : f (i,phi (j+1))=f (i,phi j+1) := by
      by_cases event : j+1=c
      · subst c; simpa [phi] using (eq i).2.symm
      · have e : phi (j+1)=phi j+1 := by dsimp [phi]; split_ifs <;> omega
        rw [e]
    change 0 ≤ 4*f (i,phi j)-f (i-1,phi j)-f (i+1,phi j)-f (i,phi (j-1))-f (i,phi (j+1)) ∧
      4*f (i,phi j)-f (i-1,phi j)-f (i+1,phi j)-f (i,phi (j-1))-f (i,phi (j+1)) ≤ 2
    rw [left,right]; exact b

noncomputable def column_equiv_at (h w cutoff : ℕ) (wide : 2*cutoff+3 ≤ w)
    (same : ∀ {W : ℕ} {f : ℕ × ℕ → ℤ}, rectvalid h W f →
      ∀ j, cutoff ≤ j → j+cutoff+1 ≤ W → ∀ i, f (i,j)=f (i,j+1)) :
    {f : ℕ × ℕ → ℤ // rectvalid h w f} ≃ {f : ℕ × ℕ → ℤ // rectvalid h (w+1) f} := by
  let c := cutoff+1
  have middle {W : ℕ} (size : 2*cutoff+3 ≤ W) {f : ℕ × ℕ → ℤ} (v : rectvalid h W f) (i : ℕ) :
      f (i,c-1)=f (i,c) ∧ f (i,c)=f (i,c+1) := by
    constructor
    · simpa [c] using same v (cutoff) le_rfl (by omega) i
    · exact same v c (by dsimp [c]; omega) (by dsimp [c]; omega) i
  refine ⟨fun f => ⟨repeatColumn c f.val,repeat_valid f.property c (by dsimp [c]; omega)
    (by dsimp [c]; omega) (middle wide f.property)⟩,
    fun f => ⟨omitColumn c f.val,omit_valid f.property c (by dsimp [c]; omega)
    (by dsimp [c]; omega) (middle (by omega) f.property)⟩,?_,?_⟩
  · intro f; apply Subtype.ext; funext ⟨i,j⟩
    dsimp only [repeatColumn,omitColumn]
    split_ifs <;> first | rfl | simp only [Nat.add_sub_cancel,Nat.sub_add_cancel (show 1 ≤ j by omega)] | (congr 2 <;> omega)
  · intro f; apply Subtype.ext; funext ⟨i,j⟩
    dsimp only [repeatColumn,omitColumn]
    by_cases e : j=c
    · subst j; simp only [le_refl,if_true,lt_self_iff_false,if_false]
      exact (middle (by omega) f.property i).2.symm
    · split_ifs <;> first | rfl | simp only [Nat.add_sub_cancel,Nat.sub_add_cancel (show 1 ≤ j by omega)] | (congr 2 <;> omega)

noncomputable def longer_equiv (h w : ℕ) (wide : 2*budget h+3 ≤ w) :
    {f : ℕ × ℕ → ℤ // rectvalid h w f} ≃ {f : ℕ × ℕ → ℤ // rectvalid h (w+1) f} :=
  column_equiv_at h w (budget h) wide (fun v => middle_columns_equal v)

theorem stabilized_count (h w : ℕ) (wide : 2*budget h+3 ≤ w) :
    Nat.card {f : ℕ × ℕ → ℤ // rectvalid h w f} =
    Nat.card {f : ℕ × ℕ → ℤ // rectvalid h (2*budget h+3) f} := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases eq : w+1=2*budget h+3
    · rw [eq]
    · have wide' : 2*budget h+3 ≤ w := by omega
      exact (Nat.card_congr (longer_equiv h w wide')).symm.trans (ih wide')

end GridProfile
#print axioms GridProfile.longer_equiv
#print axioms GridProfile.stabilized_count
