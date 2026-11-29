import GridRidge
import GridRect

/-! The exact attainable height spectrum on the central cross-section. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem ridge_formula (h i : ℕ) : ridge h i =
    ∑ j : Fin (h/2), ((min (depth h i) (j.val+1):ℕ):ℤ) := by
  simp [ridge,row_sum]

theorem rectangle_spectrum {h w : ℕ} (hw : h ≤ w) (i : ℕ) (ih : i ≤ h+1) (k : ℤ) :
    (∃ f, rectvalid h w f ∧ f (i,w/2)=k) ↔ 0 ≤ k ∧ k ≤ ridge h i := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨(rect_bounds hf i (w/2) ih (by omega)).1,sharp_row_bound hf i (w/2) ih (by omega)⟩
  · rintro ⟨non,hi⟩
    obtain ⟨b,hb⟩ := fills_interval (min h w/2) (depth h i) k non
      (by rw [min_eq_left hw]; exact hi)
    exact ⟨rectMake h w b,rectMake_valid ..,(middle_row hw b i).trans hb⟩

theorem ridge_mid (h : ℕ) : 2*ridge h (h/2)=((h/2:ℕ):ℤ)*(((h/2:ℕ):ℤ)+1) := by
  have dd : depth h (h/2)=h/2 := by dsimp [depth]; omega
  have tri (m : ℕ) : 2*(∑ j : Fin m, ((j.val+1:ℕ):ℤ)) = (m:ℤ)*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add_one]
      simp only [Nat.cast_add_one] at ih
      nlinarith
  rw [ridge_formula,dd]
  have e (j : Fin (h/2)) : min (h/2) (j.val+1) = j.val+1 := min_eq_right j.isLt
  simpa only [e] using tri (h/2)

theorem rectangle_center_spectrum {h w : ℕ} (hw : h ≤ w) (k : ℤ) :
    (∃ f, rectvalid h w f ∧ f (h/2,w/2)=k) ↔ 0 ≤ k ∧ 2*k ≤ ((h/2:ℕ):ℤ)*(((h/2:ℕ):ℤ)+1) := by
  rw [rectangle_spectrum hw _ (by omega),←ridge_mid]
  omega

theorem ridge_max (h i : ℕ) : ridge h i ≤ ridge h (h/2) := by
  have dd : depth h (h/2)=h/2 := by dsimp [depth]; omega
  simp only [ridge_formula,dd]
  apply Finset.sum_le_sum
  intro j _
  exact_mod_cast (min_le_min_right (j.val+1) (show depth h i ≤ h/2 from min_le_left ..))

theorem global_height {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (i j : ℕ) (ih : i ≤ h+1) (jh : j ≤ w+1) :
    2*f (i,j) ≤ ((h/2:ℕ):ℤ)*(((h/2:ℕ):ℤ)+1) := by
  have b := (sharp_row_bound v i j ih jh).trans (ridge_max h i)
  rw [←ridge_mid]; omega

end GridProfile
#print axioms GridProfile.rectangle_spectrum
#print axioms GridProfile.rectangle_center_spectrum
#print axioms GridProfile.global_height
