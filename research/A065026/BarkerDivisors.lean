import BarkerOriginal

namespace Barker065026
open Finset OMA.R_oeis_a065026_R1

def dividingIndices (f : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => 0 < i ∧ f n%f i=0
def divisorProduct (f : ℕ → ℕ) (n : ℕ) := ∏ i∈dividingIndices f n,f i

theorem divisor_product_excludes (n : ℕ) (h : divisorProduct b n<b n) :
    ∀ T ⊆ past n,(∏ v∈T,v)≠b n := by
  intro T ht eq
  let U := dividingIndices b n
  have sub : T ⊆ U.image b := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (ht hv)
    have div : b i ∣ b n := eq ▸ Finset.dvd_prod_of_mem id hv
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hi).2,(mem_Ico.mp hi).1,Nat.mod_eq_zero_of_dvd div⟩,rfl⟩
  have le : (∏ v∈T,v) ≤ ∏ v∈U.image b,v := Finset.prod_le_prod_of_subset_of_one_le' sub (by
    intro v hv _
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (show 1 ≤ i from (mem_filter.mp hi).2.1).trans strict_b.le_apply)
  rw [Finset.prod_image (fun _ _ _ _ h => strict_b.injective h),eq] at le
  exact (not_lt_of_ge le) h

theorem divisor_congr (f : ℕ → ℕ) (n : ℕ) (same : ∀ i ≤ n,f i=b i) :
    divisorProduct f n=divisorProduct b n := by
  have ix : dividingIndices f n=dividingIndices b n := by
    ext i; simp only [dividingIndices,mem_filter,mem_range]
    by_cases hi : i<n
    · rw [same i hi.le,same n le_rfl]
    · simp [hi]
  unfold divisorProduct; rw [ix]
  exact prod_congr rfl (fun i hi => same i (mem_range.mp (mem_filter.mp hi).1).le)

def stepTest (f : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (f n+2*f (n-6)=2*f (n-2)+4*f (n-4))

theorem table_induction (f : ℕ → ℕ) (N : ℕ) (initial : ∀ i ≤ 22,f i=b i)
    (r : ∀ i, 23 ≤ i → i ≤ N → stepTest f i=true) : ∀ i ≤ N,f i=b i := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn; by_cases isSmall : n ≤ 22
    · exact initial n isSmall
    · have eqt := of_decide_eq_true (r n (by omega) hn)
      change f n+2*f (n-6)=2*f (n-2)+4*f (n-4) at eqt
      rw [ih (n-6) (by omega) (by omega),ih (n-2) (by omega) (by omega),ih (n-4) (by omega) (by omega)] at eqt
      have br := predicted_recurrence n (by omega)
      omega

end Barker065026
