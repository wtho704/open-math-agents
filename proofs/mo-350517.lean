import OMAStatements.S_mo_350517

open OMA.S_mo_350517

namespace FibreCorrection

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {A : Forms E} {B : Forms F}

/-- Extend a closed difference, not the desired primitive itself. -/
private theorem lift (P : Pullbacks A B) {k : ℤ} {ω u : E} (hu : u ∈ degree A k)
    (du : A.d u = ω) (β : F) (hb : β ∈ degree B k) (db : B.d β = P.restrict ω) :
    ∃ η ∈ degree A k, A.d η = ω ∧ P.restrict η = β := by
  have hz : B.d (β - P.restrict u) = 0 := by
    rw [map_sub, db, P.restrictD, du, sub_self]
  have hd := (degree B k).sub_mem hb (P.restrictDegree k u hu)
  refine ⟨u + P.extend (β - P.restrict u),
    (degree A k).add_mem hu (P.extendDegree _ _ hd), ?_, ?_⟩
  · rw [map_add, du, P.extendD, hz, map_zero, add_zero]
  · rw [map_add, P.sectionLaw, add_sub_cancel]

private theorem place {k p : ℤ} {β : F} (h : β ∈ B.piece p (k - p)) :
    β ∈ degree B k ∧ β ∈ filtration B p k := by
  have hd : B.piece p (k - p) ≤ degree B k :=
    le_iSup (fun i : ℤ => B.piece i (k - i)) p
  have hf : B.piece p (k - p) ≤ filtration B p k := by
    unfold filtration
    exact le_iSup_of_le p (le_iSup_of_le (le_refl p) le_rfl)
  exact ⟨hd h, hf h⟩

end FibreCorrection

open FibreCorrection

theorem OMA.solution : type_of% @OMA.S_mo_350517.main := by
  intro E F _ _ _ _ A B P hdd p q ω hw k
  rintro ⟨u,hu,du⟩
  have liftAll := FibreCorrection.lift P hu du
  refine ⟨?_, liftAll⟩
  have hex : ∃ v, B.d v = P.restrict ω := ⟨P.restrict u, by rw [P.restrictD, du]⟩
  obtain ⟨σ,hσ,hb⟩ := hdd p q _ (P.pure _ _ _ hw) hex
  have ht := B.holType _ _ _ hσ
  rw [sub_add_cancel, show (q : ℤ) - 1 = k - (p : ℤ) by dsimp [k]; omega] at ht
  obtain ⟨hd,hf⟩ := place (B := B) (p := (p : ℤ)) (k := k) ht
  have dβ : B.d (B.hol σ) = P.restrict ω := by
    rw [Forms.d, LinearMap.add_apply, B.holSq, zero_add, hb]
  obtain ⟨η,hη,dη,he⟩ := liftAll _ hd dβ
  exact ⟨η,hη,dη,he.symm ▸ hf⟩
