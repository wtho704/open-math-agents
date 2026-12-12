import OMAStatements.S_mo_323251

open OMA.S_mo_323251 Filter Set Asymptotics
open scoped ContDiff Topology

namespace PairingAlongCurve

variable {n : ℕ} {I : Set ℝ} {A : Conn n} {α : Form n} {Y : Along n} {t : ℝ}

private theorem product (A : Conn n) (ha : DifferentiableAt ℝ α t)
    (hy : DifferentiableAt ℝ Y t) :
    HasDerivAt (fun s => α s (Y s)) (dualD A α t (Y t) + α t (D A Y t)) t := by
  have he : dualD A α t (Y t) + α t (D A Y t) =
      deriv α t (Y t) + α t (deriv Y t) := by
    simp only [dualD, D, sub_apply, ContinuousLinearMap.comp_apply, map_add]
    abel
  rw [he]
  exact ha.hasDerivAt.clm_apply hy.hasDerivAt

private theorem step (ho : IsOpen I) (ha : ContDiffOn ℝ ∞ A I)
    (hα : ContDiffOn ℝ ∞ α I) (hy : ContDiffOn ℝ ∞ Y I) (ht : t ∈ I) (k : ℕ) :
    HasDerivAt (pair A k α Y) (pair A (k+1) α Y t) t := by
  induction k generalizing α Y with
  | zero =>
    exact product A ((hα.differentiableOn (by simp)).differentiableAt (ho.mem_nhds ht))
      ((hy.differentiableOn (by simp)).differentiableAt (ho.mem_nhds ht))
  | succ k ih =>
    have hdα : ContDiffOn ℝ ∞ (dualD A α) I :=
      (hα.deriv_of_isOpen ho (by simp)).sub (hα.clm_comp ha)
    have hdy : ContDiffOn ℝ ∞ (D A Y) I :=
      (hy.deriv_of_isOpen ho (by simp)).add (ha.clm_apply hy)
    exact (ih hdα hy).fun_add (ih hα hdy)

private theorem all_orders {c : Along n} {U : Set (E n)} {f : E n → ℝ} {h : ℝ → ℝ}
    (ho : IsOpen I) (hu : IsOpen U) (hm : MapsTo c I U)
    (hc : ContDiffOn ℝ ∞ c I) (hf : ContDiffOn ℝ ∞ f U)
    (hh : EqOn h (f ∘ c) I) (ha : ContDiffOn ℝ ∞ A I) (k : ℕ) :
    EqOn (iteratedDeriv (k+1) h) (pair A k (fderiv ℝ f ∘ c) (deriv c)) I := by
  induction k with
  | zero =>
    intro t ht
    have hd : HasDerivAt (f ∘ c) (fderiv ℝ f (c t) (deriv c t)) t :=
      ((hf.differentiableOn (by simp)).differentiableAt (hu.mem_nhds (hm ht))).hasFDerivAt.comp_hasDerivAt t
        ((hc.differentiableOn (by simp)).differentiableAt (ho.mem_nhds ht)).hasDerivAt
    have he : h =ᶠ[𝓝 t] f ∘ c := Filter.Eventually.mono (ho.mem_nhds ht) fun _ hs => hh hs
    rw [iteratedDeriv_succ, iteratedDeriv_zero, he.deriv_eq]
    exact hd.deriv
  | succ k ih =>
    intro t ht
    have he : iteratedDeriv (k+1) h =ᶠ[𝓝 t] pair A k (fderiv ℝ f ∘ c) (deriv c) :=
      Filter.Eventually.mono (ho.mem_nhds ht) fun _ hs => ih hs
    have hα : ContDiffOn ℝ ∞ (fderiv ℝ f ∘ c) I :=
      (hf.fderiv_of_isOpen hu (by simp)).comp hc hm
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (step ho ha hα (hc.deriv_of_isOpen ho (by simp)) ht k).deriv

end PairingAlongCurve
open PairingAlongCurve

theorem OMA.solution : type_of% @OMA.S_mo_323251.main := by
  intro m n Φ X r hr I c U f h A hu hm hc hf he ha
  have ho : IsOpen I := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hr, hr⟩
  have hj : ∀ k, jet A c f k = iteratedDeriv k h 0 := by
    intro k
    cases k with
    | zero => rw [iteratedDeriv_zero]; exact (he h0).symm
    | succ k => exact (all_orders ho hu hm hc hf he ha k h0).symm
  refine ⟨hj, ?_, ?_⟩
  · intro k
    have hh : ContDiffOn ℝ ∞ h I := (hf.comp hc hm).congr he
    have ht := taylor_isLittleO (n := k) (convex_Ioo (-r) r) h0 (hh.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)))
    have hp : ∀ i : ℕ, iteratedDerivWithin i h I 0 = jet A c f i :=
      fun i => (iteratedDerivWithin_of_isOpen ho h0).trans (hj i).symm
    change (fun x => h x - taylorWithinEval h k I 0 x) =o[𝓝[I] 0] (fun x => (x - 0) ^ k) at ht
    rw [ho.nhdsWithin_eq h0] at ht
    simpa only [taylor_within_apply, hp, sub_zero, smul_eq_mul] using ht
  · intro Y hy
    have hα : ContDiffOn ℝ ∞ (fderiv ℝ f ∘ c) I :=
      (hf.fderiv_of_isOpen hu (by simp)).comp hc hm
    have hd := (product A ((hα.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds h0)) hy).deriv
    change (fderiv ℝ f ∘ c) 0 (D A Y 0) =
      deriv (fun t => (fderiv ℝ f ∘ c) t (Y t)) 0 - _
    rw [hd, add_sub_cancel_left]
