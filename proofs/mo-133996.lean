import OMAStatements.S_mo_133996

/- The symmetric weak pairing and the choice of a compactly supported trial
   function follow the idea of @alecdibble, LTS desk note 1676409.
   Testing against the solutions themselves lets us identify the solution
   for each such trial function using only bounded right-hand sides. -/

open OMA.S_mo_133996 MeasureTheory Filter Set Laplacian
open scoped ContDiff InnerProductSpace Topology

namespace DirichletForcing

variable {n : ℕ} {Ω : Set (E n)} {C f g u w ψ : E n → ℝ} {U W : E n → E n}

lemma bounded_trial (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (ht : Test Ω ψ) : MemLp (L C ψ) ⊤ (volume.restrict Ω) := by
  have hmul : Continuous (C * ψ) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact (hC.continuousOn.continuousAt (hΩ.mem_nhds (ht.2.2 hx))).mul ht.1.continuous.continuousAt
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hx
      have he : C * ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hzero] with y hy
        change ψ y = 0 at hy
        simp [hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr he.symm
  have hcp : HasCompactSupport (C * ψ) := ht.2.1.mul_left
  let s := ht.2.1.toSchwartzMap ht.1
  have hd : MemLp (Δ ψ) ⊤ (volume.restrict Ω) := by
    refine ((Δ s).memLp_top (volume.restrict Ω)).ae_eq ?_
    exact Eventually.of_forall fun x => SchwartzMap.laplacian_apply s x
  exact hd.neg.sub (hmul.memLp_top_of_hasCompactSupport hcp _)

lemma symmetric (hu : Solves Ω C f u U) (hw : Solves Ω C g w W) :
    (∫ x in Ω, f x * w x) = ∫ x in Ω, g x * u x := by
  rw [(hu.2.2.2 _ _ hw.1).2, (hw.2.2.2 _ _ hu.1).2]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  · exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_comm (u x) (w x)])

lemma recover (ht : Test Ω ψ) (hu : Solves Ω C (L C ψ) u U)
    (h : ∀ f : E n → ℝ, MemLp f ⊤ (volume.restrict Ω) → ∃ w W, Solves Ω C f w W) :
    u =ᵐ[volume.restrict Ω] ψ := by
  apply ae_eq_of_integral_contDiff_smul_eq (hu.1.1.locallyIntegrable (by norm_num))
    ht.1.continuous.locallyIntegrable
  intro g hg hc
  obtain ⟨w, W, hw⟩ := h g (hg.continuous.memLp_top_of_hasCompactSupport hc _)
  exact (symmetric hw hu).trans (hw.2.2.1 _ ht).symm

end DirichletForcing

open DirichletForcing

theorem OMA.solution : type_of% @OMA.S_mo_133996.main := by
  intro n _ Ω ho _ hb _ C v hC _ _ V hv hnonzero hall
  obtain ⟨ψ, ht, hne⟩ := hnonzero
  have hf := bounded_trial ho hC ht
  obtain ⟨u, U, hu, hperp⟩ := hall _ hf
  have heu := recover ht hu (by
    intro g hg
    obtain ⟨w, W, hw, _⟩ := hall g hg
    exact ⟨w, W, hw⟩)
  obtain ⟨hi, henergy⟩ := hu.2.2.2 v V hv
  let _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hfv : Integrable (fun x => L C ψ x * v x) (volume.restrict Ω) :=
    (hf.mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)).integrable_mul hv.1
  apply hne
  calc
    _ = ∫ x in Ω, (L C ψ x * v x + C x * (u x * v x)) := by
      apply integral_congr_ae
      filter_upwards [heu] with x hx
      rw [hx, L]
      ring
    _ = 0 := by
      rw [integral_add hfv hi, henergy, hperp]
      ring
