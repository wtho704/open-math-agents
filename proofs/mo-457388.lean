import OMAStatements.S_mo_457388
open OMA.S_mo_457388 MeasureTheory TemperedDistribution
open scoped SchwartzMap

private lemma weakLimit {d : ℕ} {D A : Test d → Test d} (h : Transpose D A) (s : ℝ)
    {z : Coord d × Coord d} (hz : z ∈ closure (Core D s)) : Weak A (rep s z.1) (rep s z.2) := by
  intro ψ
  let eval := fun φ : Test d => PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ.val
  have h₁ : Continuous (fun z : Coord d × Coord d => rep s z.2 ψ.val) :=
    (eval ψ).continuous.comp ((rep s).continuous.comp continuous_snd)
  have h₂ : Continuous (fun z : Coord d × Coord d => rep s z.1 (A ψ).val) :=
    (eval (A ψ)).continuous.comp ((rep s).continuous.comp continuous_fst)
  have sub : Core D s ⊆ {z : Coord d × Coord d | rep s z.2 ψ.val = rep s z.1 (A ψ).val} := by
    rintro w ⟨φ, hφ, hD⟩
    change rep s w.2 ψ.val = rep s w.1 (A ψ).val
    rw [hφ, hD]
    exact h φ ψ
  exact closure_minimal sub (isClosed_eq h₁ h₂) hz
theorem OMA.solution : type_of% @OMA.S_mo_457388.main := by
  intro d s
  constructor
  · intro u
    unfold MemSobolev
    apply exists_congr
    intro F
    exact (besselPotential_neg_apply_eq_iff s (F : DistSpace d) u).symm
  · intro D A h z hz
    have hw := weakLimit h s hz
    exact ⟨hw, fun reg => reg _ _ hw⟩
