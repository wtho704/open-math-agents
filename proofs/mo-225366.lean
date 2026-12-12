import OMAStatements.S_mo_225366

open OMA.S_mo_225366 Filter Set Topology

namespace FlowEquation

variable {M : Type} {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] {F : Motion V}

/-- Translate the derivative at zero along the flow. The law is used
only for small extra times at an admissible initial time. -/
private theorem shift (h : LocalLaw F) (f : Pair V → ℝ)
    (hf : ∀ Q, DifferentiableAt ℝ (fun r => f (move F Q r)) 0)
    (P : Pair V) (t : ℝ) (ht : t ∈ F.times P.point) :
    HasDerivAt (fun r => f (move F P r)) (drag F f (move F P t)) t := by
  have hd : HasDerivAt (fun r => f (move F (move F P t) r))
      (drag F f (move F P t)) (t - t) := by
    rw [sub_self]
    exact (hf _).hasDerivAt
  have hl : Tendsto (fun r => r - t) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r - t) := by fun_prop
    simpa only [sub_self] using hc.tendsto t
  apply (hd.comp_sub_const t t).congr_of_eventuallyEq
  filter_upwards [hl.eventually (h.iterate P t ht)] with r hr
  rw [hr, show t + (r - t) = r by ring]

private theorem velocity (h : LocalLaw F) (P : Pair V) {t : ℝ} (ht : t ∈ F.times P.point) :
    HasDerivAt (pairing F P) (drag F metric (move F P t)) t :=
  shift h metric h.first P t ht

private theorem acceleration (h : LocalLaw F) (P : Pair V) (t : ℝ) (ht : t ∈ F.times P.point) :
    HasDerivAt (deriv (pairing F P)) (drag F (drag F metric) (move F P t)) t := by
  apply (shift h (drag F metric) h.second P t ht).congr_of_eventuallyEq
  filter_upwards [(h.openTimes P.point).mem_nhds ht] with r hr
  exact (velocity h P hr).deriv

private theorem along (h : LocalLaw F) (ρ : M → ℝ) :
    twiceConformal F ρ ↔ ∀ P t, t ∈ F.times P.point →
      HasDerivAt (deriv (pairing F P)) (ρ (F.base P.point t) * pairing F P t) t := by
  constructor
  · intro hc P t ht
    exact (acceleration h P t ht).congr_deriv (hc (move F P t))
  · intro he P
    have hz := (acceleration h P 0 (h.start _)).unique (he P 0 (h.start _))
    change drag F (drag F metric) (move F P 0) =
      ρ (move F P 0).point * metric (move F P 0) at hz
    rwa [h.identity] at hz

private theorem preserved (h : LocalLaw F) {ρ : M → ℝ} (hc : twiceConformal F ρ)
    (P Q : Pair V) (hpq : P.point = Q.point) (t : ℝ) (ht : t ∈ F.times P.point) :
    area (pairing F P) (pairing F Q) t = area (pairing F P) (pairing F Q) 0 := by
  have law := (along h ρ).mp hc
  have hd (s : ℝ) (hs : s ∈ F.times P.point) :
      HasDerivAt (area (pairing F P) (pairing F Q)) 0 s := by
    have hq : s ∈ F.times Q.point := hpq ▸ hs
    have hP := (velocity h P hs).differentiableAt.hasDerivAt
    have hQ := (velocity h Q hq).differentiableAt.hasDerivAt
    apply ((hP.mul (law Q s hq)).sub ((law P s hs).mul hQ)).congr_deriv
    rw [hpq]
    ring
  exact (h.openTimes P.point).is_const_of_deriv_eq_zero (h.interval P.point)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht (h.start _)

end FlowEquation

open FlowEquation

theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro M V _ _ F h
  exact ⟨acceleration h, fun ρ => ⟨along h ρ, fun hc => preserved h hc⟩⟩
