import OMAStatements.S_mo_302796

open OMA.S_mo_302796 Set Filter Topology Module
open scoped RealInnerProductSpace

namespace CotangentCollar

variable {m : ℕ}

private theorem chart (m : ℕ) : BoundaryChart m := by
  refine ⟨?_, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · let r : Phase m → ℝ := fun x => x.1.2
    have hop : IsOpenMap r := isOpenMap_snd.comp isOpenMap_fst
    have hc : Continuous r := continuous_snd.comp continuous_fst
    change frontier (r ⁻¹' Iic 0) = _
    rw [← hop.preimage_frontier_eq_frontier_preimage hc, frontier_Iic]
    ext ⟨⟨q,t⟩,p⟩
    change t = 0 ↔ _
    constructor
    · rintro rfl
      exact ⟨(q, p), rfl⟩
    · rintro ⟨v, h⟩
      exact (congrArg r h).symm
  · intro x v
    simp [includeJet, tautological, liouville, metric]
  · intro F x A hd hin hb hsurj
    have hm : IsLocalMax (fun y => (F y).1.2) x := by
      filter_upwards [hin] with y hy
      exact (show (F y).1.2 ≤ 0 from hy).trans hb.ge
    have hz := hm.hasFDerivAt_eq_zero hd.fst.snd
    obtain ⟨v,hv⟩ := hsurj (nu m, 0)
    have he := DFunLike.congr_fun hz v
    change (A v).1.2 = 0 at he
    norm_num [hv, nu] at he

private theorem normals (m : ℕ) : BoundaryNormal m := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    constructor
    · intro h
      refine ⟨L (nu m, 0), fun w => ?_⟩
      have hd : w = includeJet (projectJet w) + conormal w • (nu m, (0 : Base m)) := by
        ext <;> simp [includeJet, projectJet, conormal, nu]
      calc
        L w = L (includeJet (projectJet w) + conormal w • (nu m, (0 : Base m))) :=
          congrArg L hd
        _ = _ := by rw [map_add, h, zero_add, map_smul, smul_eq_mul, mul_comm]
    · rintro ⟨c,h⟩ v
      rw [h]
      simp [includeJet, conormal]
  · intro w
    simp [sasaki, metric, conormal, nu]
  · rintro ⟨u,r⟩
    constructor
    · intro h
      have hu := h (0,u,0)
      have hr := h (0,0,1)
      simp [includeJet, sasaki, metric, nu] at hu hr
      exact Prod.ext hu hr
    · rintro h v
      rw [h]
      simp [includeJet, sasaki, metric, nu]

private theorem kernel (v : Jet m) :
    (∀ w, dLiouville v w = 0) ↔ v.1 = 0 ∧ v.2.1 = 0 := by
  constructor
  · intro h
    have hq := h (0,v.1,0)
    have hp := h (v.2.1,0,0)
    simp [dLiouville] at hq hp
    exact ⟨hq,hp⟩
  · rintro ⟨hu,hv⟩ w
    simp [dLiouville, hu, hv]

private theorem forms (m : ℕ) : JetForms m := by
  refine ⟨kernel, fun x => ⟨?_, ?_⟩⟩
  · intro h
    have h' := h (0,0,1) (by simp [liouville]) ((kernel _).2 ⟨rfl,rfl⟩)
    have := congrArg (fun v : Jet m => v.2.2) h'
    norm_num at this
  · rintro ⟨q,p,a⟩ ha hd
    obtain ⟨hq,hp⟩ := (kernel (q,p,a)).1 (fun w => neg_eq_zero.mp (hd w))
    change q = 0 at hq
    change p = 0 at hp
    have hz : a = 0 := by simpa [contact, liouville, hq] using ha
    rw [hq,hp,hz]
    rfl

end CotangentCollar

open CotangentCollar

theorem OMA.solution : type_of% @OMA.S_mo_302796.main := by
  intro m
  refine ⟨chart m, normals m, forms m, ?_⟩
  intro W _ _ _ J L hw hl _ hiso
  have him (u : W) (hu : u ∈ L) : J u ∈ Lᗮ :=
    (L.mem_orthogonal' _).2 (hiso u hu)
  constructor
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨u,hu,rfl⟩
      exact him u hu
    · rw [J.toLinearEquiv.finrank_map_eq]
      have hd := L.finrank_add_finrank_orthogonal
      omega
  · intro u hu
    exact ⟨him u hu, fun v _ => J.inner_map_map v u⟩
