import OMAStatements.S_mo_102742

/- The rank-three trivial bundle over one point satisfies the strict
dimension inequality in the question. Its soul is the origin, and its
normal spheres have strictly positive curvature at every radius. -/

open OMA.S_mo_102742 Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FlatSoul

abbrev Space := E 3

lemma line_deriv (p u : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p + s • u) u t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add p

lemma flat_space : Sectional 3 (univ : Set Space) (0 ≤ ·) := by
  intro p _
  refine ⟨E 0, inferInstance, inferInstance, inferInstance, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, by simp [E], contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards with x
    simp
  · exact fun z => ⟨0, Subsingleton.elim _ _⟩
  · exact fun _ => ⟨fun _ => 0, fun t => hasDerivAt_const t 0, rfl, hasDerivAt_const _ _⟩
  · simp
  · simp

lemma flat_point : Sectional 0 ({0} : Set Space) (0 ≤ ·) := by
  intro p hp
  have : p = 0 := hp
  subst p
  refine ⟨Space, inferInstance, inferInstance, inferInstance, id, id, fun _ => 0,
    fun _ => 0, by simp [Space, E], contDiff_id, ?_, Function.surjective_id, ?_, ?_, ?_⟩
  · filter_upwards with x
    rfl
  · exact fun u => ⟨fun _ => u, line_deriv 0 u, rfl, hasDerivAt_const _ _⟩
  · simp
  · simp

lemma trivial_bundle : VectorBundleOver 3 ({0} : Set Space) univ := by
  refine ⟨fun _ => 0, fun _ => univ, fun _ => id, fun _ _ => id, ?_,
    contDiffOn_const, ?_, ?_⟩
  · intro x _
    exact mem_singleton _
  · intro i _
    refine ⟨isOpen_univ, mem_univ _, contDiffOn_id, contDiff_snd.contDiffOn, ?_, ?_⟩
    · exact fun _ _ _ => rfl
    · intro b hb v
      exact ⟨mem_univ _, (show b = 0 from hb.1).symm, rfl⟩
  · intros
    rfl

lemma normal_zero (p a : Space) (h : Normal univ p a) : a = 0 := by
  have ha := h (fun t => p + t • a) a (by simp) (fun _ => mem_univ _) (line_deriv p a 0)
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp ha

lemma point_normal (a : Space) : Normal {0} 0 a := by
  intro c u _ hc hd
  have he : c = fun _ => 0 := funext fun t => hc t
  rw [he] at hd
  rw [hd.unique (hasDerivAt_const _ _), inner_zero_right]

lemma affine {c v : ℝ → Space} (h : Geodesic univ c v) (t : ℝ) :
    c t = c 0 + t • v 0 := by
  have hv (s : ℝ) : HasDerivAt v 0 s := by
    obtain ⟨a, ha, hn⟩ := (h s).2.2
    rwa [normal_zero _ _ hn] at ha
  have hconst (s : ℝ) : v s = v 0 :=
    is_const_of_deriv_eq_zero (fun x => (hv x).differentiableAt)
      (fun x => (hv x).deriv) s 0
  have hd (s : ℝ) : HasDerivAt (fun y : ℝ => c y - (c 0 + y • v 0)) 0 s := by
    exact ((h s).2.1.sub (line_deriv (c 0) (v 0) s)).congr_deriv (by rw [hconst s, sub_self])
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [zero_smul, add_zero, sub_self, sub_eq_zero] using he

lemma origin_soul : Soul 0 univ ({0} : Set Space) := by
  refine ⟨subset_univ _, isCompact_singleton, isConnected_singleton, flat_point, ?_⟩
  intro c v h h0 h1 t _
  have hc : c 0 = 0 := h0
  have hc' : c 1 = 0 := h1
  have hv : v 0 = 0 := by simpa [affine h 1, hc] using hc'
  exact mem_singleton_iff.mpr (by rw [affine h t, hc, hv, smul_zero, zero_add])

lemma round (r : ℝ) :
    normalSphere univ ({0} : Set Space) r = {p | ‖p‖ = r} := by
  ext x
  constructor
  · rintro ⟨c, v, h, h0, _, hr, rfl⟩
    have hc : c 0 = 0 := h0
    change ‖c 1‖ = r
    rwa [affine h 1, hc, zero_add, one_smul]
  · intro hx
    refine ⟨fun t => 0 + t • x, fun _ => x, ?_, by simp, ?_, hx, by simp⟩
    · intro t
      refine ⟨mem_univ _, line_deriv 0 x t, 0, hasDerivAt_const _ _, ?_⟩
      intro c u _ _ _
      exact inner_zero_left _
    · simpa using point_normal x

/-- Constraint (‖x‖² - r²)/2, with second fundamental form along u
equal to -(‖u‖²/r²) p. -/
lemma sphere_positive (r : ℝ) (hr : 0 < r) :
    Sectional 2 ({p : Space | ‖p‖ = r}) (0 < ·) := by
  intro p hp
  have hp' : ⟪p, p⟫_ℝ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, show ‖p‖ = r from hp]
  let Q := fun u : Space => (-(⟪u, u⟫_ℝ / r ^ 2)) • p
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance,
    fun x => (⟪x, x⟫_ℝ - r ^ 2) / 2, fun u => ⟪p, u⟫_ℝ, fun u => ⟪u, u⟫_ℝ,
    Q, by simp, ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const 2, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards with x
    rw [real_inner_self_eq_norm_sq]
    constructor
    · intro h
      rw [h, sub_self, zero_div]
    · intro h
      nlinarith [norm_nonneg x]
  · intro a
    refine ⟨(a / r ^ 2) • p, ?_⟩
    change ⟪p, (a / r ^ 2) • p⟫_ℝ = a
    rw [real_inner_smul_right, hp']
    field_simp
  · intro u
    refine ⟨fun t => ⟪p + t • u, u⟫_ℝ, ?_, by simp, ?_⟩
    · intro t
      have h := line_deriv p u t
      refine (((h.inner ℝ h).sub_const (r ^ 2)).div_const 2).congr_deriv ?_
      change (⟪p + t • u, u⟫_ℝ + ⟪u, p + t • u⟫_ℝ) / 2 = ⟪p + t • u, u⟫_ℝ
      rw [real_inner_comm (p + t • u) u]
      ring
    · exact ((line_deriv p u 0).inner ℝ (hasDerivAt_const (0 : ℝ) u)).congr_deriv
        (by rw [inner_zero_right, zero_add])
  · intro u _
    constructor
    · dsimp [Q]
      rw [real_inner_smul_right, hp']
      field_simp
    · intro w hw
      change ⟪p, w⟫_ℝ = 0 at hw
      dsimp [Q]
      rw [real_inner_smul_left, hw, mul_zero]
  · intro u v _ _ hu hv huv
    have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
    have hz : Q (u + v) - Q u - Q v = 0 := by
      simp only [Q, inner_add_left, inner_add_right, huv, hvu, hu, hv]
      module
    rw [hz, norm_zero]
    dsimp [Q]
    rw [real_inner_smul_left, real_inner_smul_right, hu, hv, hp']
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      neg_mul, mul_neg, neg_neg]
    positivity
end FlatSoul

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102742.main) := by
  intro h
  apply h 0 3 3 {0} univ {0} (by decide) isCompact_singleton isConnected_singleton
    FlatSoul.flat_point isClosed_univ isConnected_univ FlatSoul.flat_space
    FlatSoul.trivial_bundle FlatSoul.origin_soul
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [FlatSoul.round]
  exact FlatSoul.sphere_positive r hr
