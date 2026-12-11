import OMAReductions.R_arxiv_2309_16252_R3

-- Reduction arxiv-2309.16252.R3.H2.R3 of step arxiv-2309.16252.R3.H2
-- Credit: @wtho704

namespace OMA.R_arxiv_2309_16252_R3_H2_R3

open CategoryTheory ProfiniteGrp ProfiniteCompletion
open scoped commutatorElement

/-!
Nikolov B2 via minimal covers inside finite-rank free profinite groups.

The finite input is a case of the uniform commutator width theorem of
Nikolov and Segal. The other input concerns only perfect retracts of free
profinite groups. In particular, no density conclusion for an arbitrary
profinite group is assumed.
-/

/-- Bounded commutator width for finite perfect groups on at most d generators.
The product is ordered and shorter products can be padded with identities. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∃ t : Finset G, t.card ≤ d ∧ Subgroup.closure (t : Set G) = ⊤) →
    ∀ x : G, ∃ u v : Fin b → G,
      (List.finRange b |>.map fun i => ⁅u i, v i⁆).prod = x

/-- Only the case of perfect continuous retracts of free profinite groups. -/
def H2 : Prop :=
  ∀ (α : Type) [Finite α],
    let F := completion (GrpCat.of (FreeGroup α))
    ∀ D : Subgroup F, IsClosed (D : Set F) →
      (∃ r : F →* D, Continuous r ∧ ∀ x : D, r x = x) →
      commutator D = ⊤ →
      ∃ S : Subgroup D, Dense (S : Set D) ∧ Group.FG S ∧ commutator S = ⊤

/-- The intersection of a chain of closed covers still maps onto the base,
by compactness inside each fiber. -/
lemma minimal_cover (F P : ProfiniteGrp.{0}) (f : F →* P) (hc : Continuous f)
    (hs : Function.Surjective f) :
    ∃ D : Subgroup F, Minimal (fun S : Subgroup F =>
      IsClosed (S : Set F) ∧ Function.Surjective (f.comp S.subtype)) D := by
  let A : Set (Subgroup F) := {S | IsClosed (S : Set F) ∧
    Function.Surjective (f.comp S.subtype)}
  have ht : (⊤ : Subgroup F) ∈ A := by
    refine ⟨isClosed_univ, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hs y
    exact ⟨⟨x, trivial⟩, hx⟩
  let C : Set (OrderDual (Subgroup F)) := A
  suffices ∃ D, OrderDual.toDual (⊤ : Subgroup F) ≤ D ∧ Maximal (fun S => S ∈ C) D by
    obtain ⟨D, _, hD⟩ := this
    exact ⟨D, hD.1, fun _ h hle => hD.2 h hle⟩
  refine zorn_le_nonempty₀ C ?_ _ ht
  intro c hsub hchain S hS
  let B : c → Subgroup F := fun i => i.val
  refine ⟨OrderDual.toDual (⨅ i, B i), ⟨?_, ?_⟩, fun T hT => iInf_le B ⟨T, hT⟩⟩
  · change IsClosed ((↑(⨅ i, B i) : Set F))
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => (hsub i.property).1
  intro y
  let : Nonempty c := ⟨⟨S, hS⟩⟩
  let K : c → Set F := fun i => (B i : Set F) ∩ f ⁻¹' {y}
  have hclosed (i : c) : IsClosed (K i) :=
    (hsub i.property).1.inter (isClosed_singleton.preimage hc)
  have hne (i : c) : (K i).Nonempty := by
    obtain ⟨x, hx⟩ := (hsub i.property).2 y
    exact ⟨x, x.property, hx⟩
  have hdir : Directed (· ⊇ ·) K := by
    intro i j
    obtain ⟨k, hk, hi, hj⟩ := hchain.directedOn i.val i.property j.val j.property
    exact ⟨⟨k, hk⟩, fun _ hx => ⟨hi hx.1, hx.2⟩,
      fun _ hx => ⟨hj hx.1, hx.2⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hne (fun i => (hclosed i).isCompact) hclosed
  rw [Set.mem_iInter] at hx
  exact ⟨⟨x, Subgroup.mem_iInf.mpr fun i => (hx i).1⟩, (hx ⟨S, hS⟩).2⟩

/-- No proper closed subgroup of the cover can even have dense image. -/
lemma reflect_density {F P : ProfiniteGrp.{0}} {f : F →* P} (hc : Continuous f)
    {D : Subgroup F} (hD : Minimal (fun S : Subgroup F =>
      IsClosed (S : Set F) ∧ Function.Surjective (f.comp S.subtype)) D)
    (T : Subgroup D) (hT : Dense (T.map (f.comp D.subtype) : Set P)) :
    Dense (T : Set D) := by
  let L := T.topologicalClosure.map D.subtype
  have hL : IsClosed (L : Set F) :=
    hD.1.1.isClosedMap_subtype_val _ T.isClosed_topologicalClosure
  have hin : L ≤ D := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have he : D ≤ L := by
    refine hD.2 ⟨hL, fun y => ?_⟩ hin
    have hy : y ∈ f '' (L : Set F) := by
      apply closure_minimal _ (hc.isClosedMap _ hL) (hT y)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, subset_closure hx, rfl⟩, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hy
    exact ⟨⟨z, hz⟩, hz'⟩
  intro x
  obtain ⟨w, hw, hwx⟩ := he x.property
  have : w = x := Subtype.ext hwx
  exact this ▸ hw

lemma map_derived {G H : Type} [Group G] [Group H] (q : G →* H)
    (hs : Function.Surjective q) : (commutator G).map q = commutator H := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hs, commutator_def H]

lemma lift_generators {G H : Type} [Group G] [Group H] (q : G →* H)
    (hs : Function.Surjective q) (t : Finset H) :
    ∃ u : Finset G, (Subgroup.closure (u : Set G)).map q = Subgroup.closure (t : Set H) := by
  classical
  choose v hv using hs
  refine ⟨t.image v, ?_⟩
  rw [MonoidHom.map_closure, Finset.coe_image, Set.image_image]
  simp only [hv, Set.image_id']

lemma dense_surj_discrete {G Q : Type} [Group G] [Group Q] [TopologicalSpace G]
    [TopologicalSpace Q] [DiscreteTopology Q] (q : G →* Q) (hc : Continuous q)
    (hs : Function.Surjective q) {S : Subgroup G} (hS : Dense (S : Set G)) :
    S.map q = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨z, hz, hzy⟩ := hS.exists_mem_open
    ((isOpen_discrete ({y} : Set Q)).preimage hc) ⟨x, hx⟩
  exact ⟨z, hz, hzy⟩

/-- Finite generation makes surjective continuous endomorphisms injective:
two iterates agree in each finite quotient on the given generators. -/
lemma hopfian (P : ProfiniteGrp.{0}) (t : Finset P)
    (ht : Dense (Subgroup.closure (t : Set P) : Set P))
    (e : P →* P) (hc : Continuous e) (hs : Function.Surjective e) :
    Function.Injective e := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  obtain ⟨N, hN⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x)) (show (1 : P) ∈ ({x} : Set P)ᶜ from Ne.symm hne)
  let q := QuotientGroup.mk' N.toSubgroup
  let : DiscreteTopology (P ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have hq : Continuous q := QuotientGroup.continuous_mk
  let a : ℕ → t → P ⧸ N.toSubgroup := fun n z => q (e^[n] z)
  obtain ⟨i, j, hneij, hij⟩ := Finite.exists_ne_map_eq_of_infinite a
  obtain ⟨i, j, hlt, hij⟩ : ∃ i j, i < j ∧ a i = a j := by
    rcases hneij.lt_or_gt with h|h
    · exact ⟨i, j, h, hij⟩
    · exact ⟨j, i, h, hij.symm⟩
  have heq : ∀ z : P, q (e^[i] z) = q (e^[j] z) := by
    intro z
    refine closure_minimal ?_ (isClosed_eq (hq.comp (hc.iterate i))
      (hq.comp (hc.iterate j))) (ht z)
    let it (n : ℕ) : P →* P :=
      { toFun := e^[n], map_one' := iterate_map_one e n, map_mul' := iterate_map_mul e n }
    exact MonoidHom.eqOn_closure (f := q.comp (it i)) (g := q.comp (it j))
      (fun y hy => congrFun hij ⟨y, hy⟩)
  obtain ⟨z, hz⟩ := hs.iterate i x
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
  have he := heq z
  rw [hk, Nat.add_comm, Function.iterate_add_apply, hz,
    Function.iterate_succ_apply', hz, hx, Function.iterate_fixed (map_one e), map_one] at he
  exact hN ((QuotientGroup.eq_one_iff x).mp he) rfl

/-- A uniform finite bound passes to a compact group because the image
of the product word is closed. Only finite quotients are used. -/
lemma width_lift (P : ProfiniteGrp.{0}) (hd : Dense (commutator P : Set P))
    (hfg : ∃ t : Finset P, Dense (Subgroup.closure (t : Set P) : Set P))
    (hw : H1) : commutator P = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := hfg
  obtain ⟨b, hb⟩ := hw t.card
  let W : ((Fin b → P) × (Fin b → P)) → P := fun z =>
    (List.finRange b |>.map fun i => ⁅z.1 i, z.2 i⁆).prod
  have hW : Continuous W := by
    apply continuous_list_prod (f := fun i (z : (Fin b → P) × (Fin b → P)) =>
      ⁅z.1 i, z.2 i⁆)
    intro i _
    simp only [commutatorElement_def]
    fun_prop
  apply top_unique
  intro x _
  suffices x ∈ Set.range W by
    obtain ⟨z, rfl⟩ := this
    apply Subgroup.list_prod_mem
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  by_contra hx
  have ho : IsOpen ((fun y => x * y) ⁻¹' (Set.range W)ᶜ) :=
    hW.isClosedMap.isClosed_range.isOpen_compl.preimage (by fun_prop)
  obtain ⟨N, hN⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one ho
    (by simpa using hx)
  let q := QuotientGroup.mk' N.toSubgroup
  let : DiscreteTopology (P ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hperfect := dense_surj_discrete q hq hs hd
  rw [map_derived q hs] at hperfect
  have hgen := dense_surj_discrete q hq hs ht
  rw [MonoidHom.map_closure, ← Finset.coe_image] at hgen
  obtain ⟨u, v, huv⟩ := hb _ hperfect ⟨t.image q, Finset.card_image_le, hgen⟩ (q x)
  choose a ha using fun i => hs (u i)
  choose c hc using fun i => hs (v i)
  have he : q x = q (W (a, c)) := by
    simp only [W, map_list_prod, List.map_map, Function.comp_def, map_commutatorElement,
      ha, hc, huv]
  have hmem : x⁻¹ * W (a, c) ∈ N := (QuotientGroup.eq).mp he
  apply hN hmem
  change x * (x⁻¹ * W (a, c)) ∈ Set.range W
  rw [mul_inv_cancel_left]
  exact ⟨_, rfl⟩

/-- Extend a marking of the free generators continuously. -/
lemma extend_marking {α : Type} (P : ProfiniteGrp.{0}) (a : α → P) :
    ∃ f : completion (GrpCat.of (FreeGroup α)) →* P, Continuous f ∧
      ∀ i, f (etaFn (GrpCat.of (FreeGroup α)) (FreeGroup.of i)) = a i := by
  let g : GrpCat.of (FreeGroup α) ⟶ GrpCat.of P := GrpCat.ofHom (FreeGroup.lift a)
  let l := ProfiniteCompletion.lift (P := P) g
  refine ⟨l.hom.toMonoidHom, l.hom.continuous_toFun, fun i => ?_⟩
  have he := CategoryTheory.ConcreteCategory.congr_hom
    (ProfiniteCompletion.lift_eta (P := P) g) (FreeGroup.of i)
  exact he.trans (FreeGroup.lift_apply_of (f := a) (x := i))

lemma marking_ext {α : Type} {P : ProfiniteGrp.{0}}
    {f g : completion (GrpCat.of (FreeGroup α)) →* P}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ i, f (etaFn (GrpCat.of (FreeGroup α)) (FreeGroup.of i)) =
      g (etaFn (GrpCat.of (FreeGroup α)) (FreeGroup.of i))) : f = g := by
  let j := (eta (GrpCat.of (FreeGroup α))).hom
  have hj : f.comp j = g.comp j := FreeGroup.ext_hom _ _ he
  have hh := (ProfiniteCompletion.denseRange (GrpCat.of (FreeGroup α))).equalizer hf hg
    (funext fun z => DFunLike.congr_fun hj z)
  exact DFunLike.coe_injective hh

lemma free_cover (P : ProfiniteGrp.{0}) (t : Finset P)
    (ht : Dense (Subgroup.closure (t : Set P) : Set P)) :
    ∃ f : completion (GrpCat.of (FreeGroup t)) →* P,
      Continuous f ∧ Function.Surjective f := by
  obtain ⟨f, hf, he⟩ := extend_marking P (fun i : t => (i : P))
  refine ⟨f, hf, fun y => ?_⟩
  have hle : Subgroup.closure (t : Set P) ≤ f.range := by
    rw [Subgroup.closure_le]
    exact fun x hx => ⟨_, he ⟨x, hx⟩⟩
  exact closure_minimal (show (Subgroup.closure (t : Set P) : Set P) ⊆ Set.range f from hle)
    hf.isClosedMap.isClosed_range (ht y)

/-- Lift the free generators through the minimal cover. Restriction to the
cover is surjective by minimality and hence an automorphism by Hopficity.
Correcting the lift by its inverse produces a continuous retraction. -/
lemma retract_of_minimal {α : Type} (P : ProfiniteGrp.{0})
    (f : completion (GrpCat.of (FreeGroup α)) →* P) (hf : Continuous f)
    (D : Subgroup (completion (GrpCat.of (FreeGroup α))))
    (hD : Minimal (fun S : Subgroup (completion (GrpCat.of (FreeGroup α))) =>
      IsClosed (S : Set (completion (GrpCat.of (FreeGroup α)))) ∧
      Function.Surjective (f.comp S.subtype)) D)
    (hgen : ∃ t : Finset D, Dense (Subgroup.closure (t : Set D) : Set D)) :
    ∃ r : completion (GrpCat.of (FreeGroup α)) →* D, Continuous r ∧ ∀ x : D, r x = x := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.1.1.isCompact
  let q := f.comp D.subtype
  have hq : Continuous q := hf.comp continuous_subtype_val
  choose a ha using fun i : α => hD.1.2 (f (etaFn (GrpCat.of (FreeGroup α)) (FreeGroup.of i)))
  obtain ⟨l, hl, hla⟩ := extend_marking (ProfiniteGrp.of D) a
  have hcomp : q.comp l = f := by
    apply marking_ext (P := P) (hq.comp hl) hf
    intro i
    rw [MonoidHom.comp_apply, hla]
    exact ha i
  let e := l.comp D.subtype
  have he : Continuous e := hl.comp continuous_subtype_val
  have hs : Function.Surjective e := by
    have hd : Dense (e.range : Set D) := by
      refine reflect_density hf hD e.range ?_
      have htop : e.range.map q = ⊤ := by
        apply top_unique
        intro y _
        obtain ⟨z, hz⟩ := hD.1.2 y
        exact ⟨e z, ⟨z, rfl⟩, (DFunLike.congr_fun hcomp (z : completion
          (GrpCat.of (FreeGroup α)))).trans hz⟩
      change Dense (e.range.map q : Set P)
      rw [htop, Subgroup.coe_top]
      exact dense_univ
    exact fun y => (he.isClosedMap.isClosed_range.closure_eq ▸ hd y :
      y ∈ Set.range e)
  obtain ⟨t, ht⟩ := hgen
  let E := MulEquiv.ofBijective e ⟨hopfian (ProfiniteGrp.of D) t ht e he hs, hs⟩
  have hi : Continuous E.symm :=
    (E.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap).continuous_symm
  exact ⟨E.symm.toMonoidHom.comp l, hi.comp hl, fun x => E.symm_apply_apply x⟩

/-- The image of a dense abstract witness under a continuous epimorphism
is again a dense abstract witness. -/
lemma descend {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (q : G →* H) (hc : Continuous q) (hs : Function.Surjective q)
    (S : Subgroup G) (hd : Dense (S : Set G)) (hfg : Group.FG S)
    (hp : commutator S = ⊤) :
    ∃ T : Subgroup H, Dense (T : Set H) ∧ Group.FG T ∧ commutator T = ⊤ := by
  let p : S →* S.map q := (q.comp S.subtype).codRestrict (S.map q)
    (fun z => ⟨z, z.property, rfl⟩)
  have hps : Function.Surjective p := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨S.map q, ?_, Group.fg_of_surjective hps, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact image_closure_subset_closure_image hc ⟨x, hd x, rfl⟩
  · rw [← map_derived p hps, hp, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hps]

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro hw hr P hgen hp
  obtain ⟨t, ht⟩ := hgen
  obtain ⟨f, hf, hs⟩ := free_cover P t ht
  obtain ⟨D, hD⟩ := minimal_cover _ P f hf hs
  let q := f.comp D.subtype
  have hq : Continuous q := hf.comp continuous_subtype_val
  have hqs : Function.Surjective q := hD.1.2
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.1.1.isCompact
  have hg : ∃ u : Finset D, Dense (Subgroup.closure (u : Set D) : Set D) := by
    obtain ⟨u, hu⟩ := lift_generators q hqs t
    refine ⟨u, reflect_density hf hD _ ?_⟩
    rw [show f.comp D.subtype = q from rfl, hu]
    exact ht
  have hd : Dense (commutator D : Set D) := by
    apply reflect_density hf hD
    rw [map_derived _ hqs, hp, Subgroup.coe_top]
    exact dense_univ
  have hperf := width_lift (ProfiniteGrp.of D) hd hg hw
  have hret := retract_of_minimal P f hf D hD hg
  obtain ⟨S, hS, hfg, hsp⟩ := hr t D hD.1.1 hret hperf
  exact descend q hq hqs S hS hfg hsp

end OMA.R_arxiv_2309_16252_R3_H2_R3
