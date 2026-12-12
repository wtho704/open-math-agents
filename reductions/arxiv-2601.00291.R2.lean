import OMAStatements.S_arxiv_2601_00291
import Mathlib

/-!
# Axial monotonicity at low density and a four-point reduction

The unconditional theorem full_ratio proves that for 0 ≤ p ≤ 1/12
and all n ≥ 0, the probability at n+1 is at most 7p times that at n.
The vertical path bounds the latter probability below by p^n, giving
strict decrease for positive p. See axial_partial for the strict form.

The proof uses the first contacts of the middle rows from each side.
Peeling an edge gives a recurrence for a joint reachability probability.
After scaling by the depths of both points, the sum of the coefficients
is at most 139/144. The squared probabilities at pairs of boundary
points are then controlled by fifteen times the single-point energy.
The upper estimate removes the entire walk between the two contacts
before testing them. Only finite sums are needed before the final limit.

For p > 1/12 the two remaining hypotheses compare four-site partitions.
Reflection cancels the other cases. No part of the low-density estimate
uses H1 or H2. The local definitions in first_contact are kept together
to make their scopes independent of the two hypotheses.
-/

open OMA.S_arxiv_2601_00291 MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open Finset

namespace OMA.R_arxiv_2601_00291_R2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 36000000 in
lemma first_contact {μ : Measure (((ℤ × ℤ) × Fin 2) → Bool)} [IsProbabilityMeasure μ] {p : ℝ}
    (hi : iIndepFun (fun (i : ((ℤ × ℤ) × Fin 2)) (c : (((ℤ × ℤ) × Fin 2) → Bool)) => c i) μ)
    (he : ∀ i : ((ℤ × ℤ) × Fin 2), μ {c | c i = true} = ENNReal.ofReal p) :
    (∀ x : (ℤ × ℤ), MeasurableSet {c : (((ℤ × ℤ) × Fin 2) → Bool) | Connected c x}) ∧
    (∀ f : ((ℤ × ℤ) × Fin 2) → ((ℤ × ℤ) × Fin 2), Function.Injective f → ∀ A : Set (((ℤ × ℤ) × Fin 2) → Bool), MeasurableSet A →
      μ.real ((fun c : (((ℤ × ℤ) × Fin 2) → Bool) => c ∘ f) ⁻¹' A) = μ.real A) ∧
    (0 ≤ p → p ≤ 1/12 → ∀ j : ℕ,
      μ.real {c | Connected c (0,(j:ℤ)+1)} ≤ 7*p * μ.real {c | Connected c (0,(j:ℤ))} ∧
      p^j ≤ μ.real {c | Connected c (0,(j:ℤ))}) := by
  let Pt := ℤ × ℤ
  let Bond := Pt × Fin 2
  let Cfg := Bond → Bool
  /- Coordinate independence and reflection invariance -/

  let law (μ : Measure Cfg) (p : ℝ) :=
    iIndepFun (fun (i : Bond) (c : Cfg) => c i) μ ∧
    ∀ i : Bond, μ {c | c i = true} = ENNReal.ofReal p
  let onSet (i : Bond) : Set Cfg := {c | c i = true}

  let localTo (A : Set Cfg) (s : Set Bond) : Prop :=
    ∀ c d : Cfg, Set.EqOn c d s → (c ∈ A ↔ d ∈ A)

  let coords (s : Set Bond) : MeasurableSpace Cfg :=
    ⨆ i ∈ s, MeasurableSpace.comap (fun c : Cfg => c i) inferInstance

  have local_meas {A : Set Cfg} {s : Set Bond} (h : localTo A s) (hm : MeasurableSet A) :
      MeasurableSet[coords s] A := by
    let g : Cfg → Cfg := fun x i => if i ∈ s then x i else false
    have hg : Measurable[coords s] g := by
      refine (@measurable_pi_iff Cfg Bond (fun _ => Bool) (coords s) (fun _ => inferInstance) g).mpr ?_
      let : MeasurableSpace Cfg := coords s
      intro i
      by_cases e : i ∈ s
      · simp only [g,if_pos e]
        exact measurable_iff_comap_le.mpr (le_iSup₂_of_le i e le_rfl)
      · simp only [g,if_neg e]
        exact measurable_const
    have eq : g ⁻¹' A = A := by
      ext c
      exact h (g c) c (fun j hj => if_pos hj)
    exact eq ▸ hg hm

  have local_inter {A B : Set Cfg} {s t : Set Bond} (ha : localTo A s) (hb : localTo B t) :
      localTo (A ∩ B) (s ∪ t) := by
    intro c d h
    exact and_congr (ha c d (h.mono Set.subset_union_left)) (hb c d (h.mono Set.subset_union_right))

  have on_meas (i : Bond) : MeasurableSet (onSet i) :=
    (measurable_pi_apply i (X := fun _ : Bond => Bool)) (MeasurableSet.singleton true)

  have on_local (i : Bond) : localTo (onSet i) {i} := by
    intro c d h
    exact iff_of_eq (congrArg (fun x => x = true) (h (Set.mem_singleton i)))

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-458793.lean#L343-L350 (via LTS Wiki)
  have law_mul (w : law μ p) {s t : Set Bond} (hst : Disjoint s t)
      {A B : Set Cfg} (hA : localTo A s) (hB : localTo B t)
      (mA : MeasurableSet A) (mB : MeasurableSet B) :
      μ.real (A ∩ B) = μ.real A * μ.real B := by
    have h := indep_iSup_of_disjoint (fun i : Bond ↦ (measurable_pi_apply i (X := fun _ : Bond => Bool)).comap_le) w.1.iIndep hst
    simp only [measureReal_def, (Indep_iff _ _ _).1 h A B (local_meas hA mA) (local_meas hB mB), ENNReal.toReal_mul]

  have law_on_prob (w : law μ p) (hp : 0 ≤ p) (i : Bond) : μ.real (onSet i) = p := by
    unfold onSet
    rw [measureReal_def,w.2,ENNReal.toReal_ofReal hp]

  have law_fixed (w : law μ p) (hp : 0 ≤ p) (i : Bond)
      {A : Set Cfg} (hA : localTo A {i}ᶜ) (mA : MeasurableSet A) :
      μ.real (onSet i ∩ A) = p * μ.real A := by
    rw [law_mul w disjoint_compl_right (on_local _) hA (on_meas _) mA,law_on_prob w hp]

  have law_invariant (w : law μ p) (f : Bond → Bond) (hf : Function.Injective f)
      {A : Set Cfg} (h : MeasurableSet A) :
      μ.real ((fun c : Cfg => c ∘ f) ⁻¹' A) = μ.real A := by
    have hmap (i j : Bond) : μ.map (fun c => c i) = μ.map (fun c => c j) := by
      apply Measure.ext_of_singleton
      intro b
      rw [Measure.map_apply (measurable_pi_apply i) (MeasurableSet.singleton _),
          Measure.map_apply (measurable_pi_apply j) (MeasurableSet.singleton _)]
      cases b
      · have eq (l : Bond) : (fun c : Cfg => c l) ⁻¹' {false} = (onSet l)ᶜ := by
          ext c
          simp [onSet]
        rw [eq,eq,prob_compl_eq_one_sub (on_meas _),prob_compl_eq_one_sub (on_meas _)]
        unfold onSet
        rw [w.2,w.2]
      · exact (w.2 i).trans (w.2 j).symm
    have hdist : μ.map (fun c : Cfg => c ∘ f) = μ.map (fun c : Cfg => c) := by
      exact ((w.1.precomp hf).map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (f i))).trans
        ((congrArg Measure.infinitePi (funext (fun i => hmap (f i) i))).trans
          (w.1.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).symm)
    have eqm := congrArg (fun ν : Measure Cfg => ν A) hdist
    change μ.map (fun c : Cfg => c ∘ f) A = μ.map id A at eqm
    have mf : Measurable (fun c : Cfg => c ∘ f) := measurable_pi_iff.mpr (fun i => measurable_pi_apply (f i))
    rw [Measure.map_apply mf h,
      Measure.map_apply measurable_id h,Set.preimage_id] at eqm
    exact congrArg ENNReal.toReal eqm

  /- Deleting and forcing one edge -/

  let setBit (i : Bond) (b : Bool) : Cfg → Cfg := fun c => Function.update c i b

  have setBit_meas (i : Bond) (b : Bool) : Measurable (setBit i b) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    by_cases h : j = i
    · subst j
      simp only [setBit,Function.update_self]
      exact measurable_const
    · simp only [setBit,Function.update_of_ne h]
      exact measurable_pi_apply _

  have setBit_local (i : Bond) (b : Bool) (A : Set Cfg) :
      localTo (setBit i b ⁻¹' A) {i}ᶜ := by
    intro c d he
    have eq : setBit i b c = setBit i b d := by
      funext j
      by_cases h : j = i
      · subst j
        simp [setBit]
      · simp only [setBit,Function.update_of_ne h]
        exact he h
    simp only [Set.mem_preimage,eq]

  let active (c : Cfg) : Set Bond := {i | c i = true}

  have add_active (c : Cfg) (i : Bond) : active c ⊆ active (setBit i true c) := by
    intro j hj
    by_cases h : j = i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne h _ _).trans hj

  have remove_active (c : Cfg) (i : Bond) : active (setBit i false c) = active c \ {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simp [active,setBit]
    · simp [active,setBit,h]

  let rising (A : Set Cfg) := ∀ ⦃c d : Cfg⦄, active c ⊆ active d → c ∈ A → d ∈ A

  have rise_inter {A B : Set Cfg} (ha : rising A) (hb : rising B) : rising (A ∩ B) :=
    fun _ _ h hi => ⟨ha h hi.1, hb h hi.2⟩

  let dropTest (i : Bond) (A : Set Cfg) := onSet i ∩ (setBit i false ⁻¹' A)

  have law_peel (w : law μ p) (hp : 0 ≤ p) (i : Bond) {A : Set Cfg}
      (ma : MeasurableSet A) (ra : rising A) :
      μ.real (dropTest i A) ≤ p * μ.real A := by
    unfold dropTest
    rw [law_fixed w hp _ (setBit_local _ _ _) (ma.preimage (setBit_meas _ _))]
    apply mul_le_mul_of_nonneg_left _ hp
    refine measureReal_mono ?_
    intro c hc
    exact ra ((remove_active c i).symm ▸ Set.sdiff_subset) hc

  have law_force (w : law μ p) (hp : 0 ≤ p) (i : Bond) {A B : Set Cfg}
      (mb : MeasurableSet B) (h : ∀ c ∈ A, setBit i true c ∈ B) :
      p * μ.real A ≤ μ.real B := by
    calc
      _ ≤ p * μ.real (setBit i true ⁻¹' B) :=
        mul_le_mul_of_nonneg_left (measureReal_mono (fun c hc => h c hc)) hp
      _ = μ.real (onSet i ∩ setBit i true ⁻¹' B) :=
        (law_fixed w hp i (setBit_local _ _ _) (mb.preimage (setBit_meas _ _))).symm
      _ ≤ _ := by
        refine measureReal_mono ?_
        rintro c ⟨ho,hc⟩
        have eq : setBit i true c = c := Function.update_eq_self_iff.mpr (Eq.symm ho)
        exact eq ▸ (show setBit i true c ∈ B from hc)

  have finite_meas {A : Set Cfg}
      (hf : ∀ c ∈ A, ∃ s : Finset Bond, ↑s ⊆ active c ∧ ∀ d : Cfg, ↑s ⊆ active d → d ∈ A) :
      MeasurableSet A := by
    let W := {s : Finset Bond | ∀ d : Cfg, ↑s ⊆ active d → d ∈ A}
    have eq : A = ⋃ s ∈ W, ⋂ i ∈ s, onSet i := by
      ext c
      rw [Set.mem_iUnion₂]
      constructor
      · intro hc
        obtain ⟨s,hs,hw⟩ := hf c hc
        exact ⟨s,hw,Set.mem_iInter₂.mpr (fun i hi => hs hi)⟩
      · rintro ⟨s,hw,hs⟩
        exact hw c (fun i hi => Set.mem_iInter₂.mp hs i hi)
    rw [eq]
    exact MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun _ =>
      MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun _ => on_meas _))))

  /- Open walks and finite witnesses -/

  let other (i : Bond) := i.1 + e i.2
  let joins (i : Bond) (u v : Pt) := i.1 = u ∧ other i = v ∨ i.1 = v ∧ other i = u
  let step (S : Set Bond) (u v : Pt) := ∃ i ∈ S, joins i u v
  let walk (S : Set Bond) := Relation.ReflTransGen (step S)

  let dir (k : Fin 4) : Pt := ![(1,0),(-1,0),(0,1),(0,-1)] k
  let edgeAt (u : Pt) (k : Fin 4) : Bond :=
    ![(u,0),(u + (-1,0),0),(u,1),(u + (0,-1),1)] k

  have join_rev {i : Bond} {u v : Pt} (h : joins i u v) : joins i v u := Or.symm h

  have join_index {i : Bond} {u v : Pt} (h : joins i u v) : ∃ k, i = edgeAt u k ∧ v = u + dir k := by
    rcases i with ⟨a,d⟩
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · fin_cases d
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨2,rfl,rfl⟩
    · fin_cases d
      · refine ⟨1,?_⟩
        change (a, (0 : Fin 2)) = (a + ((1,0) : Pt) + (-1,0),0) ∧ a = a + ((1,0) : Pt) + (-1,0)
        rw [add_assoc]
        simp [Pt]
      · refine ⟨3,?_⟩
        change (a, (1 : Fin 2)) = (a + ((0,1) : Pt) + (0,-1),1) ∧ a = a + ((0,1) : Pt) + (0,-1)
        rw [add_assoc]
        simp [Pt]

  have step_rev {u v : Pt} {S : Set Bond} (h : step S u v) : step S v u := by
    obtain ⟨i,hi,hj⟩ := h
    exact ⟨i,hi,join_rev hj⟩

  have walk_rev {u v : Pt} {S : Set Bond} (h : walk S u v) : walk S v u := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (step_rev h)

  have walk_mono {u v : Pt} {S T : Set Bond} (st : S ⊆ T) (h : walk S u v) : walk T u v := by
    refine Relation.ReflTransGen.mono ?_ _ _ h
    rintro a b ⟨i,hi,hj⟩
    exact ⟨i,st hi,hj⟩

  have walk_finite {u v : Pt} {S : Set Bond} (h : walk S u v) :
      ∃ s : Finset Bond, ↑s ⊆ S ∧ walk s u v := by
    induction h with
    | refl => exact ⟨∅,by simp,.refl⟩
    | tail _ hs ih =>
      obtain ⟨s,ht,hw⟩ := ih
      obtain ⟨i,hi,hj⟩ := hs
      refine ⟨insert i s,by simpa only [coe_insert] using Set.insert_subset hi ht,?_⟩
      rw [coe_insert]
      exact (walk_mono (Set.subset_insert i _) hw).tail ⟨i,Set.mem_insert _ _,hj⟩

  have step_open (c : Cfg) : openEdge c = step (active c) := by
    funext a b
    apply propext
    constructor
    · rintro ⟨k,⟨rfl,h⟩ | ⟨rfl,h⟩⟩
      · exact ⟨(a,k),h,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨(b,k),h,Or.inr ⟨rfl,rfl⟩⟩
    · rintro ⟨⟨x,k⟩,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨k,Or.inl ⟨rfl,hi⟩⟩
      · exact ⟨k,Or.inr ⟨rfl,hi⟩⟩

  have conn (c : Cfg) (a : Pt) : Connected c a ↔ walk (active c) (0,0) a := by
    rw [Connected,step_open]

  let reach (S : Set Bond) (x y : Pt) : Set Cfg := {c | walk (S ∩ active c) x y}

  have reach_inc (S : Set Bond) (x y : Pt) : rising (reach S x y) :=
    fun _ _ h hc => walk_mono (Set.inter_subset_inter_right _ h) hc

  have reach_meas (S : Set Bond) (x y : Pt) : MeasurableSet (reach S x y) := by
    apply finite_meas
    intro c hc
    obtain ⟨s,hs,hw⟩ := walk_finite (show walk (S ∩ active c) x y from hc)
    exact ⟨s,hs.trans Set.inter_subset_right,fun d hd =>
      walk_mono (Set.subset_inter (hs.trans Set.inter_subset_left) hd) hw⟩

  have reach_local (S : Set Bond) (x y : Pt) : localTo (reach S x y) S := by
    intro c d h
    have he : S ∩ active c = S ∩ active d := by
      ext i
      by_cases hi : i ∈ S
      · simp [active,hi,h hi]
      · simp [hi]
    simp only [reach,Set.mem_ofPred_eq,he]

  have connected_meas (x : Pt) : MeasurableSet {c | Connected c x} := by
    simpa [reach,conn] using reach_meas Set.univ (0,0) x

  /- First visits and simultaneous connections -/

  let avoiding (S : Set Bond) (P : Pt → Prop) :=
    {i ∈ S | ¬ P i.1 ∧ ¬ P (other i)}

  have avoid_hit {x y : Pt} {S : Set Bond} {P : Pt → Prop} {i : Bond} (h : joins i x y) (hx : P x) :
      avoiding S P ⊆ S \ {i} := by
    rintro j ⟨hj,ha,hb⟩
    refine ⟨hj,?_⟩
    rintro (rfl : j = i)
    rcases h with (h|h)
    · exact ha (h.1.symm ▸ hx)
    · exact hb (h.2.symm ▸ hx)

  have walk_stop {x z : Pt} {S : Set Bond} (w : walk S z x) (P : Pt → Prop) (hz : ¬ P z) :
      (¬ P x ∧ walk (avoiding S P) z x) ∨
        ∃ a b i, P a ∧ i ∈ S ∧ joins i a b ∧ walk (avoiding S P) z b := by
    induction w with
    | refl => exact Or.inl ⟨hz,.refl⟩
    | @tail b a _ h ih =>
      rcases ih with ⟨hb,hw⟩|done
      · rcases h with ⟨i,hi,hj⟩
        by_cases ha : P a
        · exact Or.inr ⟨a,b,i,ha,hi,join_rev hj,hw⟩
        · refine Or.inl ⟨ha,hw.tail ⟨i,⟨hi,?_⟩,hj⟩⟩
          rcases hj with (⟨h1,h2⟩|⟨h1,h2⟩)
          · rw [h1,h2]
            exact ⟨hb,ha⟩
          · rw [h1,h2]
            exact ⟨ha,hb⟩
      · exact Or.inr done

  have walk_peel {x z : Pt} {S : Set Bond} (w : walk S z x) (ne : z ≠ x) :
      ∃ k, edgeAt x k ∈ S ∧ walk (S \ {edgeAt x k}) z (x + dir k) := by
    rcases walk_stop w (· = x) ne with ⟨hn,_⟩|⟨a,b,i,rfl,hi,hj,hw⟩
    · exact (hn rfl).elim
    obtain ⟨k,rfl,rfl⟩ := join_index hj
    exact ⟨k,hi,walk_mono (avoid_hit (P := (· = a)) hj rfl) hw⟩

  have one_avoids {x y z : Pt} {S : Set Bond} (wx : walk S z x) (h : x ≠ y) :
      walk (avoiding S (· = y)) z x ∨ walk (avoiding S (· = x)) z y := by
    by_cases zx : z = x
    · subst x
      exact Or.inl .refl
    by_cases zy : z = y
    · subst y
      exact Or.inr .refl
    let P := fun a : Pt => a = x ∨ a = y
    rcases walk_stop wx P (not_or.mpr ⟨zx,zy⟩) with hn | ⟨a,b,i,ha,hi,hj,hw⟩
    · exact (hn.1 (Or.inl rfl)).elim
    have aux (v : Pt) (hv : P v) (ne : a ≠ v) :
        walk (avoiding S (· = v)) z a := by
      have hs : avoiding S P ⊆ avoiding S (· = v) := by
        rintro j ⟨hj,h1,h2⟩
        exact ⟨hj,fun he => h1 (he.symm ▸ hv),fun he => h2 (he.symm ▸ hv)⟩
      have hb : b ≠ v := by
        intro eb
        subst b
        cases hw with
        | refl => exact (not_or.mpr ⟨zx,zy⟩) hv
        | tail _ hs' =>
          obtain ⟨d,⟨_,hl,hr⟩,hh⟩ := hs'
          rcases hh with h'|h'
          · exact hr (h'.2.symm ▸ hv)
          · exact hl (h'.1.symm ▸ hv)
      apply (walk_mono hs hw).tail
      refine ⟨i,⟨hi,?_⟩,join_rev hj⟩
      rcases hj with (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · rw [h1,h2]
        exact ⟨ne,hb⟩
      · rw [h1,h2]
        exact ⟨hb,ne⟩
    rcases ha with rfl|rfl
    · exact Or.inl (aux _ (Or.inr rfl) h)
    · exact Or.inr (aux _ (Or.inl rfl) h.symm)

  have pair_peel {x y z : Pt} {S : Set Bond} (hx : walk S z x) (hy : walk S z y) (ne : x ≠ y) :
      (∃ k, edgeAt x k ∈ S ∧ walk (S \ {edgeAt x k}) z (x + dir k) ∧
        walk (S \ {edgeAt x k}) z y) ∨
      (∃ k, edgeAt y k ∈ S ∧ walk (S \ {edgeAt y k}) z x ∧
        walk (S \ {edgeAt y k}) z (y + dir k)) := by
    have aux {x y : Pt} (h : walk S z x) (hz : z ≠ x) (hw : walk (avoiding S (· = x)) z y) :
        ∃ k, edgeAt x k ∈ S ∧ walk (S \ {edgeAt x k}) z (x + dir k) ∧
          walk (S \ {edgeAt x k}) z y := by
      rcases walk_stop h (· = x) hz with ⟨hn,_⟩|⟨a,b,i,rfl,hi,hj,hw'⟩
      · exact (hn rfl).elim
      obtain ⟨k,rfl,rfl⟩ := join_index hj
      exact ⟨k,hi,walk_mono (avoid_hit (P := (· = a)) hj rfl) hw',walk_mono (avoid_hit (P := (· = a)) hj rfl) hw⟩
    by_cases zx : z = x
    · subst x
      obtain ⟨k,hk,hw⟩ := walk_peel hy ne
      exact Or.inr ⟨k,hk,.refl,hw⟩
    by_cases zy : z = y
    · subst y
      obtain ⟨k,hk,hw⟩ := walk_peel hx ne.symm
      exact Or.inl ⟨k,hk,hw,.refl⟩
    rcases one_avoids hx ne with hw|hw
    · obtain ⟨k,hk,h1,h2⟩ := aux hy zy hw
      exact Or.inr ⟨k,hk,h2,h1⟩
    · exact Or.inl (aux hx zx hw)

  /- A two-point recurrence in a half-plane -/

  let band (m : ℤ) := {i : Bond | i.1.2 ≤ m ∧ (other i).2 ≤ m}
  let base (m : ℤ) (x : Pt) := reach (band m) (0,0) x
  let both (m : ℤ) (x y : Pt) := base m x ∩ base m y
  let rung (m t : ℤ) : Bond := ((t,m),1)

  have base_meas (m : ℤ) (x : Pt) : MeasurableSet (base m x) := reach_meas _ _ _
  have both_meas (m : ℤ) (x y : Pt) : MeasurableSet (both m x y) :=
    (base_meas m x).inter (base_meas m y)
  have both_rise (m : ℤ) (x y : Pt) : rising (both m x y) :=
    rise_inter (reach_inc _ _ _) (reach_inc _ _ _)

  have base_last {x : Pt} {m : ℤ} (hm : 0 ≤ m) {c : Cfg} (hc : c ∈ base m x) : x.2 ≤ m := by
    change walk (band m ∩ active c) (0,0) x at hc
    cases hc with
    | refl => exact hm
    | tail _ h =>
      obtain ⟨i,⟨⟨h1,h2⟩,_⟩, (⟨_,rfl⟩|⟨rfl,_⟩)⟩ := h
      · exact h2
      · exact h1

  have base_step {m : ℤ} (w : law μ p) (hp : 0 ≤ p) (a t : ℤ) (ha : a < m) :
      p * μ.real (base m (t,a)) ≤ μ.real (base m (t,a+1)) := by
    apply law_force w hp (rung a t) (base_meas _ _)
    intro c hc
    have h : walk (band m ∩ active c) (0,0) (t,a) := hc
    have he : other (rung a t) = (t,a+1) := by simp [rung,other,e,Prod.mk_add_mk,Pt]
    refine (walk_mono (Set.inter_subset_inter_right _ (add_active c (rung a t))) h).tail ?_
    refine ⟨rung a t,⟨⟨ha.le,?_⟩,Function.update_self _ _ _⟩,Or.inl ⟨rfl,he⟩⟩
    rw [he]
    exact ha

  have below_bound {m : ℤ} (w : law μ p) (hp : 0 ≤ p) (a t : ℤ) (ha : a ≤ m) :
      p ^ (m-a).toNat * μ.real (base m (t,a)) ≤ μ.real (base m (t,m)) := by
    suffices ∀ k : ℕ, ∀ y : ℤ, m-y = k →
        p ^ k * μ.real (base m (t,y)) ≤ μ.real (base m (t,m)) from
      this (m-a).toNat a (by omega)
    intro k
    induction k with
    | zero =>
      intro y hy
      have h : y = m := by omega
      simp [h]
    | succ k ih =>
      intro y hy
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (base_step w hp y t (by omega : y < m))
        (pow_nonneg hp k)).trans (ih (y+1) (by omega))

  have peel_subset (m : ℤ) (x y : Pt) (h : x ≠ y) :
      both m x y ⊆ (⋃ k, dropTest (edgeAt x k) (both m (x+dir k) y)) ∪
        (⋃ k, dropTest (edgeAt y k) (both m x (y+dir k))) := by
    rintro c ⟨hx,hy⟩
    have ex (i : Bond) : band m ∩ active (setBit i false c) = (band m ∩ active c) \ {i} := by
      rw [remove_active]
      ext j
      exact and_assoc.symm
    rcases pair_peel (S := band m ∩ active c) (z := (0,0)) hx hy h with
        ⟨k,hk,hw,hb⟩|⟨k,hk,hw,hb⟩
    · refine Or.inl (Set.mem_iUnion.mpr ⟨k,hk.2,?_⟩)
      simp only [Set.mem_preimage,both,base,reach,Set.mem_ofPred_eq,Set.mem_inter_iff,ex]
      exact ⟨hw,hb⟩
    · refine Or.inr (Set.mem_iUnion.mpr ⟨k,hk.2,?_⟩)
      simp only [Set.mem_preimage,both,base,reach,Set.mem_ofPred_eq,Set.mem_inter_iff,ex]
      exact ⟨hw,hb⟩

  have four_sum (w : law μ p) (hp : 0 ≤ p) (x : Pt) (A : Fin 4 → Set Cfg)
      (ma : ∀ k, MeasurableSet (A k)) (ra : ∀ k, rising (A k)) :
      μ.real (⋃ k, dropTest (edgeAt x k) (A k)) ≤ ∑ k, p * μ.real (A k) := by
    have he : (⋃ k, dropTest (edgeAt x k) (A k)) =
        ⋃ k ∈ univ, dropTest (edgeAt x k) (A k) := by simp
    rw [he]
    exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k _ => law_peel w hp _ (ma k) (ra k))

  have joint_bound {x y : Pt} (w : law μ p) (hp : 0 ≤ p) (m : ℤ) (h : x ≠ y) :
      μ.real (both m x y) ≤ (∑ k, p * μ.real (both m (x+dir k) y)) +
        ∑ k, p * μ.real (both m x (y+dir k)) :=
    (measureReal_mono (peel_subset m x y h)).trans ((measureReal_union_le _ _).trans
      (add_le_add (four_sum w hp x _ (fun _ => both_meas _ _ _) (fun _ => both_rise _ _ _))
        (four_sum w hp y _ (fun _ => both_meas _ _ _) (fun _ => both_rise _ _ _))))

  /- Scaling by depth -/

  let cost (k : Fin 4) : ℝ := ![1/12,1/12,7/288,7/24] k
  let level (m : ℤ) (p : ℝ) (a : ℤ) : ℝ := (Real.sqrt p) ^ (m-a).toNat
  let wt (μ : Measure Cfg) (m : ℤ) (p : ℝ) (x y : Pt) :=
    level m p x.2 * level m p y.2 * μ.real (both m x y)

  have cost_pos (k : Fin 4) : 0 ≤ cost k := by fin_cases k <;> norm_num [cost]
  have cost_sum : ∑ k, cost k = 139/288 := by
    rw [Fin.sum_univ_four]
    change (1:ℝ)/12 + 1/12 + 7/288 + 7/24 = _
    norm_num

  have level_nn (m a : ℤ) (p : ℝ) : 0 ≤ level m p a := pow_nonneg (Real.sqrt_nonneg _) _
  have level_le (m a : ℤ) (p : ℝ) (hp : p ≤ 1/12) : level m p a ≤ 1 := by
    apply pow_le_one₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_one.mpr (by linarith)
  have level_up (m a : ℤ) (p : ℝ) (ha : a < m) :
      level m p a = level m p (a+1) * Real.sqrt p := by
    have h : (m-a).toNat = (m-(a+1)).toNat + 1 := by omega
    simp only [level,h,pow_succ]

  have level_translate {m : ℤ} {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1/12)
      (x : Pt) (k : Fin 4) (hx : (x+dir k).2 ≤ m) :
      level m p x.2 * p ≤ cost k * level m p (x+dir k).2 := by
    have hs : Real.sqrt p ≤ 7/24 := by
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    have hn := level_nn m x.2 p
    fin_cases k
    · change level m p x.2 * p ≤ 1/12 * level m p (x.2 + 0)
      rw [add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right h hn
    · change level m p x.2 * p ≤ 1/12 * level m p (x.2 + 0)
      rw [add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right h hn
    · change x.2 + 1 ≤ m at hx
      change level m p x.2 * p ≤ 7/288 * level m p (x.2 + 1)
      rw [level_up m x.2 p hx,mul_assoc,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (level_nn _ _ _)
      exact (mul_le_mul hs h hp (by norm_num)).trans (by norm_num)
    · change x.2 + -1 ≤ m at hx
      change level m p x.2 * p ≤ 7/24 * level m p (x.2 + -1)
      by_cases hx' : x.2 ≤ m
      · rw [level_up m (x.2 + -1) p (by omega),show x.2 + -1 + 1 = x.2 by omega]
        calc
          _ = Real.sqrt p * (level m p x.2 * Real.sqrt p) := by
            rw [mul_left_comm,← sq,Real.sq_sqrt hp]
          _ ≤ _ := mul_le_mul_of_nonneg_right hs (mul_nonneg hn (Real.sqrt_nonneg _))
      · have h0 : (m-x.2).toNat = 0 := by omega
        have h1 : (m-(x.2 + -1)).toNat = 0 := by omega
        simp only [level,h0,h1,pow_zero,one_mul,mul_one]
        linarith

  have wt_nn (μ : Measure Cfg) (m : ℤ) (p : ℝ) (x y : Pt) :
      0 ≤ wt μ m p x y :=
    mul_nonneg (mul_nonneg (level_nn _ _ _) (level_nn _ _ _)) measureReal_nonneg

  have wt_sym (μ : Measure Cfg) (m : ℤ) (p : ℝ) (x y : Pt) :
      wt μ m p x y = wt μ m p y x := by
    simp only [wt,both,mul_comm (level m p x.2) (level m p y.2),Set.inter_comm (base m x)]

  have wt_shift {m : ℤ} (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12)
      (x y : Pt) (k : Fin 4) :
      level m p x.2 * level m p y.2 * (p * μ.real (both m (x+dir k) y)) ≤
        cost k * wt μ m p (x+dir k) y := by
    by_cases hx : (x+dir k).2 ≤ m
    · unfold wt
      have ht := mul_le_mul_of_nonneg_right (level_translate hp h x k hx)
        (mul_nonneg (level_nn m y.2 p) (measureReal_nonneg (μ := μ) (s := both m (x+dir k) y)))
      calc
        _ = level m p x.2 * p * (level m p y.2 * μ.real (both m (x+dir k) y)) := by ring
        _ ≤ _ := ht
        _ = _ := by ring
    · have he : both m (x+dir k) y = ∅ :=
        Set.eq_empty_of_forall_notMem (fun c hc => hx (base_last hm hc.1))
      simp [wt,he]

  have wt_le (μ : Measure Cfg) [IsProbabilityMeasure μ] (m : ℤ) (p : ℝ)
      (h : p ≤ 1/12) (x y : Pt) : wt μ m p x y ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (level_le _ _ _ h) (level_nn _ _ _) (level_le _ _ _ h))
      measureReal_nonneg measureReal_le_one

  have wt_recur {m : ℤ} (w : law μ p) (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12)
      {x y : Pt} (hne : x ≠ y) :
      wt μ m p x y ≤ (∑ k, cost k * wt μ m p (x+dir k) y) +
        ∑ k, cost k * wt μ m p x (y+dir k) := by
    refine (mul_le_mul_of_nonneg_left (joint_bound w hp m hne)
      (mul_nonneg (level_nn m x.2 p) (level_nn m y.2 p))).trans ?_
    rw [mul_add,mul_sum,mul_sum]
    refine add_le_add (sum_le_sum (fun k _ => wt_shift hm hp h x y k)) (sum_le_sum ?_)
    intro k _
    rw [wt_sym,mul_comm (level m p x.2)]
    unfold both
    rw [Set.inter_comm]
    exact wt_shift hm hp h y x k

  have wt_diag {m : ℤ} (w : law μ p) (hp : 0 ≤ p) (hm : 0 ≤ m) (x : Pt) :
      wt μ m p x x ≤ μ.real (base m (x.1,m)) := by
    unfold wt both
    rw [Set.inter_self,← sq]
    unfold level
    rw [← pow_mul, Nat.mul_comm, pow_mul,Real.sq_sqrt hp]
    by_cases h : x.2 ≤ m
    · exact below_bound w hp _ _ h
    · have he : base m x = ∅ := Set.eq_empty_of_forall_notMem (fun c hc => h (base_last hm hc))
      rw [he,measureReal_empty,mul_zero]
      exact measureReal_nonneg

  /- Finite translates and weighted squares -/

  let rowPt (x : ℤ) (u : Pt) : Pt := (x + u.1, u.2)
  have row_add (x : ℤ) (u v : Pt) : rowPt x u + v = rowPt x (u + v) := by
    apply Prod.ext <;> simp [rowPt,Pt,add_assoc]

  let total (μ : Measure Cfg) (m : ℤ) (F : Finset ℤ) (a : ℤ) :=
    ∑ x ∈ F, μ.real (base m (x+a,m)) ^ 2
  let energy (μ : Measure Cfg) (m : ℤ) (F : Finset ℤ) :=
    ⨆ a : ℤ, total μ m F a
  let joint (μ : Measure Cfg) (m : ℤ) (p : ℝ) (F : Finset ℤ) (u v : Pt) :=
    ∑ x ∈ F, ∑ y ∈ F, wt μ m p (rowPt x u) (rowPt y v) ^ 2

  have contraction {a : ℝ} (ha : 0 ≤ a) (f g : Fin 4 → ℝ)
      (h : a ≤ (∑ k, cost k * f k) + ∑ k, cost k * g k) :
      149/144 * a^2 ≤ (∑ k, cost k * f k ^ 2) + ∑ k, cost k * g k ^ 2 := by
    have aux (b : Fin 4 → ℝ) :
        2*a * (∑ k, cost k * b k) ≤ (∑ k, cost k * b k ^ 2) + 139/288 * a^2 := by
      rw [← cost_sum,mul_sum,sum_mul,← sum_add_distrib]
      exact sum_le_sum (fun k _ => by
        nlinarith only [mul_nonneg (cost_pos k) (sq_nonneg (b k-a))])
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ha)
    linarith only [h',aux f,aux g]

  have total_le (μ : Measure Cfg) [IsProbabilityMeasure μ] (m : ℤ) (F : Finset ℤ) (a : ℤ) :
      total μ m F a ≤ energy μ m F := by
    refine le_ciSup (f := total μ m F) ?_ a
    refine ⟨(F.card:ℝ),?_⟩
    rintro _ ⟨b,rfl⟩
    calc
      _ ≤ ∑ _x ∈ F, (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        rw [sq]
        exact mul_le_one₀ measureReal_le_one measureReal_nonneg measureReal_le_one
      _ = _ := by simp

  have energy_nn (μ : Measure Cfg) [IsProbabilityMeasure μ] (m : ℤ) (F : Finset ℤ) :
      0 ≤ energy μ m F :=
    (sum_nonneg (fun _x _ => sq_nonneg _)).trans (total_le μ m F 0)

  have energy_cross (μ : Measure Cfg) [IsProbabilityMeasure μ] (m : ℤ) (F : Finset ℤ) (a b : ℤ) :
      ∑ x ∈ F, μ.real (base m (x+a,m)) * μ.real (base m (x+b,m)) ≤ energy μ m F := by
    have hh : 2 * (∑ x ∈ F, μ.real (base m (x+a,m)) * μ.real (base m (x+b,m))) ≤
        total μ m F a + total μ m F b := by
      unfold total
      rw [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun x _ => by
        nlinarith only [sq_nonneg (μ.real (base m (x+a,m)) - μ.real (base m (x+b,m)))]
    linarith only [hh,total_le μ m F a,total_le μ m F b]

  have weight_est {m : ℤ} (w : law μ p) (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12) (x y : Pt) :
      149/144 * wt μ m p x y ^ 2 ≤
        (if x = y then 149/144 * μ.real (base m (x.1,m)) ^ 2 else 0) +
        (∑ k, cost k * wt μ m p (x+dir k) y ^ 2) +
        ∑ k, cost k * wt μ m p x (y+dir k) ^ 2 := by
    by_cases he : x = y
    · subst y
      rw [if_pos rfl]
      have hs (f : Fin 4 → ℝ) : 0 ≤ ∑ k, cost k * f k ^ 2 :=
        sum_nonneg fun k _ => mul_nonneg (cost_pos _) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_nn _ _ _ _ _) (wt_diag w hp hm x) 2)
        (by norm_num : (0:ℝ) ≤ 149/144)).trans ?_
      exact (le_add_of_nonneg_right (hs (fun k => wt μ m p (x+dir k) x))).trans
        (le_add_of_nonneg_right (hs (fun k => wt μ m p x (x+dir k))))
    · rw [if_neg he,zero_add]
      exact contraction (wt_nn _ _ _ _ _) (fun k => wt μ m p (x+dir k) y)
        (fun k => wt μ m p x (y+dir k)) (wt_recur w hm hp h he)

  have diag_est (μ : Measure Cfg) [IsProbabilityMeasure μ] (m : ℤ) (F : Finset ℤ) (u v : Pt) :
      ∑ x ∈ F, ∑ y ∈ F, (if rowPt x u = rowPt y v then
        149/144 * μ.real (base m ((rowPt x u).1,m)) ^ 2 else 0) ≤
          149/144 * energy μ m F := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_le μ m F u.1) (by norm_num : (0:ℝ) ≤ 149/144))
    unfold total
    rw [mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    let b := 149/144 * μ.real (base m (x+u.1,m)) ^ 2
    calc
      _ ≤ ∑ y ∈ F, if x+u.1-v.1 = y then b else 0 := by
        refine sum_le_sum (fun y _ => ?_)
        by_cases he : rowPt x u = rowPt y v
        · have ha : x+u.1-v.1 = y := sub_eq_iff_eq_add.mpr (congrArg Prod.fst he)
          rw [if_pos he,if_pos ha]
        · rw [if_neg he]
          split
          · unfold b
            positivity
          · exact le_rfl
      _ ≤ _ := by
        rw [sum_ite_eq]
        split
        · exact le_rfl
        · positivity

  /- Bounding duplicate first contacts -/

  have add_cost (F : Finset ℤ) (f : ℤ → ℤ → Fin 4 → ℝ) (M : ℝ)
      (hf : ∀ k, ∑ x ∈ F, ∑ y ∈ F, f x y k ≤ M) :
      ∑ x ∈ F, ∑ y ∈ F, ∑ k, cost k * f x y k ≤ 139/288 * M := by
    have he (x : ℤ) : (∑ y ∈ F, ∑ k, cost k * f x y k) =
        ∑ k, ∑ y ∈ F, cost k * f x y k := sum_comm
    simp only [he]
    rw [sum_comm,← cost_sum,sum_mul]
    refine sum_le_sum (fun k _ => ?_)
    simpa only [mul_sum] using mul_le_mul_of_nonneg_left (hf k) (cost_pos k)

  have sup_bound {ι : Type} [Nonempty ι] (f : ι → ℝ) (b : ℝ) (hb : ∀ x, f x ≤ b)
      (a c d : ℝ) (h : c < d)
      (hf : ∀ M : ℝ, (∀ x, f x ≤ M) → ∀ x, d * f x ≤ a + c * M) (x : ι) :
      (d-c) * f x ≤ a := by
    let M := ⨆ y, f y
    have hle (y : ι) : f y ≤ M := le_ciSup (f := f)
      ⟨b,by rintro _ ⟨z,rfl⟩; exact hb z⟩ y
    by_cases hd : 0 < d
    · have hm : M ≤ (a+c*M)/d := ciSup_le fun y =>
        (le_div_iff₀ hd).mpr ((mul_comm _ _).le.trans (hf M hle y))
      have he := (le_div_iff₀ hd).mp hm
      nlinarith only [he,mul_le_mul_of_nonneg_left (hle x) (sub_nonneg.mpr h.le)]
    · have hx := hf M hle x
      nlinarith only [hx,mul_le_mul_of_nonpos_left (hle x) (le_trans h.le (not_lt.mp hd))]

  have joint_finite {p : ℝ} (μ : Measure Cfg) [IsProbabilityMeasure μ] (m : ℤ) (F : Finset ℤ)
      (h : p ≤ 1/12) (u v : Pt) : joint μ m p F u v ≤ (F.card:ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _x ∈ F, ∑ _y ∈ F, (1:ℝ) := by
        refine sum_le_sum (fun x _ => sum_le_sum (fun y _ => ?_))
        rw [sq]
        exact mul_le_one₀ (wt_le _ _ _ h _ _) (wt_nn _ _ _ _ _) (wt_le _ _ _ h _ _)
      _ = _ := by simp [sq]

  have joint_energy {m : ℤ} (w : law μ p) (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12) (F : Finset ℤ)
      (u v : Pt) : joint μ m p F u v ≤ 15 * energy μ m F := by
    let f := fun q : Pt × Pt => joint μ m p F q.1 q.2
    have q := sup_bound f ((F.card:ℝ)^2) (fun _ => joint_finite _ _ _ h _ _)
      (149/144 * energy μ m F) (139/144) (149/144) (by norm_num)
    have main : ∀ M : ℝ, (∀ o, f o ≤ M) → ∀ o, 149/144 * f o ≤
        149/144 * energy μ m F + 139/144 * M := by
      intro M hM o
      rcases o with ⟨l,r⟩
      have hL := add_cost F (fun x y k =>
        wt μ m p (rowPt x l + dir k) (rowPt y r) ^ 2) M
        (fun k => by simp only [row_add]; exact hM (l+dir k,r))
      have hR := add_cost F (fun x y k =>
        wt μ m p (rowPt x l) (rowPt y r + dir k) ^ 2) M
        (fun k => by simp only [row_add]; exact hM (l,r+dir k))
      have he := sum_le_sum (s := F) (fun x _ => sum_le_sum (s := F) (fun y _ =>
        weight_est w hm hp h (rowPt x l) (rowPt y r)))
      simp only [sum_add_distrib] at he
      simp only [f,joint,mul_sum]
      refine he.trans ?_
      have ha := add_le_add (add_le_add (diag_est μ m F l r) hL) hR
      refine ha.trans (le_of_eq ?_)
      ring
    have final := q main (u,v)
    change (149/144 - 139/144) * joint μ m p F u v ≤ _ at final
    linarith only [final,energy_nn μ m F]

  have duplicate_bound {m : ℤ} (w : law μ p) (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12)
      (F : Finset ℤ) (a : ℤ) :
      ∑ x ∈ F, ∑ y ∈ F, μ.real (both m (x+a,m) (y+a,m)) ^ 2 ≤ 15 * energy μ m F := by
    simpa [joint,wt,rowPt,level] using joint_energy w hm hp h F (a,m) (a,m)

  /- Finite inclusion-exclusion and lattice reflection -/

  have count_lower (μ : Measure Cfg) [IsProbabilityMeasure μ] (F : Finset ℤ)
      (A : ℤ → Set Cfg) (K : ℤ → ℤ → ℝ)
      (ha : ∀ x, MeasurableSet (A x)) (hk : ∀ x, 0 ≤ K x x)
      (h : ∀ x y, x ≠ y → μ.real (A x ∩ A y) ≤ K x y) :
      2 * (∑ x ∈ F, μ.real (A x)) ≤
        2 * μ.real (⋃ x ∈ F, A x) + ∑ x ∈ F, ∑ y ∈ F, K x y := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F haF ih =>
      let U := ⋃ x ∈ F, A x
      have h1 : μ.real (U ∩ A a) ≤ ∑ x ∈ F, μ.real (A x ∩ A a) := by
        have he : U ∩ A a = ⋃ x ∈ F, A x ∩ A a := by simp [U,Set.iUnion_inter]
        rw [he]
        exact measureReal_biUnion_finset_le _ _
      have h2 : μ.real (U ∩ A a) ≤ ∑ x ∈ F, K x a :=
        h1.trans (sum_le_sum (fun x hx => h x a (by rintro rfl; contradiction)))
      have h3 : μ.real (U ∩ A a) ≤ ∑ x ∈ F, K a x := by
        refine h1.trans (sum_le_sum (fun x hx => ?_))
        rw [Set.inter_comm]
        exact h a x (by rintro rfl; contradiction)
      have hu := measureReal_union_add_inter (μ := μ) (s := U) (ha a) (measure_ne_top _ _) (measure_ne_top _ _)
      have he : (⋃ x ∈ insert a F, A x) = U ∪ A a := by simp [U,Set.union_comm]
      rw [he]
      simp only [sum_insert haF,sum_add_distrib]
      change 2 * (∑ x ∈ F, μ.real (A x)) ≤ 2 * μ.real U + _ at ih
      linarith only [ih,hu,h2,h3,hk a]

  let reflect (n : ℤ) (x : Pt) : Pt := (x.1,n-x.2)
  let flipB (n : ℤ) (i : Bond) : Bond :=
    ((i.1.1,n-(other i).2),i.2)
  let flipped (n : ℤ) (A : Set Cfg) := (fun c : Cfg => c ∘ flipB n) ⁻¹' A
  let high (n m : ℤ) := {i : Bond | n-m ≤ i.1.2 ∧ n-m ≤ (other i).2}

  have reflect_twice (n : ℤ) (x : Pt) : reflect n (reflect n x) = x := by
    simp [reflect]

  have flip_twice (n : ℤ) (i : Bond) : flipB n (flipB n i) = i := by
    rcases i with ⟨⟨x,y⟩,k⟩
    fin_cases k <;> simp [flipB,other,e,Pt]
    ring

  have flip_rung (n m x : ℤ) : flipB n (rung m x) = rung (n-m-1) x := by
    simp [flipB,rung,other,e,Pt]
    ring

  have flip_inj (n : ℤ) : Function.Injective (flipB n) :=
    Function.LeftInverse.injective (f := flipB n) (g := flipB n) (flip_twice n)

  have flip_meas (n : ℤ) {A : Set Cfg} (ha : MeasurableSet A) : MeasurableSet (flipped n A) :=
    ha.preimage (show Measurable (fun c : Cfg => c ∘ flipB n) from
      measurable_pi_iff.mpr (fun i => measurable_pi_apply (flipB n i)))

  have flip_local (n m : ℤ) {A : Set Cfg} (h : localTo A (band m)) :
      localTo (flipped n A) (high n m) := by
    intro c d e
    apply h (c ∘ flipB n) (d ∘ flipB n)
    intro i hi
    apply e
    change i.1.2 ≤ m ∧ (other i).2 ≤ m at hi
    simp only [high,Set.mem_ofPred_eq,flipB,other,Pt,Prod.snd_add] at hi ⊢
    omega

  have joins_flip (n : ℤ) {i : Bond} {x y : Pt} (h : joins i x y) :
      joins (flipB n i) (reflect n x) (reflect n y) := by
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rcases i with ⟨⟨a,b⟩,k⟩ <;>
      fin_cases k <;> simp [joins,flipB,other,reflect,e,Pt] <;> omega

  have walk_flip (n : ℤ) {S T : Set Bond} {x y : Pt} (h : walk S x y)
      (hf : ∀ i ∈ S, flipB n i ∈ T) : walk T (reflect n x) (reflect n y) := by
    induction h with
    | refl => exact .refl
    | tail _ h' ih =>
      rcases h' with ⟨i,hi,hj⟩
      exact ih.tail ⟨flipB n i,hf i hi,joins_flip n hj⟩

  have lower_upper (w : law μ p) {n m : ℤ} (h : 2*m < n)
      {A B : Set Cfg} (la : localTo A (band m)) (lb : localTo B (band m))
      (ma : MeasurableSet A) (mb : MeasurableSet B) :
      μ.real (A ∩ flipped n B) = μ.real A * μ.real B := by
    have he : Disjoint (band m) (high n m) := Set.disjoint_left.mpr
      (fun _ hl hu => (not_lt_of_ge (le_trans hu.1 hl.1)) (by omega))
    rw [law_mul w he la (flip_local _ _ lb) ma (flip_meas _ mb)]
    unfold flipped
    rw [law_invariant w _ (flip_inj n) mb]

  /- Two facing boundary edges -/

  let bars (n m x y : ℤ) := onSet (rung m x) ∩ onSet (rung (n-m-1) y)
  let ends (n m x y : ℤ) := ({rung m x} : Set Bond) ∪ {rung (n-m-1) y}
  let meetAt (n m x y : ℤ) :=
    bars n m x y ∩ (base m (x,m) ∩ flipped n (base m (y,m)))
  let price (n m : ℤ) (p : ℝ) := if n = 2*m+1 then p else p^2

  have base_local (m : ℤ) (x : Pt) : localTo (base m x) (band m) := reach_local _ _ _

  have bars_local (n m x y : ℤ) : localTo (bars n m x y) (ends n m x y) :=
    local_inter (on_local _) (on_local _)

  have bars_meas (n m x y : ℤ) : MeasurableSet (bars n m x y) :=
    (on_meas _).inter (on_meas _)

  have meet_meas (n m x y : ℤ) : MeasurableSet (meetAt n m x y) :=
    (bars_meas _ _ _ _).inter ((base_meas _ _).inter (flip_meas _ (base_meas _ _)))

  have ends_out {n m : ℤ} (hn : 2*m < n) (x y : ℤ) :
      Disjoint (ends n m x y) (band m ∪ high n m) := by
    apply Set.disjoint_left.mpr
    intro i hi
    rcases hi with (h|h) <;> rw [Set.mem_singleton_iff] at h <;> subst i <;>
      simp [band,high,rung,other,e,Pt] <;> omega

  have price_nn (hp : 0 ≤ p) (n m : ℤ) : 0 ≤ price n m p := by
    unfold price
    split <;> positivity

  have bars_cost {n m : ℤ} (w : law μ p) (hp : 0 ≤ p) {x y : ℤ} (ne : rung m x ≠ rung (n-m-1) y) :
      μ.real (bars n m x y) = p^2 := by
    have h : Disjoint ({rung m x} : Set Bond) {rung (n-m-1) y} :=
      Set.disjoint_singleton_left.mpr ne
    unfold bars
    rw [law_mul w h (on_local _) (on_local _) (on_meas _) (on_meas _),
      law_on_prob w hp,law_on_prob w hp,sq]

  have bars_diag (w : law μ p) (hp : 0 ≤ p) (n m x : ℤ) :
      μ.real (bars n m x x) = price n m p := by
    unfold price
    split
    · rename_i he
      unfold bars
      rw [show n-m-1 = m by omega,Set.inter_self,law_on_prob w hp]
    · exact bars_cost w hp (fun he => by
        have : m = n-m-1 := congrArg (fun i : Bond => i.1.2) he
        omega)

  have meet_eq {n m : ℤ} (w : law μ p) (hn : 2*m < n) (x y : ℤ) :
      μ.real (meetAt n m x y) =
        μ.real (bars n m x y) * (μ.real (base m (x,m)) * μ.real (base m (y,m))) := by
    unfold meetAt
    rw [law_mul w (ends_out hn _ _) (bars_local _ _ _ _)
      (local_inter (base_local _ _) (flip_local _ _ (base_local _ _))) (bars_meas _ _ _ _)
      ((base_meas _ _).inter (flip_meas _ (base_meas _ _))),
      lower_upper w hn (base_local _ _) (base_local _ _) (base_meas _ _) (base_meas _ _)]

  have meet_diag {n m : ℤ} (w : law μ p) (hp : 0 ≤ p) (hn : 2*m < n) (x : ℤ) :
      μ.real (meetAt n m x x) = price n m p * μ.real (base m (x,m)) ^ 2 := by
    rw [meet_eq w hn,bars_diag w hp,sq]

  have meet_off {n m : ℤ} (w : law μ p) (hp : 0 ≤ p) (hn : 2*m+1 < n) (x y : ℤ) :
      μ.real (meetAt n m x y) =
        p^2 * (μ.real (base m (x,m)) * μ.real (base m (y,m))) := by
    rw [meet_eq w (by omega : 2*m < n)]
    have h : rung m x ≠ rung (n-m-1) y := fun he => by
      have : m = n-m-1 := congrArg (fun i : Bond => i.1.2) he
      omega
    rw [bars_cost w hp h]

  have meet_pair {n m : ℤ} (w : law μ p) (hp : 0 ≤ p) (hn : 2*m < n) (x y : ℤ) (hne : x ≠ y) :
      μ.real (meetAt n m x x ∩ meetAt n m y y) =
        price n m p ^ 2 * μ.real (both m (x,m) (y,m)) ^ 2 := by
    let A := both m (x,m) (y,m)
    have e : meetAt n m x x ∩ meetAt n m y y =
        (bars n m x x ∩ bars n m y y) ∩ (A ∩ flipped n A) := by
      ext c
      simp only [meetAt,A,both,flipped,Set.mem_inter_iff,Set.mem_preimage]
      constructor
      · rintro ⟨⟨a,b,d⟩,e,f,g⟩
        exact ⟨⟨a,e⟩,⟨b,f⟩,d,g⟩
      · rintro ⟨⟨a,e⟩,⟨b,f⟩,d,g⟩
        exact ⟨⟨a,b,d⟩,e,f,g⟩
    have hdis : Disjoint (ends n m x x) (ends n m y y) := by
      refine Set.disjoint_left.mpr ?_
      intro i hi hj
      have e1 : i.1.1 = x := by rcases hi with (rfl|rfl) <;> rfl
      have e2 : i.1.1 = y := by rcases hj with (rfl|rfl) <;> rfl
      exact hne (e1.symm.trans e2)
    have hbo : Disjoint (ends n m x x ∪ ends n m y y) (band m ∪ high n m) :=
      Set.disjoint_union_left.mpr ⟨ends_out hn x x,ends_out hn y y⟩
    have ha : localTo A (band m) :=
      fun c d h => and_congr (base_local _ _ c d h) (base_local _ _ c d h)
    have ma : MeasurableSet A := both_meas _ _ _
    rw [e,law_mul w hbo (local_inter (bars_local _ _ _ _) (bars_local _ _ _ _))
        (local_inter ha (flip_local _ _ ha)) ((bars_meas _ _ _ _).inter (bars_meas _ _ _ _))
        (ma.inter (flip_meas _ ma)),lower_upper w hn ha ha ma ma,
      law_mul w hdis (bars_local _ _ _ _) (bars_local _ _ _ _) (bars_meas _ _ _ _) (bars_meas _ _ _ _),
      bars_diag w hp,bars_diag w hp,sq,sq]

  /- Lower bounds at odd and even distances -/

  let tau (μ : Measure Cfg) (n : ℤ) := μ.real {c | Connected c (0,n)}

  have rung_step (c : Cfg) (a x : ℤ) (h : c ∈ onSet (rung a x)) :
      step (active c) (x,a) (x,a+1) :=
    ⟨rung a x,h,Or.inl ⟨rfl,by simp [other,rung,e,Prod.mk_add_mk,Pt]⟩⟩

  have meet_connect {n m : ℤ} (hn : 2*m < n) (hn' : n ≤ 2*m+2) (x : ℤ) :
      meetAt n m x x ⊆ {c | Connected c (0,n)} := by
    rintro c ⟨⟨hb,ht⟩,h1,h2⟩
    have wa : walk (active c) (0,0) (x,m) :=
      walk_mono (Set.inter_subset_right (s := band m)) h1
    have wb : walk (band m ∩ active (c ∘ flipB n)) (0,0) (x,m) := h2
    have wu : walk (active c) (0,n) (x,n-m) := by
      simpa only [reflect,sub_zero] using
        (walk_flip (T := active c) n wb (fun _ hi => hi.2))
    have hstep : walk (active c) (0,0) (x,n-m) := by
      by_cases he : n = 2*m+1
      · rw [show n-m = m+1 by omega]
        exact wa.tail (rung_step c m x hb)
      · have hr := rung_step c (n-m-1) x ht
        rw [show n-m-1 = m+1 by omega] at hr
        rw [show n-m = m+1+1 by omega]
        exact (wa.tail (rung_step c m x hb)).tail hr
    exact (conn c _).mpr (hstep.trans (walk_rev wu))

  have lower_total {n m : ℤ} (w : law μ p) (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12)
      (hn : 2*m < n) (hn' : n ≤ 2*m+2) (F : Finset ℤ) (a : ℤ) :
      2 * price n m p * total μ m F a ≤
        2 * tau μ n + price n m p ^ 2 * (15 * energy μ m F) := by
    let A := fun x => meetAt n m (x+a) (x+a)
    let K := fun x y => price n m p ^ 2 * μ.real (both m (x+a,m) (y+a,m)) ^ 2
    have h1 : ∀ x y, x ≠ y → μ.real (A x ∩ A y) ≤ K x y :=
      fun x y he => (meet_pair w hp hn (x+a) (y+a) (by omega)).le
    have h2 := count_lower μ F A K (fun _ => meet_meas _ _ _ _) (fun _ => by unfold K; positivity) h1
    have he : (∑ x ∈ F, μ.real (A x)) = price n m p * total μ m F a := by
      simp only [A,meet_diag w hp hn,total,mul_sum]
    have he' : (∑ x ∈ F, ∑ y ∈ F, K x y) ≤ price n m p ^ 2 * (15 * energy μ m F) := by
      simpa only [K,mul_sum] using
        mul_le_mul_of_nonneg_left (duplicate_bound w hm hp h F a) (sq_nonneg (price n m p))
    have hl : μ.real (⋃ x ∈ F, A x) ≤ tau μ n := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      exact Set.iUnion_subset (fun x => Set.iUnion_subset (fun _ => meet_connect hn hn' (x+a)))
    rw [he,← mul_assoc] at h2
    exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) he')

  have lower_energy {n m : ℤ} (w : law μ p) (hm : 0 ≤ m) (hp : 0 ≤ p) (h : p ≤ 1/12)
      (hn : 2*m < n) (hn' : n ≤ 2*m+2) (F : Finset ℤ) :
      (price n m p - 15/2 * price n m p ^ 2) * energy μ m F ≤ tau μ n := by
    have hn0 : 0 ≤ tau μ n := measureReal_nonneg
    rcases (price_nn hp n m).eq_or_lt with he | hpos
    · rw [← he]
      simpa using hn0
    have h2 : 0 < 2 * price n m p := by positivity
    have ht : energy μ m F ≤ (2 * tau μ n + price n m p ^ 2 * (15 * energy μ m F)) /
        (2 * price n m p) :=
      ciSup_le fun a => (le_div_iff₀ h2).mpr (by
        rw [mul_comm]
        exact lower_total w hm hp h hn hn' F a)
    linarith only [(le_div_iff₀ h2).mp ht]

  /- Splitting a walk at its first contact -/

  let hit (S : Set Bond) (m x : ℤ) :=
    rung m x ∈ S ∧ walk (band m ∩ S) (0,0) (x,m)

  have hit_mono {S T : Set Bond} {m x : ℤ} (h : hit S m x) (st : S ⊆ T) :
      hit T m x := ⟨st h.1,walk_mono (Set.inter_subset_inter_right _ st) h.2⟩

  have hit_meet {n m x y : ℤ} {c : Cfg} (a : hit (active c) m x)
      (b : hit (active (c ∘ flipB n)) m y) : c ∈ meetAt n m x y := by
    refine ⟨⟨a.1,?_⟩,a.2,b.2⟩
    have hc : c (flipB n (rung m y)) = true := b.1
    rw [flip_rung] at hc
    exact hc

  have joins_step {x y : Pt} {m : ℤ} {i : Bond} (hj : joins i x y)
      (hx : x.2 ≤ m) (hy : m < y.2) :
      i = rung m x.1 ∧ x = (x.1,m) ∧ y = (x.1,m+1) := by
    obtain ⟨k,rfl,rfl⟩ := join_index hj
    rcases x with ⟨a,b⟩
    fin_cases k <;> simp [edgeAt,dir,rung,Prod.mk_add_mk,Pt,Bond] at hx hy ⊢ <;> omega

  have join_band {x y : Pt} {m : ℤ} {i : Bond} (hj : joins i x y)
      (hx : x.2 ≤ m) (hy : y.2 ≤ m) : i ∈ band m := by
    change i.1.2 ≤ m ∧ (other i).2 ≤ m
    rcases hj with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩

  have peel_head {u v : Pt} {S : Set Bond} (h : walk S u v) (hne : u ≠ v) :
      ∃ i ∈ S, ∃ z, joins i u z ∧ walk (S \ {i}) z v := by
    rcases walk_stop (walk_rev h) (· = u) hne.symm with ⟨hn,_⟩|⟨a,b,i,rfl,hi,hj,hw⟩
    · exact (hn rfl).elim
    exact ⟨i,hi,b,hj,walk_rev (walk_mono (avoid_hit (P := (· = a)) hj rfl) hw)⟩

  have split_walk {m : ℤ} {v : Pt} (hv : m < v.2) (s : Finset Bond) (u : Pt)
      (hu : u.2 ≤ m) (hw : walk (s : Set Bond) u v) :
      ∃ x : ℤ, ∃ T : Set Bond, T ⊆ ↑s ∧ rung m x ∈ (↑s : Set Bond) \ T ∧
        walk (band m ∩ ((↑s : Set Bond) \ T)) u (x,m) ∧ walk T (x,m+1) v := by
    induction s using Finset.strongInductionOn generalizing u with
    | _ s ih =>
      obtain ⟨i,hi,z,hj,hz⟩ := peel_head hw (fun he => by rw [he] at hu; omega)
      by_cases h : z.2 ≤ m
      · have h' : walk (↑(s.erase i) : Set Bond) z v := by rw [coe_erase]; exact hz
        obtain ⟨x,T,ht,hr,hb,hw'⟩ := ih (s.erase i) (erase_ssubset hi) z h h'
        rw [coe_erase] at ht hr hb
        have hs : ((s : Set Bond) \ {i}) \ T ⊆ ((s : Set Bond) \ T) :=
          fun _ h => ⟨h.1.1,h.2⟩
        refine ⟨x,T,ht.trans Set.sdiff_subset,hs hr,?_,hw'⟩
        refine (walk_mono (Set.inter_subset_inter_right _ hs) hb).head ⟨i,⟨join_band hj hu h,hi,?_⟩,hj⟩
        exact fun ht' => (ht ht').2 rfl
      · obtain ⟨he,hu',hz'⟩ := joins_step hj hu (lt_of_not_ge h)
        refine ⟨u.1,↑s \ {i},Set.sdiff_subset,?_,?_,?_⟩
        · rw [← he]
          exact ⟨hi,fun hl => hl.2 rfl⟩
        · rw [← hu']
        · rw [← hz']
          exact hz

  have split_hit {S : Set Bond} {m : ℤ} {v : Pt} (hm : 0 ≤ m) (hv : m < v.2)
      (h : walk S (0,0) v) :
      ∃ x : ℤ, ∃ T : Set Bond, T ⊆ S ∧ hit (S \ T) m x ∧ walk T (x,m+1) v := by
    obtain ⟨s,hs,hw⟩ := walk_finite h
    obtain ⟨x,T,ht,hr,hb,hw'⟩ := split_walk hv s (0,0) hm hw
    refine ⟨x,T,ht.trans hs,hit_mono (S := (s : Set Bond) \ T) ⟨hr,hb⟩ ?_,hw'⟩
    exact fun i hi => ⟨hs hi.1,hi.2⟩

  /- Measurable disjoint connections -/

  let blank (s : Finset Bond) (c : Cfg) : Cfg := fun i => if i ∈ s then false else c i

  let bridge (n m x : ℤ) (u : Pt) : Set Cfg := {c |
    ∃ (y : ℤ) (s : Finset Bond), (s : Set Bond) ⊆ active c ∧
      walk (s : Set Bond) u (y,n-m-1) ∧ blank s c ∈ meetAt n m x y}

  have blank_meas (s : Finset Bond) : Measurable (blank s) := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    by_cases h : i ∈ s
    · simp only [blank,if_pos h]
      exact measurable_const
    · simp only [blank,if_neg h]
      exact measurable_pi_apply _

  have blank_active (s : Finset Bond) (c : Cfg) :
      active (blank s c) = active c \ (s : Set Bond) := by
    ext i
    by_cases h : i ∈ s <;> simp [active,blank,h]

  have blank_erase (s : Finset Bond) (c : Cfg) {i : Bond} (hi : i ∈ s) :
      blank (s.erase i) (setBit i false c) = blank s c := by
    funext j
    by_cases h : j = i
    · subst j
      simp [blank,setBit,hi]
    · simp [blank,setBit,h]

  have meet_rise (n m x y : ℤ) : rising (meetAt n m x y) := by
    intro c d h hc
    have h' : active (c ∘ flipB n) ⊆ active (d ∘ flipB n) := fun i hi => h (a := flipB n i) hi
    exact ⟨⟨h hc.1.1,h hc.1.2⟩,reach_inc _ _ _ h hc.2.1,reach_inc _ _ _ h' hc.2.2⟩

  have bridge_rise (n m x : ℤ) (u : Pt) : rising (bridge n m x u) := by
    rintro c d h ⟨y,s,hs,hw,hb⟩
    refine ⟨y,s,hs.trans h,hw,meet_rise n m x y ?_ hb⟩
    rw [blank_active,blank_active]
    exact fun i hh => ⟨h hh.1,hh.2⟩

  have bridge_meas (n m x : ℤ) (u : Pt) : MeasurableSet (bridge n m x u) := by
    let W := fun y : ℤ => {s : Finset Bond | walk (s : Set Bond) u (y,n-m-1)}
    have he : bridge n m x u =
        ⋃ y, ⋃ s ∈ W y, (⋂ i ∈ s, onSet i) ∩ (blank s ⁻¹' meetAt n m x y) := by
      ext c
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter]
      constructor
      · rintro ⟨y,s,hs,hw,hb⟩
        exact ⟨y,s,hw,fun i hi => hs hi,hb⟩
      · rintro ⟨y,s,hw,hs,hb⟩
        exact ⟨y,s,fun i hi => hs i hi,hw,hb⟩
    rw [he]
    refine MeasurableSet.iUnion (fun y => MeasurableSet.iUnion (fun s => MeasurableSet.iUnion
      (fun _ => MeasurableSet.inter ?_ ((meet_meas _ _ _ _).preimage (blank_meas _)))))
    exact MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun _ => on_meas _))

  have conn_bridge {m n : ℤ} (hm : 0 ≤ m) (hn : 2*m+1 < n) :
      {c | Connected c (0,n)} ⊆ ⋃ x, bridge n m x (x,m+1) := by
    intro c hc
    have hw := (conn c (0,n)).mp hc
    obtain ⟨x,T,ht,hx,hw'⟩ := split_hit hm (by change m < n; omega) hw
    let U := flipB n ⁻¹' T
    have hu : walk U (0,0) (x,n-(m+1)) := by
      have hflip : ∀ i ∈ T, flipB n i ∈ U := by
        intro i hi
        change flipB n (flipB n i) ∈ T
        rwa [flip_twice]
      simpa only [reflect,sub_self] using walk_flip n (walk_rev hw') hflip
    obtain ⟨y,V,hv,hy,hw''⟩ := split_hit hm (by change m < n-(m+1); omega) hu
    let W := flipB n ⁻¹' V
    have hw3 : walk W (x,m+1) (y,n-m-1) := by
      have hflip : ∀ i ∈ V, flipB n i ∈ W := by
        intro i hi
        change flipB n (flipB n i) ∈ V
        rwa [flip_twice]
      have h := walk_flip n (walk_rev hw'') hflip
      simpa only [reflect,show n-(n-m-1) = m+1 by omega,show n-(m+1) = n-m-1 by omega] using h
    obtain ⟨s,hs,ws⟩ := walk_finite hw3
    have hst : (s : Set Bond) ⊆ T := by
      intro i hi
      have h : flipB n (flipB n i) ∈ T := hv (hs hi)
      rwa [flip_twice] at h
    refine Set.mem_iUnion.mpr ⟨x,y,s,hst.trans ht,ws,hit_meet (hit_mono hx ?_) (hit_mono hy ?_)⟩
    · rw [blank_active]
      exact fun i hi => ⟨hi.1, fun h => hi.2 (hst h)⟩
    · intro i hi
      change flipB n i ∈ active (blank s c)
      rw [blank_active]
      refine ⟨ht hi.1,fun h => hi.2 ?_⟩
      have hh : flipB n (flipB n i) ∈ V := hs h
      rwa [flip_twice] at hh

  /- Upper bounds from the middle segment -/

  let terminal (n m x : ℤ) (u : Pt) := if u.2 = n-m-1 then meetAt n m x u.1 else ∅
  let sumBr (μ : Measure Cfg) (n m : ℤ) (F : Finset ℤ) (u : Pt) :=
    ∑ x ∈ F, μ.real (bridge n m x (rowPt x u))

  have bridge_peel (n m x : ℤ) (u : Pt) :
      bridge n m x u ⊆ terminal n m x u ∪
        (⋃ k, dropTest (edgeAt u k) (bridge n m x (u+dir k))) := by
    rintro c ⟨y,s,hs,hw,hb⟩
    by_cases he : u = (y,n-m-1)
    · subst u
      left
      unfold terminal
      rw [if_pos rfl]
      exact meet_rise n m x y (by rw [blank_active]; exact Set.sdiff_subset) hb
    · right
      obtain ⟨k,hk,hk'⟩ := walk_peel (walk_rev hw) (Ne.symm he)
      let i := edgeAt u k
      have hi : i ∈ s := hk
      refine Set.mem_iUnion.mpr ⟨k,hs hk,y,s.erase i,?_,?_,?_⟩
      · rw [remove_active,coe_erase]
        exact fun j hj => ⟨hs hj.1,hj.2⟩
      · rw [coe_erase]
        exact walk_rev hk'
      · rw [blank_erase s c hi]
        exact hb

  have sumBr_bound {n m : ℤ} (w : law μ p) (hp : 0 ≤ p) (hn : 2*m+1 < n)
      (F : Finset ℤ) (u : Pt) :
      sumBr μ n m F u ≤ (if u.2 = n-m-1 then p^2 * energy μ m F else 0) +
        ∑ k, p * sumBr μ n m F (u+dir k) := by
    have aux (x : ℤ) (z : Pt) :
        μ.real (bridge n m x z) ≤ μ.real (terminal n m x z) +
          ∑ k, p * μ.real (bridge n m x (z+dir k)) :=
      (measureReal_mono (bridge_peel n m x z)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (four_sum w hp z _ (fun _ => bridge_meas _ _ _ _)
          (fun _ => bridge_rise _ _ _ _))))
    have hsum := sum_le_sum (s := F) (fun x _ => aux x (rowPt x u))
    rw [sum_add_distrib] at hsum
    refine hsum.trans (add_le_add ?_ ?_)
    · by_cases he : u.2 = n-m-1
      · have ht := mul_le_mul_of_nonneg_left (energy_cross μ m F 0 u.1) (sq_nonneg p)
        have eq (x : ℤ) : terminal n m x (rowPt x u) = meetAt n m x (x+u.1) :=
          if_pos (show (rowPt x u).2 = n-m-1 from he)
        rw [if_pos he]
        simpa only [eq,meet_off w hp hn,add_zero,mul_sum] using ht
      · simp [terminal,rowPt,he]
    · rw [sum_comm]
      simp only [sumBr,mul_sum,row_add,le_refl]

  have sumBr_sup {n m : ℤ} (w : law μ p) (hp : 0 ≤ p) (h : p ≤ 1/12) (hn : 2*m+1 < n)
      (F : Finset ℤ) (u : Pt) :
      sumBr μ n m F u ≤ 3/2 * p^2 * energy μ m F := by
    have hb (z : Pt) : sumBr μ n m F z ≤ F.card := by
      calc
        _ ≤ ∑ _x ∈ F, (1:ℝ) := sum_le_sum fun _ _ => measureReal_le_one
        _ = _ := by simp
    have hs : (1-4*p) * sumBr μ n m F u ≤ p^2 * energy μ m F := by
      refine sup_bound _ _ hb _ (4*p) 1 (by linarith) ?_ u
      intro M hM z
      rw [one_mul]
      refine (sumBr_bound w hp hn F z).trans (add_le_add ?_ ?_)
      · split
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (energy_nn μ m F)
      · calc
          _ ≤ ∑ _k : Fin 4, p * M :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM _) hp
          _ = _ := by simp; ring
    have ht : 0 ≤ sumBr μ n m F u := sum_nonneg fun _ _ => measureReal_nonneg
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr h) ht]

  have sumBr_one (w : law μ p) (hp : 0 ≤ p) (h : p ≤ 1/12)
      (F : Finset ℤ) (m : ℤ) :
      sumBr μ (2*m+3) m F (0,m+1) ≤ 6*p^3 * energy μ m F := by
    have hn : 2*m+1 < 2*m+3 := by omega
    have hs := sumBr_bound w hp hn F (0,m+1)
    rw [if_neg (show ((0,m+1) : Pt).2 ≠ 2*m+3-m-1 by simp; omega),zero_add] at hs
    exact hs.trans (calc
      _ ≤ ∑ _k : Fin 4, p * (3/2*p^2 * energy μ m F) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sumBr_sup w hp h hn F _) hp
      _ = _ := by simp; ring)

  /- The uniform ratio inequality -/

  have finite_to_all (μ : Measure Cfg) [IsProbabilityMeasure μ] (A : Set Cfg)
      (B : ℤ → Set Cfg) (r : ℝ) (h : A ⊆ ⋃ i, B i)
      (hf : ∀ F : Finset ℤ, (∑ i ∈ F, μ.real (B i)) ≤ r) :
      μ.real A ≤ r := by
    let U := fun F : Finset ℤ => ⋃ i ∈ F, B i
    have hU : Monotone U :=
      fun _ _ ht => Set.iUnion_subset fun i => Set.iUnion_subset fun hi =>
        fun _ hc => Set.mem_iUnion₂.mpr ⟨i,ht hi,hc⟩
    have ha : A ⊆ ⋃ F, U F := by
      refine h.trans (Set.iUnion_subset (fun i => ?_))
      intro c hc
      exact Set.mem_iUnion.mpr ⟨{i},Set.mem_iUnion₂.mpr ⟨i,mem_singleton_self _,hc⟩⟩
    have he : μ A ≤ ENNReal.ofReal r := by
      refine (measure_mono ha).trans ?_
      rw [hU.measure_iUnion]
      refine iSup_le (fun F => ?_)
      have hu : μ.real (U F) ≤ r := (measureReal_biUnion_finset_le F B).trans (hf F)
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal hu
    have hr : 0 ≤ r := by simpa using hf ∅
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal hr).le

  have upper_to_all {m n : ℤ} (hm : 0 ≤ m) (hn : 2*m+1 < n) (r : ℝ)
      (h : ∀ F : Finset ℤ, sumBr μ n m F (0,m+1) ≤ r) : tau μ n ≤ r := by
    refine finite_to_all μ _ _ r (conn_bridge hm hn) ?_
    intro F
    simpa only [sumBr,rowPt,add_zero] using h F

  have origin_case (w : law μ p) (hp : 0 ≤ p) : tau μ 1 ≤ 7*p*tau μ 0 := by
    have he : tau μ 0 = 1 := by
      have hu : {c | Connected c (0,(0:ℤ))} = Set.univ :=
        Set.eq_univ_of_forall (fun _ => Relation.ReflTransGen.refl)
      unfold tau
      rw [hu,probReal_univ]
    have ha : {c | Connected c (0,(1:ℤ))} ⊆ ⋃ k ∈ univ, onSet (edgeAt (0,1) k) := by
      intro c hc
      obtain ⟨k,hk,_⟩ := walk_peel ((conn c _).mp hc) (by simp [Pt])
      exact Set.mem_iUnion₂.mpr ⟨k,mem_univ _,hk⟩
    rw [he,mul_one]
    refine (measureReal_mono ha (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    simp [law_on_prob w hp]
    linarith

  have odd_to_even (w : law μ p) (hp : 0 ≤ p) (h : p ≤ 1/12) (m : ℤ) (hm : 0 ≤ m) :
      tau μ (2*m+2) ≤ 7*p*tau μ (2*m+1) := by
    have hn : 2*m+1 < 2*m+2 := by omega
    refine upper_to_all hm hn _ (fun F => (sumBr_sup w hp h hn F _).trans ?_)
    have hl := lower_energy w hm hp h (show 2*m < 2*m+1 by omega) hn.le F
    unfold price at hl
    rw [if_pos rfl] at hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 7*p))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (energy_nn _ _ _)
    nlinarith only [sq_nonneg p,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr h)]

  have even_to_odd (w : law μ p) (hp : 0 ≤ p) (h : p ≤ 1/12) (m : ℤ) (hm : 0 ≤ m) :
      tau μ (2*m+3) ≤ 7*p*tau μ (2*m+2) := by
    refine upper_to_all hm (by omega : 2*m+1 < 2*m+3) _ (fun F => (sumBr_one w hp h F m).trans ?_)
    have hl := lower_energy w hm hp h (show 2*m < 2*m+2 by omega) le_rfl F
    unfold price at hl
    rw [if_neg (show 2*m+2 ≠ 2*m+1 by omega)] at hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 7*p))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (energy_nn _ _ _)
    have ht : p^2 ≤ (1/12:ℝ)^2 := pow_le_pow_left₀ hp h _
    nlinarith only [pow_nonneg hp 3,mul_nonneg (pow_nonneg hp 3) (sub_nonneg.mpr ht)]

  have small_p (w : law μ p) (hp : 0 ≤ p) (h : p ≤ 1/12) (n : ℤ) (hn : 0 ≤ n) :
      tau μ (n+1) ≤ 7*p*tau μ n := by
    by_cases he : n = 0
    · subst n
      simpa using origin_case w hp
    let m := (n-1)/2
    have hm : 0 ≤ m := by unfold m; omega
    have hcase : n = 2*m+1 ∨ n = 2*m+2 := by unfold m; omega
    rcases hcase with e|e
    · rw [e,show 2*m+1+1 = 2*m+2 by omega]
      exact odd_to_even w hp h m hm
    · rw [e,show 2*m+2+1 = 2*m+3 by omega]
      exact even_to_odd w hp h m hm

  /- The vertical path and positive lower bound -/

  have direct (w : law μ p)
      (hp : 0 ≤ p) (n : ℕ) : p^n ≤ tau μ n := by
    have he : base (n:ℤ) (0,0) = Set.univ := Set.eq_univ_of_forall (fun c => .refl)
    have h := below_bound w hp 0 0 (show (0:ℤ) ≤ n by omega)
    rw [he,probReal_univ,mul_one,sub_zero,Int.toNat_natCast] at h
    refine h.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro c hc
    exact (conn c _).mpr (walk_mono (Set.inter_subset_right (s := band (n:ℤ))) hc)

  have w : law μ p := ⟨hi,he⟩
  refine ⟨connected_meas,fun f hf A ha => law_invariant w f hf ha,?_⟩
  intro hp h j
  exact ⟨small_p w hp h _ (by omega),direct w hp j⟩

/- At heights 0, n, n+1, 2n+1, let X mean the first point connects
only to the nearer of the middle two, and Y only to the farther.
The map f reflects all bonds in the perpendicular bisector.
The four-point observable is related to Section 5 of Y. Shmalo,
Nearby connection probabilities in planar percolation, Zenodo 24996597.
Here the two comparisons are separate and n is unrestricted above. -/

/-- Both outer sites attach to different middle sites. Compare the
two possible pairings, with two distinct clusters. -/
def H1 : Prop :=
  ∀ (μ : Measure (((ℤ × ℤ) × Fin 2) → Bool)) [IsProbabilityMeasure μ] (p : ℝ),
    1/12 < p → p ≤ 1 →
    iIndepFun (fun (i : ((ℤ × ℤ) × Fin 2)) (c : (((ℤ × ℤ) × Fin 2) → Bool)) => c i) μ →
    (∀ i : ((ℤ × ℤ) × Fin 2), μ {c | c i = true} = ENNReal.ofReal p) →
    ∀ n : ℕ, 0 < n →
    let A := {c : (((ℤ × ℤ) × Fin 2) → Bool) | Connected c (0,(n:ℤ))}
    let B := {c : (((ℤ × ℤ) × Fin 2) → Bool) | Connected c (0,(n:ℤ)+1)}
    let f := fun (c : (((ℤ × ℤ) × Fin 2) → Bool)) (i : ((ℤ × ℤ) × Fin 2)) =>
      c ((i.1.1,2*(n:ℤ)+1-(i.1+e i.2).2),i.2)
    let X := A \ B
    let Y := B \ A
    μ.real (Y ∩ f ⁻¹' Y) ≤ μ.real (X ∩ f ⁻¹' X)

/-- Just one outer site attaches to a middle site. The other outer
site is connected to neither middle site. -/
def H2 : Prop :=
  ∀ (μ : Measure (((ℤ × ℤ) × Fin 2) → Bool)) [IsProbabilityMeasure μ] (p : ℝ),
    1/12 < p → p ≤ 1 →
    iIndepFun (fun (i : ((ℤ × ℤ) × Fin 2)) (c : (((ℤ × ℤ) × Fin 2) → Bool)) => c i) μ →
    (∀ i : ((ℤ × ℤ) × Fin 2), μ {c | c i = true} = ENNReal.ofReal p) →
    ∀ n : ℕ, 0 < n →
    let A := {c : (((ℤ × ℤ) × Fin 2) → Bool) | Connected c (0,(n:ℤ))}
    let B := {c : (((ℤ × ℤ) × Fin 2) → Bool) | Connected c (0,(n:ℤ)+1)}
    let f := fun (c : (((ℤ × ℤ) × Fin 2) → Bool)) (i : ((ℤ × ℤ) × Fin 2)) =>
      c ((i.1.1,2*(n:ℤ)+1-(i.1+e i.2).2),i.2)
    let X := A \ B
    let Y := B \ A
    let Z := f ⁻¹' X ∪ f ⁻¹' Y
    μ.real (Y \ Z) ≤ μ.real (X \ Z)

lemma remove_equal {D : Type} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    (f : D → D) (hf : Measurable f) (inv : Function.Involutive f)
    (pres : ∀ S, MeasurableSet S → ν.real (f ⁻¹' S) = ν.real S)
    (A B : Set D) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : ν.real ((B \ A) ∩ f ⁻¹' (B \ A)) ≤ ν.real ((A \ B) ∩ f ⁻¹' (A \ B)))
    (hs : ν.real ((B \ A) \ (f ⁻¹' (A \ B) ∪ f ⁻¹' (B \ A))) ≤
      ν.real ((A \ B) \ (f ⁻¹' (A \ B) ∪ f ⁻¹' (B \ A)))) :
    ν.real B ≤ ν.real A := by
  let X := A \ B
  let Y := B \ A
  let U := f ⁻¹' X
  let V := f ⁻¹' Y
  have mx : MeasurableSet X := ha.diff hb
  have my : MeasurableSet Y := hb.diff ha
  have mu : MeasurableSet U := mx.preimage hf
  have mv : MeasurableSet V := my.preimage hf
  have split (Z : Set D) :
      ν.real (Z ∩ U) + ν.real (Z ∩ V) + ν.real (Z \ (U ∪ V)) = ν.real Z := by
    have e1 : (Z \ U) ∩ V = Z ∩ V := by
      ext x
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hu => hu.2 h.2.1⟩,h.2⟩⟩
    have e2 : (Z \ U) \ V = Z \ (U ∪ V) := by ext; simp; tauto
    have h1 := measureReal_inter_add_sdiff (μ := ν) (s := Z) mu (measure_ne_top _ _)
    have h2 := measureReal_inter_add_sdiff (μ := ν) (s := Z \ U) mv (measure_ne_top _ _)
    rw [e1,e2] at h2
    rw [add_assoc,h2,h1]
  have eq : ν.real (X ∩ V) = ν.real (Y ∩ U) := by
    have h := pres _ (mx.inter mv)
    have ee : f ⁻¹' (X ∩ V) = Y ∩ U := by
      ext x
      simp only [V,U,Set.mem_inter_iff,Set.mem_preimage,inv x,and_comm]
    rw [ee] at h
    exact h.symm
  have cmp : ν.real Y ≤ ν.real X := by
    rw [← split Y,← split X,eq]
    exact add_le_add (by rw [add_comm]; exact add_le_add hd le_rfl) hs
  have e1 := measureReal_inter_add_sdiff (μ := ν) (s := A) hb (measure_ne_top _ _)
  have e2 := measureReal_inter_add_sdiff (μ := ν) (s := B) ha (measure_ne_top _ _)
  rw [Set.inter_comm] at e2
  rw [← e2,← e1]
  exact add_le_add le_rfl cmp

lemma pattern_compare (h1 : H1) (h2 : H2) {μ : Measure (((ℤ × ℤ) × Fin 2) → Bool)} [IsProbabilityMeasure μ] {p : ℝ}
    (hi : iIndepFun (fun (i : ((ℤ × ℤ) × Fin 2)) (c : (((ℤ × ℤ) × Fin 2) → Bool)) => c i) μ)
    (he : ∀ i : ((ℤ × ℤ) × Fin 2), μ {c | c i = true} = ENNReal.ofReal p)
    (hp : 1/12 < p) (hp1 : p ≤ 1) (n : ℕ) (hn : 0 < n) :
    μ.real {c | Connected c (0,(n:ℤ)+1)} ≤ μ.real {c | Connected c (0,(n:ℤ))} := by
  let g := fun (i : ((ℤ × ℤ) × Fin 2)) => (((i.1.1,2*(n:ℤ)+1-(i.1+e i.2).2),i.2) : ((ℤ × ℤ) × Fin 2))
  let f : (((ℤ × ℤ) × Fin 2) → Bool) → (((ℤ × ℤ) × Fin 2) → Bool) := fun c => c ∘ g
  have hg : Function.Involutive g := by
    rintro ⟨⟨a,b⟩,k⟩
    fin_cases k <;> simp [g,e]
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => measurable_pi_apply (g i))
  have inv : Function.Involutive f := by
    intro c
    funext i
    exact congrArg c (hg i)
  obtain ⟨hm,hp',_⟩ := first_contact hi he
  exact remove_equal μ f hf inv (hp' g hg.injective) _ _ (hm _) (hm _)
    (h1 μ p hp hp1 hi he n hn) (h2 μ p hp hp1 hi he n hn)

lemma transfer {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    {C : ((ℤ × ℤ) × Fin 2) → Ω → Bool} (hC : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (he : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    let ν := μ.map (fun ω i => C i ω)
    iIndepFun (fun (i : ((ℤ × ℤ) × Fin 2)) (c : (((ℤ × ℤ) × Fin 2) → Bool)) => c i) ν ∧
    (∀ i : ((ℤ × ℤ) × Fin 2), ν {c | c i = true} = ENNReal.ofReal p) ∧
    (∀ x : (ℤ × ℤ), ν.real {c | Connected c x} = μ.real {ω | Connected (fun i => C i ω) x}) := by
  let f : Ω → (((ℤ × ℤ) × Fin 2) → Bool) := fun ω i => C i ω
  have hf : Measurable f := measurable_pi_iff.mpr hC
  let : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have ind : iIndepFun (fun (i : ((ℤ × ℤ) × Fin 2)) (c : (((ℤ × ℤ) × Fin 2) → Bool)) => c i) (μ.map f) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i : ((ℤ × ℤ) × Fin 2) =>
      measurable_pi_apply i (X := fun _ : ((ℤ × ℤ) × Fin 2) => Bool))).mpr
    have ha (i : ((ℤ × ℤ) × Fin 2)) : (μ.map f).map (fun c : (((ℤ × ℤ) × Fin 2) → Bool) => c i) = μ.map (C i) :=
      Measure.map_map (measurable_pi_apply i) hf
    change (μ.map f).map id = _
    simp only [Measure.map_id,ha]
    exact hi.map_fun_eq_infinitePi_map hC
  have eq (i : ((ℤ × ℤ) × Fin 2)) : (μ.map f) {c | c i = true} = ENNReal.ofReal p := by
    have ma : MeasurableSet {c : (((ℤ × ℤ) × Fin 2) → Bool) | c i = true} :=
      (measurable_pi_apply i (X := fun _ : ((ℤ × ℤ) × Fin 2) => Bool)) (MeasurableSet.singleton true)
    rw [Measure.map_apply hf ma]
    exact he i
  refine ⟨ind,eq,?_⟩
  intro x
  change (μ.map f).real {c | Connected c x} = _
  rw [measureReal_def,Measure.map_apply hf ((first_contact ind eq).1 x)]
  rfl

lemma full_ratio {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    {C : ((ℤ × ℤ) × Fin 2) → Ω → Bool} (hp : 0 ≤ p) (ph : p ≤ 1/12)
    (hC : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (he : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    μ.real {ω | Connected (fun i => C i ω) (0,(n:ℤ)+1)} ≤
      7*p * μ.real {ω | Connected (fun i => C i ω) (0,(n:ℤ))} ∧
    p^n ≤ μ.real {ω | Connected (fun i => C i ω) (0,(n:ℤ))} := by
  obtain ⟨hd,hm,ht⟩ := transfer hC hi he
  let : IsProbabilityMeasure (μ.map (fun ω i => C i ω)) :=
    Measure.isProbabilityMeasure_map (measurable_pi_iff.mpr hC).aemeasurable
  rw [← ht,← ht]
  exact (first_contact hd hm).2.2 hp ph n

lemma axial_partial {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ((ℤ × ℤ) × Fin 2) → Ω → Bool)
    (hp : 0 ≤ p) (ph : p ≤ 1/12)
    (hC : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (he : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    μ {ω | Connected (fun i => C i ω) (0,(n:ℤ)+1)} ≤
      μ {ω | Connected (fun i => C i ω) (0,(n:ℤ))} ∧
    (0 < p → μ {ω | Connected (fun i => C i ω) (0,(n:ℤ)+1)} <
      μ {ω | Connected (fun i => C i ω) (0,(n:ℤ))}) := by
  have ⟨r,b⟩ := full_ratio hp ph hC hi he n
  have hle : 7*p < 1 := by linarith
  constructor
  · exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (r.trans (mul_le_of_le_one_left ((pow_nonneg hp n).trans b) hle.le))
  · intro hp'
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (r.trans_lt (mul_lt_of_lt_one_left ((pow_pos hp' n).trans_le b) hle))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_00291.main := by
  intro h1 h2 Ω _ μ _ p C hp hp1 hC hi he n
  by_cases h : p ≤ 1/12
  · exact (axial_partial μ p C hp h hC hi he n).1
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    have hu : {ω | Connected (fun i => C i ω) (0,((0:ℕ):ℤ))} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => Relation.ReflTransGen.refl)
    rw [hu]
    exact measure_mono (Set.subset_univ _)
  obtain ⟨hd,hm,ht⟩ := transfer hC hi he
  let : IsProbabilityMeasure (μ.map (fun ω i => C i ω)) :=
    Measure.isProbabilityMeasure_map (measurable_pi_iff.mpr hC).aemeasurable
  have hl := pattern_compare h1 h2 hd hm (lt_of_not_ge h) hp1 n hn
  rw [ht,ht] at hl
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hl

end OMA.R_arxiv_2601_00291_R2
