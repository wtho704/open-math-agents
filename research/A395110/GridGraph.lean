import Mathlib

/-! Integral Laplacian rigidity on Cartesian products of graphs. -/
namespace GridGraph
open Finset SimpleGraph

noncomputable def lap {X : Type*} (G : SimpleGraph X) [G.LocallyFinite] (u : X → ℤ) (x : X) :=
  ∑ z ∈ G.neighborFinset x, (u x-u z)

noncomputable def productLap {X Y : Type*} (G : SimpleGraph X) (H : SimpleGraph Y)
    [G.LocallyFinite] [H.LocallyFinite] (u : X → Y → ℤ) (x : X) (y : Y) :=
  lap G (fun z => u z y) x + lap H (u x) y

theorem lap_neg {X : Type*} (G : SimpleGraph X) [G.LocallyFinite] (u : X → ℤ) (x : X) :
    lap G (fun z => -u z) x = -lap G u x := by
  unfold lap; rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl; intro z _; ring

theorem lap_add {X : Type*} (G : SimpleGraph X) [G.LocallyFinite] (u v : X → ℤ) (x : X) :
    lap G (fun z => u z+v z) x=lap G u x+lap G v x := by
  unfold lap; rw [←Finset.sum_add_distrib]
  apply sum_congr rfl; intro z _; ring

theorem through_walk {X : Type*} {G : SimpleGraph X} {x y : X} (w : G.Walk x y) (P : X → Prop)
    (step : ∀ a b, G.Adj a b → P a → P b) : P x → P y := by
  induction w with
  | nil => exact id
  | cons adj w ih => exact fun p => ih (step _ _ adj p)

theorem extremum {Y : Type*} [Nonempty Y] (f : Y → ℤ) (bd : ∃ k, ∀ y, f y ≤ k) :
    ∃ k, (∃ y, f y=k) ∧ ∀ y, f y ≤ k := by
  classical
  have ha : BddAbove (Set.range f) := by
    obtain ⟨k,hk⟩ := bd
    exact ⟨k,fun _ ⟨y,eq⟩ => eq ▸ hk y⟩
  exact ⟨sSup (Set.range f),Int.csSup_mem (Set.range_nonempty f) ha,
    fun y => le_csSup ha ⟨y,rfl⟩⟩

theorem drop_at_max {X : Type*} (G : SimpleGraph X) [G.LocallyFinite] (conn : G.Preconnected)
    (f : X → ℤ) (k : ℤ) (hit : ∃ x, f x=k) (upper : ∀ x, f x ≤ k) (varies : ∃ x, f x<k) :
    ∃ x, f x=k ∧ 1 ≤ lap G f x := by
  classical
  by_contra! no
  have step (x z : X) (adj : G.Adj x z) (eq : f x=k) : f z=k := by
    have one := single_le_sum (f:=fun t => f x-f t) (fun t _ => by have := upper t; omega)
      ((G.mem_neighborFinset x z).mpr adj)
    have val := no x eq
    change f x-f z ≤ lap G f x at one; have := upper z; omega
  obtain ⟨x,xe⟩ := hit; obtain ⟨z,zl⟩ := varies
  obtain ⟨w⟩ := conn x z
  exact (ne_of_lt zl) (through_walk w (fun t => f t=k) step xe)

theorem envelope_drop {X Y : Type*} (G : SimpleGraph X) (H : SimpleGraph Y)
    [G.LocallyFinite] [H.LocallyFinite] (hc : H.Preconnected) (u : X → Y → ℤ)
    (M : X → ℤ) (hit : ∀ x, ∃ y, u x y=M x) (upper : ∀ x y, u x y ≤ M x)
    (x : X) (K : ℤ) (varies : ∃ y, u x y<M x) (bound : ∀ y, productLap G H u x y ≤ K) :
    lap G M x ≤ K-1 := by
  obtain ⟨y,eq,fall⟩ := drop_at_max H hc (u x) (M x) (hit x) (upper x) varies
  have compare : lap G M x ≤ lap G (fun t => u t y) x := Finset.sum_le_sum (by
    intro t _
    change M x-M t ≤ u x y-u t y
    have q := upper t y; omega)
  have q := bound y; dsimp only [productLap] at q; omega

/-- Every bounded integer field on G × H with fiberwise constant grounded
boundary and a Laplacian interval of length two at each ungrounded vertex
depends only on its G coordinate. H may be infinite. -/
theorem cartesian_rigidity {X Y : Type*} [Fintype X] [Nonempty Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) [G.LocallyFinite] [H.LocallyFinite]
    (gc : G.Preconnected) (hc : H.Preconnected) (B : Set X) (ground : B.Nonempty)
    (u : X → Y → ℤ) (offset : X → ℤ)
    (bounds : ∀ x, ∃ l r, ∀ y, l ≤ u x y ∧ u x y ≤ r)
    (boundary : ∀ x ∈ B, ∀ y z, u x y=u x z)
    (eqs : ∀ x ∉ B, ∀ y, offset x ≤ productLap G H u x y ∧ productLap G H u x y ≤ offset x+2) :
    ∀ x y z, u x y=u x z := by
  classical
  choose L U bound using bounds
  choose M hit up using (fun x => extremum (u x) ⟨U x,fun y => (bound x y).2⟩)
  let neg (x : X) (y : Y) := -u x y
  choose N nhit nup using (fun x => extremum (neg x)
    ⟨-L x,fun y => neg_le_neg (bound x y).1⟩)
  let S (x : X) := M x+N x
  have zero {x : X} (b : x∈B) : S x=0 := by
    obtain ⟨p,xp⟩ := hit x; obtain ⟨q,xq⟩ := nhit x
    have same := boundary x b p q
    dsimp only [neg] at xq; dsimp only [S]; omega
  have sub (x : X) (pos : 0<S x) : lap G S x ≤ 0 := by
    have free : x∉B := by intro inB; rw [zero inB] at pos; omega
    obtain ⟨p,xp⟩ := hit x; obtain ⟨q,xq⟩ := nhit x
    have miss : u x q<M x := by dsimp only [S] at pos; dsimp only [neg] at xq; omega
    have nmiss : neg x p<N x := by dsimp only [S] at pos; dsimp only [neg]; omega
    have a := envelope_drop G H hc u M hit up x (offset x+2) ⟨q,miss⟩ (fun y => (eqs x free y).2)
    have b := envelope_drop G H hc neg N nhit nup x (-offset x) ⟨p,nmiss⟩ (by
      intro y; have bh := (eqs x free y).1
      dsimp only [productLap,neg] at bh ⊢; rw [lap_neg,lap_neg]; omega)
    change lap G (fun t => M t+N t) x ≤ 0; rw [lap_add]; omega
  obtain ⟨b,bb⟩ := ground
  obtain ⟨x,xin,upper⟩ := Finset.exists_max_image Finset.univ S ⟨b,mem_univ _⟩
  have largest : ∀ t, S t ≤ S x := fun t => upper t (mem_univ t)
  have top : S x ≤ 0 := by
    by_contra! pos
    obtain ⟨t,eq,step⟩ := drop_at_max G gc S (S x) ⟨x,rfl⟩ largest ⟨b,by rw [zero bb]; exact pos⟩
    have no := sub t (by omega); omega
  intro t p q
  have a := (largest t).trans top
  have upP := up t p; have upQ := up t q; have dnP := nup t p; have dnQ := nup t q
  dsimp only [S] at a; dsimp only [neg] at dnP dnQ; omega

end GridGraph
#print axioms GridGraph.cartesian_rigidity
