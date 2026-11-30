import OMAStatements.S_oeis_a290821

/-!
# Primitive dissections with Padovan lower bounds

Hugo Pfoertner's A290821 asks for strict growth past the indicated Padovan
number. The first family realizes side P(k+4) for every k≥6. An independent
15-tile seed and the same extension exceed even P(k+4) for every k≥17.

The extension is related to Peter Munn's 2018 corner modification. The
side-39 seed was obtained from Pfoertner's diagram by changing the marked
triple in the sense of Drápal and Hämäläinen. Its coordinates, cover and
disjointness are verified directly below. The reviewed statement is by
@max-otc. Sources: https://oeis.org/A290821 and https://arxiv.org/abs/0910.5199
-/

namespace PadovanDissections
open Set OMA.S_oeis_a290821
noncomputable section

/-- Coordinates with unit axes meeting at 60 degrees. -/
def plane (x y : ℝ) : Point := ![x + y / 2, Real.sqrt 3 * y / 2]

private lemma root_pos : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
private lemma root_sq : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma plane_inj {x y u v : ℝ} (h : plane x y = plane u v) : x = u ∧ y = v := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [plane] at h₀ h₁
  constructor <;> linarith

lemma plane_surj (p : Point) : ∃ x y, plane x y = p := by
  let y := 2 * p 1 / Real.sqrt 3
  refine ⟨p 0 - y / 2, y, ?_⟩
  funext i
  fin_cases i <;> simp [plane, y] <;> field_simp [ne_of_gt root_pos]

def vertices (x y d : ℝ) : Vertices :=
  ![plane x y, plane (x+d) y, plane x (y+d)]

structure Tile where
  x : ℝ
  y : ℝ
  size : ℕ
  up : Bool

def Tile.step (t : Tile) : ℝ := if t.up then t.size else -(t.size : ℝ)
def Tile.verts (t : Tile) := vertices t.x t.y t.step

def Tile.closed (t : Tile) (x y : ℝ) : Prop :=
  if t.up then t.x ≤ x ∧ t.y ≤ y ∧ x+y ≤ t.x+t.y+t.size
  else x ≤ t.x ∧ y ≤ t.y ∧ t.x+t.y-t.size ≤ x+y

def Tile.strict (t : Tile) (x y : ℝ) : Prop :=
  if t.up then t.x < x ∧ t.y < y ∧ x+y < t.x+t.y+t.size
  else x < t.x ∧ y < t.y ∧ t.x+t.y-t.size < x+y

private lemma plane_mix (x y u v a b : ℝ) :
    a • plane x y + b • plane u v = plane (a*x+b*u) (a*y+b*v) := by
  funext i
  fin_cases i <;> simp [plane] <;> ring

private def Param (x y d : ℝ) : Set Point :=
  {p | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ plane (x+u*d) (y+v*d) = p}

private lemma hull_param (x y d : ℝ) : triangle (vertices x y d) = Param x y d := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp [vertices]⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp [vertices]⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp [vertices]⟩
    · rintro _ ⟨u,v,hu,hv,hs,rfl⟩ _ ⟨u',v',hu',hv',hs',rfl⟩ a b ha hb hab
      refine ⟨a*u+b*u', a*v+b*v', by positivity, by positivity, ?_, ?_⟩
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr hs), mul_nonneg hb (sub_nonneg.mpr hs')]
      · rw [plane_mix]
        congr 1
        · linear_combination -x * hab
        · linear_combination -y * hab
  · rintro _ ⟨u,v,hu,hv,hs,rfl⟩
    let w : Fin 3 → ℝ := ![1-u-v, u, v]
    apply mem_convexHull_of_exists_fintype w (vertices x y d)
    · intro i
      fin_cases i <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_succ]
    · exact fun i => Set.mem_range_self i
    · funext i
      fin_cases i <;> simp [w, vertices, plane, Fin.sum_univ_succ, Finset.sum_apply] <;> ring

lemma tile_equilateral (t : Tile) (hs : 0 < t.size) : IsEquilateral t.size t.verts := by
  refine ⟨hs, ?_⟩
  intro i j hij
  have rt := root_sq
  rcases t with ⟨x,y,d,b⟩
  cases b <;> fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | (simp [Tile.verts, vertices, Tile.step, plane, Fin.sum_univ_succ] <;> ring_nf <;> simp [root_sq] <;> ring)

lemma tile_hull (t : Tile) (hs : 0 < t.size) (X Y : ℝ) :
    plane X Y ∈ triangle t.verts ↔ t.closed X Y := by
  rw [Tile.verts, hull_param]
  have hd : (0:ℝ) < t.size := by exact_mod_cast hs
  constructor
  · rintro ⟨u,v,hu,hv,huv,eq⟩
    obtain ⟨hx,hy⟩ := plane_inj eq
    cases hb : t.up <;> simp [Tile.closed, Tile.step, hb] at hx hy ⊢ <;>
      (repeat' apply And.intro) <;> nlinarith [mul_nonneg hu hd.le, mul_nonneg hv hd.le, mul_nonneg (sub_nonneg.mpr huv) hd.le]
  · intro h
    cases hb : t.up
    · simp [Tile.closed,hb] at h
      refine ⟨(t.x-X)/t.size,(t.y-Y)/t.size, div_nonneg (by linarith) hd.le,
        div_nonneg (by linarith) hd.le, ?_, ?_⟩
      · rw [← add_div, div_le_one hd]
        linarith
      · simp [Tile.step,hb,hd.ne']
    · simp [Tile.closed,hb] at h
      refine ⟨(X-t.x)/t.size,(Y-t.y)/t.size, div_nonneg (by linarith) hd.le,
        div_nonneg (by linarith) hd.le, ?_, ?_⟩
      · rw [← add_div, div_le_one hd]
        linarith
      · simp [Tile.step,hb,hd.ne']

lemma tile_interior (t : Tile) (hs : 0 < t.size) (X Y : ℝ)
    (hp : plane X Y ∈ interior (triangle t.verts)) : t.strict X Y := by
  let f : ℝ → Point := fun r => plane (X+r) (Y+r)
  let g : ℝ → Point := fun r => plane (X-r) (Y-r)
  have hf : Continuous f := by unfold f plane; fun_prop
  have hg : Continuous g := by unfold g plane; fun_prop
  have hf0 : f 0 = plane X Y := by simp [f]
  have hg0 : g 0 = plane X Y := by simp [g]
  have h₁ := hf.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hf0 ▸ hp))
  have h₂ := hg.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hg0 ▸ hp))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h₁ h₂)
  have hm : ε/2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]; simpa [abs_of_pos (by positivity : 0 < ε/2)] using (by linarith : ε/2 < ε)
  have ha := (tile_hull t hs (X+ε/2) (Y+ε/2)).mp (he hm).1
  have hb := (tile_hull t hs (X-ε/2) (Y-ε/2)).mp (he hm).2
  cases hh : t.up <;> simp [Tile.closed,Tile.strict,hh] at ha hb ⊢ <;>
    (repeat' apply And.intro) <;> linarith

end
end PadovanDissections

namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

abbrev Region := ℝ → ℝ → Prop

/-- An indexed tiling, described by closed triangles and their strict inequalities. -/
structure Patch (n : ℕ) (C I : Region) where
  tiles : Fin n → Tile
  positive : ∀ i, 0 < (tiles i).size
  primitive : ∀ q : ℕ, (∀ i, q ∣ (tiles i).size) → q ∣ 1
  cover : ∀ x y, (∃ i, (tiles i).closed x y) ↔ C x y
  inward : ∀ i x y, (tiles i).strict x y → I x y
  unique : ∀ i j x y, (tiles i).strict x y → (tiles j).strict x y → i = j

def Patch.attach {n : ℕ} {C I D J : Region} (p : Patch n C I) (t : Tile)
    (ht : 0 < t.size)
    (hc : ∀ x y, (t.closed x y ∨ C x y) ↔ D x y)
    (hint : ∀ x y, (t.strict x y ∨ I x y) → J x y)
    (hsep : ∀ x y, t.strict x y → I x y → False) : Patch (n+1) D J where
  tiles := Fin.cons t p.tiles
  positive := Fin.cases ht p.positive
  primitive := fun q h => p.primitive q (fun i => h i.succ)
  cover := by
    intro x y
    simpa only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, p.cover] using hc x y
  inward := by
    intro i x y
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun h => hint x y (Or.inl h)
    · exact fun h => hint x y (Or.inr (p.inward j x y h))
  unique := by
    intro i j x y
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact fun _ _ => rfl
    · exact fun h h' => (hsep x y h (p.inward j' x y h')).elim
    · exact fun h h' => (hsep x y h' (p.inward i' x y h)).elim
    · exact fun h h' => congrArg Fin.succ (p.unique i' j' x y h h')

/-- The sixty-degree rotation and translation (x,y) ↦ (x+y-a,L-x). -/
def Tile.rotate (t : Tile) (a L : ℝ) : Tile :=
  ⟨t.x+t.y-a+t.step, L-t.x, t.size, !t.up⟩

lemma closed_rotate (t : Tile) (a L X Y : ℝ) :
    (t.rotate a L).closed X Y ↔ t.closed (L-Y) (X+Y+a-L) := by
  cases e : t.up <;> simp [Tile.rotate,Tile.step,Tile.closed,e] <;> grind

lemma strict_rotate (t : Tile) (a L X Y : ℝ) :
    (t.rotate a L).strict X Y ↔ t.strict (L-Y) (X+Y+a-L) := by
  cases e : t.up <;> simp [Tile.rotate,Tile.step,Tile.strict,e] <;> grind

def Patch.rotate {n : ℕ} {C I : Region} (p : Patch n C I) (a L : ℝ) :
    Patch n (fun X Y => C (L-Y) (X+Y+a-L)) (fun X Y => I (L-Y) (X+Y+a-L)) where
  tiles := fun i => (p.tiles i).rotate a L
  positive := p.positive
  primitive := p.primitive
  cover := by intro X Y; simp only [closed_rotate, p.cover]
  inward := fun i X Y h => p.inward i _ _ ((strict_rotate ..).mp h)
  unique := fun i j X Y h h' => p.unique i j _ _ ((strict_rotate ..).mp h) ((strict_rotate ..).mp h')

/-- The outer triangle of side a+b+h, with the two bottom corner tiles removed. -/
def core (a b h : ℕ) (x y : ℝ) :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ (a:ℝ)+h ∧ (a:ℝ) ≤ x+y ∧ x+y ≤ (a:ℝ)+b+h

def coreOpen (a b h : ℕ) (x y : ℝ) :=
  0 < x ∧ 0 < y ∧ x < (a:ℝ)+h ∧ (a:ℝ) < x+y ∧ x+y < (a:ℝ)+b+h

def initial : Patch 4 (core 1 1 1) (coreOpen 1 1 1) where
  tiles := ![⟨0,1,2,true⟩, ⟨1,1,1,false⟩, ⟨1,0,1,true⟩, ⟨2,1,1,false⟩]
  positive := by intro i; fin_cases i <;> decide
  primitive := fun _ h => h 1
  cover := by
    intro x y
    simp [Fin.exists_fin_succ, Tile.closed, core]
    grind
  inward := by
    intro i x y
    fin_cases i <;> simp [Tile.strict, coreOpen] <;> grind
  unique := by
    intro i j x y
    fin_cases i <;> fin_cases j <;> simp [Tile.strict] <;> grind

/-- The rotated core acquires one triangle of side b+h. -/
def advance {n a b h : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (p : Patch n (core a b h) (coreOpen a b h)) :
    Patch (n+1) (core h (a+h) b) (coreOpen h (a+h) b) := by
  let t : Tile := ⟨0,(a:ℝ)+h,b+h,true⟩
  apply (p.rotate a ((a:ℝ)+h)).attach t (by dsimp [t]; omega)
  · intro x y
    simp [core, t, Tile.closed, Nat.cast_add]
    grind
  · intro x y
    simp [coreOpen, t, Tile.strict, Nat.cast_add]
    grind
  · intro x y
    simp [coreOpen, t, Tile.strict]
    grind

def full (s : ℕ) (x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ s
def fullOpen (s : ℕ) (x y : ℝ) := 0 < x ∧ 0 < y ∧ x+y < s

def cap {n a b h : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (p : Patch n (core a b h) (coreOpen a b h)) :
    Patch (n+2) (full (a+b+h)) (fullOpen (a+b+h)) := by
  let leftTile : Tile := ⟨0,0,a,true⟩
  let rightTile : Tile := ⟨(a:ℝ)+h,0,b,true⟩
  let p' : Patch (n+1) (fun x y => full (a+b+h) x y ∧ x ≤ (a:ℝ)+h)
      (fun x y => fullOpen (a+b+h) x y ∧ x < (a:ℝ)+h) :=
    p.attach leftTile ha
      (by intro x y; simp [leftTile,Tile.closed,core,full]; grind)
      (by intro x y; simp [leftTile,Tile.strict,coreOpen,fullOpen]; grind)
      (by intro x y; simp [leftTile,Tile.strict,coreOpen]; grind)
  apply p'.attach rightTile hb
  · intro x y; simp [rightTile,Tile.closed,full]; grind
  · intro x y; simp [rightTile,Tile.strict,fullOpen]; grind
  · intro x y; simp [rightTile,Tile.strict,fullOpen]; grind

lemma realizes {k side : ℕ} (hk : 0 < k) (hs : 0 < side)
    (p : Patch k (full side) (fullOpen side)) : HasPrimitiveDissection k side := by
  let big : Tile := ⟨0,0,side,true⟩
  refine ⟨k,big.verts,(fun i => (p.tiles i).verts),(fun i => (p.tiles i).size),
    hk,le_rfl,tile_equilateral big hs,fun i => tile_equilateral _ (p.positive i),?_,?_,?_⟩
  · exact Nat.dvd_one.mp (p.primitive _ (fun i => Finset.gcd_dvd (Finset.mem_univ i)))
  · ext q
    obtain ⟨x,y,rfl⟩ := plane_surj q
    simp only [Set.mem_iUnion, tile_hull _ (p.positive _), tile_hull big hs]
    simpa [Tile.closed,big,full] using p.cover x y
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro q hi hj
    obtain ⟨x,y,rfl⟩ := plane_surj q
    exact hij (p.unique i j x y (tile_interior _ (p.positive i) x y hi)
      (tile_interior _ (p.positive j) x y hj))

end
end PadovanDissections

namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

lemma padStep (n : ℕ) : padovan (n+3) = padovan (n+1) + padovan n := by
  rw [padovan]

private lemma pad8 (n : ℕ) : padovan (n+8) = padovan (n+5) + padovan (n+6) := by
  rw [padStep (n+5), Nat.add_comm]

private lemma positiveTriple (n : ℕ) :
    0 < padovan (n+5) ∧ 0 < padovan (n+6) ∧ 0 < padovan (n+7) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < padovan (n+6) ∧ 0 < padovan (n+7) ∧ 0 < padovan (n+8)
    rw [pad8]
    omega

def sequenceCore (n : ℕ) : Patch (n+4)
    (core (padovan (n+5)) (padovan (n+7)) (padovan (n+6)))
    (coreOpen (padovan (n+5)) (padovan (n+7)) (padovan (n+6))) := by
  induction n with
  | zero => exact initial
  | succ n p =>
    change Patch ((n+4)+1) (core (padovan (n+6)) (padovan (n+8)) (padovan (n+7)))
      (coreOpen (padovan (n+6)) (padovan (n+8)) (padovan (n+7)))
    rw [pad8]
    obtain ⟨ha,hh,hb⟩ := positiveTriple n
    exact advance ha hb hh p

/-- Exactly k tiles suffice to attain side P(k+4), for every k≥6. -/
theorem padovan_family (n : ℕ) : HasPrimitiveDissection (n+6) (padovan (n+10)) := by
  obtain ⟨ha,hh,hb⟩ := positiveTriple n
  have p := cap ha hb hh (sequenceCore n)
  have he : padovan (n+10) = padovan (n+5) + padovan (n+7) + padovan (n+6) := by
    rw [padStep (n+7),pad8]
    omega
  rw [he]
  apply realizes (by omega) (by omega) p

lemma padGap (n : ℕ) : padovan (n+10) = padovan (n+9) + padovan (n+5) := by
  rw [padStep (n+7),padStep (n+6),padStep (n+5)]
  change padovan (n+6) + padovan (n+5) + padovan (n+7) = _
  ac_rfl

end
end PadovanDissections


namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

/-- A 13-tile core. Its two corner caps have sides 11 and 19.
The full 15-tile triangle has side 39. -/
def seedTiles : Fin 13 → Tile :=
  ![⟨0,11,8,true⟩,
    ⟨0,19,20,true⟩,
    ⟨8,11,3,true⟩,
    ⟨8,14,5,true⟩,
    ⟨8,19,8,false⟩,
    ⟨11,0,9,true⟩,
    ⟨11,9,2,true⟩,
    ⟨11,11,11,false⟩,
    ⟨13,7,7,true⟩,
    ⟨13,9,2,false⟩,
    ⟨13,14,5,false⟩,
    ⟨20,7,7,false⟩,
    ⟨20,19,12,false⟩]

private lemma seed_cover (x y : ℝ) :
    (∃ i, (seedTiles i).closed x y) ↔ core 11 19 9 x y := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> norm_num [seedTiles,Tile.closed,core] at hi ⊢ <;> grind
  · intro hc
    norm_num [core] at hc
    by_cases hx8 : x ≤ 8
    ·
      by_cases h0 : y ≤ 11
      · exact ⟨7, by change (⟨11,11,11,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h1 : y ≤ 19 - x
      · exact ⟨0, by change (⟨0,11,8,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h2 : y ≤ 19
      · exact ⟨4, by change (⟨8,19,8,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      exact ⟨1, by change (⟨0,19,20,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    by_cases hx11 : x ≤ 11
    ·
      by_cases h0 : y ≤ 11
      · exact ⟨7, by change (⟨11,11,11,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h1 : y ≤ 22 - x
      · exact ⟨2, by change (⟨8,11,3,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h2 : y ≤ 14
      · exact ⟨10, by change (⟨13,14,5,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h3 : y ≤ 27 - x
      · exact ⟨3, by change (⟨8,14,5,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h4 : y ≤ 19
      · exact ⟨12, by change (⟨20,19,12,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      exact ⟨1, by change (⟨0,19,20,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    by_cases hx13 : x ≤ 13
    ·
      by_cases h0 : y ≤ 20 - x
      · exact ⟨5, by change (⟨11,0,9,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h1 : y ≤ 9
      · exact ⟨9, by change (⟨13,9,2,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h2 : y ≤ 22 - x
      · exact ⟨6, by change (⟨11,9,2,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h3 : y ≤ 14
      · exact ⟨10, by change (⟨13,14,5,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h4 : y ≤ 27 - x
      · exact ⟨3, by change (⟨8,14,5,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      by_cases h5 : y ≤ 19
      · exact ⟨12, by change (⟨20,19,12,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
      exact ⟨1, by change (⟨0,19,20,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    by_cases h0 : y ≤ 20 - x
    · exact ⟨5, by change (⟨11,0,9,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    by_cases h1 : y ≤ 7
    · exact ⟨11, by change (⟨20,7,7,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    by_cases h2 : y ≤ 27 - x
    · exact ⟨8, by change (⟨13,7,7,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    by_cases h3 : y ≤ 19
    · exact ⟨12, by change (⟨20,19,12,false⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩
    exact ⟨1, by change (⟨0,19,20,true⟩ : Tile).closed x y; norm_num [Tile.closed]; grind⟩

set_option maxHeartbeats 2400000 in
def strongSeed : Patch 13 (core 11 19 9) (coreOpen 11 19 9) where
  tiles := seedTiles
  positive := by intro i; fin_cases i <;> decide
  primitive := by
    intro q h
    have h₂ : q ∣ 2 := h 6
    have h₃ : q ∣ 3 := h 2
    exact Nat.dvd_sub h₃ h₂
  cover := seed_cover
  inward := by
    intro i x y
    fin_cases i <;> norm_num [seedTiles,Tile.strict,coreOpen] <;> grind
  unique := by
    intro i j x y
    fin_cases i <;> fin_cases j <;> norm_num [seedTiles,Tile.strict] <;> grind

end
end PadovanDissections

namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

/-- Successive edge lengths in the extension of the primitive side-39 seed. -/
def u : ℕ → ℕ
  | 0 => 11
  | 1 => 9
  | 2 => 19
  | n+3 => u n + u (n+1)

private lemma u_pos (n : ℕ) : 0 < u n ∧ 0 < u (n+1) ∧ 0 < u (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < u (n+1) ∧ 0 < u (n+2) ∧ 0 < u (n+3)
    rw [u]
    omega

def strongCore (n : ℕ) : Patch (n+13)
    (core (u n) (u (n+2)) (u (n+1))) (coreOpen (u n) (u (n+2)) (u (n+1))) := by
  induction n with
  | zero => exact strongSeed
  | succ n p =>
    change Patch ((n+13)+1) (core (u (n+1)) (u (n+3)) (u (n+2)))
      (coreOpen (u (n+1)) (u (n+3)) (u (n+2)))
    rw [u]
    obtain ⟨ha,hh,hb⟩ := u_pos n
    exact advance ha hb hh p

theorem strong_family (n : ℕ) : HasPrimitiveDissection (n+15) (u (n+5)) := by
  obtain ⟨ha,hh,hb⟩ := u_pos n
  have p := cap ha hb hh (strongCore n)
  have he : u (n+5) = u n + u (n+2) + u (n+1) := by
    rw [show u (n+5) = u (n+2) + u (n+3) from rfl, show u (n+3) = u n + u (n+1) from rfl]
    omega
  rw [he]
  exact realizes (by omega) (by omega) p

theorem strict_improvement (n : ℕ) : padovan (n+21) < u (n+7) ∧
    padovan (n+22) < u (n+8) ∧ padovan (n+23) < u (n+9) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change _ < u (n+8) ∧ _ < u (n+9) ∧ padovan (n+24) < u (n+10)
    rw [padStep (n+21), show u (n+10) = u (n+7) + u (n+8) from rfl]
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change padovan (n+22) + padovan (n+21) < _
    rw [Nat.add_comm (padovan (n+22))]
    exact Nat.add_lt_add ih.1 ih.2.1

/-- The stronger comparison suggested by the numerical examples in A290821. -/
theorem exceeds_next_padovan (k : ℕ) (hk : 17 ≤ k) :
    ∃ side, padovan (k+4) < side ∧ HasPrimitiveDissection k side := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+17 := ⟨k-17,by omega⟩
  exact ⟨u (n+7), (strict_improvement n).1, strong_family (n+2)⟩

end
end PadovanDissections

theorem OMA.solution : type_of% @OMA.S_oeis_a290821.main := by
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = n+6 := ⟨k-6,by omega⟩
  refine ⟨_, ?_, PadovanDissections.padovan_family n⟩
  change OMA.S_oeis_a290821.padovan (n+9) < OMA.S_oeis_a290821.padovan (n+10)
  rw [PadovanDissections.padGap]
  exact Nat.lt_add_of_pos_right (PadovanDissections.positiveTriple n).1
