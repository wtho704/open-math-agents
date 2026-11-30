import A290821Base

/-!
# An exponential lower bound for primitive equilateral triangle dissections

A band of 35 triangles connects sides 7401 and 24254. It has gcd one.
Nesting it gives side 24254^j with 35j+1 tiles. For every constant C,
all sufficiently large budgets k admit a primitive dissection with side
larger than C times P(k+4). See README.md for sources and coordinates.
-/

namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

def band (a s : ℕ) (x y : ℝ) :=
  0 ≤ x ∧ 0 ≤ y ∧ (a:ℝ) ≤ x+y ∧ x+y ≤ s

def bandOpen (a s : ℕ) (x y : ℝ) :=
  0 < x ∧ 0 < y ∧ (a:ℝ) < x+y ∧ x+y < s

def Tile.zoom (t : Tile) (d : ℕ) : Tile :=
  ⟨d*t.x,d*t.y,d*t.size,t.up⟩

private lemma zoomAt (t : Tile) (d : ℕ) (hd : 0 < d) (x y : ℝ) :
    ((t.zoom d).closed (d*x) (d*y) ↔ t.closed x y) ∧
    ((t.zoom d).strict (d*x) (d*y) ↔ t.strict x y) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  cases e : t.up <;>
    simp [Tile.zoom,Tile.closed,Tile.strict,e,← mul_add,← mul_sub,h]

lemma zoomClosed (t : Tile) (d : ℕ) (hd : 0 < d) (x y : ℝ) :
    (t.zoom d).closed x y ↔ t.closed (x/d) (y/d) := by
  have h : (d:ℝ) ≠ 0 := by positivity
  simpa [mul_div_assoc',h] using (zoomAt t d hd (x/d) (y/d)).1

lemma zoomStrict (t : Tile) (d : ℕ) (hd : 0 < d) (x y : ℝ) :
    (t.zoom d).strict x y ↔ t.strict (x/d) (y/d) := by
  have h : (d:ℝ) ≠ 0 := by positivity
  simpa [mul_div_assoc',h] using (zoomAt t d hd (x/d) (y/d)).2

private lemma dilated (a s d : ℕ) (hd : 0 < d) (x y : ℝ) :
    (band a s (x/d) (y/d) ↔ band (a*d) (s*d) x y) ∧
    (bandOpen a s (x/d) (y/d) ↔ bandOpen (a*d) (s*d) x y) ∧
    (full s (x/d) (y/d) ↔ full (s*d) x y) ∧
    (fullOpen s (x/d) (y/d) ↔ fullOpen (s*d) x y) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  simp [band,bandOpen,full,fullOpen,← add_div,le_div_iff₀ h,div_le_iff₀ h,
    lt_div_iff₀ h,div_lt_iff₀ h,h]

private lemma common_scaled {n : ℕ} {C I : Region} (p : Patch n C I) (q f : ℕ)
    (hd : ∀ i, q ∣ f * (p.tiles i).size) : q ∣ f := by
  have h1 : Finset.univ.gcd (fun i => (p.tiles i).size) = 1 :=
    Nat.dvd_one.mp (p.primitive _ (fun i => Finset.gcd_dvd (f := fun j => (p.tiles j).size) (Finset.mem_univ i)))
  have h2 := Finset.dvd_gcd (s := (Finset.univ : Finset (Fin n))) (f := fun i => f * (p.tiles i).size)
    (fun i _ => hd i)
  simpa [Finset.gcd_mul_left,h1] using h2

/-- Place a scaled copy of the shell around a scaled copy of the inner tiling. -/
def nest {m n a s d : ℕ} (shell : Patch m (band a s) (bandOpen a s))
    (inner : Patch n (full d) (fullOpen d)) (ha : 0 < a) (hd : 0 < d)
    (has : a < s) (hcop : a.Coprime d) :
    Patch (m+n) (full (s*d)) (fullOpen (s*d)) := by
  let e : (Fin m ⊕ Fin n) ≃ Fin (m+n) := finSumFinEquiv
  let tile : (Fin m ⊕ Fin n) → Tile := Sum.elim
    (fun i => (shell.tiles i).zoom d) (fun i => (inner.tiles i).zoom a)
  refine ⟨fun i => tile (e.symm i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases e.symm i with
    | inl j => exact Nat.mul_pos hd (shell.positive j)
    | inr j => exact Nat.mul_pos ha (inner.positive j)
  · intro q h
    have h' (j : Fin m ⊕ Fin n) := h (e j)
    simp only [Equiv.symm_apply_apply] at h'
    have hx := common_scaled shell q d (fun i => h' (.inl i))
    have hy := common_scaled inner q a (fun i => h' (.inr i))
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hy hx
  · intro x y
    have he : (∃ i, (tile (e.symm i)).closed x y) ↔ ∃ j, (tile j).closed x y := by
      constructor
      · rintro ⟨i,hi⟩; exact ⟨e.symm i,hi⟩
      · rintro ⟨j,hj⟩; exact ⟨e j, by simpa using hj⟩
    rw [he, Sum.exists]
    change ((∃ i, ((shell.tiles i).zoom d).closed x y) ∨ (∃ i, ((inner.tiles i).zoom a).closed x y)) ↔ _
    simp only [zoomClosed _ d hd, zoomClosed _ a ha, shell.cover, inner.cover,
      (dilated a s d hd x y).1, (dilated 0 d a ha x y).2.2.1, Nat.mul_comm d a]
    have had : (a:ℝ)*d ≤ s*d := by exact_mod_cast Nat.mul_le_mul_right d has.le
    unfold band full
    push_cast at *
    grind
  · intro i x y
    cases e.symm i with
    | inl j =>
      intro h
      have hh := shell.inward j _ _ ((zoomStrict _ d hd x y).mp h)
      have hh' := (dilated a s d hd x y).2.1.mp hh
      exact ⟨hh'.1,hh'.2.1,hh'.2.2.2⟩
    | inr j =>
      intro h
      have hh := (dilated 0 d a ha x y).2.2.2.mp
        (inner.inward j _ _ ((zoomStrict _ a ha x y).mp h))
      have hm : d*a ≤ s*d := by rw [Nat.mul_comm d a]; exact Nat.mul_le_mul_right d has.le
      exact ⟨hh.1,hh.2.1,lt_of_lt_of_le hh.2.2 (by exact_mod_cast hm)⟩
  · intro i j x y hi hj
    apply e.symm.injective
    generalize hx : e.symm i = I at hi ⊢
    generalize hy : e.symm j = J at hj ⊢
    have sep (f : Fin m) (g : Fin n) (hf : (tile (.inl f)).strict x y)
        (hg : (tile (.inr g)).strict x y) : False := by
      have hp := (dilated a s d hd x y).2.1.mp (shell.inward f _ _ ((zoomStrict _ d hd x y).mp hf))
      have hq := (dilated 0 d a ha x y).2.2.2.mp (inner.inward g _ _ ((zoomStrict _ a ha x y).mp hg))
      have hlt := hp.2.2.1
      have hgt := hq.2.2
      rw [Nat.mul_comm d a] at hgt
      exact (not_lt_of_ge hgt.le) hlt
    cases I <;> cases J
    · congr 1
      exact shell.unique _ _ _ _ ((zoomStrict _ d hd x y).mp hi) ((zoomStrict _ d hd x y).mp hj)
    · exact (sep _ _ hi hj).elim
    · exact (sep _ _ hj hi).elim
    · congr 1
      exact inner.unique _ _ _ _ ((zoomStrict _ a ha x y).mp hi) ((zoomStrict _ a ha x y).mp hj)

def unitPatch : Patch 1 (full 1) (fullOpen 1) where
  tiles := fun _ => ⟨0,0,1,true⟩
  positive := fun _ => by decide
  primitive := fun _ h => h 0
  cover := by intro x y; simp [Tile.closed,full]
  inward := by intro i x y; simp [Tile.strict,fullOpen]
  unique := fun _ _ _ _ _ _ => Subsingleton.elim _ _

end
end PadovanDissections

namespace PadovanDissections
noncomputable section

structure LatticeTile where
  x : ℤ
  y : ℤ
  size : ℕ
  up : Bool
  deriving DecidableEq

def LatticeTile.tile (t : LatticeTile) : Tile := ⟨t.x,t.y,t.size,t.up⟩

def LatticeTile.xlo (t : LatticeTile) := if t.up then t.x else t.x-(t.size : ℤ)
def LatticeTile.xhi (t : LatticeTile) := if t.up then t.x+(t.size:ℤ) else t.x
def LatticeTile.ylo (t : LatticeTile) := if t.up then t.y else t.y-(t.size:ℤ)
def LatticeTile.yhi (t : LatticeTile) := if t.up then t.y+(t.size:ℤ) else t.y
def LatticeTile.zlo (t : LatticeTile) := if t.up then t.x+t.y else t.x+t.y-(t.size:ℤ)
def LatticeTile.zhi (t : LatticeTile) := if t.up then t.x+t.y+(t.size:ℤ) else t.x+t.y

def LatticeTile.separated (a b : LatticeTile) : Prop :=
  a.xhi ≤ b.xlo ∨ b.xhi ≤ a.xlo ∨ a.yhi ≤ b.ylo ∨ b.yhi ≤ a.ylo ∨
  a.zhi ≤ b.zlo ∨ b.zhi ≤ a.zlo

instance (a b : LatticeTile) : Decidable (a.separated b) := by
  unfold LatticeTile.separated
  infer_instance

def LatticeTile.within (t : LatticeTile) (a s : ℕ) : Prop :=
  0 ≤ t.xlo ∧ 0 ≤ t.ylo ∧ (a:ℤ) ≤ t.zlo ∧ t.zhi ≤ (s:ℤ)

instance (t : LatticeTile) (a s : ℕ) : Decidable (t.within a s) := by
  unfold LatticeTile.within
  infer_instance

private lemma boundsClosed (t : LatticeTile) (x y : ℝ) (h : t.tile.closed x y) :
    (t.xlo:ℝ) ≤ x ∧ x ≤ t.xhi ∧ (t.ylo:ℝ) ≤ y ∧ y ≤ t.yhi ∧
    (t.zlo:ℝ) ≤ x+y ∧ x+y ≤ t.zhi := by
  cases e : t.up <;> simp [LatticeTile.xlo,LatticeTile.xhi,LatticeTile.ylo,LatticeTile.yhi,
    LatticeTile.zlo,LatticeTile.zhi,LatticeTile.tile,Tile.closed,e] at h ⊢ <;> grind

private lemma boundsStrict (t : LatticeTile) (x y : ℝ) (h : t.tile.strict x y) :
    (t.xlo:ℝ) < x ∧ x < t.xhi ∧ (t.ylo:ℝ) < y ∧ y < t.yhi ∧
    (t.zlo:ℝ) < x+y ∧ x+y < t.zhi := by
  cases e : t.up <;> simp [LatticeTile.xlo,LatticeTile.xhi,LatticeTile.ylo,LatticeTile.yhi,
    LatticeTile.zlo,LatticeTile.zhi,LatticeTile.tile,Tile.strict,e] at h ⊢ <;> grind

lemma closedBand {t : LatticeTile} {a s : ℕ} {x y : ℝ} (hw : t.within a s)
    (h : t.tile.closed x y) : band a s x y := by
  obtain ⟨hx,hy,hz,ht⟩ := hw
  have H := boundsClosed t x y h
  exact ⟨le_trans (by exact_mod_cast hx) H.1,le_trans (by exact_mod_cast hy) H.2.2.1,
    le_trans (by exact_mod_cast hz) H.2.2.2.2.1,le_trans H.2.2.2.2.2 (by exact_mod_cast ht)⟩

lemma strictBand {t : LatticeTile} {a s : ℕ} {x y : ℝ} (hw : t.within a s)
    (h : t.tile.strict x y) : bandOpen a s x y := by
  obtain ⟨hx,hy,hz,ht⟩ := hw
  have H := boundsStrict t x y h
  exact ⟨lt_of_le_of_lt (by exact_mod_cast hx) H.1,lt_of_le_of_lt (by exact_mod_cast hy) H.2.2.1,
    lt_of_le_of_lt (by exact_mod_cast hz) H.2.2.2.2.1,lt_of_lt_of_le H.2.2.2.2.2 (by exact_mod_cast ht)⟩

lemma cannotOverlap {a b : LatticeTile} {x y : ℝ} (hs : a.separated b)
    (ha : a.tile.strict x y) (hb : b.tile.strict x y) : False := by
  obtain ⟨ax,ax',ay,ay',az,az'⟩ := boundsStrict a x y ha
  obtain ⟨bx,bx',by₁,by₂,bz,bz'⟩ := boundsStrict b x y hb
  rcases hs with h|h|h|h|h|h
  · have hr : (a.xhi:ℝ) ≤ b.xlo := by exact_mod_cast h
    linarith
  · have hr : (b.xhi:ℝ) ≤ a.xlo := by exact_mod_cast h
    linarith
  · have hr : (a.yhi:ℝ) ≤ b.ylo := by exact_mod_cast h
    linarith
  · have hr : (b.yhi:ℝ) ≤ a.ylo := by exact_mod_cast h
    linarith
  · have hr : (a.zhi:ℝ) ≤ b.zlo := by exact_mod_cast h
    linarith
  · have hr : (b.zhi:ℝ) ≤ a.zlo := by exact_mod_cast h
    linarith

end
end PadovanDissections

namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

/-- A band between concentric triangles with sides 7401 and 24254. -/
def shellTiles : Fin 35 → LatticeTile := ![
  ⟨0,7401,4555,true⟩,
  ⟨0,11956,12298,true⟩,
  ⟨3038,4363,3038,true⟩,
  ⟨3038,7401,3038,false⟩,
  ⟨4555,5884,1090,true⟩,
  ⟨4555,6974,427,true⟩,
  ⟨4555,7401,1517,false⟩,
  ⟨4982,6974,663,true⟩,
  ⟨4982,7637,4319,true⟩,
  ⟨4982,11956,4982,false⟩,
  ⟨5645,5884,431,true⟩,
  ⟨5645,6315,659,true⟩,
  ⟨5645,6974,1090,false⟩,
  ⟨6076,4363,1325,true⟩,
  ⟨6076,5688,196,true⟩,
  ⟨6076,5884,1521,false⟩,
  ⟨6272,5688,595,true⟩,
  ⟨6272,6283,32,true⟩,
  ⟨6272,6315,627,false⟩,
  ⟨6304,6283,1354,true⟩,
  ⟨6304,6315,32,false⟩,
  ⟨6304,7637,1322,false⟩,
  ⟨6867,4897,791,true⟩,
  ⟨6867,5688,791,false⟩,
  ⟨7401,0,4897,true⟩,
  ⟨7401,4363,4363,false⟩,
  ⟨7401,4897,534,false⟩,
  ⟨7658,4640,1643,true⟩,
  ⟨7658,4897,257,false⟩,
  ⟨7658,6283,1386,false⟩,
  ⟨9301,4640,2997,true⟩,
  ⟨9301,7637,2997,false⟩,
  ⟨12298,0,11956,true⟩,
  ⟨12298,4640,4640,false⟩,
  ⟨12298,11956,7316,false⟩]

private lemma shellWithin : ∀ i, (shellTiles i).within 7401 24254 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma shellSeparates : ∀ i j, i ≠ j → (shellTiles i).separated (shellTiles j) := by decide

private lemma column0 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 0 ≤ x) (hr : x ≤ 3038) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 7401
  · exact ⟨3, by change (⟨3038,7401,3038,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 11956 - x
  · exact ⟨0, by change (⟨0,7401,4555,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 11956
  · exact ⟨9, by change (⟨4982,11956,4982,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column1 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 3038 ≤ x) (hr : x ≤ 4555) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 10439 - x
  · exact ⟨2, by change (⟨3038,4363,3038,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 7401
  · exact ⟨6, by change (⟨4555,7401,1517,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 11956 - x
  · exact ⟨0, by change (⟨0,7401,4555,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 11956
  · exact ⟨9, by change (⟨4982,11956,4982,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column2 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 4555 ≤ x) (hr : x ≤ 4982) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 10439 - x
  · exact ⟨2, by change (⟨3038,4363,3038,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 5884
  · exact ⟨15, by change (⟨6076,5884,1521,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 11529 - x
  · exact ⟨4, by change (⟨4555,5884,1090,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6974
  · exact ⟨12, by change (⟨5645,6974,1090,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 11956 - x
  · exact ⟨5, by change (⟨4555,6974,427,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 11956
  · exact ⟨9, by change (⟨4982,11956,4982,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column3 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 4982 ≤ x) (hr : x ≤ 5645) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 10439 - x
  · exact ⟨2, by change (⟨3038,4363,3038,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 5884
  · exact ⟨15, by change (⟨6076,5884,1521,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 11529 - x
  · exact ⟨4, by change (⟨4555,5884,1090,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6974
  · exact ⟨12, by change (⟨5645,6974,1090,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 12619 - x
  · exact ⟨7, by change (⟨4982,6974,663,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 7637
  · exact ⟨21, by change (⟨6304,7637,1322,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h8 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column4 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 5645 ≤ x) (hr : x ≤ 6076) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 10439 - x
  · exact ⟨2, by change (⟨3038,4363,3038,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 5884
  · exact ⟨15, by change (⟨6076,5884,1521,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 11960 - x
  · exact ⟨10, by change (⟨5645,5884,431,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6315
  · exact ⟨18, by change (⟨6272,6315,627,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 12619 - x
  · exact ⟨11, by change (⟨5645,6315,659,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 7637
  · exact ⟨21, by change (⟨6304,7637,1322,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h8 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column5 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 6076 ≤ x) (hr : x ≤ 6272) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 11764 - x
  · exact ⟨13, by change (⟨6076,4363,1325,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 5688
  · exact ⟨23, by change (⟨6867,5688,791,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 11960 - x
  · exact ⟨14, by change (⟨6076,5688,196,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6315
  · exact ⟨18, by change (⟨6272,6315,627,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 12619 - x
  · exact ⟨11, by change (⟨5645,6315,659,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 7637
  · exact ⟨21, by change (⟨6304,7637,1322,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h8 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column6 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 6272 ≤ x) (hr : x ≤ 6304) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 11764 - x
  · exact ⟨13, by change (⟨6076,4363,1325,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 5688
  · exact ⟨23, by change (⟨6867,5688,791,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 12555 - x
  · exact ⟨16, by change (⟨6272,5688,595,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6283
  · exact ⟨29, by change (⟨7658,6283,1386,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 12587 - x
  · exact ⟨17, by change (⟨6272,6283,32,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 6315
  · exact ⟨20, by change (⟨6304,6315,32,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 12619 - x
  · exact ⟨11, by change (⟨5645,6315,659,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h8 : y ≤ 7637
  · exact ⟨21, by change (⟨6304,7637,1322,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h9 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h10 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column7 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 6304 ≤ x) (hr : x ≤ 6867) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 11764 - x
  · exact ⟨13, by change (⟨6076,4363,1325,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 5688
  · exact ⟨23, by change (⟨6867,5688,791,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 12555 - x
  · exact ⟨16, by change (⟨6272,5688,595,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6283
  · exact ⟨29, by change (⟨7658,6283,1386,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 13941 - x
  · exact ⟨19, by change (⟨6304,6283,1354,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 7637
  · exact ⟨31, by change (⟨9301,7637,2997,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h8 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column8 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 6867 ≤ x) (hr : x ≤ 7401) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 4363
  · exact ⟨25, by change (⟨7401,4363,4363,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 11764 - x
  · exact ⟨13, by change (⟨6076,4363,1325,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 4897
  · exact ⟨26, by change (⟨7401,4897,534,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 12555 - x
  · exact ⟨22, by change (⟨6867,4897,791,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 6283
  · exact ⟨29, by change (⟨7658,6283,1386,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 13941 - x
  · exact ⟨19, by change (⟨6304,6283,1354,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 7637
  · exact ⟨31, by change (⟨9301,7637,2997,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h8 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column9 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 7401 ≤ x) (hr : x ≤ 7658) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 12298 - x
  · exact ⟨24, by change (⟨7401,0,4897,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 4897
  · exact ⟨28, by change (⟨7658,4897,257,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 12555 - x
  · exact ⟨22, by change (⟨6867,4897,791,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 6283
  · exact ⟨29, by change (⟨7658,6283,1386,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 13941 - x
  · exact ⟨19, by change (⟨6304,6283,1354,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 7637
  · exact ⟨31, by change (⟨9301,7637,2997,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h6 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h7 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column10 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 7658 ≤ x) (hr : x ≤ 9301) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 12298 - x
  · exact ⟨24, by change (⟨7401,0,4897,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 4640
  · exact ⟨33, by change (⟨12298,4640,4640,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 13941 - x
  · exact ⟨27, by change (⟨7658,4640,1643,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 7637
  · exact ⟨31, by change (⟨9301,7637,2997,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h4 : y ≤ 16938 - x
  · exact ⟨8, by change (⟨4982,7637,4319,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h5 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column11 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 9301 ≤ x) (hr : x ≤ 12298) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  by_cases h0 : y ≤ 12298 - x
  · exact ⟨24, by change (⟨7401,0,4897,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h1 : y ≤ 4640
  · exact ⟨33, by change (⟨12298,4640,4640,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h2 : y ≤ 16938 - x
  · exact ⟨30, by change (⟨9301,4640,2997,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  by_cases h3 : y ≤ 11956
  · exact ⟨34, by change (⟨12298,11956,7316,false⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩
  exact ⟨1, by change (⟨0,11956,12298,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

private lemma column12 (x y : ℝ) (hc : band 7401 24254 x y) (hl : 12298 ≤ x) (hr : x ≤ 24254) :
    ∃ k, (shellTiles k).tile.closed x y := by
  obtain ⟨_,hy,hz,ht⟩ := hc
  exact ⟨32, by change (⟨12298,0,11956,true⟩ : LatticeTile).tile.closed x y; norm_num [LatticeTile.tile,Tile.closed]; grind⟩

def reservoir : Patch 35 (band 7401 24254) (bandOpen 7401 24254) where
  tiles := fun i => (shellTiles i).tile
  positive := by decide
  primitive := by
    intro q h
    have h₀ : q ∣ 4555 := h 0
    have h₁ : q ∣ 12298 := h 1
    exact (show Nat.gcd 4555 12298 = 1 by decide) ▸ Nat.dvd_gcd h₀ h₁
  inward := fun i _ _ => strictBand (shellWithin i)
  unique := by
    intro i j x y hi hj
    by_contra hn
    exact cannotOverlap (shellSeparates _ _ hn) hi hj
  cover := by
    intro x y
    constructor
    · rintro ⟨i,hi⟩
      exact closedBand (shellWithin i) hi
    · intro h
      by_cases c0 : x ≤ 3038
      · exact column0 _ _ h h.1 c0
      by_cases c1 : x ≤ 4555
      · exact column1 _ _ h (by linarith [not_le.mp c0]) c1
      by_cases c2 : x ≤ 4982
      · exact column2 _ _ h (by linarith [not_le.mp c1]) c2
      by_cases c3 : x ≤ 5645
      · exact column3 _ _ h (by linarith [not_le.mp c2]) c3
      by_cases c4 : x ≤ 6076
      · exact column4 _ _ h (by linarith [not_le.mp c3]) c4
      by_cases c5 : x ≤ 6272
      · exact column5 _ _ h (by linarith [not_le.mp c4]) c5
      by_cases c6 : x ≤ 6304
      · exact column6 _ _ h (by linarith [not_le.mp c5]) c6
      by_cases c7 : x ≤ 6867
      · exact column7 _ _ h (by linarith [not_le.mp c6]) c7
      by_cases c8 : x ≤ 7401
      · exact column8 _ _ h (by linarith [not_le.mp c7]) c8
      by_cases c9 : x ≤ 7658
      · exact column9 _ _ h (by linarith [not_le.mp c8]) c9
      by_cases c10 : x ≤ 9301
      · exact column10 _ _ h (by linarith [not_le.mp c9]) c10
      by_cases c11 : x ≤ 12298
      · exact column11 _ _ h (by linarith [not_le.mp c10]) c11
      exact column12 _ _ h (by linarith [not_le.mp c11]) ((le_add_of_nonneg_right h.2.1).trans (by simpa using h.2.2.2))

end
end PadovanDissections

namespace PadovanDissections
open OMA.S_oeis_a290821
noncomputable section

/-- Nest the 35-tile band around the origin. Since the two side lengths are
coprime, each resulting dissection is primitive. -/
def nested (j : ℕ) : Patch (35*j+1) (full (24254^j)) (fullOpen (24254^j)) := by
  induction j with
  | zero => simpa using unitPatch
  | succ j p =>
    have co : Nat.Coprime 7401 (24254^j) := (show Nat.Coprime 7401 24254 by decide).pow_right j
    have h := nest reservoir p (by decide) (by positivity) (by decide) co
    rw [show 35*(j+1)+1 = 35+(35*j+1) by omega,
      show (24254:ℕ)^(j+1) = 24254 * 24254^j from pow_succ' ..]
    exact h

theorem nested_dissections (j : ℕ) : HasPrimitiveDissection (35*j+1) (24254^j) :=
  realizes (by omega) (by positivity) (nested j)

/-- The exponential base of the constructed family is greater than 4/3. -/
theorem base_comparison : (4:ℕ)^35 < 24254 * 3^35 := by decide

private lemma mono_tiles {m n s : ℕ} (h : m ≤ n) (p : HasPrimitiveDissection m s) :
    HasPrimitiveDissection n s := by
  obtain ⟨r,v,t,d,hr,hm,rest⟩ := p
  exact ⟨r,v,t,d,hr,hm.trans h,rest⟩

theorem every_budget (k : ℕ) (hk : 1 ≤ k) :
    HasPrimitiveDissection k (24254^((k-1)/35)) := by
  exact mono_tiles (by omega) (nested_dissections _)

set_option maxHeartbeats 2000000 in
private lemma pad35 (n : ℕ) :
    padovan (n+45) ≤ 20000 * padovan (n+10) ∧
    padovan (n+46) ≤ 20000 * padovan (n+11) ∧
    padovan (n+47) ≤ 20000 * padovan (n+12) := by
  induction n with
  | zero => norm_num [padovan]
  | succ n ih =>
    change _ ≤ _ ∧ _ ≤ _ ∧ padovan (n+48) ≤ 20000 * padovan (n+13)
    refine ⟨ih.2.1,ih.2.2,?_⟩
    rw [padStep (n+45),padStep (n+10)]
    change padovan (n+46) + padovan (n+45) ≤ 20000*(padovan (n+11) + padovan (n+10))
    omega

private lemma pad_blocks (n : ℕ) :
    padovan (35*n+39) ≤ 20000^n * padovan 39 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (pad35 (35*n+29)).1
    change padovan (35*n+74) ≤ 20000 * padovan (35*n+39) at hh
    rw [show 35*(n+1)+39 = 35*n+74 by omega,pow_succ']
    exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 20000 ih)

private lemma grow_blocks (n : ℕ) : (n+5)*20000^n ≤ 5*24254^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hm : (n+1+5)*20000 ≤ 24254*(n+5) := by omega
    calc
      (n+1+5)*20000^(n+1) = ((n+1+5)*20000)*20000^n := by rw [pow_succ']; ring
      _ ≤ (24254*(n+5))*20000^n := Nat.mul_le_mul_right _ hm
      _ ≤ 5*24254^(n+1) := by
        simpa only [pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 24254 ih

private lemma pad_mono_tail : Monotone (fun n : ℕ => padovan (n+9)) :=
  monotone_nat_of_le_succ fun n => by
    change padovan (n+9) ≤ padovan (n+10)
    rw [padGap]
    omega

/-- Every fixed multiple of P(k+4) is eventually exceeded, for every budget. -/
theorem dominates_all_multiples (C : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ side : ℕ,
    C * padovan (k+4) < side ∧ HasPrimitiveDissection k side := by
  let L := 5*C*padovan 39
  refine ⟨35*(L+1)+1, ?_⟩
  intro k hk
  let j := (k-1)/35
  have hj : L < j := by dsimp [j]; omega
  have hk5 : 5 ≤ k := by omega
  have hr : k+4 ≤ 35*j+39 := by dsimp [j]; omega
  have hp : padovan (k+4) ≤ padovan (35*j+39) := by
    simpa only [show k-5+9 = k+4 by omega,show 35*j+30+9 = 35*j+39 by omega] using
      (pad_mono_tail (show k-5 ≤ 35*j+30 by omega))
  have hp' := hp.trans (pad_blocks j)
  have hOne : 0 < (20000:ℕ)^j := by positivity
  have hsmall : (5*C*padovan 39)*20000^j < (j+5)*20000^j :=
    Nat.mul_lt_mul_of_pos_right (by change L < j+5; omega) hOne
  have hFinal : 5*(C*padovan (k+4)) < 5*24254^j :=
    calc
      _ ≤ (5*C*padovan 39)*20000^j := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (5*C) hp'
      _ < (j+5)*20000^j := hsmall
      _ ≤ _ := grow_blocks j
  exact ⟨24254^j,by omega,every_budget k (by omega)⟩

end
end PadovanDissections

namespace PadovanDissections
noncomputable section

/-- The least and greatest sizes of the tiles are both attained. -/
def exactSizes {m : ℕ} {C I : Region} (p : Patch m C I) (lo hi : ℕ) : Prop :=
  (∀ i, lo ≤ (p.tiles i).size ∧ (p.tiles i).size ≤ hi) ∧
    (∃ i, (p.tiles i).size = lo) ∧ ∃ i, (p.tiles i).size = hi

private lemma nest_occurs {m n a s d : ℕ} (shell : Patch m (band a s) (bandOpen a s))
    (inner : Patch n (full d) (fullOpen d)) (ha hd has co) (z : ℕ) :
    (∃ i, ((nest shell inner ha hd has co).tiles i).size = z) ↔
    (∃ i, d*(shell.tiles i).size = z) ∨ ∃ i, a*(inner.tiles i).size = z := by
  let e : (Fin m ⊕ Fin n) ≃ Fin (m+n) := finSumFinEquiv
  let f : Fin m ⊕ Fin n → Tile := Sum.elim
    (fun i => (shell.tiles i).zoom d) (fun i => (inner.tiles i).zoom a)
  change (∃ i, (f (e.symm i)).size = z) ↔ _
  constructor
  · rintro ⟨i,h⟩
    cases p : e.symm i with
    | inl j => exact Or.inl ⟨j, by simpa [p,f,Tile.zoom] using h⟩
    | inr j => exact Or.inr ⟨j, by simpa [p,f,Tile.zoom] using h⟩
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · exact ⟨e (.inl i),by simpa [f,Tile.zoom] using h⟩
    · exact ⟨e (.inr j),by simpa [f,Tile.zoom] using h⟩

private lemma nest_extremes {m n a s d : ℕ} (shell : Patch m (band a s) (bandOpen a s))
    (inner : Patch n (full d) (fullOpen d)) (ha hd has co) {l h L H : ℕ}
    (gs : exactSizes shell l h) (gi : exactSizes inner L H) :
    exactSizes (nest shell inner ha hd has co) (min (d*l) (a*L)) (max (d*h) (a*H)) := by
  have occ := nest_occurs shell inner ha hd has co
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨j,hj⟩|⟨j,hj⟩ := (occ _).mp ⟨i,rfl⟩
    · rw [← hj]
      exact ⟨(min_le_left ..).trans (Nat.mul_le_mul_left _ (gs.1 j).1),
        (Nat.mul_le_mul_left _ (gs.1 j).2).trans (le_max_left ..)⟩
    · rw [← hj]
      exact ⟨(min_le_right ..).trans (Nat.mul_le_mul_left _ (gi.1 j).1),
        (Nat.mul_le_mul_left _ (gi.1 j).2).trans (le_max_right ..)⟩
  · apply (occ _).mpr
    cases le_total (d*l) (a*L) with
    | inl e => obtain ⟨i,hi⟩ := gs.2.1; exact Or.inl ⟨i,by rw [hi,min_eq_left e]⟩
    | inr e => obtain ⟨i,hi⟩ := gi.2.1; exact Or.inr ⟨i,by rw [hi,min_eq_right e]⟩
  · apply (occ _).mpr
    cases le_total (d*h) (a*H) with
    | inl e => obtain ⟨i,hi⟩ := gi.2.2; exact Or.inr ⟨i,by rw [hi,max_eq_right e]⟩
    | inr e => obtain ⟨i,hi⟩ := gs.2.2; exact Or.inl ⟨i,by rw [hi,max_eq_left e]⟩

private lemma shell_extremes : exactSizes reservoir 32 12298 := by
  refine ⟨?_,⟨17,rfl⟩,⟨1,rfl⟩⟩
  change ∀ i, 32 ≤ (shellTiles i).size ∧ (shellTiles i).size ≤ 12298
  decide

/-- For every j there is a primitive Euclidean dissection with 35(j+1)+1 tiles,
smallest side 32·7401^j and largest side 12298·24254^j. -/
theorem primitive_size_profile (j : ℕ) : ∃ m, ∃ p : Patch m (full (24254^(j+1))) (fullOpen (24254^(j+1))),
    m = 35*(j+1)+1 ∧ exactSizes p (32*7401^j) (12298*24254^j) := by
  induction j with
  | zero =>
    have e := nest_extremes reservoir unitPatch (by decide) (by decide) (by decide)
      (by decide) shell_extremes (show exactSizes unitPatch 1 1 by
        exact ⟨fun _ => ⟨le_rfl,le_rfl⟩,⟨0,rfl⟩,⟨0,rfl⟩⟩)
    exact ⟨36,_,rfl,by simpa using e⟩
  | succ j ih =>
    obtain ⟨m,p,hm,hp⟩ := ih
    have co : Nat.Coprime 7401 (24254^(j+1)) := (show Nat.Coprime 7401 24254 by decide).pow_right _
    have e := nest_extremes reservoir p (by decide) (by positivity) (by decide) co shell_extremes hp
    rw [show (24254:ℕ)^(j+1+1) = 24254*(24254^(j+1)) from pow_succ' ..]
    refine ⟨35+m,nest reservoir p (by decide) (by positivity) (by decide) co,by omega,?_⟩
    have lo : 7401*(32*7401^j) ≤ 24254^(j+1)*32 := by
      have h := Nat.pow_le_pow_left (show 7401 ≤ 24254 by decide) (j+1)
      simpa only [pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 32 h
    have hi : 7401*(12298*24254^j) ≤ 24254^(j+1)*12298 := by
      have h := Nat.mul_le_mul_right (12298*24254^j) (show 7401 ≤ 24254 by decide)
      simpa only [pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
    rw [min_eq_right lo,max_eq_left hi] at e
    simpa only [pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e

end
end PadovanDissections
