import OMAStatements.S_mo_165168
import Mathlib

/-!
# A cube counterexample to the three-dimensional Japanese theorem

One subdivision uses the regular tetrahedron on the even-parity vertices and
the four corner cells at the odd-parity vertices. The other uses one cell for
each ordering of the three coordinates.

We compute the inradii from the altitudes of three representative cells.
Barycentric coordinates verify coverage and the shared faces of both
subdivisions. Coordinate reflections and permutations transfer the inradii
from the representatives to every cell.
-/

open scoped BigOperators InnerProductSpace
open Affine AffineSubspace EuclideanGeometry

noncomputable section

namespace CubeInradii

abbrev Point := EuclideanSpace ℝ (Fin 3)

def point (x y z : ℝ) : Point := !₂[x, y, z]

@[simp] lemma point_zero (x y z : ℝ) : point x y z 0 = x := rfl
@[simp] lemma point_one (x y z : ℝ) : point x y z 1 = y := rfl
@[simp] lemma point_two (x y z : ℝ) : point x y z 2 = z := rfl

/-- The unit corner, coordinate-order, and regular tetrahedra, respectively. -/
def vertices (shape : Fin 3) : Fin 4 → Point :=
  ![![point 0 0 0, point 1 0 0, point 0 1 0, point 0 0 1],
    ![point 0 0 0, point 1 0 0, point 1 1 0, point 1 1 1],
    ![point 0 0 0, point 0 1 1, point 1 0 1, point 1 1 0]] shape

lemma sum_coord {ι : Type*} (s : Finset ι) (v : ι → Point) (i : Fin 3) :
    (∑ j ∈ s, v j) i = ∑ j ∈ s, v j i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih => simp [Finset.sum_insert hj, PiLp.add_apply, ih]

lemma vertices_independent (shape : Fin 3) : AffineIndependent ℝ (vertices shape) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum hzero i
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hzero
  have hcoord (j : Fin 3) : (∑ k, w k * vertices shape k j) = 0 := by
    simpa [sum_coord, PiLp.smul_apply] using congrArg (fun x : Point => x j) hzero
  have h₀ := hcoord 0
  have h₁ := hcoord 1
  have h₂ := hcoord 2
  fin_cases shape <;>
    norm_num [vertices, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
      at hsum h₀ h₁ h₂
  all_goals
    have hw : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    fin_cases i
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2

def tetrahedron (shape : Fin 3) : Simplex ℝ Point 3 :=
  ⟨vertices shape, vertices_independent shape⟩

/-- Each row gives the affine weights of a vertex's perpendicular foot. -/
def weights (shape : Fin 3) (i : Fin 4) : Fin 4 → ℝ :=
  ![![![0, 1 / 3, 1 / 3, 1 / 3], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 1, 0, 0], ![1 / 2, 0, 1 / 2, 0], ![0, 1 / 2, 0, 1 / 2], ![0, 0, 1, 0]],
    ![![0, 1 / 3, 1 / 3, 1 / 3], ![1 / 3, 0, 1 / 3, 1 / 3],
      ![1 / 3, 1 / 3, 0, 1 / 3], ![1 / 3, 1 / 3, 1 / 3, 0]]] shape i

def foot (shape : Fin 3) (i : Fin 4) : Point :=
  ∑ j, weights shape i j • vertices shape j

lemma sum_weights (shape : Fin 3) (i : Fin 4) : ∑ j, weights shape i j = 1 := by
  fin_cases shape <;> fin_cases i <;>
    norm_num [weights, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

lemma weight_at_vertex (shape : Fin 3) (i : Fin 4) : weights shape i i = 0 := by
  fin_cases shape <;> fin_cases i <;> norm_num [weights]

lemma foot_in_face (shape : Fin 3) (i : Fin 4) :
    foot shape i ∈ affineSpan ℝ (vertices shape '' ({i} : Set (Fin 4))ᶜ) := by
  have h := affineCombination_mem_affineSpan_image (s := Finset.univ)
    (sum_weights shape i) (s' := ({i} : Set (Fin 4))ᶜ)
    (fun j _ hj => by
      have hji : j = i := by simpa using hj
      subst j
      exact weight_at_vertex shape i) (vertices shape)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_weights shape i)] at h
  exact h

lemma orthogonal_to_face_vertices (shape : Fin 3) (i j : Fin 4) (hji : j ≠ i) :
    ⟪vertices shape i - foot shape i, vertices shape j - foot shape i⟫_ℝ = 0 := by
  fin_cases shape <;> fin_cases i <;> fin_cases j <;> first
  | exact False.elim (hji rfl)
  | norm_num [PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply, foot, sum_coord,
      PiLp.smul_apply, vertices, weights, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]

lemma altitude_foot (shape : Fin 3) (i : Fin 4) :
    (tetrahedron shape).altitudeFoot i = foot shape i := by
  let s := tetrahedron shape
  have hspan : Set.range (s.faceOpposite i).points = vertices shape '' ({i} : Set (Fin 4))ᶜ :=
    s.range_faceOpposite_points i
  have hmem : foot shape i ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
    rw [hspan]
    exact foot_in_face shape i
  suffices hperp : vertices shape i - foot shape i ∈
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ by
    exact coe_orthogonalProjection_eq_iff_mem.mpr
      ⟨hmem, by simpa [s, tetrahedron, vsub_eq_sub] using hperp⟩
  let normal := vertices shape i - foot shape i
  have hker : (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction ≤
      (innerSL ℝ normal).ker := by
    rw [hspan, direction_affineSpan, vectorSpan, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    change ⟪normal, vertices shape j - vertices shape k⟫_ℝ = 0
    have hdiff : vertices shape j - vertices shape k =
        (vertices shape j - foot shape i) - (vertices shape k - foot shape i) := by abel
    rw [hdiff, inner_sub_right,
      orthogonal_to_face_vertices shape i j (by simpa using hj),
      orthogonal_to_face_vertices shape i k (by simpa using hk), sub_self]
  exact (Submodule.mem_orthogonal' _ _).mpr fun _ hv => hker hv

/-- Squared lengths of the four altitude segments. -/
def heightSq (shape : Fin 3) (i : Fin 4) : ℝ :=
  ![![1 / 3, 1, 1, 1], ![1, 1 / 2, 1 / 2, 1], ![4 / 3, 4 / 3, 4 / 3, 4 / 3]] shape i

lemma height_sq (shape : Fin 3) (i : Fin 4) :
    ((tetrahedron shape).height i) ^ 2 = heightSq shape i := by
  rw [Simplex.height, altitude_foot, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  change ∑ j, ((vertices shape i - foot shape i) j) ^ 2 = heightSq shape i
  fin_cases shape <;> fin_cases i <;>
    norm_num [PiLp.sub_apply, foot, sum_coord, PiLp.smul_apply,
      vertices, weights, heightSq, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]

lemma inradius_formula (s : Simplex ℝ Point 3) :
    s.inradius = (∑ i, (s.height i)⁻¹)⁻¹ := by
  rw [s.inradius_eq_abs_inv_sum]
  simp only [Simplex.excenterWeightsUnnorm, Finset.notMem_empty, if_false, one_mul]
  exact abs_of_nonneg (by positivity)

def inverseHeight (shape : Fin 3) (i : Fin 4) : ℝ :=
  ![![Real.sqrt 3, 1, 1, 1], ![1, Real.sqrt 2, Real.sqrt 2, 1],
    ![Real.sqrt 3 / 2, Real.sqrt 3 / 2, Real.sqrt 3 / 2, Real.sqrt 3 / 2]] shape i

lemma inverse_height (shape : Fin 3) (i : Fin 4) :
    ((tetrahedron shape).height i)⁻¹ = inverseHeight shape i := by
  have hnonneg : 0 ≤ inverseHeight shape i := by
    fin_cases shape <;> fin_cases i <;> simp [inverseHeight] <;> positivity
  apply (sq_eq_sq₀ (by positivity) hnonneg).mp
  rw [inv_pow, height_sq]
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases shape <;> fin_cases i <;>
    norm_num [heightSq, inverseHeight, div_pow, hs₂, hs₃]

lemma inradius_from_inverse_heights (shape : Fin 3) :
    (tetrahedron shape).inradius =
      (inverseHeight shape 0 + inverseHeight shape 1 + inverseHeight shape 2 + inverseHeight shape 3)⁻¹ := by
  rw [inradius_formula]
  change (∑ i : Fin 4, ((tetrahedron shape).height i)⁻¹)⁻¹ = _
  rw [Fin.sum_univ_four]
  simp only [inverse_height]

lemma corner_inradius : (tetrahedron 0).inradius = (3 + Real.sqrt 3)⁻¹ := by
  rw [inradius_from_inverse_heights]
  change (Real.sqrt 3 + 1 + 1 + 1)⁻¹ = (3 + Real.sqrt 3)⁻¹
  congr 1
  ring

lemma chain_inradius : (tetrahedron 1).inradius = (2 * (1 + Real.sqrt 2))⁻¹ := by
  rw [inradius_from_inverse_heights]
  change (1 + Real.sqrt 2 + Real.sqrt 2 + 1)⁻¹ = (2 * (1 + Real.sqrt 2))⁻¹
  congr 1
  ring

lemma regular_inradius : (tetrahedron 2).inradius = Real.sqrt 3 / 6 := by
  rw [inradius_from_inverse_heights]
  change (Real.sqrt 3 / 2 + Real.sqrt 3 / 2 + Real.sqrt 3 / 2 + Real.sqrt 3 / 2)⁻¹ =
    Real.sqrt 3 / 6
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsum : Real.sqrt 3 / 2 + Real.sqrt 3 / 2 + Real.sqrt 3 / 2 + Real.sqrt 3 / 2 =
      2 * Real.sqrt 3 := by ring
  rw [hsum]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The regular cell and four corner cells have a smaller inradius sum than
the six coordinate-order cells. -/
theorem reference_totals_differ :
    (tetrahedron 2).inradius + 4 * (tetrahedron 0).inradius <
      6 * (tetrahedron 1).inradius := by
  rw [regular_inradius, corner_inradius, chain_inradius]
  have hfive : Real.sqrt 3 / 6 + 4 * (3 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 / 2 := by
    have h : 3 + Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsix : 6 * (2 * (1 + Real.sqrt 2))⁻¹ = 3 * (Real.sqrt 2 - 1) := by
    have h : 1 + Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfive, hsix]
  have h₂ : (7 / 5 : ℝ) < Real.sqrt 2 := by
    by_contra! h
    have hsq := mul_le_mul h h (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 7 / 5)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h₃ : (8 / 5 : ℝ) < Real.sqrt 3 := by
    by_contra! h
    have hsq := mul_le_mul h h (Real.sqrt_nonneg 3) (by norm_num : (0 : ℝ) ≤ 8 / 5)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

end CubeInradii

namespace CubeSubdivision

open CubeInradii (Point point sum_coord)

def cubeVertex (i : Fin 8) : Point :=
  match i.val with
  | 0 => point 0 0 0
  | 1 => point 1 0 0
  | 2 => point 0 1 0
  | 3 => point 1 1 0
  | 4 => point 0 0 1
  | 5 => point 1 0 1
  | 6 => point 0 1 1
  | _ => point 1 1 1

def fiveIndices (cell : Fin 5) : Fin 4 → Fin 8 :=
  ![![0, 6, 5, 3], ![1, 0, 3, 5], ![2, 3, 0, 6], ![4, 5, 6, 0], ![7, 6, 5, 3]] cell

def sixIndices (cell : Fin 6) : Fin 4 → Fin 8 :=
  ![![0, 1, 3, 7], ![0, 1, 5, 7], ![0, 2, 3, 7],
    ![0, 2, 6, 7], ![0, 4, 5, 7], ![0, 4, 6, 7]] cell

def five (cell : Fin 5) : Fin 4 → Point := cubeVertex ∘ fiveIndices cell

def six (cell : Fin 6) : Fin 4 → Point := cubeVertex ∘ sixIndices cell

def fiveWeights (p : Point) (cell : Fin 5) : Fin 4 → ℝ :=
  let x := p 0
  let y := p 1
  let z := p 2
  ![![1 - (x + y + z) / 2, (y + z - x) / 2, (x + z - y) / 2, (x + y - z) / 2],
    ![x - y - z, 1 - x, y, z],
    ![y - x - z, x, 1 - y, z],
    ![z - x - y, x, y, 1 - z],
    ![x + y + z - 2, 1 - x, 1 - y, 1 - z]] cell

def sixWeights (p : Point) (cell : Fin 6) : Fin 4 → ℝ :=
  let x := p 0
  let y := p 1
  let z := p 2
  ![![1 - x, x - y, y - z, z],
    ![1 - x, x - z, z - y, y],
    ![1 - y, y - x, x - z, z],
    ![1 - y, y - z, z - x, x],
    ![1 - z, z - x, x - y, y],
    ![1 - z, z - y, y - x, x]] cell

def cubeBox : Set Point := {p | ∀ i, p i ∈ Set.Icc 0 1}

lemma coord_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

lemma box_of_coords {x y z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    point x y z ∈ cubeBox := by
  intro i
  rcases coord_cases i with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

lemma cubeBox_convex : Convex ℝ cubeBox := by
  intro p hp q hq a b ha hb hab i
  have hpi := hp i
  have hqi := hq i
  change 0 ≤ a * p i + b * q i ∧ a * p i + b * q i ≤ 1
  exact ⟨add_nonneg (mul_nonneg ha hpi.1) (mul_nonneg hb hqi.1), by
    simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left hpi.2 ha)
      (mul_le_mul_of_nonneg_left hqi.2 hb)⟩

lemma cube_hull_in_box : convexHull ℝ (Set.range cubeVertex) ⊆ cubeBox := by
  refine convexHull_min ?_ cubeBox_convex
  rintro _ ⟨j, rfl⟩
  fin_cases j <;> apply box_of_coords <;> norm_num [Set.mem_Icc]

lemma mem_hull_of_weights (p : Point) (v : Fin 4 → Point) (w : Fin 4 → ℝ)
    (hnonneg : ∀ i, 0 ≤ w i) (hweight : ∑ i, w i = 1)
    (hpoint : ∑ i, w i • v i = p) :
    p ∈ convexHull ℝ (Set.range v) := by
  have h := affineCombination_mem_convexHull (s := Finset.univ) (v := v)
    (fun i _ => hnonneg i) hweight
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ hweight, hpoint] at h

lemma five_weights_sum (p : Point) (cell : Fin 5) :
    ∑ i, fiveWeights p cell i = 1 := by
  fin_cases cell <;>
    simp [fiveWeights, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four] <;> ring

lemma six_weights_sum (p : Point) (cell : Fin 6) :
    ∑ i, sixWeights p cell i = 1 := by
  fin_cases cell <;>
    simp [sixWeights, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val]

lemma five_weights_point (p : Point) (cell : Fin 5) :
    ∑ i, fiveWeights p cell i • five cell i = p := by
  ext d
  rcases coord_cases d with rfl | rfl | rfl <;> fin_cases cell <;>
    norm_num [fiveWeights, five, fiveIndices, cubeVertex, sum_coord, PiLp.smul_apply,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val] <;> ring

lemma six_weights_point (p : Point) (cell : Fin 6) :
    ∑ i, sixWeights p cell i • six cell i = p := by
  ext d
  rcases coord_cases d with rfl | rfl | rfl <;> fin_cases cell <;>
    norm_num [sixWeights, six, sixIndices, cubeVertex, sum_coord, PiLp.smul_apply,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val]

lemma five_nonnegative (p : Point) (hp : p ∈ cubeBox) :
    ∃ cell, ∀ i, 0 ≤ fiveWeights p cell i := by
  have hx := hp 0
  have hy := hp 1
  have hz := hp 2
  refine ⟨if p 0 > p 1 + p 2 then 1 else if p 1 > p 0 + p 2 then 2
    else if p 2 > p 0 + p 1 then 3 else if p 0 + p 1 + p 2 > 2 then 4 else 0, ?_⟩
  split_ifs <;> intro i <;> fin_cases i <;>
    simp [fiveWeights, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

lemma six_nonnegative (p : Point) (hp : p ∈ cubeBox) :
    ∃ cell, ∀ i, 0 ≤ sixWeights p cell i := by
  have hx := hp 0
  have hy := hp 1
  have hz := hp 2
  refine ⟨if p 1 ≤ p 0 then
      (if p 2 ≤ p 1 then 0 else if p 2 ≤ p 0 then 1 else 4)
    else (if p 2 ≤ p 0 then 2 else if p 2 ≤ p 1 then 3 else 5), ?_⟩
  split_ifs <;> intro i <;> fin_cases i <;>
    simp [sixWeights, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val] <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

theorem five_cover_cube :
    (⋃ cell, convexHull ℝ (Set.range (five cell))) = convexHull ℝ (Set.range cubeVertex) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun cell => convexHull_mono ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact Set.mem_range_self _
  · intro p hp
    obtain ⟨cell, hcell⟩ := five_nonnegative p (cube_hull_in_box hp)
    exact Set.mem_iUnion.2 ⟨cell, mem_hull_of_weights p _ _ hcell (five_weights_sum p cell)
      (five_weights_point p cell)⟩

theorem six_cover_cube :
    (⋃ cell, convexHull ℝ (Set.range (six cell))) = convexHull ℝ (Set.range cubeVertex) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun cell => convexHull_mono ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact Set.mem_range_self _
  · intro p hp
    obtain ⟨cell, hcell⟩ := six_nonnegative p (cube_hull_in_box hp)
    exact Set.mem_iUnion.2 ⟨cell, mem_hull_of_weights p _ _ hcell (six_weights_sum p cell)
      (six_weights_point p cell)⟩

end CubeSubdivision


namespace CubeSubdivision

open CubeInradii (Point point)

lemma independent_of_coordinates (v : Fin 4 → Point) (coord : Point → Fin 4 → ℝ)
    (hsum : ∀ p, ∑ j, coord p j = 1) (hpoint : ∀ p, ∑ j, coord p j • v j = p) :
    AffineIndependent ℝ v := by
  have hspan : affineSpan ℝ (Set.range v) = ⊤ := by
    apply top_unique
    intro p _
    have hp := affineCombination_mem_affineSpan (s := Finset.univ) (hsum p) v
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ (hsum p), hpoint p] at hp
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n := 3) (by decide),
    ← direction_affineSpan, hspan, direction_top]
  simp

lemma five_independent (c : Fin 5) : AffineIndependent ℝ (five c) :=
  independent_of_coordinates _ (fun p => fiveWeights p c)
    (fun p => five_weights_sum p c) (fun p => five_weights_point p c)

lemma six_independent (c : Fin 6) : AffineIndependent ℝ (six c) :=
  independent_of_coordinates _ (fun p => sixWeights p c)
    (fun p => six_weights_sum p c) (fun p => six_weights_point p c)

lemma nonnegative_of_mem_hull {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    {p : Point} {w : Fin 4 → ℝ} (hsum : ∑ j, w j = 1)
    (hpoint : ∑ j, w j • v j = p) (hp : p ∈ convexHull ℝ (Set.range v)) :
    ∀ j, 0 ≤ w j := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, u, hu, hsu, hup⟩ := hp
  let padded := (s : Set (Fin 4)).indicator u
  have hpad : ∑ j, padded j = 1 := by
    rw [Finset.sum_indicator_subset _ (Finset.subset_univ s)]
    exact hsu
  have hsame : Finset.univ.affineCombination ℝ v w =
      Finset.univ.affineCombination ℝ v padded := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, hpoint]
    change p = (Finset.univ : Finset (Fin 4)).affineCombination ℝ v ((s : Set (Fin 4)).indicator u)
    rw [← Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ s)]
    exact hup.symm
  have heq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv
    w padded hsum hpad hsame
  rw [heq]
  intro j
  by_cases hj : j ∈ s
  · simpa [padded, hj] using hu j hj
  · simp [padded, hj]

/-- A convex combination supported on common vertices belongs to their hull. -/
lemma mem_shared_hull {v u : Fin 4 → Point} {p : Point} {w : Fin 4 → ℝ}
    (hsum : ∑ j, w j = 1) (hpoint : ∑ j, w j • v j = p) (hnonneg : ∀ j, 0 ≤ w j)
    (hzero : ∀ j, v j ∉ Set.range u → w j = 0) :
    p ∈ convexHull ℝ (Set.range v ∩ Set.range u) := by
  classical
  let shared := (Finset.univ : Finset (Fin 4)).filter fun j => v j ∈ Set.range u
  have hsum' : ∑ j ∈ shared, w j = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ shared)]
    · exact hsum
    · intro j _ hj
      exact hzero j (by simpa [shared] using hj)
  have hpoint' : ∑ j ∈ shared, w j • v j = p := by
    rw [Finset.sum_subset (Finset.subset_univ shared)]
    · exact hpoint
    · intro j _ hj
      rw [hzero j (by simpa [shared] using hj), zero_smul]
  have h := shared.centerMass_mem_convexHull (s := Set.range v ∩ Set.range u)
    (fun j _ => hnonneg j) (hsum'.symm ▸ zero_lt_one) (fun j hj =>
      ⟨Set.mem_range_self j, (Finset.mem_filter.mp hj).2⟩)
  simpa [Finset.centerMass, hsum', hpoint'] using h

set_option maxHeartbeats 16000000 in
lemma five_weights_on_shared (p : Point) (a b : Fin 5) (i : Fin 4)
    (ha : ∀ j, 0 ≤ fiveWeights p a j) (hb : ∀ j, 0 ≤ fiveWeights p b j)
    (hnot : ∀ j, fiveIndices a i ≠ fiveIndices b j) :
    fiveWeights p a i = 0 := by
  have a₀ := ha 0
  have a₁ := ha 1
  have a₂ := ha 2
  have a₃ := ha 3
  have b₀ := hb 0
  have b₁ := hb 1
  have b₂ := hb 2
  have b₃ := hb 3
  have hn := And.intro (hnot 0) (And.intro (hnot 1) (And.intro (hnot 2) (hnot 3)))
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    norm_num [fiveIndices, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Fin.ext_iff] at hn <;>
    norm_num [fiveWeights, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four] at a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ ⊢ <;>
    linarith only [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]

set_option maxHeartbeats 16000000 in
lemma six_weights_on_shared (p : Point) (a b : Fin 6) (i : Fin 4)
    (ha : ∀ j, 0 ≤ sixWeights p a j) (hb : ∀ j, 0 ≤ sixWeights p b j)
    (hnot : ∀ j, sixIndices a i ≠ sixIndices b j) :
    sixWeights p a i = 0 := by
  have a₀ := ha 0
  have a₁ := ha 1
  have a₂ := ha 2
  have a₃ := ha 3
  have b₀ := hb 0
  have b₁ := hb 1
  have b₂ := hb 2
  have b₃ := hb 3
  have hn := And.intro (hnot 0) (And.intro (hnot 1) (And.intro (hnot 2) (hnot 3)))
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    norm_num [sixIndices, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Fin.ext_iff] at hn <;>
    norm_num [sixWeights, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four] at a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ ⊢ <;>
    linarith only [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]

theorem five_meet_in_face (a b : Fin 5) :
    convexHull ℝ (Set.range (five a)) ∩ convexHull ℝ (Set.range (five b)) =
      convexHull ℝ (Set.range (five a) ∩ Set.range (five b)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  rintro p ⟨ha, hb⟩
  have hna := nonnegative_of_mem_hull (five_independent a) (five_weights_sum p a)
    (five_weights_point p a) ha
  have hnb := nonnegative_of_mem_hull (five_independent b) (five_weights_sum p b)
    (five_weights_point p b) hb
  apply mem_shared_hull (five_weights_sum p a) (five_weights_point p a) hna
  intro i hi
  apply five_weights_on_shared p a b i hna hnb
  intro j hj
  exact hi ⟨j, congrArg cubeVertex hj.symm⟩

theorem six_meet_in_face (a b : Fin 6) :
    convexHull ℝ (Set.range (six a)) ∩ convexHull ℝ (Set.range (six b)) =
      convexHull ℝ (Set.range (six a) ∩ Set.range (six b)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  rintro p ⟨ha, hb⟩
  have hna := nonnegative_of_mem_hull (six_independent a) (six_weights_sum p a)
    (six_weights_point p a) ha
  have hnb := nonnegative_of_mem_hull (six_independent b) (six_weights_sum p b)
    (six_weights_point p b) hb
  apply mem_shared_hull (six_weights_sum p a) (six_weights_point p a) hna
  intro i hi
  apply six_weights_on_shared p a b i hna hnb
  intro j hj
  exact hi ⟨j, congrArg cubeVertex hj.symm⟩

end CubeSubdivision


namespace CubeSubdivision

open CubeInradii (Point point)

def fiveSimplex (c : Fin 5) : Simplex ℝ Point 3 := ⟨five c, five_independent c⟩

def sixSimplex (c : Fin 6) : Simplex ℝ Point 3 := ⟨six c, six_independent c⟩

lemma cube_vertex_bit (v : Fin 8) (d : Fin 3) :
    cubeVertex v d = 0 ∨ cubeVertex v d = 1 := by
  fin_cases v <;> rcases coord_cases d with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl

/-- Negate the coordinates whose corner coordinate is one. -/
def reflectLinear (v : Fin 8) : Point →ₗᵢ[ℝ] Point where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 fun d => (1 - 2 * cubeVertex v d) * x d
      map_add' := by
        intro x y
        ext d
        change (1 - 2 * cubeVertex v d) * (x d + y d) =
          (1 - 2 * cubeVertex v d) * x d + (1 - 2 * cubeVertex v d) * y d
        ring
      map_smul' := by
        intro t x
        ext d
        change (1 - 2 * cubeVertex v d) * (t * x d) = t * ((1 - 2 * cubeVertex v d) * x d)
        ring }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro d _
    change ((1 - 2 * cubeVertex v d) * x d) ^ 2 = (x d) ^ 2
    rcases cube_vertex_bit v d with h | h <;> rw [h] <;> ring

def reflectIntoCorner (v : Fin 8) : Point →ᵃⁱ[ℝ] Point :=
  (AffineIsometryEquiv.vaddConst ℝ (cubeVertex v)).toAffineIsometry.comp
    (reflectLinear v).toAffineIsometry

lemma reflectIntoCorner_coord (v : Fin 8) (x : Point) (d : Fin 3) :
    reflectIntoCorner v x d = (1 - 2 * cubeVertex v d) * x d + cubeVertex v d := rfl

def axisOrder (c : Fin 6) : Fin 3 ≃ Fin 3 :=
  ![Equiv.refl (Fin 3), Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 0 1).trans (Equiv.swap 0 2), (Equiv.swap 0 2).trans (Equiv.swap 0 1),
    Equiv.swap 0 2] c

def permuteAxes (c : Fin 6) : Point →ᵃⁱ[ℝ] Point :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (axisOrder c)).toLinearIsometry.toAffineIsometry

lemma six_isometric_to_chain (c : Fin 6) :
    sixSimplex c = (CubeInradii.tetrahedron 1).map
      (permuteAxes c).toAffineMap (permuteAxes c).injective := by
  apply Simplex.ext
  intro i
  ext d
  fin_cases c <;> fin_cases i <;> fin_cases d <;> rfl

lemma five_isometric_to_corner (c : Fin 5) (hc : c ≠ 0) :
    fiveSimplex c = (CubeInradii.tetrahedron 0).map
      (reflectIntoCorner (fiveIndices c 0)).toAffineMap (reflectIntoCorner (fiveIndices c 0)).injective := by
  apply Simplex.ext
  intro i
  ext d
  change five c i d =
    reflectIntoCorner (fiveIndices c 0) (CubeInradii.vertices 0 i) d
  rw [reflectIntoCorner_coord]
  fin_cases c
  · exact (hc rfl).elim
  all_goals
    fin_cases i <;> rcases coord_cases d with rfl | rfl | rfl <;>
      norm_num [five, fiveIndices, cubeVertex, CubeInradii.vertices, Matrix.cons_val,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma five_regular_cell : fiveSimplex 0 = CubeInradii.tetrahedron 2 := by
  apply Simplex.ext
  intro i
  fin_cases i <;> rfl

lemma five_cell_inradius (c : Fin 5) :
    (fiveSimplex c).inradius = if c = 0 then (CubeInradii.tetrahedron 2).inradius
      else (CubeInradii.tetrahedron 0).inradius := by
  split_ifs with hc
  · subst c
    rw [five_regular_cell]
  · rw [five_isometric_to_corner c hc, Simplex.inradius_map]

lemma six_cell_inradius (c : Fin 6) :
    (sixSimplex c).inradius = (CubeInradii.tetrahedron 1).inradius := by
  rw [six_isometric_to_chain, Simplex.inradius_map]

end CubeSubdivision


namespace CubeSubdivision

open scoped Classical
open CubeInradii (Point point)
open OMA.S_mo_165168 (IsTetrahedralization region)

lemma cube_vertex_injective : Function.Injective cubeVertex := by
  intro a b h
  have hz := And.intro (congrArg (fun p : Point => p 0) h)
    (And.intro (congrArg (fun p : Point => p 1) h) (congrArg (fun p : Point => p 2) h))
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [cubeVertex] at hz

lemma indexed_ranges_injective {ι : Type*} (I : ι → Fin 4 → Fin 8)
    (hI : Function.Injective fun a => Finset.univ.image (I a)) :
    Function.Injective fun a => Set.range (cubeVertex ∘ I a) := by
  have subset_of_range_eq (a b : ι) (h : Set.range (cubeVertex ∘ I a) = Set.range (cubeVertex ∘ I b)) :
      Finset.univ.image (I a) ⊆ Finset.univ.image (I b) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    have hm : (cubeVertex ∘ I a) i ∈ Set.range (cubeVertex ∘ I b) := by
      rw [← h]
      exact Set.mem_range_self i
    obtain ⟨j, hj⟩ := hm
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, cube_vertex_injective hj⟩
  intro a b h
  apply hI
  exact Finset.Subset.antisymm (subset_of_range_eq a b h) (subset_of_range_eq b a h.symm)

lemma five_index_sets_distinct :
    ∀ a b : Fin 5, Finset.univ.image (fiveIndices a) = Finset.univ.image (fiveIndices b) → a = b := by
  decide +kernel

lemma six_index_sets_distinct :
    ∀ a b : Fin 6, Finset.univ.image (sixIndices a) = Finset.univ.image (sixIndices b) → a = b := by
  decide +kernel

lemma five_ranges_distinct : Function.Injective fun a => Set.range (fiveSimplex a).points :=
  indexed_ranges_injective fiveIndices (fun a b => five_index_sets_distinct a b)

lemma six_ranges_distinct : Function.Injective fun a => Set.range (sixSimplex a).points :=
  indexed_ranges_injective sixIndices (fun a b => six_index_sets_distinct a b)

def cubeVertices : Finset Point := by
  classical
  exact Finset.univ.image cubeVertex

lemma cube_vertices_range : (cubeVertices : Set Point) = Set.range cubeVertex := by
  ext p
  simp [cubeVertices]

def cubeCenter : Point := point (1 / 2) (1 / 2) (1 / 2)

lemma center_coord (d : Fin 3) : cubeCenter d = 1 / 2 := by
  rcases coord_cases d with rfl | rfl | rfl <;> rfl

lemma cube_cospherical :
    ∃ (center : Point) (radius : ℝ), (cubeVertices : Set Point) ⊆ Metric.sphere center radius := by
  refine ⟨cubeCenter, Real.sqrt 3 / 2, ?_⟩
  rw [cube_vertices_range]
  rintro _ ⟨v, rfl⟩
  rw [Metric.mem_sphere, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs (d : Fin 3) : ((cubeVertex v - cubeCenter) d) ^ 2 = (1 / 4 : ℝ) := by
    rcases cube_vertex_bit v d with h | h <;> norm_num [PiLp.sub_apply, h, center_coord]
  simp_rw [hs]
  norm_num [Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma box_in_cube_hull : cubeBox ⊆ convexHull ℝ (Set.range cubeVertex) := by
  intro p hp
  obtain ⟨c, hc⟩ := five_nonnegative p hp
  rw [← five_cover_cube]
  exact Set.mem_iUnion.mpr ⟨c, mem_hull_of_weights p _ _ hc (five_weights_sum p c)
    (five_weights_point p c)⟩

lemma cube_full_dimensional : (interior (convexHull ℝ (cubeVertices : Set Point))).Nonempty := by
  rw [cube_vertices_range]
  let openBox : Set Point := ⋂ d : Fin 3, (fun p : Point => p d) ⁻¹' Set.Ioo 0 1
  have hopen : IsOpen openBox :=
    isOpen_iInter_of_finite fun d =>
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) d)
  have hsub : openBox ⊆ cubeBox := by
    intro p hp d
    have hd : p d ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_iInter.mp hp d
    exact ⟨hd.1.le, hd.2.le⟩
  refine ⟨cubeCenter, mem_interior.mpr ⟨openBox, hsub.trans box_in_cube_hull, hopen, ?_⟩⟩
  apply Set.mem_iInter.mpr
  intro d
  change cubeCenter d ∈ Set.Ioo (0 : ℝ) 1
  norm_num [center_coord, Set.mem_Ioo]

lemma tetrahedralization_of_cells {ι : Type*} [Fintype ι] (cells : ι → Simplex ℝ Point 3)
    (hvertices : ∀ c, Set.range (cells c).points ⊆ (cubeVertices : Set Point))
    (hcover : (⋃ c, convexHull ℝ (Set.range (cells c).points)) =
      convexHull ℝ (cubeVertices : Set Point))
    (hsets : Function.Injective fun c => Set.range (cells c).points)
    (hfaces : ∀ a b, convexHull ℝ (Set.range (cells a).points) ∩
        convexHull ℝ (Set.range (cells b).points) =
          convexHull ℝ (Set.range (cells a).points ∩ Set.range (cells b).points)) :
    IsTetrahedralization cubeVertices (Finset.univ.image cells) := by
  classical
  constructor
  · intro t ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
    exact hvertices c
  constructor
  · have hu : (⋃ t ∈ Finset.univ.image cells, region t) =
        ⋃ c, convexHull ℝ (Set.range (cells c).points) := by
      ext p
      constructor
      · intro hp
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hp
        obtain ⟨hs, hm⟩ := Set.mem_iUnion.mp ht
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
        exact Set.mem_iUnion.mpr ⟨c, hm⟩
      · intro hp
        obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hp
        exact Set.mem_iUnion.mpr ⟨cells c, Set.mem_iUnion.mpr
          ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hc⟩⟩
    exact hu.trans hcover
  · intro t ht u hu hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨fun eq => hne (congrArg cells (hsets eq)), hfaces a b⟩

lemma five_is_tetrahedralization :
    IsTetrahedralization cubeVertices (Finset.univ.image fiveSimplex) := by
  apply tetrahedralization_of_cells fiveSimplex
    (hsets := five_ranges_distinct) (hfaces := five_meet_in_face)
  · intro c
    rw [cube_vertices_range]
    rintro _ ⟨j, rfl⟩
    exact Set.mem_range_self _
  · simpa only [cube_vertices_range, fiveSimplex] using five_cover_cube

lemma six_is_tetrahedralization :
    IsTetrahedralization cubeVertices (Finset.univ.image sixSimplex) := by
  apply tetrahedralization_of_cells sixSimplex
    (hsets := six_ranges_distinct) (hfaces := six_meet_in_face)
  · intro c
    rw [cube_vertices_range]
    rintro _ ⟨j, rfl⟩
    exact Set.mem_range_self _
  · simpa only [cube_vertices_range, sixSimplex] using six_cover_cube

lemma five_sum :
    (∑ t ∈ Finset.univ.image fiveSimplex, t.inradius) =
      (CubeInradii.tetrahedron 2).inradius + 4 * (CubeInradii.tetrahedron 0).inradius := by
  classical
  rw [Finset.sum_image]
  · simp_rw [five_cell_inradius]
    simp [Fin.sum_univ_succ]
  · intro a _ b _ hab
    exact five_ranges_distinct (congrArg (fun t : Simplex ℝ Point 3 => Set.range t.points) hab)

lemma six_sum :
    (∑ t ∈ Finset.univ.image sixSimplex, t.inradius) =
      6 * (CubeInradii.tetrahedron 1).inradius := by
  classical
  rw [Finset.sum_image]
  · simp [six_cell_inradius, nsmul_eq_mul]
  · intro a _ b _ hab
    exact six_ranges_distinct (congrArg (fun t : Simplex ℝ Point 3 => Set.range t.points) hab)

end CubeSubdivision

open CubeSubdivision

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165168.main) := by
  classical
  intro h
  have eq := h cubeVertices cube_cospherical cube_full_dimensional
    (Finset.univ.image fiveSimplex) (Finset.univ.image sixSimplex)
    five_is_tetrahedralization six_is_tetrahedralization
  rw [five_sum, six_sum] at eq
  exact CubeInradii.reference_totals_differ.ne eq
