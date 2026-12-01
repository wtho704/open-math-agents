import OMAStatements.S_arxiv_2203_16901

/-!
Wu and Chen, "Improved Lower Bounds on the Domination Number of Hypercubes
and Binary Codes with Covering Radius One", Theorem 2 (arXiv:2203.16901).

Closed-ball labels consist of one label for each coordinate and a label for
the identity. Two distinct labels describe the other vertex having both
corresponding points as common closed neighbors. This treats distance one
and distance two uniformly in the counting argument.
-/

open Finset
open scoped BigOperators

namespace OMA.HypercubeDomination

private abbrev Vertex (n : ℕ) := Fin n → ZMod 2
private abbrev Label (n : ℕ) := Option (Fin n)

variable {n : ℕ}

private def axis (a : Label n) : Vertex n := fun i => if some i = a then 1 else 0

private lemma vertex_add_self (v : Vertex n) : v + v = 0 := by
  ext i
  change v i + v i = 0
  rw [← two_mul]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

private def shift (v : Vertex n) (a : Label n) : Vertex n := v + axis a

private def across (v : Vertex n) (a b : Label n) : Vertex n := shift (shift v a) b

private lemma shift_none (v : Vertex n) : shift v none = v := by
  have h : axis (n := n) none = 0 := by funext i; rfl
  simp [shift, h]

private lemma shift_twice (v : Vertex n) (a : Label n) : shift (shift v a) a = v := by
  simp [shift, add_assoc, vertex_add_self]

private lemma across_self (v : Vertex n) (a : Label n) : across v a a = v :=
  shift_twice v a

private lemma across_comm (v : Vertex n) (a b : Label n) :
    across v a b = across v b a := by
  unfold across shift
  abel

private lemma shift_across_right (v : Vertex n) (a b : Label n) :
    shift (across v a b) b = shift v a := shift_twice _ _

private lemma shift_across_left (v : Vertex n) (a b : Label n) :
    shift (across v a b) a = shift v b := by
  rw [across_comm, shift_across_right]

private lemma shift_across_swap (v : Vertex n) (a b c : Label n) :
    shift (across v a b) c = shift (across v a c) b := by
  unfold across shift
  abel

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bit_not (b : Bool) : bit (!b) = bit b + 1 := by
  cases b <;> decide

private def binary : Bool ≃ ZMod 2 where
  toFun := bit
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

private def vertices (n : ℕ) : (Fin n → Bool) ≃ Vertex n :=
  Equiv.piCongrRight fun _ => binary

private lemma vertices_update (v : Fin n → Bool) (i : Fin n) :
    vertices n (Function.update v i (!v i)) = shift (vertices n v) (some i) := by
  funext j
  change bit (Function.update v i (!v i) j) = bit (v j) + axis (some i) j
  by_cases h : j = i
  · subst j
    simp [axis, bit_not]
  · simp [axis, h, Function.update_of_ne]

private def ball {R : Type*} [AddCommMonoid R] (f : Vertex n → R) (v : Vertex n) : R :=
  ∑ a : Label n, f (shift v a)

private def translation (R : Type*) [CommSemiring R] (n : ℕ) :
    Multiplicative (Vertex n) →* Module.End R (Vertex n → R) where
  toFun t :=
    { toFun := fun f v => f (v + t.toAdd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext v
    change f (v + 0) = f v
    rw [add_zero]
  map_mul' t s := by
    apply LinearMap.ext
    intro f
    funext v
    change f (v + (t.toAdd + s.toAdd)) = f (v + t.toAdd + s.toAdd)
    rw [add_assoc]

private def ballOp (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.End R (Vertex n → R) :=
  ∑ a : Label n, translation R n (Multiplicative.ofAdd (axis a))

private lemma ballOp_apply {R : Type*} [CommSemiring R] (f : Vertex n → R) (v : Vertex n) :
    ballOp R n f v = ball f v := by
  simp only [ballOp, LinearMap.sum_apply, Finset.sum_apply]
  rfl

-- In the commutative group algebra, taking a prime-characteristic power
-- of a sum of translations distributes over the sum.
private lemma ballOp_pow {p : ℕ} [Fact p.Prime] :
    (ballOp (ZMod p) n) ^ p =
      ∑ a : Label n, (translation (ZMod p) n (Multiplicative.ofAdd (axis a))) ^ p := by
  let : CharP (AddMonoidAlgebra (ZMod p) (Vertex n)) p :=
    charP_of_injective_algebraMap' (ZMod p) p
  let lift := AddMonoidAlgebra.lift (ZMod p) (Module.End (ZMod p) (Vertex n → ZMod p))
    (Vertex n) (translation (ZMod p) n)
  let δ (a : Label n) : AddMonoidAlgebra (ZMod p) (Vertex n) :=
    AddMonoidAlgebra.single (axis a) 1
  have mapδ (a : Label n) : lift (δ a) = translation (ZMod p) n (Multiplicative.ofAdd (axis a)) := by
    simp [lift, δ]
  rw [← show lift (∑ a : Label n, δ a) = ballOp (ZMod p) n by simp [map_sum, mapδ, ballOp]]
  rw [← map_pow, sum_pow_char, map_sum]
  simp [mapδ]

private lemma translation_sq (R : Type*) [CommSemiring R] (a : Label n) :
    (translation R n (Multiplicative.ofAdd (axis a))) ^ 2 = 1 := by
  rw [← map_pow, show Multiplicative.ofAdd (axis a) ^ 2 = 1 by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd (vertex_add_self (axis a))]
  exact map_one _

private lemma ball_two (f : Vertex n → ZMod 2) (v : Vertex n) :
    ball (ball f) v = (n + 1 : ZMod 2) * f v := by
  have h : (ballOp (ZMod 2) n) ^ 2 =
      ∑ _ : Label n, (1 : Module.End (ZMod 2) (Vertex n → ZMod 2)) := by
    rw [ballOp_pow]
    simp [translation_sq]
  have hv := congrArg (fun g : Module.End (ZMod 2) (Vertex n → ZMod 2) => g f v) h
  rw [pow_two] at hv
  have hop : ∀ g : Vertex n → ZMod 2, ballOp (ZMod 2) n g = ball g :=
    fun g => funext (ballOp_apply g)
  simpa [Module.End.mul_apply, hop, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_const, nsmul_eq_mul, add_mul] using hv

private lemma ball_three (f : Vertex n → ZMod 3) (v : Vertex n) :
    ball (ball (ball f)) v = ball f v := by
  have h : (ballOp (ZMod 3) n) ^ 3 = ballOp (ZMod 3) n := by
    rw [ballOp_pow]
    simp [pow_succ _ 2, translation_sq, ballOp]
  have hv := congrArg (fun g : Module.End (ZMod 3) (Vertex n → ZMod 3) => g f v) h
  rw [pow_succ _ 2, pow_two] at hv
  have hop : ∀ g : Vertex n → ZMod 3, ballOp (ZMod 3) n g = ball g :=
    fun g => funext (ballOp_apply g)
  simpa [Module.End.mul_apply, hop] using hv

private def code (D : Finset (Vertex n)) (v : Vertex n) : ℤ :=
  if v ∈ D then 1 else 0

private def excess (D : Finset (Vertex n)) (v : Vertex n) : ℤ := ball (code D) v - 1

private def centers (D : Finset (Vertex n)) (v : Vertex n) : Finset (Label n) :=
  univ.filter fun a => shift v a ∈ D

private def surfeit (D : Finset (Vertex n)) (v : Vertex n) : Prop :=
  v ∉ D ∧ 3 ≤ ball (excess D) v

private noncomputable def heavy (D : Finset (Vertex n)) (v : Vertex n) : Finset (Label n) := by
  classical
  exact univ.filter fun a => surfeit D (shift v a)

private lemma center_mem (D : Finset (Vertex n)) (v : Vertex n) (a : Label n) :
    a ∈ centers D v ↔ shift v a ∈ D := by simp [centers]

private lemma heavy_mem (D : Finset (Vertex n)) (v : Vertex n) (a : Label n) :
    a ∈ heavy D v ↔ surfeit D (shift v a) := by simp [heavy]

private lemma code_nonneg (D : Finset (Vertex n)) (v : Vertex n) : 0 ≤ code D v := by
  simp [code]; split <;> norm_num

private lemma code_le_one (D : Finset (Vertex n)) (v : Vertex n) : code D v ≤ 1 := by
  simp [code]; split <;> norm_num

private lemma ball_code (D : Finset (Vertex n)) (v : Vertex n) :
    ball (code D) v = ((centers D v).card : ℤ) := by
  simp [ball, code, centers]

private lemma excess_nonneg (D : Finset (Vertex n)) (hD : ∀ v, (centers D v).Nonempty)
    (v : Vertex n) : 0 ≤ excess D v := by
  rw [excess, ball_code]
  exact sub_nonneg.mpr (by exact_mod_cast (Finset.card_pos.mpr (hD v)))

private lemma card_centers_of_excess_one {D : Finset (Vertex n)} {v : Vertex n}
    (hv : excess D v = 1) : (centers D v).card = 2 := by
  rw [excess, ball_code] at hv
  omega

private lemma cast_ball {p : ℕ} (f : Vertex n → ℤ) (v : Vertex n) :
    ((ball f v : ℤ) : ZMod p) = ball (fun u => (f u : ZMod p)) v := by
  simp [ball]

private lemma cast_excess {p : ℕ} (D : Finset (Vertex n)) :
    (fun u => (excess D u : ZMod p)) = fun u => ball (fun w => (code D w : ZMod p)) u - 1 := by
  funext u
  simp only [excess, Int.cast_sub, Int.cast_one, cast_ball]

private lemma ball_const {R : Type*} [CommSemiring R] (r : R) (v : Vertex n) :
    ball (fun _ => r) v = (n + 1 : R) * r := by
  simp [ball, nsmul_eq_mul, add_mul]

private lemma ball_sub {R : Type*} [CommRing R] (f g : Vertex n → R) (v : Vertex n) :
    ball (fun u => f u - g u) v = ball f v - ball g v := by
  simp [ball, Finset.sum_sub_distrib]

private lemma ball_excess_parity (D : Finset (Vertex n)) (hn : 6 ∣ n) (v : Vertex n) :
    ball (excess D) v % 2 = if v ∈ D then 0 else 1 := by
  have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by omega)
  have hcast : ((ball (excess D) v : ℤ) : ZMod 2) = ((code D v - 1 : ℤ) : ZMod 2) := by
    rw [cast_ball, cast_excess, ball_sub, ball_two, ball_const, hz]
    simp
  have he := (ZMod.intCast_eq_intCast_iff' _ _ 2).mp hcast
  by_cases h : v ∈ D <;> simpa [code, h] using he

private def offdiag (D : Finset (Vertex n)) (v : Vertex n) : ℤ :=
  ∑ a : Label n, ∑ b ∈ univ.erase a, excess D (across v a b)

private lemma ball_split {R : Type*} [AddCommMonoid R] (f : Vertex n → R)
    (v : Vertex n) (a : Label n) :
    ball f (shift v a) = f v + ∑ b ∈ univ.erase a, f (across v a b) := by
  have he := Finset.sum_erase_add (univ : Finset (Label n))
    (fun b => f (across v a b)) (mem_univ a)
  change (∑ b : Label n, f (across v a b)) = _
  rw [← he, across_self, add_comm]

private lemma ball_ball {R : Type*} [CommSemiring R] (f : Vertex n → R) (v : Vertex n) :
    ball (ball f) v =
      (n + 1 : R) * f v + ∑ a : Label n, ∑ b ∈ univ.erase a, f (across v a b) := by
  change (∑ a : Label n, ball f (shift v a)) = _
  simp_rw [ball_split f v]
  simp [Finset.sum_add_distrib, nsmul_eq_mul, add_mul]

private lemma offdiag_mod_three (D : Finset (Vertex n)) (hn : 6 ∣ n) (v : Vertex n) :
    3 ∣ offdiag D v := by
  have hz : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by omega)
  let e : Vertex n → ZMod 3 := fun u => (excess D u : ZMod 3)
  let f : Vertex n → ZMod 3 := fun u => (code D u : ZMod 3)
  have he : e = fun u => ball f u - 1 := cast_excess D
  have hc : ball (fun _ : Vertex n => (1 : ZMod 3)) = fun _ => 1 := by
    funext u
    simp [ball_const, hz]
  have hbe : ball e = fun u => ball (ball f) u - 1 := by
    funext u
    rw [he, ball_sub, hc]
  have h : ball (ball e) v = e v := by
    rw [hbe, ball_sub, ball_three, hc, he]
  have hoff := ball_ball e v
  rw [h, hz, zero_add, one_mul] at hoff
  have hzero := add_left_cancel (hoff.symm.trans (add_zero (e v)).symm)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  simpa [offdiag, e] using hzero

private lemma two_terms_le_ball (f : Vertex n → ℤ) (hf : ∀ v, 0 ≤ f v)
    (v : Vertex n) {a b : Label n} (hab : a ≠ b) :
    f (shift v a) + f (shift v b) ≤ ball f v := by
  calc
    _ = ∑ i ∈ ({a, b} : Finset (Label n)), f (shift v i) := by simp [hab]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf _)

private lemma mem_heavy_of_two_excesses {D : Finset (Vertex n)}
    (hD : ∀ v, (centers D v).Nonempty) (hn : 6 ∣ n) {v : Vertex n} {a b : Label n}
    (hab : a ≠ b) (hu : 1 ≤ excess D v) (hw : 1 ≤ excess D (across v a b))
    (ha : shift v a ∉ D) :
    a ∈ heavy D v := by
  have he := two_terms_le_ball (excess D) (excess_nonneg D hD) (shift v a) hab
  rw [shift_twice] at he
  change excess D v + excess D (across v a b) ≤ _ at he
  have hodd := ball_excess_parity D hn (shift v a)
  simp only [ha, if_false] at hodd
  exact (heavy_mem D v a).2 ⟨ha, by omega⟩

private lemma excess_zero_outside {D : Finset (Vertex n)}
    (hD : ∀ v, (centers D v).Nonempty) (hn : 6 ∣ n) {v : Vertex n} {a b : Label n}
    (hab : a ≠ b) (hu : 1 ≤ excess D v) (ha : a ∉ centers D v ∪ heavy D v) :
    excess D (across v a b) = 0 := by
  have hn₀ := excess_nonneg D hD (across v a b)
  by_contra hw
  have hnD : shift v a ∉ D := fun hm => ha (mem_union_left _ ((center_mem D v a).2 hm))
  exact ha (mem_union_right _ (mem_heavy_of_two_excesses hD hn hab hu (by omega) hnD))

/-- For an edge with a code label as one endpoint, all contributing third
labels belong to the union of the code labels and the surfeit labels. -/
private lemma excess_restrict {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {v : Vertex n} {a b : Label n} (ha : a ∈ centers D v)
    (hb : b ∈ centers D v ∪ heavy D v) (hu : 1 ≤ excess D v) :
    excess D (across v a b) =
      (∑ c ∈ centers D v ∪ heavy D v, code D (shift (across v a b) c)) - 1 := by
  rw [excess]
  congr 1
  symm
  refine Finset.sum_subset (subset_univ _) ?_
  intro c _ hc
  have hac : c ≠ a := fun h => hc (h ▸ mem_union_left _ ha)
  have hbc : c ≠ b := fun h => hc (h ▸ hb)
  have hz := excess_zero_outside hD hn hac hu hc
  rw [across_comm] at hz
  have hle := two_terms_le_ball (code D) (code_nonneg D) (across v a c) hbc
  rw [shift_across_right, shift_across_swap] at hle
  have h1 : code D (shift v a) = 1 := by simp [code, (center_mem D v a).1 ha]
  have h0 := code_nonneg D (shift (across v a b) c)
  rw [h1] at hle
  change ball (code D) (across v a c) - 1 = 0 at hz
  omega

private def edgeWeight (D : Finset (Vertex n)) (v : Vertex n) (a b : Label n) : ℤ :=
  if a = b then 0 else excess D (across v a b)

private lemma edgeWeight_self (D : Finset (Vertex n)) (v : Vertex n) (a : Label n) :
    edgeWeight D v a a = 0 := by simp [edgeWeight]

private lemma edgeWeight_comm (D : Finset (Vertex n)) (v : Vertex n) (a b : Label n) :
    edgeWeight D v a b = edgeWeight D v b a := by
  simp only [edgeWeight, across_comm v b a, eq_comm (a := b)]

private lemma sum_edgeWeight_erase (D : Finset (Vertex n)) (v : Vertex n) (a : Label n)
    (s : Finset (Label n)) :
    (∑ b ∈ s, edgeWeight D v a b) = ∑ b ∈ s.erase a, excess D (across v a b) := by
  have h : s.filter (fun b => b ≠ a) = s.erase a := by ext b; simp [and_comm]
  rw [← h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : a = b <;> simp [edgeWeight, hb, eq_comm (a := b)]

private lemma edgeWeight_zero {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {v : Vertex n} (hu : 1 ≤ excess D v) {a b : Label n}
    (ha : a ∉ centers D v ∪ heavy D v) : edgeWeight D v a b = 0 := by
  by_cases hab : a = b
  · simp [edgeWeight, hab]
  · simp [edgeWeight, hab, excess_zero_outside hD hn hab hu ha]

private lemma row_restrict {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {v : Vertex n} (hu : 1 ≤ excess D v) (a : Label n) :
    ball (excess D) (shift v a) =
      excess D v + ∑ b ∈ centers D v ∪ heavy D v, edgeWeight D v a b := by
  rw [ball_split, ← sum_edgeWeight_erase]
  congr 1
  symm
  refine Finset.sum_subset (subset_univ _) ?_
  intro b _ hb
  rw [edgeWeight_comm]
  exact edgeWeight_zero hD hn hu hb

private lemma offdiag_restrict {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {v : Vertex n} (hu : 1 ≤ excess D v) :
    offdiag D v =
      ∑ a ∈ centers D v ∪ heavy D v, ∑ b ∈ centers D v ∪ heavy D v, edgeWeight D v a b := by
  let s := centers D v ∪ heavy D v
  unfold offdiag
  simp_rw [← sum_edgeWeight_erase]
  have hinner (a : Label n) :
      (∑ b ∈ s, edgeWeight D v a b) = ∑ b : Label n, edgeWeight D v a b := by
    refine Finset.sum_subset (subset_univ _) ?_
    intro b _ hb
    rw [edgeWeight_comm]
    exact edgeWeight_zero hD hn hu hb
  simp_rw [← hinner]
  symm
  refine Finset.sum_subset (subset_univ _) ?_
  intro a _ ha
  exact Finset.sum_eq_zero fun b _ => edgeWeight_zero hD hn hu ha

private lemma shift_across_cycle (v : Vertex n) (a b c : Label n) :
    shift (across v b c) a = shift (across v a b) c := by
  unfold across shift
  abel

/-- An excess-one vertex with at most two surfeit neighbors has exactly two.
The second vertex meeting both of those closed neighbors has excess at
least two. The mod-three relation is on the off-diagonal sum and the
mod-two relation is on the row of a surfeit label. -/
private lemma light_charge {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {v : Vertex n} (hv : excess D v = 1) (hH : (heavy D v).card ≤ 2) :
    ∃ c d : Label n, c ≠ d ∧ heavy D v = {c,d} ∧ 2 ≤ excess D (across v c d) := by
  classical
  obtain ⟨a, b, hab, hC⟩ := Finset.card_eq_two.1 (card_centers_of_excess_one hv)
  have haC : a ∈ centers D v := by simp [hC]
  have hbC : b ∈ centers D v := by simp [hC]
  have haD : code D (shift v a) = 1 := by simp [code, (center_mem D v a).1 haC]
  have hbD : code D (shift v b) = 1 := by simp [code, (center_mem D v b).1 hbC]
  have disjoint_code (i) (hi : i ∈ heavy D v) : shift v i ∉ D :=
    ((heavy_mem D v i).1 hi).1
  have label_ne (i) (hi : i ∈ heavy D v) : i ≠ a ∧ i ≠ b := by
    constructor
    · intro h
      rw [h] at hi
      exact disjoint_code a hi ((center_mem D v a).1 haC)
    · intro h
      rw [h] at hi
      exact disjoint_code b hi ((center_mem D v b).1 hbC)
  let s := centers D v ∪ heavy D v
  let E := edgeWeight D v
  have hdiag (i) : E i i = 0 := edgeWeight_self D v i
  have hcomm (i j) : E i j = E j i := edgeWeight_comm D v i j
  have eformula (i j) (hij : i ≠ j) (hi : i ∈ centers D v) (hj : j ∈ s) :
      E i j = (∑ k ∈ s, code D (shift (across v i j) k)) - 1 := by
    simpa only [E, edgeWeight, if_neg hij] using excess_restrict hD hn hi hj (by omega)
  have hdiv : 3 ∣ ∑ i ∈ s, ∑ j ∈ s, E i j := by
    rw [← offdiag_restrict hD hn (by omega : 1 ≤ excess D v)]
    exact offdiag_mod_three D hn v
  rcases (show (heavy D v).card = 0 ∨ (heavy D v).card = 1 ∨
      (heavy D v).card = 2 by omega) with hzero | hone | htwo
  · have hs : s = {a,b} := by simp [s, hC, Finset.card_eq_zero.1 hzero]
    have eab : E a b = 1 := by
      rw [eformula a b hab haC (mem_union_left _ hbC), hs]
      simp [Finset.sum_insert, hab, shift_across_left, shift_across_right, haD, hbD]
    simp [hs, Finset.sum_insert, hab, hdiag, hcomm b a, eab] at hdiv
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hone
    have hcH : c ∈ heavy D v := by simp [hc]
    obtain ⟨hca,hcb⟩ := label_ne c hcH
    have hcD : code D (shift v c) = 0 := by simp [code, disjoint_code c hcH]
    have hs : s = {a,b,c} := by ext i; simp [s, hC, hc]
    let X := code D (shift (across v a b) c)
    have eab : E a b = 1 + X := by
      rw [eformula a b hab haC (mem_union_left _ hbC), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, shift_across_left,
        shift_across_right, haD, hbD, X]
    have eac : E a c = X := by
      rw [eformula a c hca.symm haC (mem_union_right _ hcH), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, shift_across_left,
        shift_across_right, shift_across_swap v a c b, haD, hcD, X]
    have ebc : E b c = X := by
      rw [eformula b c hcb.symm hbC (mem_union_right _ hcH), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, shift_across_left,
        shift_across_right, shift_across_cycle v a b c, hbD, hcD, X]
    simp [hs, Finset.sum_insert, hab, hca.symm, hcb.symm, hdiag,
      hcomm b a, hcomm c a, hcomm c b, eab, eac, ebc] at hdiv
    omega
  · obtain ⟨c,d,hcd,hpair⟩ := Finset.card_eq_two.1 htwo
    have hcH : c ∈ heavy D v := by simp [hpair]
    have hdH : d ∈ heavy D v := by simp [hpair]
    obtain ⟨hca,hcb⟩ := label_ne c hcH
    obtain ⟨hda,hdb⟩ := label_ne d hdH
    have hcD : code D (shift v c) = 0 := by simp [code, disjoint_code c hcH]
    have hdD : code D (shift v d) = 0 := by simp [code, disjoint_code d hdH]
    have hs : s = {a,b,c,d} := by ext i; simp [s, hC, hpair, or_left_comm]
    let X := code D (shift (across v a b) c)
    let Y := code D (shift (across v a b) d)
    let Z := code D (shift (across v a c) d)
    let W := code D (shift (across v b c) d)
    have eab : E a b = 1 + X + Y := by
      rw [eformula a b hab haC (mem_union_left _ hbC), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
        shift_across_left, shift_across_right, haD, hbD, X, Y]
      omega
    have eac : E a c = X + Z := by
      rw [eformula a c hca.symm haC (mem_union_right _ hcH), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
        shift_across_left, shift_across_right, shift_across_swap v a c b, haD, hcD, X, Z]
      omega
    have ead : E a d = Y + Z := by
      rw [eformula a d hda.symm haC (mem_union_right _ hdH), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
        shift_across_left, shift_across_right, shift_across_swap v a d b,
        shift_across_swap v a d c, haD, hdD, Y, Z]
      omega
    have ebc : E b c = X + W := by
      rw [eformula b c hcb.symm hbC (mem_union_right _ hcH), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
        shift_across_left, shift_across_right, shift_across_cycle v a b c, hbD, hcD, X, W]
      omega
    have ebd : E b d = Y + W := by
      rw [eformula b d hdb.symm hbC (mem_union_right _ hdH), hs]
      simp [Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
        shift_across_left, shift_across_right, shift_across_cycle v a b d,
        shift_across_swap v b d c, hbD, hdD, Y, W]
      omega
    -- The off-diagonal sum counts each edge twice. The row at c is even
    -- after removing the contribution of v, which has excess one.
    have hmod := ball_excess_parity D hn (shift v c)
    rw [row_restrict hD hn (by omega : 1 ≤ excess D v), hv] at hmod
    change (1 + ∑ j ∈ s, E c j) % 2 = _ at hmod
    simp [hs, Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
      hdiag, hcomm c a, hcomm c b, eac, ebc, disjoint_code c hcH] at hmod
    simp [hs, Finset.sum_insert, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd,
      hdiag, hcomm b a, hcomm c a, hcomm c b, hcomm d a, hcomm d b, hcomm d c,
      eab, eac, ead, ebc, ebd] at hdiv
    have hZ0 : 0 ≤ Z := code_nonneg _ _
    have hZ1 : Z ≤ 1 := code_le_one _ _
    have hW0 : 0 ≤ W := code_nonneg _ _
    have hW1 : W ≤ 1 := code_le_one _ _
    have ht0 : 0 ≤ E c d := by
      simpa [E, edgeWeight, hcd] using excess_nonneg D hD (across v c d)
    have ht : 2 ≤ E c d := by omega
    exact ⟨c,d,hcd,hpair,by simpa [E, edgeWeight, hcd] using ht⟩

private noncomputable def bad (D : Finset (Vertex n)) : Finset (Vertex n) := by
  classical
  exact univ.filter fun v => excess D v = 1 ∧ (heavy D v).card ≤ 2

private noncomputable def charge (D : Finset (Vertex n)) (v : Vertex n) : Vertex n :=
  v + ∑ a ∈ heavy D v, axis a

private noncomputable def fiber (D : Finset (Vertex n)) (v : Vertex n) : Finset (Vertex n) :=
  (bad D).filter fun u => charge D u = v

private lemma bad_mem (D : Finset (Vertex n)) (v : Vertex n) :
    v ∈ bad D ↔ excess D v = 1 ∧ (heavy D v).card ≤ 2 := by simp [bad]

private lemma pair_charge {D : Finset (Vertex n)} {u : Vertex n} {a b : Label n}
    (hab : a ≠ b) (hp : heavy D u = {a,b}) : charge D u = across u a b := by
  simp [charge, hp, Finset.sum_insert, hab, across, shift, add_assoc]

private lemma charge_data {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {u : Vertex n} (hu : u ∈ bad D) :
    (heavy D u).card = 2 ∧ 2 ≤ excess D (charge D u) := by
  obtain ⟨hu1, hu2⟩ := (bad_mem D u).1 hu
  obtain ⟨a, b, hab, hp, he⟩ := light_charge hD hn hu1 hu2
  exact ⟨by simp [hp, hab], by rwa [pair_charge hab hp]⟩

private lemma pair_of_mem_card_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) {i : α} (hi : i ∈ s) : ∃ j, i ≠ j ∧ s = {i,j} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 hs
  simp only [hs, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨b, hab, hs⟩
  · exact ⟨a, hab.symm, by rw [hs, Finset.pair_comm]⟩

private lemma across_cancel_left (u : Vertex n) (i j k : Label n) :
    across (across u i j) i k = across u j k := by
  rw [across_comm u i j]
  change shift (shift (shift (shift u j) i) i) k = across u j k
  rw [shift_twice]
  rfl

private lemma across_twice (u : Vertex n) (i j : Label n) :
    across (across u i j) i j = u := by rw [across_cancel_left, across_self]

/-- Each charged vertex gives an edge on the non-code labels of the charge
recipient. If two such edges meet, their other endpoints give a code
label at the first vertex, so the incidence degree is at most three. -/
private lemma charge_card {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) (v : Vertex n) :
    2 * (fiber D v).card ≤ 3 * (univ \ centers D v).card := by
  classical
  let F := fiber D v
  let edges := F.image (heavy D)
  let good := (univ : Finset (Label n)) \ centers D v
  have fiber_spec {u} (hu : u ∈ F) : u ∈ bad D ∧ charge D u = v := mem_filter.1 hu
  have edge_card {s} (hs : s ∈ edges) : s.card = 2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
    exact (charge_data hD hn (fiber_spec hu).1).1
  have card_edges : edges.card = F.card := by
    apply Finset.card_image_of_injOn
    intro u hu w hw he
    have h := (fiber_spec hu).2.trans (fiber_spec hw).2.symm
    change u + ∑ a ∈ heavy D u, axis a = w + ∑ a ∈ heavy D w, axis a at h
    rw [he] at h
    exact add_right_cancel h
  have edge_good {s} (hs : s ∈ edges) : s ⊆ good := by
    intro i hi
    have hs₂ := edge_card hs
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
    obtain ⟨j, hij, hp⟩ := pair_of_mem_card_two hs₂ hi
    have hj : j ∈ heavy D u := by simp [hp]
    have he := (pair_charge hij hp).symm.trans (fiber_spec hu).2
    have hshift := shift_across_left u i j
    rw [he] at hshift
    exact mem_sdiff.2 ⟨mem_univ i, fun h =>
      ((heavy_mem D u j).1 hj).1 (hshift ▸ (center_mem D v i).1 h)⟩
  have degree (i : Label n) : ((edges.filter fun s => i ∈ s).card) ≤ 3 := by
    let atI := edges.filter fun s => i ∈ s
    change atI.card ≤ 3
    by_cases hne : atI.Nonempty
    · obtain ⟨s, hs⟩ := hne
      obtain ⟨hsE, hi⟩ := mem_filter.1 hs
      obtain ⟨u, hu, hsu⟩ := mem_image.1 hsE
      obtain ⟨j, hij, hj⟩ := pair_of_mem_card_two (edge_card hsE) hi
      have hp := hsu.trans hj
      let B := insert ({i,j} : Finset (Label n))
        ((centers D u).image fun k => ({i,k} : Finset (Label n)))
      have hsub : atI ⊆ B := by
        intro t ht
        obtain ⟨htE, hit⟩ := mem_filter.1 ht
        obtain ⟨w, hw, htw⟩ := mem_image.1 htE
        obtain ⟨k, hik, hk⟩ := pair_of_mem_card_two (edge_card htE) hit
        by_cases hjk : j = k
        · exact mem_insert.2 (Or.inl (by simpa [hjk] using hk))
        have hpw := htw.trans hk
        have he : w = across u j k := by
          calc
            w = across (across w i k) i k := (across_twice w i k).symm
            _ = across v i k := by rw [← pair_charge hik hpw, (fiber_spec hw).2]
            _ = across (across u i j) i k := by rw [← pair_charge hij hp, (fiber_spec hu).2]
            _ = across u j k := across_cancel_left u i j k
        have hkj : k ≠ j := Ne.symm hjk
        have hkH : k ∉ heavy D u := by simp [hp, hik.symm, hkj]
        have hu1 := (bad_mem D u).1 (fiber_spec hu).1
        have hw1 := (bad_mem D w).1 (fiber_spec hw).1
        have hkD : k ∈ centers D u := by
          by_contra hkC
          have hz := excess_zero_outside hD hn hkj (by omega : 1 ≤ excess D u)
            (by simp [hkC, hkH])
          rw [across_comm, ← he] at hz
          omega
        exact mem_insert.2 (Or.inr (mem_image.2 ⟨k, hkD, hk.symm⟩))
      calc
        atI.card ≤ B.card := card_le_card hsub
        _ ≤ ((centers D u).image fun k => ({i,k} : Finset (Label n))).card + 1 :=
          card_insert_le _ _
        _ ≤ 3 := by
          have hle : ((centers D u).image fun k => ({i,k} : Finset (Label n))).card ≤
              (centers D u).card := card_image_le
          rw [card_centers_of_excess_one ((bad_mem D u).1 (fiber_spec hu).1).1] at hle
          omega
    · simp [Finset.not_nonempty_iff_eq_empty.1 hne]
  have count :
      (∑ s ∈ edges, s.card) = ∑ i ∈ good, (edges.filter fun s => i ∈ s).card := by
    calc
      _ = ∑ s ∈ edges, ∑ i ∈ good, if i ∈ s then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.sum_boole]
        have hfilter : good.filter (fun i => i ∈ s) = s := by
          ext i
          exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨edge_good hs h, h⟩⟩
        simp [hfilter]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, Nat.cast_id]
  change 2 * F.card ≤ 3 * good.card
  calc
    _ = ∑ s ∈ edges, s.card := by
      rw [← card_edges]
      simp [Finset.sum_congr rfl (fun s hs => edge_card hs), mul_comm]
    _ = _ := count
    _ ≤ ∑ _i ∈ good, 3 := Finset.sum_le_sum fun i _ => degree i
    _ = _ := by simp [mul_comm]

private def flipEquiv (a : Label n) : Vertex n ≃ Vertex n where
  toFun v := shift v a
  invFun v := shift v a
  left_inv v := shift_twice v a
  right_inv v := shift_twice v a

private lemma sum_ball_mul (f g : Vertex n → ℤ) :
    (∑ v, g v * ball f v) = ∑ v, f v * ball g v := by
  simp only [ball, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v a => f v * g (shift v a))]
  apply Finset.sum_congr rfl
  intro a _
  apply Fintype.sum_equiv (flipEquiv a)
  intro v
  change g v * f (shift v a) = f (shift v a) * g (shift (shift v a) a)
  rw [shift_twice, mul_comm]

private lemma sum_code (D : Finset (Vertex n)) : (∑ v, code D v) = (D.card : ℤ) := by
  classical
  rw [show (∑ v, code D v) =
      ∑ v : Vertex n, if v ∈ D then (1 : ℤ) else 0 from rfl, Finset.sum_boole]
  simp

private lemma total_excess (D : Finset (Vertex n)) :
    (∑ v, excess D v) = ((n : ℤ) + 1) * D.card - (2 : ℤ)^n := by
  simp only [excess, Finset.sum_sub_distrib]
  have hex := sum_ball_mul (code D) (fun _ => 1)
  simp only [one_mul, ball_const, mul_one, ← Finset.sum_mul, sum_code, mul_comm (D.card : ℤ)] at hex
  rw [hex]
  simp [Nat.cast_pow]

private lemma card_noncode (D : Finset (Vertex n)) (v : Vertex n) :
    (((univ : Finset (Label n)) \ centers D v).card : ℤ) = (n : ℤ) - excess D v := by
  have h := Finset.card_sdiff_add_card_eq_card (subset_univ (centers D v))
  have hn : (univ : Finset (Label n)).card = n + 1 := by simp
  rw [hn] at h
  rw [excess, ball_code]
  omega

private lemma heavy_card_of_excess_ge_two {D : Finset (Vertex n)}
    (hD : ∀ v, (centers D v).Nonempty) (hn : 6 ∣ n) {v : Vertex n}
    (hv : 2 ≤ excess D v) : ((heavy D v).card : ℤ) = (n : ℤ) - excess D v := by
  have he : heavy D v = univ \ centers D v := by
    ext a
    rw [heavy_mem, mem_sdiff, center_mem]
    simp only [mem_univ, true_and]
    constructor
    · exact And.left
    · intro ha
      refine ⟨ha, ?_⟩
      have hodd := ball_excess_parity D hn (shift v a)
      simp only [ha, if_false] at hodd
      have hsum : 0 ≤ ∑ b ∈ univ.erase a, excess D (across v a b) :=
        Finset.sum_nonneg fun b _ => excess_nonneg D hD (across v a b)
      rw [ball_split] at hodd ⊢
      omega
  rw [he, card_noncode]

private lemma sum_fibers (D : Finset (Vertex n)) :
    (∑ v, ((fiber D v).card : ℤ)) = ((bad D).card : ℤ) := by
  classical
  exact_mod_cast
    (Finset.card_eq_sum_card_fiberwise (f := charge D) (s := bad D) (t := univ)
      (fun _ _ => mem_univ _)).symm

private noncomputable def active (D : Finset (Vertex n)) (v : Vertex n) : ℤ := by
  classical
  exact if surfeit D v then 1 else 0

private lemma ball_active (D : Finset (Vertex n)) (v : Vertex n) :
    ball (active D) v = ((heavy D v).card : ℤ) := by
  classical
  simp [ball, active, heavy]

private def surplus (D : Finset (Vertex n)) : ℤ :=
  ∑ v, (1 - code D v) * (ball (excess D) v - 1)

private lemma active_le_surplus {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) (v : Vertex n) :
    2 * (active D v * ball (excess D) v) ≤
      3 * ((1 - code D v) * (ball (excess D) v - 1)) := by
  classical
  have h := ball_excess_parity D hn v
  have hnonneg : 0 ≤ ball (excess D) v :=
    Finset.sum_nonneg fun a _ => excess_nonneg D hD (shift v a)
  by_cases hd : v ∈ D
  · simp [active, surfeit, code, hd]
  · simp only [active, surfeit, hd, not_false_eq_true, true_and, code, if_false,
      sub_zero, one_mul] at *
    split <;> omega

private lemma load_le_surplus {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) :
    2 * (∑ v, excess D v * ((heavy D v).card : ℤ)) ≤ 3 * surplus D := by
  simp_rw [← ball_active, ← sum_ball_mul (excess D) (active D)]
  rw [surplus, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => active_le_surplus hD hn v

private lemma surplus_identity (D : Finset (Vertex n)) :
    surplus D + (∑ v, excess D v * (excess D v - 1)) =
      ((n : ℤ) - 1) * (∑ v, excess D v) - (2 : ℤ)^n + D.card := by
  let g : Vertex n → ℤ := fun v => 1 - code D v
  have hg : (∑ v, g v) = (2 : ℤ)^n - D.card := by
    simp [g, Finset.sum_sub_distrib, sum_code, Nat.cast_pow]
  have hb (v : Vertex n) : ball g v = (n : ℤ) - excess D v := by
    dsimp [g]
    rw [ball_sub, ball_const, excess]
    ring
  have hζ : surplus D = (∑ v, excess D v * ((n : ℤ) - excess D v)) -
      ((2 : ℤ)^n - D.card) := by
    change (∑ v, g v * (ball (excess D) v - 1)) = _
    calc
      _ = (∑ v, g v * ball (excess D) v) - ∑ v, g v := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = _ := by rw [sum_ball_mul, hg]; simp only [hb]
  rw [hζ, sub_add_eq_add_sub, ← Finset.sum_add_distrib, Finset.mul_sum]
  have he (v : Vertex n) :
      excess D v * ((n : ℤ) - excess D v) + excess D v * (excess D v - 1) =
        ((n : ℤ) - 1) * excess D v := by ring
  simp_rw [he]
  ring

private lemma charge_zero {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {v : Vertex n} (hv : excess D v < 2) :
    (fiber D v).card = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 ?_)
  intro u hu
  obtain ⟨hbad, he⟩ := mem_filter.1 hu
  have hlarge := (charge_data hD hn hbad).2
  rw [he] at hlarge
  omega

/-- The charging inequality. The coefficient five also works in dimension
six, where integrality of the code size gives the claimed bound. -/
private lemma charge_inequality {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {k : ℤ} (hk : k ≤ 6) (hnk : 2*k ≤ (n : ℤ) + 4) :
    k * (∑ v, excess D v) ≤
      2 * (∑ v, excess D v * ((heavy D v).card : ℤ)) +
        3 * (∑ v, excess D v * (excess D v - 1)) := by
  classical
  have pointwise (v : Vertex n) :
      k * excess D v ≤
        2 * (excess D v * ((heavy D v).card : ℤ)) +
        3 * (excess D v * (excess D v - 1)) + 2 * code (bad D) v -
        2 * ((fiber D v).card : ℤ) := by
    let e := excess D v
    have he0 : 0 ≤ e := excess_nonneg D hD v
    by_cases hlight : e < 2
    · rw [charge_zero hD hn hlight]
      rcases (show e = 0 ∨ e = 1 by omega) with h0 | h1
      · change e = 0 at h0
        change k * e ≤ 2 * (e * _) + 3 * (e * (e - 1)) + 2 * code (bad D) v - _
        simp [h0, code_nonneg]
      · change k * e ≤ 2 * (e * _) + 3 * (e * (e - 1)) + 2 * code (bad D) v - _
        rw [h1]
        simp only [one_mul, sub_self, mul_zero, add_zero, Nat.cast_zero, sub_zero]
        by_cases hv : v ∈ bad D
        · have hh := (charge_data hD hn hv).1
          simp [code, hv, hh, hk]
        · have hh : 3 ≤ (heavy D v).card := by
            by_contra h
            exact hv ((bad_mem D v).2 ⟨h1, by omega⟩)
          simp only [code, hv, if_false, mul_zero, add_zero]
          omega
    · have he2 : 2 ≤ excess D v := by omega
      have hcard := charge_card hD hn v
      have hcard' : 2 * ((fiber D v).card : ℤ) ≤
          3 * (((univ : Finset (Label n)) \ centers D v).card : ℤ) := by exact_mod_cast hcard
      rw [card_noncode] at hcard'
      have hb : v ∉ bad D := fun h => by
        have h' := (bad_mem D v).1 h
        omega
      rw [heavy_card_of_excess_ge_two hD hn he2, code, if_neg hb]
      have he2' : 0 ≤ e - 2 := by omega
      have hc : 0 ≤ e + 2 + 2 * (n : ℤ) - k := by omega
      change k * e ≤ 2 * (e * ((n : ℤ) - e)) + 3 * (e * (e - 1)) + 2 * 0 - _
      calc
        k * e ≤ k * e + ((e - 2) * (e + 2 + 2 * (n : ℤ) - k) + ((n : ℤ) + 4 - 2*k)) := by
          have hprod := mul_nonneg he2' hc
          linarith
        _ = 2 * (e * ((n : ℤ) - e)) + 3 * (e * (e - 1)) - 3 * ((n : ℤ) - e) := by ring
        _ ≤ _ := by change 2 * ((fiber D v).card : ℤ) ≤ 3 * ((n : ℤ) - e) at hcard'; linarith
  calc
    _ = ∑ v, k * excess D v := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun v _ => pointwise v
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fibers,
        sum_code, add_sub_cancel_right]

-- The charged incidences and the surplus estimate count the same
-- neighborhoods in opposite orders.
private lemma linear_bound {D : Finset (Vertex n)} (hD : ∀ v, (centers D v).Nonempty)
    (hn : 6 ∣ n) {k : ℤ} (hk : k ≤ 6) (hnk : 2*k ≤ (n : ℤ) + 4) :
    k * (((n : ℤ) + 1) * D.card - (2 : ℤ)^n) ≤
      3 * (((n : ℤ)^2) * D.card - (n : ℤ) * (2 : ℤ)^n) := by
  have h := charge_inequality hD hn hk hnk
  have hm := load_le_surplus hD hn
  have hζ := surplus_identity D
  have hδ := total_excess D
  rw [hδ] at h hζ
  calc
    _ ≤ 3 * (surplus D + (∑ v, excess D v * (excess D v - 1))) := by linarith
    _ = _ := by rw [hζ]; ring

private lemma bound_for_code {D : Finset (Vertex n)}
    (hD : ∀ v, (centers D v).Nonempty) (hn : 6 ∣ n) (hp : 0 < n) :
    ((n : ℝ) - 2) * 2 ^ n / ((n : ℝ)^2 - 2 * n - 2) ≤ (D.card : ℝ) := by
  have hn₀ : 6 ≤ n := by omega
  have hnℝ : (6 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hpos : 0 < (n : ℝ)^2 - 2 * n - 2 := by nlinarith [sq_nonneg ((n : ℝ) - 6)]
  apply (div_le_iff₀ hpos).2
  have h : ((n : ℤ) - 2) * 2 ^ n ≤ (D.card : ℤ) * ((n : ℤ)^2 - 2 * n - 2) := by
    by_cases h6 : n = 6
    · have hb := linear_bound hD hn (k := 5) (by norm_num) (by omega)
      subst n
      norm_num at hb ⊢
      omega
    · have hb := linear_bound hD hn (k := 6) (by norm_num) (by omega)
      nlinarith only [hb]
  exact_mod_cast h

private lemma bound_for_dominating {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (hn : 6 ∣ n) (hp : 0 < n) :
    ((n : ℝ) - 2) * 2 ^ n / ((n : ℝ)^2 - 2 * n - 2) ≤ (S.card : ℝ) := by
  let D := S.map (vertices n).toEmbedding
  have hD (v : Vertex n) : (centers D v).Nonempty := by
    let u := (vertices n).symm v
    have huv : vertices n u = v := (vertices n).apply_symm_apply v
    rcases hS u with hm | ⟨i, hi⟩
    · refine ⟨none, (center_mem D v none).2 ?_⟩
      rw [shift_none, ← huv]
      exact Finset.mem_map.2 ⟨u, hm, rfl⟩
    · refine ⟨some i, (center_mem D v (some i)).2 ?_⟩
      rw [← huv, ← vertices_update]
      exact Finset.mem_map.2 ⟨_, hi, rfl⟩
  simpa [D] using bound_for_code hD hn hp

end OMA.HypercubeDomination

open OMA.S_arxiv_2203_16901 OMA.HypercubeDomination in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_16901.main := by
  intro n hn hdiv
  have hnonempty : {k : ℕ | ∃ S : Finset (Fin n → Bool), S.card = k ∧ IsDominating n S}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, rfl, fun v => Or.inl (Finset.mem_univ v)⟩
  obtain ⟨S, hs, hdom⟩ := Nat.sInf_mem hnonempty
  change S.card = domNum n at hs
  rw [← hs]
  exact bound_for_dominating hdom hdiv hn
