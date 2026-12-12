import OMAReductions.R_Green31_green_31_variants_abelian_R2

-- Reduction Green31.green_31.variants.abelian.R2.H2.R1 of step Green31.green_31.variants.abelian.R2.H2
-- Credit: @wtho704

/-!
# Sidon sets from length-two Witt coordinates

For p = 2, 3, 5 construct coordinates q,s on (ℤ/p²)^d over the field K
of size p^d. The first is additive and surjective. The second has defect xy,
xy(x+y), or xy(x+y)((x+y)²-xy) respectively. Here x,y are first coordinates.
Adding a multiple of p prescribes s because s(pv) is the Frobenius of q(v).

For p = 2, 3 take the section s = 0. For odd p retain one element in each
negation orbit to handle zero sums. For p = 5 use the section s(x) = z x³.
If a+b = c+d ≠ 0 and the pair products differ, collisions force
  a² + b² + c² + d² + 6z = 0.
Keep the largest fiber of x ↦ f(x²), where f is a nonzero coordinate
functional. Choose z with f(z) different from that value. Applying f now
rules out the displayed equation since 4 = -1 and 6 = 1 in characteristic 5.

This gives strong Sidon sets of size at least 2^d, (3^d+1)/2, ceil(5^d/10),
respectively. We also handle mixed groups (ℤ/9)^m × (ℤ/3)^(2mn).
For K ⊂ L of sizes 3^m and 3^(m+mn), let P : L → K be a K-linear
retraction. Keep Witt coordinates projected onto K, and keep a, a² modulo K.
One nonzero representative per negation orbit of P(a) ensures P(a+b) ≠ 0.
For a collision, w = ab-cd lies in K by the squares, and w P(a+b) = 0
by the projected carry. Thus w = 0. We obtain ((3^m-1)/2) 3^(mn) elements.
For (ℤ/25)^m × (ℤ/5)^(2mn), use the cubic section again. Record a and a³
modulo K, so that (ab-cd)(a+b) lies in K. The other factor in the projected
collision identity is excluded by a fiber of a prime-field functional on P(a²).
This gives ceil(5^(m+mn)/10) elements. All cases lift through subquotients.
For limits of the method see regular_iff and cubic_section_limit.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R2_H2_R1

/-- The length-two carry on one cyclic factor for p = 2, 3, 5. -/
private lemma single_carry {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    {K : Type} [Field K] [Algebra (ZMod p) K] (z : K) :
    let r := ZMod.castHom (dvd_mul_right p p) (ZMod p)
    let q := fun x : ZMod (p*p) => algebraMap (ZMod p) K (r x) * z
    ∃ s : ZMod (p*p) → K, ∀ x y, s (x+y) = s x + s y -
        q x * q y * (if p = 2 then 1 else if p = 3 then q x + q y else
          (q x + q y) * ((q x + q y)^2 - q x * q y)) := by
  rcases hp with rfl | rfl | rfl
  · let h := fun x : ZMod (2*2) => ((x.val / 2 : ℕ) : ZMod 2)
    let r := ZMod.castHom (dvd_mul_right 2 2) (ZMod 2)
    have hc : ∀ x y, h (x+y) = h x + h y - r x * r y := by
      unfold h r
      decide +kernel
    refine ⟨fun x => algebraMap (ZMod 2) K (h x) * z^2, ?_⟩
    intro x y
    simp only [hc, map_sub, map_add, map_mul, if_true, r]
    ring
  · let h := fun x : ZMod (3*3) => (((x.val + 1) / 3 : ℕ) : ZMod 3)
    let r := ZMod.castHom (dvd_mul_right 3 3) (ZMod 3)
    have hc : ∀ x y, h (x+y) = h x + h y - r x * r y * (r x + r y) := by
      unfold h r
      decide +kernel
    refine ⟨fun x => algebraMap (ZMod 3) K (h x) * z^3, ?_⟩
    intro x y
    simp only [hc, map_sub, map_add, map_mul, show (3 : ℕ) ≠ 2 by decide, if_false, if_true, r]
    ring
  · let h := fun x : ZMod (5*5) => ((x.val / 5 +
        (if x.val % 5 = 2 then 4 else if x.val % 5 = 3 then 2 else
        if x.val % 5 = 4 then 1 else 0) : ℕ) : ZMod 5)
    let r := ZMod.castHom (dvd_mul_right 5 5) (ZMod 5)
    have hc : ∀ x y, h (x+y) = h x + h y - r x * r y *
        ((r x + r y)*((r x + r y)^2 - r x*r y)) := by
      unfold h r
      decide +kernel
    refine ⟨fun x => algebraMap (ZMod 5) K (h x) * z^5, ?_⟩
    intro x y
    simp only [hc, map_sub, map_add, map_mul, map_pow, show (5:ℕ) ≠ 2 by decide,
      show (5:ℕ) ≠ 3 by decide, if_false, r]
    ring

/-- The cross term for joining partial sums is the same carry. -/
private lemma join_carries {K V : Type} [Field K] [AddCommGroup V] (p : ℕ)
    (q : V →+ K) (q' : V →+ K) (s s' : V → K)
    (hs : ∀ x y, s (x+y) = s x + s y -
        q x * q y * (if p = 2 then 1 else if p = 3 then q x + q y else
          (q x + q y) * ((q x + q y)^2 - q x * q y)))
    (hs' : ∀ x y, s' (x+y) = s' x + s' y -
        q' x * q' y * (if p = 2 then 1 else if p = 3 then q' x + q' y else
          (q' x + q' y) * ((q' x + q' y)^2 - q' x * q' y))) :
    ∃ t : V → K, ∀ x y, t (x+y) = t x + t y -
        (q+q') x * (q+q') y * (if p = 2 then 1 else if p = 3 then (q+q') x + (q+q') y else
          ((q+q') x + (q+q') y) * (((q+q') x + (q+q') y)^2 - (q+q') x * (q+q') y)) := by
  refine ⟨fun x => s x + s' x - q x * q' x * (if p = 2 then 1 else if p = 3 then q x + q' x else
          (q x + q' x) * ((q x + q' x)^2 - q x * q' x)), ?_⟩
  intro x y
  simp only [hs, hs', map_add, AddMonoidHom.add_apply]
  split_ifs <;> ring

/-- First and second Witt coordinates on a power of the cyclic group of order p². -/
private lemma coordinates {p d : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3 ∨ p = 5)
    {K : Type} [Field K] [Algebra (ZMod p) K] (b : Module.Basis (Fin d) (ZMod p) K) :
    ∃ (q : (Fin d → ZMod (p*p)) →+ K) (s : (Fin d → ZMod (p*p)) → K),
      Function.Surjective q ∧ ∀ x y, s (x+y) = s x + s y -
        q x * q y * (if p = 2 then 1 else if p = 3 then q x + q y else
          (q x + q y) * ((q x + q y)^2 - q x * q y)) := by
  let V := Fin d → ZMod (p*p)
  let r := ZMod.castHom (dvd_mul_right p p) (ZMod p)
  let f (i : Fin d) : V →+ K :=
    { toFun := fun x => algebraMap (ZMod p) K (r (x i)) * b i
      map_zero' := by simp [V]
      map_add' := by intros; simp [V, add_mul] }
  have partialSum (I : Finset (Fin d)) :
      ∃ s : V → K, ∀ x y, s (x+y) = s x + s y -
        (∑ i ∈ I, f i) x * (∑ i ∈ I, f i) y *
          (if p = 2 then 1 else if p = 3 then (∑ i ∈ I, f i) x + (∑ i ∈ I, f i) y else
          ((∑ i ∈ I, f i) x + (∑ i ∈ I, f i) y) * (((∑ i ∈ I, f i) x + (∑ i ∈ I, f i) y)^2 - (∑ i ∈ I, f i) x * (∑ i ∈ I, f i) y)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := single_carry hp (b i)
      exact join_carries p (f i) _ (fun x => t (x i)) s (fun x y => ht (x i) (y i)) hs
  obtain ⟨s, hs⟩ := partialSum Finset.univ
  refine ⟨∑ i, f i, s, ?_, hs⟩
  intro z
  choose x hx using fun i => ZMod.castHom_surjective (dvd_mul_right p p) (b.repr z i)
  refine ⟨x, ?_⟩
  rw [AddMonoidHom.finsetSum_apply]
  simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, r, hx, Algebra.smul_def] using b.sum_repr z

/-- Multiplication by the prime recovers Frobenius in the second coordinate. -/
private lemma witt_multiple {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3 ∨ p = 5)
    {V K : Type} [AddCommGroup V] [Field K] [CharP K p]
    (q : V →+ K) (s : V → K)
    (hs : ∀ x y, s (x+y) = s x + s y -
        q x * q y * (if p = 2 then 1 else if p = 3 then q x + q y else
          (q x + q y) * ((q x + q y)^2 - q x * q y))) :
    ∀ v : V, q (p • v) = 0 ∧ s (p • v) = q v ^ p := by
  intro v
  constructor
  · rw [map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · rcases hp with rfl | rfl | rfl
    · have e : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
      rw [two_smul, hs, if_pos rfl]
      linear_combination (s v - q v ^ 2) * e
    · have e : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
      rw [show (3 : ℕ) • v = v + v + v by abel, hs, hs, map_add]
      simp only [show (3 : ℕ) ≠ 2 by decide, if_false, if_true]
      linear_combination (s v - 3 * q v ^ 3) * e
    · have e : (5 : K) = 0 := by simpa using CharP.cast_eq_zero K 5
      rw [show (5 : ℕ) • v = v+v+v+v+v by abel]
      simp only [hs, map_add, show (5:ℕ) ≠ 2 by decide, show (5:ℕ) ≠ 3 by decide, if_false]
      linear_combination (s v - 125 * q v ^ 5) * e

/-- Move in the kernel of the first coordinate to prescribe the second one. -/
private lemma take_section {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3 ∨ p = 5)
    {V K : Type} [AddCommGroup V] [Field K] [Finite K] [CharP K p]
    (q : V →+ K) (s : V → K) (hq : Function.Surjective q) (g : K → K)
    (hs : ∀ x y, s (x+y) = s x + s y -
        q x * q y * (if p = 2 then 1 else if p = 3 then q x + q y else
          (q x + q y) * ((q x + q y)^2 - q x * q y))) :
    ∃ t : K → V, ∀ x, q (t x) = x ∧ s (t x) = g x := by
  have step := witt_multiple hp q s hs
  have choose_one (x : K) : ∃ v, q v = x ∧ s v = g x := by
    obtain ⟨u, hu⟩ := hq x
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective (frobenius_inj K p) (g x - s u)
    rw [frobenius_def] at ha
    obtain ⟨v, hv⟩ := hq a
    exact ⟨u + p • v, by rw [map_add, hu, (step v).1, add_zero],
      by rw [hs, (step v).1, (step v).2, hv, ha, mul_zero, zero_mul, sub_zero]; abel⟩
  exact Classical.axiomOfChoice choose_one

/-- Take all elements in characteristic two, and one per negation orbit in
odd characteristic. The extra copy of zero in the count gives the rounding. -/
private lemma representatives (K : Type) [Field K] [Fintype K] (p : ℕ) :
    ∃ A : Finset K,
      (if p = 2 then Fintype.card K else (Fintype.card K + 1) / 2) ≤ A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, p ≠ 2 → a + b = 0 → a = b := by
  classical
  by_cases h : p = 2
  · exact ⟨Finset.univ, by simp [h], by simp [h]⟩
  let f := Fintype.equivFin K
  let A := Finset.univ.filter fun x : K => f x ≤ f (-x)
  have hu : A ∪ A.image Neg.neg = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_image]
    rcases le_total (f x) (f (-x)) with hx | hx
    · exact .inl (by simp [A, hx])
    · exact .inr ⟨-x, by simp [A, hx], neg_neg x⟩
  refine ⟨A, ?_, ?_⟩
  · rw [if_neg h]
    have he := Finset.card_union_le A (A.image Neg.neg)
    rw [hu, Finset.card_univ] at he
    have hi : (A.image Neg.neg).card ≤ A.card := Finset.card_image_le
    omega
  intro a ha b hb _ hab
  have h₁ := (Finset.mem_filter.mp ha).2
  have h₂ := (Finset.mem_filter.mp hb).2
  rw [show -a = b by linear_combination -hab] at h₁
  rw [show -b = a by linear_combination -hab] at h₂
  exact f.injective (le_antisymm h₁ h₂)

private lemma five_sum : ∀ x y : ZMod 5, x+x+x+x+(6:ℕ) • y = 0 → y = x := by decide +kernel

/-- A fiber on which a prescribed additive functional excludes the exceptional root. -/
private lemma square_fiber {K : Type} [Field K] [Fintype K]
    (f : K →+ ZMod 5) (v : K) (hf : f v = 1) :
    ∃ (A : Finset K) (z : K), (Fintype.card K + 9) / 10 ≤ A.card ∧
      (∀ a ∈ A, ∀ b ∈ A, a + b = 0 → a = b) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, f (a^2 + b^2 + c^2 + d^2 + 6*z) ≠ 0) := by
  classical
  obtain ⟨A,hsize,hneg⟩ := representatives K 5
  have hp : 0 < Fintype.card K := Fintype.card_pos
  norm_num at hsize
  have hc : (Finset.univ : Finset (ZMod 5)).card * ((A.card-1)/5) < A.card := by
    rw [Finset.card_univ,ZMod.card]
    omega
  obtain ⟨r,_,hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := A) (f := fun a => f (a^2)) (fun _ _ => Finset.mem_univ _) hc
  let z := if r = 0 then v else 0
  have hz : f z ≠ r := by
    unfold z
    split
    · rename_i he
      rw [hf,he]
      decide +kernel
    · rename_i he
      rw [map_zero]
      exact Ne.symm he
  refine ⟨A.filter (fun a => f (a^2) = r),z,?_,?_,?_⟩
  · omega
  · exact fun x hx y hy => hneg x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (by decide)
  intro a ha b hb c hc d hd h
  rw [show 6*z = (6:ℕ) • z by simp [nsmul_eq_mul]] at h
  simp only [map_add, map_nsmul, (Finset.mem_filter.mp ha).2,
    (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hd).2] at h
  exact hz (five_sum r (f z) h)

/-- On the largest of five classes of squares, a cubic shift can avoid
the exceptional equation from the degree-five carry. -/
private lemma choose_fiber {K : Type} [Field K] [Fintype K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hd : d ≠ 0) (b : Module.Basis (Fin d) (ZMod p) K) :
    ∃ (A : Finset K) (z : K),
      (if p = 2 then Fintype.card K else if p = 5 then (Fintype.card K + 9) / 10
       else (Fintype.card K + 1) / 2) ≤ A.card ∧
      (∀ a ∈ A, ∀ b ∈ A, p ≠ 2 → a + b = 0 → a = b) ∧ (p ≠ 5 → z = 0) ∧
      (p = 5 → ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a^2 + b^2 + c^2 + d^2 + 6*z ≠ 0) := by
  classical
  obtain ⟨A,hsize,hneg⟩ := representatives K p
  by_cases h5 : p = 5
  case neg => exact ⟨A,0,by simpa only [if_neg h5] using hsize,hneg,fun _ => rfl,fun h => (h5 h).elim⟩
  subst p
  let i : Fin d := ⟨0,Nat.pos_of_ne_zero hd⟩
  let f := b.coord i
  have hf : f (b i) = 1 := by simp [f, Module.Basis.coord_apply]
  obtain ⟨B,z,hsize',hneg',hsq⟩ := square_fiber f.toAddMonoidHom (b i) hf
  refine ⟨B,z,by simpa using hsize',fun a ha b hb _ => hneg' a ha b hb,
    fun h => (h rfl).elim,?_⟩
  intro _ a ha b hb c hc d hd he
  exact hsq a ha b hb c hc d hd (by rw [he,map_zero])

/-- The extra root of the quadratic in the pair product would force
the sum of the four squares to be -6z. -/
private lemma fifth_product {K : Type} [Field K] (a b c d z : K)
    (hadd : a+b = c+d) (hne : a+b ≠ 0) (hsq : a^2+b^2+c^2+d^2+6*z ≠ 0)
    (h : z*a^3 + z*b^3 - a*b*((a+b)*((a+b)^2-a*b)) =
      z*c^3 + z*d^3 - c*d*((c+d)*((c+d)^2-c*d))) :
    a*b = c*d := by
  have hd : d = a+b-c := by linear_combination -hadd
  subst d
  have he : (a*b - c*(a+b-c)) * (a+b) *
      (a*b + c*(a+b-c) - (a+b)^2 - 3*z) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with h₁|h₂
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hne)
  exact (hsq (by linear_combination -2*h₂)).elim

/-- Equality of lifted pair sums gives equality of sums and of carries.
Outside the exceptional zero sum, this also recovers the product. -/
private lemma section_sidon {V K : Type} [AddCommGroup V] [Field K] (p : ℕ)
    (q : V →+ K) (s : V → K)
    (hs : ∀ x y, s (x+y) = s x + s y -
        q x * q y * (if p = 2 then 1 else if p = 3 then q x + q y else
          (q x + q y) * ((q x + q y)^2 - q x * q y)))
    (z₀ : K) (t : K → V) (ht : ∀ x, q (t x) = x ∧ s (t x) = z₀*x^3)
    (A : Finset K) (hA : ∀ a ∈ A, ∀ b ∈ A, p ≠ 2 → a + b = 0 → a = b)
    (hp : p = 2 ∨ p = 3 ∨ p = 5) (hz₀ : p ≠ 5 → z₀ = 0)
    (hsq : p = 5 → ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a^2+b^2+c^2+d^2+6*z₀ ≠ 0)
    (hchar : p ≠ 2 → (2 : K) ≠ 0)
    [DecidableEq V] : IsSidon (A.image t : Set V) := by
  intro x hx z hz y hy w hw h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
  have ht₁ := fun x => (ht x).1
  have ht₂ := fun x => (ht x).2
  have hadd : a + b = c + d := by simpa only [map_add, ht₁] using congrArg q h
  have he := congrArg s h
  simp only [hs, ht₁, ht₂] at he
  by_cases hu : (if p = 2 then 1 else a+b) = 0
  · split at hu
    · exact absurd hu one_ne_zero
    · rename_i hp
      have hab := hA a ha b hb hp hu
      have hcd := hA c hc d hd hp (hadd.symm.trans hu)
      have hac : a = c := mul_left_cancel₀ (hchar hp)
        (show (2 : K) * a = 2 * c by linear_combination hadd + hab - hcd)
      exact Or.inl ⟨congrArg t hac, congrArg t (hab.symm.trans (hac.trans hcd))⟩
  have hmul : a*b = c*d := by
    by_cases h5 : p = 5
    · have hp₂ : p ≠ 2 := by omega
      have hp₃ : p ≠ 3 := by omega
      rw [if_neg hp₂] at hu
      apply fifth_product a b c d z₀ hadd hu (hsq h5 a ha b hb c hc d hd)
      simpa only [if_neg hp₂,if_neg hp₃] using he
    apply mul_right_cancel₀ hu
    have hz := hz₀ h5
    rcases hp with rfl|rfl|rfl
    · simpa only [hz,zero_mul,add_zero,zero_sub,neg_inj,if_true] using he
    · simpa only [hz,zero_mul,add_zero,zero_sub,neg_inj,← hadd,
        show (3:ℕ) ≠ 2 by decide,if_false,if_true] using he
    · exact (h5 rfl).elim
  have hz : (a-c)*(a-d) = 0 := by linear_combination a * hadd - hmul
  rcases mul_eq_zero.mp hz with hl | hr
  · have heq := sub_eq_zero.mp hl
    exact Or.inl ⟨congrArg t heq, congrArg t (show b = d by linear_combination hadd - heq)⟩
  · have heq := sub_eq_zero.mp hr
    exact Or.inr ⟨congrArg t heq, congrArg t (show b = c by linear_combination hadd - heq)⟩

/-- A strong Sidon set of size at least 2^d in (ℤ/4)^d, (3^d+1)/2 in (ℤ/9)^d,
or ceil(5^d/10) in (ℤ/25)^d. -/
def H1 : Prop :=
  ∀ p d : ℕ, p = 2 ∨ p = 3 ∨ p = 5 →
    ∃ S : Finset (Fin d → ZMod (p*p)), IsSidon (S : Set (Fin d → ZMod (p*p))) ∧
      (if p = 2 then p^d else if p = 5 then (p^d + 9) / 10 else (p^d + 1) / 2) ≤ S.card

theorem homocyclic_sidon : H1 := by
  classical
  intro p d hp
  by_cases hd : d = 0
  · refine ⟨{0}, ?_, by simp [hd]⟩
    intro a ha b hb c hc e he _
    simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb hc he
    exact Or.inl ⟨ha.trans hb.symm, hc.trans he.symm⟩
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl | rfl <;> decide⟩
  let K := GaloisField p d
  let _ : Fintype K := Fintype.ofFinite K
  have hk : Fintype.card K = p^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p d hd
  let b := Module.finBasisOfFinrankEq (ZMod p) K (GaloisField.finrank p hd)
  obtain ⟨q, s, hq, hs⟩ := coordinates hp b
  obtain ⟨A,z,hsize,hA,hz₀,hsq⟩ := choose_fiber hd b
  obtain ⟨t, ht⟩ := take_section hp q s hq (fun x => z*x^3) hs
  have hi : Function.Injective t := fun x y h =>
    (ht x).1.symm.trans ((congrArg q h).trans (ht y).1)
  have hchar : p ≠ 2 → (2 : K) ≠ 0 := by
    intro h
    have hz := CharP.cast_eq_zero K p
    intro he
    rcases hp.resolve_left h with h₃|h₅
    · replace hz := (congrArg (fun n : ℕ => (n : K)) h₃.symm).trans hz
      norm_num at hz
      exact one_ne_zero (show (1 : K) = 0 by linear_combination hz - he)
    · replace hz := (congrArg (fun n : ℕ => (n : K)) h₅.symm).trans hz
      norm_num at hz
      exact one_ne_zero (show (1 : K) = 0 by linear_combination hz - 2*he)
  refine ⟨A.image t, section_sidon p q s hs z t ht A hA hp hz₀ hsq hchar, ?_⟩
  rw [Finset.card_image_of_injective _ hi]
  rwa [hk] at hsize

/-- Lift a Sidon set in a quotient of a subgroup, keeping one representative per coset. -/
theorem lift_sidon {G V : Type} [AddCommGroup G] [AddCommGroup V]
    (U : AddSubgroup G) (f : U →+ V) (hf : Function.Surjective f)
    (S : Finset V) (hS : IsSidon (S : Set V)) :
    ∃ T : Finset G, IsSidon (T : Set G) ∧ T.card = S.card := by
  classical
  choose e he using hf
  let g := fun x => (e x : G)
  have hi : Function.Injective g := by
    intro x y h
    have h' : e x = e y := Subtype.ext h
    exact (he x).symm.trans ((congrArg f h').trans (he y))
  refine ⟨S.image g, ?_, Finset.card_image_of_injective S hi⟩
  intro a ha c hc b hb d hd h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
  have h' : e x + e y = e z + e w := Subtype.ext h
  have hsum : x + y = z + w := by simpa only [map_add, he] using congrArg f h'
  rcases hS x hx z hz y hy w hw hsum with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨congrArg g h₁, congrArg g h₂⟩
  · exact Or.inr ⟨congrArg g h₁, congrArg g h₂⟩

private lemma digit_kernel {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    ∀ x : ZMod (p*p), p • x = 0 → ZMod.castHom (dvd_mul_right p p) (ZMod p) x = 0 := by
  rcases hp with rfl|rfl|rfl <;> decide +kernel

/-- Every elementary character on a free module over ℤ/p² can be lifted one digit. -/
private lemma lift_characters {p d m : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3 ∨ p = 5) {K : Type} [Field K] [Algebra (ZMod p) K]
    (b : Module.Basis (Fin m) (ZMod p) K)
    (h : (Fin d → ZMod (p*p)) →+ K) :
    ∃ f : (Fin d → ZMod (p*p)) →+ (Fin m → ZMod (p*p)),
      ∀ v, p • f v = 0 → h v = 0 := by
  classical
  let r := ZMod.castHom (dvd_mul_right p p) (ZMod p)
  let e := Pi.basisFun (ZMod (p*p)) (Fin d)
  choose y hy using fun (i : Fin d) (j : Fin m) =>
    ZMod.castHom_surjective (dvd_mul_right p p) (b.equivFun (h (e i)) j)
  let f := (e.constr (ZMod (p*p)) y).toAddMonoidHom
  have hf (i : Fin d) : f (e i) = y i := by simp [f]
  have hr : ∀ x : ZMod (p*p), p • x = 0 → r x = 0 := by
    exact digit_kernel hp
  refine ⟨f, fun v hv => b.equivFun.injective ?_⟩
  rw [map_zero]
  ext j
  let g : (Fin d → ZMod (p*p)) →+ ZMod p :=
    (Pi.evalAddMonoidHom (fun _ : Fin m => ZMod p) j).comp (b.equivFun.toLinearMap.toAddMonoidHom.comp h)
  have he (v : Fin d → ZMod (p*p)) : g v = r (f v j) := by
    conv_lhs => rw [← e.sum_repr v]
    conv_rhs => rw [← e.sum_repr v]
    rw [map_sum, map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ZMod.natCast_zmod_val (e.repr v i), Nat.cast_smul_eq_nsmul,
      map_nsmul, map_nsmul, Pi.smul_apply, map_nsmul, hf]
    exact congrArg ((e.repr v i).val • ·) (hy i j).symm
  exact (he v).trans (hr _ (congrFun hv j))

/-- A linear projection onto the base field, and coordinates for its kernel. -/
private lemma projection_coordinates {p k : ℕ} [Fact p.Prime] (K L : Type)
    [Field K] [Field L] [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L]
    [IsScalarTower (ZMod p) K L] [Finite K] [Finite L]
    (hk : Module.finrank (ZMod p) L = Module.finrank (ZMod p) K + k) :
    ∃ (P : L →ₗ[K] K) (E : L →+ (Fin k → ZMod p)),
      (∀ z, P (algebraMap K L z) = z) ∧
      (∀ x, E x = 0 → x = algebraMap K L (P x)) ∧
      Function.Bijective (fun x => (P x,E x)) := by
  classical
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have hs (z : K) : P (algebraMap K L z) = z := DFunLike.congr_fun hP z
  let T := P.restrictScalars (ZMod p)
  have hT : Function.Surjective T := fun z => ⟨algebraMap K L z,hs z⟩
  have hdim := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT,finrank_top,hk] at hdim
  let b := (Module.finBasisOfFinrankEq (ZMod p) (LinearMap.ker T)
    (Nat.add_left_cancel hdim)).equivFun
  let R : L →+ LinearMap.ker T :=
    { toFun := fun x => ⟨x - algebraMap K L (P x),by
        change P _ = 0
        rw [map_sub,hs,sub_self]⟩
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp; abel }
  let E := b.toLinearMap.toAddMonoidHom.comp R
  have he (x : L) (hx : E x = 0) : x = algebraMap K L (P x) := by
    have hr : R x = 0 := b.injective (hx.trans (map_zero b).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hr)
  refine ⟨P,E,hs,he,?_,?_⟩
  · intro x y h
    have h₁ : P x = P y := congrArg Prod.fst h
    have h₂ : E x = E y := congrArg Prod.snd h
    apply sub_eq_zero.mp
    rw [he (x-y) (by rw [map_sub,h₂,sub_self]), map_sub, h₁, sub_self,map_zero]
  · rintro ⟨u,v⟩
    let z := b.symm v
    have hz : P (z : L) = 0 := z.property
    have hR : R (algebraMap K L u + z) = z := by
      apply Subtype.ext
      change algebraMap K L u + (z:L) - algebraMap K L (P _) = z
      rw [map_add P, hs, hz,add_zero,add_sub_cancel_left]
    refine ⟨algebraMap K L u + z,Prod.ext ?_ ?_⟩
    · exact (map_add P _ _).trans (by rw [hs,hz,add_zero])
    · change b (R _) = v
      rw [hR,b.apply_symm_apply]

/-- Knowing the projected order-p² coordinates still determines the projected
second coordinate once the first coordinate is known. -/
private lemma descend_carry {p d m : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3 ∨ p = 5) {K L : Type} [Field K] [Field L]
    [Algebra (ZMod p) K] [Algebra K L] [CharP L p] [Fintype L]
    (b : Module.Basis (Fin m) (ZMod p) K)
    (hcard : Fintype.card L = p^d) (P : L →ₗ[K] K)
    (q : (Fin d → ZMod (p*p)) →+ L) (s : (Fin d → ZMod (p*p)) → L)
    (hq : Function.Surjective q)
    (hs : ∀ x y, s (x+y) = s x + s y - q x * q y *
      (if p = 2 then 1 else if p = 3 then q x + q y else
        (q x + q y) * ((q x + q y)^2 - q x * q y))) :
    ∃ f : (Fin d → ZMod (p*p)) →+ (Fin m → ZMod (p*p)),
      (∀ v, f v = 0 → P (q v ^ p) = 0) ∧
      (∀ x y, q x = q y → f x = f y → P (s x) = P (s y)) := by
  classical
  let h := P.toAddMonoidHom.comp ((frobenius L p).toAddMonoidHom.comp q)
  obtain ⟨f,hf⟩ := lift_characters hp b h
  have hh (v) (hv : p • f v = 0) : P (q v ^ p) = 0 := hf v hv
  refine ⟨f,fun v hv => hh v (by rw [hv,smul_zero]),?_⟩
  have hsec (g : L → L) : ∃ t : L → (Fin d → ZMod (p*p)), ∀ x, q (t x) = x ∧ s (t x) = g x := by
    exact take_section hp q s hq g hs
  have hi : Function.Injective (fun v => (q v,s v)) := by
    apply Function.Bijective.injective
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · rintro ⟨a,c⟩
      obtain ⟨t,ht⟩ := hsec (fun _ => c)
      exact ⟨t a, Prod.ext (ht a).1 (ht a).2⟩
    · rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod,hcard,← mul_pow]
  have step := witt_multiple hp q s hs
  intro x y hqxy hfxy
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (frobenius_inj L p) (s x - s y)
  rw [frobenius_def] at ha
  obtain ⟨v,hv⟩ := hq a
  have hx : x = y + p • v := by
    apply hi
    refine Prod.ext ?_ ?_
    · change q x = q _
      rw [map_add,(step v).1,add_zero,hqxy]
    · change s x = s _
      rw [hs,(step v).1,(step v).2,hv,ha,mul_zero,zero_mul,sub_zero]
      abel
  rw [hx,map_add,map_nsmul] at hfxy
  have hz := hh v (add_left_cancel (hfxy.trans (add_zero _).symm))
  rwa [hv,ha,map_sub,sub_eq_zero] at hz

/-- A large subset on which no pair sum projects to zero. -/
private lemma regular_sums {K L : Type} [Field K] [Field L] [Fintype K] [CharP K 3]
    {k : ℕ} (P : L → K) (E : L → Fin k → ZMod 3)
    (hPE : Function.Bijective (fun x => (P x,E x))) :
    ∃ A : Finset L, ((Fintype.card K - 1)/2)*3^k ≤ A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, P a + P b ≠ 0 := by
  classical
  obtain ⟨B,hs,hB⟩ := representatives K 3
  let e := Equiv.ofBijective _ hPE
  let S := (B.erase 0) ×ˢ (Finset.univ : Finset (Fin k → ZMod 3))
  refine ⟨S.image e.symm,?_,?_⟩
  · simp only [Finset.card_image_of_injective _ e.symm.injective, S, Finset.card_product,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    apply Nat.mul_le_mul_right
    norm_num at hs
    by_cases h : (0:K) ∈ B
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hP (a) (ha : a ∈ S.image e.symm) : P a ∈ B.erase 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have h₁ : P (e.symm x) = x.1 := congrArg Prod.fst (e.apply_symm_apply x)
    rw [h₁]
    exact (Finset.mem_product.mp hx).1
  intro a ha b hb h
  obtain ⟨hna,ha'⟩ := Finset.mem_erase.mp (hP a ha)
  have he := hB _ ha' _ (Finset.mem_erase.mp (hP b hb)).2 (by decide) h
  have e₃ : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  apply hna
  linear_combination (P a) * e₃ - h - he

/-- The projected carry recovers the component in the subfield, while the
quadratic coordinate recovers the pair product modulo the subfield. -/
private lemma recover_product {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharP L 3] {k : ℕ} (P : L →ₗ[K] K) (E : L →+ (Fin k → ZMod 3))
    (hE : ∀ x, E x = 0 → x = algebraMap K L (P x)) {a b c d : L}
    (hs : a+b=c+d) (hne : P a + P b ≠ 0)
    (he : E (a^2) + E (b^2) = E (c^2) + E (d^2))
    (hp : P (a*b*(a+b)) = P (c*d*(c+d))) : a*b = c*d := by
  let w := a*b - c*d
  have e₃ : (3:L) = 0 := by simpa using CharP.cast_eq_zero L 3
  have hw : w = a^2+b^2 - (c^2+d^2) := by
    unfold w
    linear_combination (a*b-c*d)*e₃ - (a+b+c+d)*hs
  have hew : w = algebraMap K L (P w) := by
    apply hE
    rw [hw,map_sub,map_add,map_add,he,sub_self]
  have hz : P (w * (a+b)) = 0 := by
    unfold w
    rw [← hs] at hp
    rw [sub_mul,map_sub]
    exact sub_eq_zero.mpr hp
  rw [hew,← Algebra.smul_def,map_smul,smul_eq_mul,map_add] at hz
  have hwz := (mul_eq_zero.mp hz).resolve_right hne
  exact sub_eq_zero.mp (hew.trans (by rw [hwz,map_zero]))

/-- Combine a projected Witt section with two elementary coordinates. -/
private lemma mixed_section {V K L : Type} [AddCommGroup V] [Field K] [Field L]
    [Algebra K L] {p k m : ℕ} (P : L →ₗ[K] K) (E : L →+ (Fin k → ZMod p))
    (hP : ∀ z, P (algebraMap K L z) = z) (hE : ∀ x, E x = 0 → x = algebraMap K L (P x))
    (q : V →+ L) (s : V → L) (C : L → L → L) (g u : L → L)
    (hs : ∀ x y, s (x+y) = s x + s y - C (q x) (q y))
    (t : L → V) (ht : ∀ a, q (t a) = a ∧ s (t a) = g a)
    (f : V →+ (Fin m → ZMod (p*p))) (hf : ∀ v, f v = 0 → P (q v ^ p) = 0)
    (hsf : ∀ x y, q x = q y → f x = f y → P (s x) = P (s y))
    (A : Finset L) (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a+b = c+d → E (u a) + E (u b) = E (u c) + E (u d) →
      P (g a + g b - C a b) = P (g c + g d - C c d) → a*b = c*d) :
    ∃ S : Finset ((Fin m → ZMod (p*p)) × (Fin k → ZMod p) × (Fin k → ZMod p)),
      IsSidon (S : Set ((Fin m → ZMod (p*p)) × (Fin k → ZMod p) × (Fin k → ZMod p))) ∧ S.card = A.card := by
  classical
  let j := fun a => (f (t a), E a, E (u a))
  have h₁ := fun a => (ht a).1
  have h₂ := fun a => (ht a).2
  have hq (x y : V) (hxy : f x = f y) (he : E (q x) = E (q y)) : q x = q y := by
    have hx := hf (x-y) (by rw [map_sub,hxy,sub_self])
    have hw := hE (q (x-y)) (by rw [map_sub,map_sub,he,sub_self])
    rw [hw,← map_pow,hP] at hx
    have hz := eq_zero_of_pow_eq_zero hx
    apply sub_eq_zero.mp
    rw [← map_sub,hw,hz,map_zero]
  have hi : Function.Injective j := by
    intro a b h
    have h₃ : E a = E b := congrArg (fun p => p.2.1) h
    have hh := hq (t a) (t b) (congrArg Prod.fst h) (by rw [h₁,h₁,h₃])
    rwa [h₁,h₁] at hh
  refine ⟨A.image j,?_,Finset.card_image_of_injective _ hi⟩
  intro x hx z hz y hy w hw h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
  have hf' : f (t a) + f (t b) = f (t c) + f (t d) := congrArg Prod.fst h
  have he : E a + E b = E c + E d := congrArg (fun p => p.2.1) h
  have he' : E (u a) + E (u b) = E (u c) + E (u d) := congrArg (fun p => p.2.2) h
  rw [← map_add,← map_add] at hf'
  have hq' := hq _ _ hf' (by simp only [map_add,h₁,he])
  have hp := hsf _ _ hq' hf'
  simp only [map_add,h₁] at hq'
  simp only [hs,h₁,h₂] at hp
  have hmul := hA a ha b hb c hc d hd hq' he' hp
  have hz : (a-c)*(a-d) = 0 := by linear_combination a * hq' - hmul
  rcases mul_eq_zero.mp hz with hl | hr
  · have heq := sub_eq_zero.mp hl
    exact Or.inl ⟨congrArg j heq, congrArg j (show b = d by linear_combination hq' - heq)⟩
  · have heq := sub_eq_zero.mp hr
    exact Or.inr ⟨congrArg j heq, congrArg j (show b = c by linear_combination hq' - heq)⟩

/-- Mixed groups with m cyclic factors of order nine and 2mn of order three. -/
def H2 : Prop :=
  ∀ m n : ℕ, m ≠ 0 →
    ∃ S : Finset ((Fin m → ZMod 9) × (Fin (m*n) → ZMod 3) × (Fin (m*n) → ZMod 3)),
      IsSidon (S : Set ((Fin m → ZMod 9) × (Fin (m*n) → ZMod 3) × (Fin (m*n) → ZMod 3))) ∧
      ((3^m-1)/2)*3^(m*n) ≤ S.card

theorem mixed_sidon : H2 := by
  classical
  intro m n hm
  let K := GaloisField 3 m
  let d := m + m*n
  have hd : d ≠ 0 := by unfold d; omega
  let L := GaloisField 3 d
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  have hk : Fintype.card K = 3^m :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 3 m hm)
  have hl : Fintype.card L = 3^d :=
    (Nat.card_eq_fintype_card (α := L)).symm.trans (GaloisField.card 3 d hd)
  have hkm : Module.finrank (ZMod 3) K = m := GaloisField.finrank 3 hm
  have hld : Module.finrank (ZMod 3) L = d := GaloisField.finrank 3 hd
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank (ZMod 3) K ∣ Module.finrank (ZMod 3) L by
      rw [hkm,hld]
      exact dvd_add dvd_rfl (dvd_mul_right _ _))
  let _ : Algebra K L := ι.toAlgebra
  let _ : IsScalarTower (ZMod 3) K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨P,E,hP,hE,hPE⟩ := projection_coordinates (p := 3) (k := m*n) K L (by rw [hkm,hld])
  obtain ⟨A,hsize,hA⟩ := regular_sums P E hPE
  let b := Module.finBasisOfFinrankEq (ZMod 3) K hkm
  let c := Module.finBasisOfFinrankEq (ZMod 3) L hld
  have hp : 3 = (2:ℕ) ∨ 3 = (3:ℕ) ∨ 3 = (5:ℕ) := by decide
  obtain ⟨q,s,hq,hs⟩ := coordinates hp c
  obtain ⟨t,ht⟩ := take_section hp q s hq (fun _ => 0) hs
  have hs' : ∀ x y, s (x+y) = s x + s y - q x*q y*(q x + q y) := by simpa using hs
  obtain ⟨f,hf,hsf⟩ := descend_carry hp b hl P q s hq hs
  obtain ⟨S,hS,hcard⟩ := mixed_section (p := 3) P E hP hE q s
    (fun a b => a*b*(a+b)) (fun _ => 0) (fun a => a^2) hs' t ht f hf hsf A (by
      intro a ha b hb c _ d _ hadd he hp'
      simp only [add_zero,zero_sub,map_neg] at hp'
      exact recover_product P E hE hadd (hA a ha b hb) he (neg_injective hp'))
  refine ⟨S,hS,?_⟩
  rwa [hcard,← hk]

/-- In characteristic five, cubes modulo K determine (ab-cd)(a+b) modulo K.
The remaining projected equation is a product, with one factor in K. -/
private lemma fifth_projected {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharP L 5] {k : ℕ} (P : L →ₗ[K] K) (E : L →+ (Fin k → ZMod 5))
    (hE : ∀ x, E x = 0 → x = algebraMap K L (P x)) {a b c d z : L}
    (hs : a+b=c+d) (hab : a+b=0 → a=b) (hcd : c+d=0 → c=d)
    (hne : P (a^2+b^2+c^2+d^2+6*z) ≠ 0)
    (he : E (a^3) + E (b^3) = E (c^3) + E (d^3))
    (hp : P (z*a^3+z*b^3-a*b*((a+b)*((a+b)^2-a*b))) =
      P (z*c^3+z*d^3-c*d*((c+d)*((c+d)^2-c*d)))) : a*b = c*d := by
  have e₅ : (5:L) = 0 := by simpa using CharP.cast_eq_zero L 5
  have h₂ : (2:L) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1:L) = 0 by linear_combination e₅ - 2*h)
  have h₃ : (3:L) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1:L) = 0 by linear_combination 2*h - e₅)
  by_cases ht : a+b = 0
  · have ht' := hs.symm.trans ht
    have ha : a = 0 := mul_left_cancel₀ h₂ (by linear_combination ht + hab ht)
    have hc : c = 0 := mul_left_cancel₀ h₂ (by linear_combination ht' + hcd ht')
    rw [ha,hc,zero_mul,zero_mul]
  let w := a^3+b^3-(c^3+d^3)
  have hw : w = algebraMap K L (P w) := hE w (by
    unfold w
    rw [map_sub,map_add,map_add,he,sub_self])
  have hfac : w * (a^2+b^2+c^2+d^2+6*z) =
      (6:ℕ) • ((z*a^3+z*b^3-a*b*((a+b)*((a+b)^2-a*b))) -
        (z*c^3+z*d^3-c*d*((c+d)*((c+d)^2-c*d)))) := by
    unfold w
    rw [nsmul_eq_mul,show d = a+b-c by linear_combination -hs]
    ring
  have hz := congrArg P hfac
  rw [map_nsmul,map_sub,hp,sub_self,smul_zero,hw,← Algebra.smul_def,
    map_smul,smul_eq_mul] at hz
  have hzero : w = 0 := hw.trans (by rw [(mul_eq_zero.mp hz).resolve_right hne,map_zero])
  have hf : w = -(3:L) * ((a*b-c*d)*(a+b)) := by
    unfold w
    rw [show d = a+b-c by linear_combination -hs]
    ring
  rw [hf] at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr h₃))).resolve_right ht)

/-- Mixed groups with m cyclic factors of order twenty-five and 2mn of order five. -/
def H3 : Prop :=
  ∀ m n : ℕ, m ≠ 0 →
    ∃ S : Finset ((Fin m → ZMod 25) × (Fin (m*n) → ZMod 5) × (Fin (m*n) → ZMod 5)),
      IsSidon (S : Set ((Fin m → ZMod 25) × (Fin (m*n) → ZMod 5) × (Fin (m*n) → ZMod 5))) ∧
      (5^(m+m*n)+9)/10 ≤ S.card

theorem mixed_fifth_sidon : H3 := by
  classical
  intro m n hm
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := GaloisField 5 m
  let d := m + m*n
  have hd : d ≠ 0 := by unfold d; omega
  let L := GaloisField 5 d
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  have hl : Fintype.card L = 5^d :=
    (Nat.card_eq_fintype_card (α := L)).symm.trans (GaloisField.card 5 d hd)
  have hkm : Module.finrank (ZMod 5) K = m := GaloisField.finrank 5 hm
  have hld : Module.finrank (ZMod 5) L = d := GaloisField.finrank 5 hd
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank (ZMod 5) K ∣ Module.finrank (ZMod 5) L by
      rw [hkm,hld]
      exact dvd_add dvd_rfl (dvd_mul_right _ _))
  let _ : Algebra K L := ι.toAlgebra
  let _ : IsScalarTower (ZMod 5) K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨P,E,hP,hE,hPE⟩ := projection_coordinates (p := 5) (k := m*n) K L (by rw [hkm,hld])
  let b := Module.finBasisOfFinrankEq (ZMod 5) K hkm
  let c := Module.finBasisOfFinrankEq (ZMod 5) L hld
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let g := (b.coord i).toAddMonoidHom.comp P.toAddMonoidHom
  have hg : g (algebraMap K L (b i)) = 1 := by
    change b.coord i (P (algebraMap K L (b i))) = 1
    rw [hP]
    simp [Module.Basis.coord_apply]
  obtain ⟨A,z,hsize,hneg,hsq⟩ := square_fiber g _ hg
  have hp : 5 = (2:ℕ) ∨ 5 = (3:ℕ) ∨ 5 = (5:ℕ) := by decide
  obtain ⟨q,s,hq,hs⟩ := coordinates hp c
  obtain ⟨t,ht⟩ := take_section hp q s hq (fun a => z*a^3) hs
  obtain ⟨f,hf,hsf⟩ := descend_carry hp b hl P q s hq hs
  obtain ⟨S,hS,hcard⟩ := mixed_section (p := 5) P E hP hE q s
    (fun a b => a*b*((a+b)*((a+b)^2-a*b))) (fun a => z*a^3) (fun a => a^3)
    (by simpa using hs) t ht f hf hsf A (by
      intro a ha b0 hb c hc d0 hd hadd he hp'
      refine fifth_projected P E hE hadd (hneg a ha b0 hb) (hneg c hc d0 hd) ?_ he hp'
      intro hz
      apply hsq a ha b0 hb c hc d0 hd
      change b.coord i (P _) = 0
      rw [hz,map_zero])
  refine ⟨S,hS,?_⟩
  rw [hcard]
  rwa [hl] at hsize

/- Two restrictions on potential extensions of mixed_sidon.
For general linear projections, regular_iff characterizes the case in which
one hyperplane contains all exceptional pair sums. In relative degree three
with ranks one and two, cubic_section_limit gives a power saving even if
arbitrary sets of parameters and arbitrary exceptional sums are allowed.
These results describe the construction, not all Sidon sets in the group. -/

section Regular
open Module

private lemma reciprocal_difference {K L : Type} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype L] (U V : Submodule K L)
    (hdim : finrank K U + finrank K V = finrank K L)
    (f : L →ₗ[K] K) (hf : f ≠ 0)
    (h : ∀ s, f s ≠ 0 → ∀ x ∈ U, s * x ∈ V → x = 0) :
    ∀ x ∈ U, ∀ y ∈ U, (x⁻¹ - y⁻¹)⁻¹ ∈ U := by
  classical
  let F : L →ₗ[K] Module.Dual K L :=
    { toFun := fun z =>
        { toFun := fun v => f (z*v)
          map_add' := fun _ _ => by simp [mul_add]
          map_smul' := fun k x => by simp }
      map_add' := fun _ _ => by ext v; simp [add_mul]
      map_smul' := fun k x => by ext v; simp }
  have hFi : Function.Injective F := by
    intro x y hxy
    by_contra hne
    apply hf
    ext z
    have ht : f (x * (z / (x-y))) = f (y * (z / (x-y))) :=
      DFunLike.congr_fun hxy (z / (x-y))
    have hz : z = x * (z / (x-y)) - y * (z / (x-y)) := by
      rw [← sub_mul, mul_div_cancel₀ z (sub_ne_zero.2 hne)]
    rw [hz, map_sub, ht, sub_self, LinearMap.zero_apply]
  have hmem (x : U) : F (x.val⁻¹) ∈ V.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    change f (x.val⁻¹ * v) = 0
    by_cases hx : x.val = 0
    · simp [hx]
    by_contra hn
    exact hx (h _ hn _ x.property (by rw [mul_right_comm, inv_mul_cancel₀ hx, one_mul]; exact hv))
  let e : U → V.dualAnnihilator := fun x => ⟨F (x.val⁻¹), hmem x⟩
  let _ : Fintype V.dualAnnihilator :=
    Fintype.ofInjective (fun g : V.dualAnnihilator => fun x : L => g.val x)
      (fun _ _ he => Subtype.ext (LinearMap.ext (congrFun he)))
  have he : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card e).2
    refine ⟨fun x y hxy => Subtype.ext (inv_injective (hFi (congrArg Subtype.val hxy))), ?_⟩
    have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [Module.card_eq_pow_finrank (K := K), Module.card_eq_pow_finrank (K := K)
      (V := V.dualAnnihilator), show finrank K U = finrank K V.dualAnnihilator by omega]
  intro x hx y hy
  obtain ⟨z,hz⟩ := he.2 (e ⟨x,hx⟩ - e ⟨y,hy⟩)
  have h' : F (z.val⁻¹) = F (x⁻¹) - F (y⁻¹) :=
    congrArg (fun u : V.dualAnnihilator => u.val) hz
  rw [← map_sub] at h'
  rw [← hFi h', inv_inv]
  exact z.property

private lemma square_div_mem {K L : Type} [Field K] [Field L] [Algebra K L]
    {U : Submodule K L} (h : ∀ x ∈ U, ∀ y ∈ U, (x⁻¹ - y⁻¹)⁻¹ ∈ U) :
    ∀ x ∈ U, ∀ y ∈ U, x ^ 2 / y ∈ U := by
  intro x hx y hy
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : y = 0
  · simp [h1]
  by_cases h2 : x = y
  · rw [h2, pow_two, mul_div_cancel_right₀ _ h1]
    exact hy
  have he : x ^ 2 / y = x - (x⁻¹ - (x - y)⁻¹)⁻¹ := by
    have hh : x⁻¹ - (x-y)⁻¹ = -y / (x * (x-y)) := by
      field_simp [sub_ne_zero.2 h2]
      ring
    rw [hh, inv_div]
    field_simp
    ring
  exact he ▸ U.sub_mem hx (h x hx (x-y) (U.sub_mem hx hy))

private lemma normalized_mul {K L : Type} [Field K] [Field L] [Algebra K L] [Fintype L]
    {U : Submodule K L} (h : ∀ x ∈ U, ∀ y ∈ U, x ^ 2 / y ∈ U) {a : L}
    (ha : a ∈ U) (hn : a ≠ 0) {x y : L} (hx : x ∈ U) (hy : y ∈ U) : x * y / a ∈ U := by
  by_cases h2 : (2 : K) = 0
  · have hL : (2 : L) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (algebraMap K L) h2
    let φ : U → U := fun z => ⟨z.val^2 / a, h _ z.property _ ha⟩
    have hi : Function.Injective φ := by
      intro z w hzw
      have he : z.val ^ 2 / a = w.val ^ 2 / a := congrArg Subtype.val hzw
      have h' := (div_left_inj' hn).1 he
      apply Subtype.ext
      apply sub_eq_zero.1
      apply eq_zero_of_pow_eq_zero (n := 2)
      rw [sub_sq, hL, h', zero_mul, zero_mul, sub_zero, ← two_mul, hL, zero_mul]
    obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hi) ⟨x,hx⟩
    have he : z.val ^ 2 / a = x := congrArg Subtype.val hz
    rw [← he]
    by_cases hy0 : y = 0
    · simp [hy0]
    have hh : z.val ^ 2 / a * y / a = z.val ^ 2 / (a^2/y) := by field_simp
    rw [hh]
    exact h _ z.property _ (h a ha y hy)
  · have hh : (2 : K) • (x * y / a) = (x + y)^2 / a - x^2 / a - y^2 / a := by
      rw [Algebra.smul_def, map_ofNat]
      ring
    have ht : (2 : K) • (x * y / a) ∈ U := hh ▸
      U.sub_mem (U.sub_mem (h _ (U.add_mem hx hy) a ha) (h x hx a ha)) (h y hy a ha)
    simpa only [inv_smul_smul₀ h2] using U.smul_mem (2 : K)⁻¹ ht

/-- If all pair sums outside a single hyperplane are regular for the projected
product, the kernel U must be a scalar multiple of an intermediate field. -/
theorem regular_rigidity {K L : Type} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype L] (U V : Submodule K L)
    (hdim : finrank K U + finrank K V = finrank K L)
    (f : L →ₗ[K] K) (hf : f ≠ 0)
    (h : ∀ s, f s ≠ 0 → ∀ x ∈ U, s * x ∈ V → x = 0)
    {a : L} (ha : a ∈ U) (hn : a ≠ 0) :
    ∃ F : IntermediateField K L, (∀ x : L, x ∈ F ↔ a*x ∈ U) ∧
      finrank K F = finrank K U ∧ finrank K U ∣ finrank K L := by
  classical
  have hs := square_div_mem (reciprocal_difference U V hdim f hf h)
  let F : IntermediateField K L :=
    { carrier := {x | a*x ∈ U}
      zero_mem' := by simp
      one_mem' := by simpa using ha
      add_mem' := fun {x y} hx hy => by
        change a * (x+y) ∈ U
        rw [mul_add]
        exact U.add_mem hx hy
      mul_mem' := fun {x y} hx hy => by
        change a * (x*y) ∈ U
        rw [show a * (x*y) = (a*x)*(a*y)/a by field_simp]
        exact normalized_mul hs ha hn hx hy
      algebraMap_mem' := fun k => by
        change a * algebraMap K L k ∈ U
        rw [mul_comm, ← Algebra.smul_def]
        exact U.smul_mem _ ha
      inv_mem' := fun x hx => by
        change a * x⁻¹ ∈ U
        rw [show a * x⁻¹ = a ^ 2 / (a*x) by rw [div_mul_eq_div_div, pow_two,
          mul_div_cancel_right₀ _ hn, div_eq_mul_inv]]
        exact hs a ha _ hx }
  let e : F ≃ U :=
    { toFun := fun x => ⟨a*x.val,x.property⟩
      invFun := fun y => ⟨y.val / a, by
        change a * (y.val / a) ∈ U
        rw [mul_div_cancel₀ _ hn]
        exact y.property⟩
      left_inv := fun x => Subtype.ext (mul_div_cancel_left₀ x.val hn)
      right_inv := fun y => Subtype.ext (mul_div_cancel₀ y.val hn) }
  have he : finrank K F = finrank K U := by
    apply Nat.pow_right_injective (a := Fintype.card K) Fintype.one_lt_card
    change Fintype.card K ^ finrank K F = Fintype.card K ^ finrank K U
    rw [← Module.card_eq_pow_finrank, ← Module.card_eq_pow_finrank]
    exact Fintype.card_congr e
  refine ⟨F, fun _ => Iff.rfl, he, finrank F L, ?_⟩
  rw [← he, Module.finrank_mul_finrank]

/-- Exact criterion for the hyperplane argument. The other kernel must be
stable under multiplication by the same intermediate field. -/
theorem regular_iff {K L : Type} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype L] (U V : Submodule K L)
    (hdim : finrank K U + finrank K V = finrank K L) (f : L →ₗ[K] K) (hf : f ≠ 0)
    {a : L} (ha : a ∈ U) (hn : a ≠ 0) :
    (∀ s, f s ≠ 0 → ∀ x ∈ U, s * x ∈ V → x = 0) ↔
    (∃ F : IntermediateField K L, (∀ x : L, x ∈ F ↔ a*x ∈ U) ∧
      (∀ z ∈ V, ∀ x : L, x ∈ F → z*x ∈ V) ∧ ∀ z ∈ V, f (z/a) = 0) := by
  classical
  constructor
  · intro h
    obtain ⟨F,hF,-⟩ := regular_rigidity U V hdim f hf h ha hn
    have hv (z : L) (hz : z ∈ V) (x : L) (hx : x ∈ U) (h0 : x ≠ 0) :
        f (z/x) = 0 := by
      by_contra hh
      exact h0 (h _ hh x hx (by rwa [div_mul_cancel₀ _ h0]))
    refine ⟨F,hF,?_,fun z hz => hv z hz a ha hn⟩
    obtain ⟨s,hs⟩ : ∃ s, f s ≠ 0 := by
      by_contra! h0
      exact hf (LinearMap.ext h0)
    let j := fun y : V × U => y.1.val + s * y.2.val
    have hj : Function.Bijective j := by
      apply (Fintype.bijective_iff_injective_and_card j).2
      constructor
      · rintro ⟨u,x⟩ ⟨v,y⟩ he
        change u.val + s*x.val = v.val + s*y.val at he
        have hd : s * (x.val - y.val) = v.val - u.val := by linear_combination he
        have heq : x = y := Subtype.ext (sub_eq_zero.1
          (h _ hs _ (U.sub_mem x.property y.property) (hd.symm ▸ V.sub_mem v.property u.property)))
        subst y
        have : u = v := Subtype.ext (add_right_cancel he)
        rw [this]
      · rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := K) (V := U),
          Module.card_eq_pow_finrank (K := K) (V := V), Module.card_eq_pow_finrank (K := K) (V := L),
          ← pow_add, add_comm, hdim]
    intro z hz t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    obtain ⟨⟨v,x⟩,he⟩ := hj.2 (z*t)
    change v.val + s*x.val = z*t at he
    by_cases hx : x.val = 0
    · rw [← he, hx, mul_zero, add_zero]
      exact v.property
    have hxt : x.val/t ∈ U := by
      have h1 : x.val/a ∈ F := (hF _).2 (by rw [mul_div_cancel₀ _ hn]; exact x.property)
      have h2 := (hF _).1 (F.div_mem h1 ht)
      rwa [← mul_div_assoc, mul_div_cancel₀ _ hn] at h2
    have he1 := hv z hz _ hxt (div_ne_zero hx ht0)
    rw [div_div_eq_mul_div, ← he, add_div, mul_div_cancel_right₀ _ hx, map_add,
      hv _ v.property _ x.property hx, zero_add] at he1
    exact (hs he1).elim
  · rintro ⟨F,hF,hV,hfV⟩ s hs x hx he
    by_contra h0
    have hxF : x/a ∈ F := (hF _).2 (by rw [mul_div_cancel₀ _ hn]; exact hx)
    have h' := hfV _ (hV _ he _ (F.inv_mem hxF))
    rw [inv_div, show s*x*(a/x)/a = s by field_simp] at h'
    exact hs h'

end Regular

section Cubic
open Finset

private lemma sq_pos {L : Type} [Fintype L] (v : L → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

private lemma ortho_sum {K L : Type} [Fintype L] (f : L → ℝ) (z : K → L → ℝ)
    (s : Finset K) (hp : ∀ i ∈ s, z i ⬝ᵥ f = z i ⬝ᵥ z i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z i ⬝ᵥ z j = 0) :
    ∑ i ∈ s, z i ⬝ᵥ z i ≤ f ⬝ᵥ f := by
  have h1 : (∑ i ∈ s, z i) ⬝ᵥ f = ∑ i ∈ s, z i ⬝ᵥ z i := by
    rw [sum_dotProduct]
    exact sum_congr rfl hp
  have h2 : (∑ i ∈ s, z i) ⬝ᵥ (∑ i ∈ s, z i) = ∑ i ∈ s, z i ⬝ᵥ z i := by
    rw [sum_dotProduct]
    refine sum_congr rfl fun i hi => ?_
    rw [dotProduct_sum, sum_eq_single_of_mem i hi (fun j hj hn => ho i hi j hj hn.symm)]
  have := sq_pos (f - ∑ i ∈ s, z i)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, dotProduct_comm f (∑ i ∈ s, z i), h1] at this
  linarith

private lemma twice_bessel {K L : Type} [Fintype K] [Fintype L]
    (f : L → ℝ) (P : K → (L → ℝ) → L → ℝ)
    (hadj : ∀ i g h, P i g ⬝ᵥ h = g ⬝ᵥ P i h)
    (hid : ∀ i g, P i (P i g) = P i g)
    (hc : ∀ i j g, P i (P j g) = P j (P i g))
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i (P j (P k f)) = 0) :
    ∑ i : K, P i f ⬝ᵥ P i f ≤ 2 * (f ⬝ᵥ f) := by
  classical
  let z := fun i => P i f
  have hp (i) (g : L → ℝ) : P i g ⬝ᵥ g = P i g ⬝ᵥ P i g := by
    rw [hadj i g g, hadj i g (P i g), hid]
  have hrow (i) : ∑ j, z i ⬝ᵥ z j ≤ 2 * (z i ⬝ᵥ z i) := by
    have hj (j) : z i ⬝ᵥ z j = P j (z i) ⬝ᵥ P j (z i) := by
      rw [← hp]
      unfold z
      rw [← hadj j, hc j i, ← hadj i (P i (P j f)) f, hid]
    have hb : ∑ j ∈ univ.erase i, P j (z i) ⬝ᵥ P j (z i) ≤ z i ⬝ᵥ z i := by
      refine ortho_sum (z i) (fun j => P j (z i)) _ (fun j _ => hp j _) ?_
      intro j hj k hk hne
      rw [hadj]
      unfold z
      rw [ht j k i hne (ne_of_mem_erase hj) (ne_of_mem_erase hk), dotProduct_zero]
    rw [← sum_erase_add _ _ (mem_univ i)]
    have he := sum_congr (s₁ := univ.erase i) rfl (fun j _ => hj j)
    rw [he]
    linarith
  have hz : (∑ i, z i) ⬝ᵥ (∑ i, z i) ≤ 2 * ∑ i, z i ⬝ᵥ z i := by
    rw [sum_dotProduct, mul_sum]
    exact sum_le_sum fun i _ => by rw [dotProduct_sum]; exact hrow i
  have he : (∑ i, z i) ⬝ᵥ f = ∑ i, z i ⬝ᵥ z i := by
    rw [sum_dotProduct]
    exact sum_congr rfl fun i _ => hp i f
  have hd := sq_pos ((f+f) - ∑ i, z i)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_add, add_dotProduct,
      add_dotProduct, dotProduct_comm f (∑ i, z i), dotProduct_add, he] at hd
  change ∑ i, z i ⬝ᵥ z i ≤ _
  linarith

private lemma avg_laws {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    (D : K → K →+ L) (P : K → (L → ℝ) → L → ℝ)
    (hP : ∀ i g x, P i g x = (∑ t, g (x + D i t)) / (Fintype.card K : ℝ)) :
    (∀ i g h, P i g ⬝ᵥ h = g ⬝ᵥ P i h) ∧
    (∀ i g, P i (P i g) = P i g) ∧
    (∀ i j g, P i (P j g) = P j (P i g)) ∧
    (∀ i g, P i (fun x => g (-x)) = fun x => P i g (-x)) := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i g h
    simp only [dotProduct, hP, div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div, sum_mul, mul_sum]
    congr 1
    rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset K))
      (f := fun (x : L) (t : K) => g x * h (x + D i t))]
    refine Fintype.sum_equiv (Equiv.neg K) _ _ fun t => ?_
    refine Fintype.sum_equiv (Equiv.addRight (D i t)) _ _ fun x => ?_
    simp
  · intro i g
    funext x
    have hs (t : K) : P i g (x + D i t) = P i g x := by
      rw [hP, hP]
      congr 1
      refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun y => ?_
      simp [add_assoc]
    rw [hP]
    simp_rw [hs]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hq]
  · intro i j g
    funext x
    simp only [hP, ← sum_div]
    rw [sum_comm]
    simp only [add_right_comm x (D i _)]
  · intro i g
    funext x
    rw [hP,hP]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg K) _ _ fun t => ?_
    simp [add_comm]

private lemma line_bessel {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    (D : K → K →+ L)
    (hb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective fun t : K × K × K => D i t.1 + D j t.2.1 + D k t.2.2)
    (f : L → ℝ) (hf : ∑ x, f x = 0)
    (P : K → (L → ℝ) → L → ℝ)
    (hP : ∀ i g x, P i g x = (∑ t, g (x + D i t)) / (Fintype.card K : ℝ)) :
    ∑ i : K, P i f ⬝ᵥ P i f ≤ 2 * (f ⬝ᵥ f) := by
  obtain ⟨h1,h2,h3,-⟩ := avg_laws D P hP
  apply twice_bessel f P h1 h2 h3
  intro i j k hij hik hjk
  funext x
  let e := (Equiv.ofBijective _ (hb i j k hij hik hjk)).trans (Equiv.addLeft x)
  have he := Fintype.sum_equiv e (fun t => f (x + D i t.1 + D j t.2.1 + D k t.2.2)) f
    (fun t => by simp [e,add_assoc])
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_prod_type, hf] at he
  simp only [hP, ← sum_div, he, zero_div, Pi.zero_apply]

private lemma reflection {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    (D : K → K →+ L) (P : K → (L → ℝ) → L → ℝ)
    (hP : ∀ i g x, P i g x = (∑ t, g (x + D i t)) / (Fintype.card K : ℝ))
    (i : K) (f : L → ℝ) :
    -(P i f ⬝ᵥ P i f) ≤ (∑ t : K, ∑ x : L, f (D i t - x) * f x) /
      (Fintype.card K : ℝ) := by
  obtain ⟨hadj,hid,-,hneg⟩ := avg_laws D P hP
  let r := fun (g : L → ℝ) x => g (-x)
  have hR : r (P i f) ⬝ᵥ r (P i f) = P i f ⬝ᵥ P i f :=
    Fintype.sum_equiv (Equiv.neg L) _ _ fun _ => rfl
  have hb := sq_pos (P i f + r (P i f))
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hR, dotProduct_comm (r (P i f)) (P i f)] at hb
  have he : P i f ⬝ᵥ r (P i f) = P i f ⬝ᵥ r f := by
    rw [show r (P i f) = P i (r f) from (hneg i f).symm, ← hadj, hid]
  rw [he] at hb
  have ht : -(P i f ⬝ᵥ P i f) ≤ P i f ⬝ᵥ r f := by linarith
  apply ht.trans_eq
  simp only [dotProduct, hP, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  refine Fintype.sum_equiv (Equiv.neg L) _ _ fun x => ?_
  simp [r, sub_eq_add_neg, add_comm]

private lemma balanced_energy {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    (D : K → K →+ L)
    (hb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective fun t : K × K × K => D i t.1 + D j t.2.1 + D k t.2.2)
    (f : L → ℝ) (hf : ∑ x, f x = 0)
    (B : ℝ) (hB : ∀ i t, ∑ x : L, f (D i t - x) * f x ≤ B) :
    (Fintype.card K : ℝ) * (-B) ≤ 2 * (f ⬝ᵥ f) := by
  let P := fun i (g : L → ℝ) x => (∑ t, g (x + D i t)) / (Fintype.card K : ℝ)
  have he := line_bessel D hb f hf P (fun _ _ _ => rfl)
  have hi (i) : -B ≤ P i f ⬝ᵥ P i f := by
    have h := reflection D P (fun _ _ _ => rfl) i f
    have hc : (∑ t : K, ∑ x : L, f (D i t - x) * f x) / (Fintype.card K : ℝ) ≤ B := by
      rw [div_le_iff₀ (by positivity), mul_comm B]
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun t _ => hB i t)
    linarith
  have := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  exact this.trans he

/-- If every three of q lines span a finite group, a uniform upper bound B
on the number of ordered pairs above sums on those lines gives a density bound. -/
theorem line_pair_bound {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq L] (D : K → K →+ L)
    (hb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective fun t : K × K × K => D i t.1 + D j t.2.1 + D k t.2.2)
    (A : Finset L) (B : ℕ) (hB : ∀ i t, (A.filter (fun x => D i t - x ∈ A)).card ≤ B) :
    Fintype.card K * A.card ^ 2 ≤
      Fintype.card L * (Fintype.card K * B + 2 * A.card) := by
  let a : ℝ := A.card
  let n : ℝ := Fintype.card L
  let q : ℝ := Fintype.card K
  let c := a / n
  let u := fun x => if x ∈ A then (1 : ℝ) else 0
  let f := fun x => u x - c
  have hn : 0 < n := by unfold n; positivity
  have hq : 0 < q := by unfold q; positivity
  have hu : (∑ x : L, u x) = a := by simp [u, a, sum_ite_mem]
  have hc : n * c = a := mul_div_cancel₀ _ hn.ne'
  have hf : (∑ x : L, f x) = 0 := by
    simp only [f, sum_sub_distrib, hu, sum_const, card_univ, nsmul_eq_mul]
    exact sub_eq_zero.2 hc.symm
  have hff : f ⬝ᵥ f = a - a * c := by
    have hx (x : L) : f x * f x = u x - c * u x - c * u x + c * c := by
      unfold f u
      split <;> ring
    simp only [dotProduct, hx, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu,
      sum_const, card_univ, nsmul_eq_mul]
    change a - c * a - c * a + c * (n * c) = _
    rw [hc]
    ring
  have he (i t : K) : ∑ x : L, f (D i t - x) * f x ≤ (B : ℝ) - a * c := by
    let z := D i t
    have hz : (∑ x : L, u (z - x)) = a := (Fintype.sum_equiv (Equiv.subLeft z) _ u
      (fun x => rfl)).trans hu
    have hr : ∑ x : L, u (z - x) * u x ≤ (B : ℝ) := by
      have hx (x : L) : u (z - x) * u x =
          if x ∈ A.filter (fun x => z-x ∈ A) then (1 : ℝ) else 0 := by
        by_cases h : x ∈ A <;> simp [u, h]
      simp only [hx, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hB i t
    have hx (x : L) : f (z - x) * f x =
        u (z - x) * u x - c * u (z - x) - c * u x + c * c := by unfold f; ring
    change ∑ x : L, f (z - x) * f x ≤ _
    simp only [hx, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu, hz,
      sum_const, card_univ, nsmul_eq_mul]
    change (∑ x : L, u (z-x) * u x) - c * a - c * a + c * (n * c) ≤ _
    rw [hc]
    linarith
  have h := balanced_energy D hb f hf _ he
  rw [hff] at h
  change q * -((B : ℝ) - a * c) ≤ 2 * (a - a * c) at h
  have ha : 0 ≤ a := by unfold a; positivity
  have hca : 0 ≤ c := div_nonneg ha hn.le
  have h1 : q * (a * c) ≤ q * (B : ℝ) + 2 * a := by linarith [mul_nonneg ha hca]
  have h2 : q * a ^ 2 ≤ n * (q * (B : ℝ) + 2 * a) := by
    calc
      _ = q * a * (n * c) := by rw [hc]; ring
      _ = n * (q * (a * c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hn.le
  unfold q a n at h2
  exact_mod_cast h2

-- Mapping both orientations to different Boolean tags avoids choosing an order on the field.
private lemma pair_capacity {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq L] (ι : K →+* L) (s w : L) (hw : w ≠ 0) (A : Finset L)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=s → c+d=s →
      ∀ r : K, a*b-c*d = ι r * w → a=c ∨ a=d) :
    (A.filter (fun x => s - x ∈ A)).card * Fintype.card K ≤ 2 * Fintype.card L := by
  classical
  let B := A.filter (fun x => s - x ∈ A)
  let e := Fintype.equivFin L
  let F := fun p : L × K =>
    (decide (e p.1 ≤ e (s - p.1)), p.1 * (s - p.1) + ι p.2 * w)
  have hc : (B ×ˢ (univ : Finset K)).card ≤ (univ : Finset (Bool × L)).card := by
    refine card_le_card_of_injOn F (fun _ _ => mem_univ _) ?_
    rintro ⟨a,r⟩ ha ⟨c,t⟩ hcc he
    obtain ⟨ha,hb⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 ha)).1
    obtain ⟨hc,hd⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 hcc)).1
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    change decide (e a ≤ e (s - a)) = decide (e c ≤ e (s - c)) at he₁
    change a * (s-a) + ι r * w = c * (s-c) + ι t * w at he₂
    have h : a=c ∨ a=s-c :=
      hs _ ha _ hb _ hc _ hd (by ring) (by ring) (t-r) (by
        rw [map_sub]; linear_combination he₂)
    have hac : a = c := by
      rcases h with h|h
      · exact h
      · rw [h, sub_sub_cancel] at he₁
        have hv : e (s-c) ≤ e c ↔ e c ≤ e (s-c) := by simpa using he₁
        rw [h]
        exact e.injective (le_antisymm (hv.mpr (le_total _ _ |>.elim hv.mp id))
          (le_total _ _ |>.elim hv.mp id))
    subst c
    have hrt := ι.injective (mul_right_cancel₀ hw (add_left_cancel he₂))
    rw [hrt]
  simpa only [card_product, card_univ, Fintype.card_prod, Fintype.card_bool, B] using hc

private lemma reciprocal_independence {K L : Type} [Field K] [Field L]
    (ι : K →+* L) {β γ : L} (hg : γ ≠ 0)
    (hβ : ∀ a b c : K, ι a * β^2 + ι b * β + ι c = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hn : ∀ i, β + ι i ≠ 0)
    {i j k : K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : K)
    (h : ι a * (γ / (β + ι i)) + ι b * (γ / (β + ι j)) + ι c * (γ / (β + ι k)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' : ι a / (β + ι i) + ι b / (β + ι j) + ι c / (β + ι k) = 0 := by
    apply mul_left_cancel₀ hg
    rw [mul_zero, mul_add, mul_add]
    convert h using 1
    ring
  have hi := hn i
  have hj := hn j
  have hk := hn k
  field_simp at h'
  obtain ⟨h₀,h₁,h₂⟩ := hβ (a+b+c) (a*(j+k)+b*(i+k)+c*(i+j)) (a*j*k+b*i*k+c*i*j)
    (by simp only [map_add, map_mul]; linear_combination h')
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * ((i-j)*(i-k)) = 0 by
      linear_combination i^2 * h₀ - i * h₁ + h₂)).resolve_right
    exact mul_ne_zero (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hik)
  have hb : b = 0 := by
    apply (mul_eq_zero.mp (show b * ((j-i)*(j-k)) = 0 by
      linear_combination j^2 * h₀ - j * h₁ + h₂)).resolve_right
    exact mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hjk)
  exact ⟨ha, hb, by simpa [ha,hb] using h₀⟩

private lemma reciprocal_lines {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    (ι : K →+* L) (hL : Fintype.card L = Fintype.card K ^ 3)
    {β γ : L} (hg : γ ≠ 0)
    (hβ : ∀ a b c : K, ι a * β^2 + ι b * β + ι c = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hn : ∀ i, β + ι i ≠ 0) (D : K → K →+ L)
    (hD : ∀ i t, D i t = ι t * (γ / (β + ι i))) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective fun t : K × K × K => D i t.1 + D j t.2.1 + D k t.2.2 := by
  intro i j k hij hik hjk
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by
    simp only [Fintype.card_prod, hL]; ring⟩
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have he : D i (a-d) + D j (b-e) + D k (c-f) = 0 := by
    simp only [map_sub]
    change D i a + D j b + D k c = D i d + D j e + D k f at h
    linear_combination h
  simp only [hD] at he
  obtain ⟨h1,h2,h3⟩ := reciprocal_independence ι hg hβ hn hij hik hjk _ _ _ he
  rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3]

/-- Limitation of the projected-product construction in a cubic extension L/K.
Suppose that a pair is recovered from its sum s, its product z modulo a K-plane,
and sz modulo a K-line. Then even an arbitrary choice of the allowed points has
size at most 2 q^(5/2), where q is the order of K. Both kernels may be larger. -/
theorem cubic_obstruction {K L G H : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    [AddCommGroup G] [AddCommGroup H] (ι : K →+* L)
    (hL : Fintype.card L = Fintype.card K ^ 3) {β u v : L} (hu : u ≠ 0) (hv : v ≠ 0)
    (hβ : ∀ a b c : K, ι a * β^2 + ι b * β + ι c = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (E : L →+ G) (P : L →+ H)
    (hE : ∀ r t, E (u * (ι r * β + ι t)) = 0)
    (hP : ∀ r, P (v * ι r) = 0) (A : Finset L)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      E (a*b) = E (c*d) → P (a*b*(a+b)) = P (c*d*(c+d)) → a = c ∨ a = d) :
    A.card ^ 2 ≤ 4 * Fintype.card K ^ 5 := by
  classical
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hn (i : K) : β + ι i ≠ 0 := by
    intro h
    have := (hβ 0 1 i (by simpa using h)).2.1
    exact one_ne_zero this
  let γ := v / u
  have hg : γ ≠ 0 := div_ne_zero hv hu
  let D : K → K →+ L := fun i =>
    { toFun := fun t => ι t * (γ / (β + ι i))
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul] }
  have hb := reciprocal_lines ι hL hg hβ hn D (fun _ _ => rfl)
  have hi (i t : K) : (A.filter (fun x => D i t - x ∈ A)).card ≤ 2 * q^2 := by
    have hcap := pair_capacity ι (D i t) (u * (β + ι i)) (mul_ne_zero hu (hn i)) A (by
      intro a ha b hbb c hc d hd h1 h2 r hr
      refine hs a ha b hbb c hc d hd (h1.trans h2.symm) ?_ ?_
      · apply sub_eq_zero.1
        rw [← map_sub, hr]
        convert hE r (r*i) using 2
        rw [map_mul]
        ring
      · apply sub_eq_zero.1
        rw [← map_sub, h1, h2, ← sub_mul, hr]
        have he : ι r * (u * (β + ι i)) * D i t = v * ι (r*t) := by
          change ι r * (u * (β + ι i)) * (ι t * ((v/u) / (β + ι i))) = _
          rw [map_mul]
          field_simp [hn i]
        rw [he, hP])
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [hL] at hcap
    exact hcap.trans_eq (show 2 * q ^ 3 = 2 * q ^ 2 * q by ring)
  have ht := line_pair_bound D hb A _ hi
  rw [hL] at ht
  have hA : A.card ≤ q^3 := A.card_le_univ.trans hL.le
  apply Nat.le_of_mul_le_mul_left _ hq
  refine ht.trans ?_
  change q^3 * (q * (2 * q^2) + 2 * A.card) ≤ q * (4 * q^5)
  calc
    _ ≤ q^3 * (q * (2 * q^2) + 2 * q^3) := by gcongr
    _ = q * (4 * q^5) := by ring

end Cubic

open Module in
/-- Every linear projection to one plus two coordinates over the base field
of a cubic extension is subject to the obstruction, regardless of the kernels. -/
theorem cubic_rank_bound {K L G H : Type} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype L] [AddCommGroup G] [AddCommGroup H] [Module K G] [Module K H]
    (hd : finrank K L = 3) (E : L →ₗ[K] G) (P : L →ₗ[K] H)
    (hE : finrank K (LinearMap.range E) ≤ 1) (hP : finrank K (LinearMap.range P) ≤ 2)
    (A : Finset L)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      E (a*b) = E (c*d) → P (a*b*(a+b)) = P (c*d*(c+d)) → a = c ∨ a = d) :
    A.card ^ 2 ≤ 4 * Fintype.card K ^ 5 := by
  classical
  have he : 2 ≤ finrank K (LinearMap.ker E) := by
    have := E.finrank_range_add_finrank_ker
    omega
  have hp : 1 ≤ finrank K (LinearMap.ker P) := by
    have := P.finrank_range_add_finrank_ker
    omega
  obtain ⟨u,hu,hnu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker E)
    (fun h => by rw [h, finrank_bot] at he; omega)
  obtain ⟨v,hv,hnv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker P)
    (fun h => by rw [h, finrank_bot] at hp; omega)
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ LinearMap.ker E, w ∉ Submodule.span K {u} := by
    by_contra! h
    have hle : LinearMap.ker E ≤ Submodule.span K {u} := fun x hx => h x hx
    have ht := Submodule.finrank_mono hle
    rw [finrank_span_singleton hnu] at ht
    omega
  let β := w/u
  have hβ : β ∉ (algebraMap K L).range := by
    rintro ⟨t,ht⟩
    apply hw'
    apply Submodule.mem_span_singleton.2
    exact ⟨t, by rw [Algebra.smul_def, ht]; exact div_mul_cancel₀ _ hnu⟩
  have hmin : (minpoly K β).natDegree = 3 := by
    have h := IsIntegral.of_finite K β
    have h1 := (minpoly.two_le_natDegree_iff h).2 hβ
    have h2 := minpoly.degree_dvd h
    rw [hd, Nat.dvd_prime Nat.prime_three] at h2
    omega
  have hq : Fintype.card L = Fintype.card K ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := K), hd]
  refine cubic_obstruction (algebraMap K L) hq (β := β) hnu hnv ?_
    E.toAddMonoidHom P.toAddMonoidHom ?_ ?_ A hs
  · intro a b c h
    have hi := linearIndependent_pow (K := K) β
    rw [hmin] at hi
    have hz : ∑ i : Fin 3, (![c,b,a] i) • β^(i:ℕ) = 0 := by
      simp [Fin.sum_univ_three, Algebra.smul_def]
      linear_combination h
    have hg := Fintype.linearIndependent_iff.1 hi ![c,b,a] hz
    exact ⟨hg 2, hg 1, hg 0⟩
  · intro r t
    have hh : u * (algebraMap K L r * β + algebraMap K L t) = r • w + t • u := by
      rw [Algebra.smul_def, Algebra.smul_def]
      unfold β
      field_simp
    rw [hh]
    exact LinearMap.mem_ker.1 ((LinearMap.ker E).add_mem
      ((LinearMap.ker E).smul_mem r hw) ((LinearMap.ker E).smul_mem t hu))
  · intro r
    rw [mul_comm, ← Algebra.smul_def]
    exact LinearMap.mem_ker.1 ((LinearMap.ker P).smul_mem _ hv)

open Module in
/-- Direct application to a Sidon parametrization. Its pair sums are assumed
to be determined by a+b, the projected sum of squares and the projected
cubic carry. No linearity is required of the parametrization. -/
theorem cubic_section_limit {K L G H T : Type} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype L] [AddCommGroup G] [AddCommGroup H] [Module K G] [Module K H]
    [AddCommGroup T] (hd : finrank K L = 3) (E : L →ₗ[K] G) (P : L →ₗ[K] H)
    (hE : finrank K (LinearMap.range E) ≤ 1) (hP : finrank K (LinearMap.range P) ≤ 2)
    (A : Finset L) (j : L → T) (hi : Set.InjOn j ↑A) (hj : IsSidon (j '' (A : Set L)))
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d →
      E (a^2) + E (b^2) = E (c^2) + E (d^2) →
      P (a*b*(a+b)) = P (c*d*(c+d)) → j a + j b = j c + j d) :
    A.card ^ 2 ≤ 4 * Fintype.card K ^ 5 := by
  apply cubic_rank_bound hd E P hE hP A
  intro a ha b hb c hc d hd' hsum he hp
  have hsq : E (a^2) + E (b^2) = E (c^2) + E (d^2) := by
    rw [← map_add, ← map_add, show a^2+b^2 = (a+b)^2 - (a*b+a*b) by ring,
      show c^2+d^2 = (c+d)^2 - (c*d+c*d) by ring, hsum, map_sub, map_sub, map_add, map_add, he]
  have hsum' := h a ha b hb c hc d hd' hsum hsq hp
  rcases hj (j a) ⟨a,ha,rfl⟩ (j c) ⟨c,hc,rfl⟩ (j b) ⟨b,hb,rfl⟩ (j d) ⟨d,hd',rfl⟩ hsum'
    with ⟨h1,-⟩ | ⟨h1,-⟩
  · exact Or.inl (hi ha hc h1)
  · exact Or.inr (hi ha hd' h1)

/-- The remaining high-rank groups have no sufficiently large subquotient of
any of the indicated types. -/
def H4 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
    2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
    (∀ (p m : ℕ), p = 2 ∨ p = 3 ∨ p = 5 →
      ∀ (U : AddSubgroup G) (f : U →+ (Fin m → ZMod (p*p))), Function.Surjective f →
        10000 * (if p = 2 then p^m else if p = 5 then (p^m + 9) / 10 else (p^m + 1) / 2)^2 < Fintype.card G) →
    (∀ (m n : ℕ), m ≠ 0 →
      ∀ (U : AddSubgroup G)
        (f : U →+ ((Fin m → ZMod 9) × (Fin (m*n) → ZMod 3) × (Fin (m*n) → ZMod 3))),
        Function.Surjective f → 10000 * (((3^m-1)/2)*3^(m*n))^2 < Fintype.card G) →
    (∀ (m n : ℕ), m ≠ 0 →
      ∀ (U : AddSubgroup G)
        (f : U →+ ((Fin m → ZMod 25) × (Fin (m*n) → ZMod 5) × (Fin (m*n) → ZMod 5))),
        Function.Surjective f → 10000 * ((5^(m+m*n)+9)/10)^2 < Fintype.card G) →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green31_green_31_variants_abelian_R2.H2 := by
  classical
  intro h₁ h₂ h₃ h₄ G _ _ r d hd he hsize
  have sufficient {V : Type} [AddCommGroup V] (U : AddSubgroup G)
      (f : U →+ V) (hf : Function.Surjective f) (N : ℕ)
      (hbound : Fintype.card G ≤ 10000 * N^2)
      (hex : ∃ S : Finset V, IsSidon (S : Set V) ∧ N ≤ S.card) :
      ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
        0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ) := by
    obtain ⟨S, hS, hcard⟩ := hex
    obtain ⟨T, hT, hTcard⟩ := lift_sidon U f hf S hS
    refine ⟨T, Green31.isGroupSidon_of_isSidon hT, ?_⟩
    have hb : Fintype.card G ≤ 10000 * T.card^2 := by
      rw [hTcard]
      exact hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _))
    have hb' : (Fintype.card G : ℝ) ≤ (100 * (T.card : ℝ)) ^ 2 := by
      rw [mul_pow, show (100 : ℝ)^2 = 10000 by norm_num]
      exact_mod_cast hb
    have hh := Real.sqrt_le_sqrt hb'
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * (T.card : ℝ))] at hh
    linarith
  by_cases h : ∀ (p m : ℕ), p = 2 ∨ p = 3 ∨ p = 5 →
      ∀ (U : AddSubgroup G) (f : U →+ (Fin m → ZMod (p*p))), Function.Surjective f →
        10000 * (if p = 2 then p^m else if p = 5 then (p^m + 9) / 10 else (p^m + 1) / 2)^2 < Fintype.card G
  · by_cases hm : ∀ (m n : ℕ), m ≠ 0 →
      ∀ (U : AddSubgroup G)
        (f : U →+ ((Fin m → ZMod 9) × (Fin (m*n) → ZMod 3) × (Fin (m*n) → ZMod 3))),
        Function.Surjective f → 10000 * (((3^m-1)/2)*3^(m*n))^2 < Fintype.card G
    · by_cases hn : ∀ (m n : ℕ), m ≠ 0 →
      ∀ (U : AddSubgroup G)
        (f : U →+ ((Fin m → ZMod 25) × (Fin (m*n) → ZMod 5) × (Fin (m*n) → ZMod 5))),
        Function.Surjective f → 10000 * ((5^(m+m*n)+9)/10)^2 < Fintype.card G
      · exact h₄ G r d hd he hsize h hm hn
      push Not at hn
      obtain ⟨m,n,hm',U,f,hf,hbound⟩ := hn
      exact sufficient U f hf _ hbound (h₃ m n hm')
    push Not at hm
    obtain ⟨m,n,hm,U,f,hf,hbound⟩ := hm
    exact sufficient U f hf _ hbound (h₂ m n hm)
  push Not at h
  obtain ⟨p, m, hp, U, f, hf, hbound⟩ := h
  exact sufficient U f hf _ hbound (h₁ p m hp)

end OMA.R_Green31_green_31_variants_abelian_R2_H2_R1
