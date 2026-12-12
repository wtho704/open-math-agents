import OMAStatements.S_mo_208020

-- Reduction mo-208020.R2 of Probability of many overlapping zero inner products on a circle
-- Credit: @wtho704
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_208020_R2

open OMA.S_mo_208020

-- Two purely geometric inputs. Below we prove the probability estimate
-- by averaging the cosine of the correlation phase over differences of
-- grid points. This only uses positivity of a square, with no quadrature limit.
-- All random sums, the block embeddings, the estimate outside the short
-- ball, and the final asymptotics are part of this file.

-- Stable graph lattice, short-vector estimate.
-- Follows mathematically from Letwin, Reis and Rothvoss, arXiv:2610.29238v2,
-- Corollary 4.4 (4.6) at s = 1/10 in dimension 2m. Here G is a Gram matrix.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    let stable := fun (T : Fin m → Fin m → ℝ) =>
      ∀ k : ℕ, 0 < k → k ≤ 2*m → ∀ a b : Fin k → Fin m → ℤ,
        let y := fun i p => (∑ j, T p j * (a i j : ℝ)) - b i p
        let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
          ∑ p, ((a i p : ℝ) * a j p / 10000 + 10000 * y i p * y j p)
        0 < G.det → 1 ≤ G.det
    ∀ T : Fin m → Fin m → ℝ, stable T →
      ∀ S : Finset ((Fin m → ℤ) × (Fin m → ℤ)),
        (∀ z ∈ S, (∑ i : Fin m, ((z.1 i : ℝ)^2 / 10000 +
          10000 * ((∑ j, T i j * (z.1 j : ℝ)) - z.2 i)^2)) ≤ (m : ℝ) / 5000) →
        (S.card : ℝ) ≤ Real.exp ((m : ℝ)/4)

-- Exceptional grid frequencies for the negacyclic multiplication matrix
-- precomposed with the involution X ↦ X⁻¹. Only powers of two occur.
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (∃ e : ℕ, m = 2^e) →
    let stable := fun (T : Fin m → Fin m → ℝ) =>
      ∀ k : ℕ, 0 < k → k ≤ 2*m → ∀ a b : Fin k → Fin m → ℤ,
        let y := fun i p => (∑ j, T p j * (a i j : ℝ)) - b i p
        let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
          ∑ p, ((a i p : ℝ) * a j p / 10000 + 10000 * y i p * y j p)
        0 < G.det → 1 ≤ G.det
    let q := (m+1)^2
    let T := fun (u l : Fin m → Fin q) (c a : Fin m) =>
      (if a.val + c.val < m then (1 : ℝ) else -1) *
      (((u (a+c)).val : ℝ) - (l (a+c)).val) / (q : ℝ)
    ∀ l : Fin m → Fin q, ∀ S : Finset (Fin m → Fin q),
      (∀ u ∈ S, ¬stable (T u l)) →
      (S.card : ℝ) ≤ (Fintype.card (Fin m → Fin q) : ℝ) *
        Real.exp (-(m : ℝ) * Real.log m / 4)

-- Exact real Fourier transforms for independent signs and lazy signs.
lemma factor_cos {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p x : ι → A → ℝ) (y : ι → ℝ)
    (h : ∀ i, ∑ a, (p i a : ℂ) * Complex.exp (↑(x i a) * Complex.I) = (y i : ℂ)) :
    ∑ w : ι → A, (∏ i, p i (w i)) * Real.cos (∑ i, x i (w i)) = ∏ i, y i := by
  have hc : ∑ w : ι → A, ((∏ i, p i (w i) : ℝ) : ℂ) *
      Complex.exp (↑(∑ i, x i (w i)) * Complex.I) = ((∏ i, y i : ℝ) : ℂ) := by
    conv_rhs =>
      rw [Complex.ofReal_prod]
      enter [2, i]
      rw [← h]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        Finset.prod_mul_distrib]
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hc

lemma lazy_general {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ∑ w : ι → Fin 3, (∏ i, if w i = 0 then (1/2 : ℝ) else 1/4) * Real.cos (∑ i, (wval (w i) : ℝ) * x i) =
      ∏ i, (1 + Real.cos (x i)) / 2 := by
  apply factor_cos (fun _ a => if a = 0 then 1/2 else 1/4)
      (fun i a => (wval a : ℝ) * x i)
  intro i
  rw [Fin.sum_univ_three]
  norm_num [wval, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, Complex.ofReal_cos, Complex.cos]
  ring

lemma lazy_cos {n : ℕ} (x : Fin n → ℝ) :
    ∑ w : Fin n → Fin 3, weightW w * Real.cos (∑ i, (wval (w i) : ℝ) * x i) =
      ∏ i, (1 + Real.cos (x i)) / 2 := lazy_general x

lemma lazy_blocks {r m : ℕ} (x : Fin r × Fin m → ℝ) :
    ∏ i, (1 + Real.cos (x i)) / 2 =
      ∑ g : Fin r → Fin m → Fin 3, (∏ b, weightW (g b)) *
       Real.cos (∑ b, ∑ a, (wval (g b a) : ℝ) * x (b,a)) := by
  rw [← lazy_general]
  apply Fintype.sum_equiv (Equiv.curry _ _ _)
  intro g
  rw [Fintype.prod_prod_type, Fintype.sum_prod_type]
  rfl

lemma sign_cos {n : ℕ} (x : Fin n → ℝ) :
    ∑ v : Fin n → Bool, (1 / 2 : ℝ)^n * Real.cos (∑ i, x i * (vval (v i) : ℝ)) =
      ∏ i, Real.cos (x i) := by
  have hs := factor_cos (fun _ : Fin n => fun _ : Bool => (1/2 : ℝ))
      (fun i a => x i * (vval a : ℝ)) (fun i => Real.cos (x i)) (by
        intro i
        rw [Fintype.sum_bool]
        norm_num [vval, Complex.ofReal_cos, Complex.cos]
        ring)
  simpa using hs

lemma pos_cos {ι : Type} [Fintype ι] (f : ι → ℝ) :
    0 ≤ ∑ u, ∑ l, Real.cos (f u - f l) := by
  simp_rw [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma drop_prod {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : κ → ι) (hs : Function.Injective s) (f : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    ∏ i, f i ≤ ∏ j, f (s j) := by
  classical
  rw [← Finset.prod_image hs.injOn]
  exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
    (fun i _ => h₀ i) (fun i _ _ => h₁ i)

lemma weight_nonneg {n : ℕ} (w : Fin n → Fin 3) : 0 ≤ weightW w := by
  apply Finset.prod_nonneg
  intro i _
  split <;> norm_num

lemma weight_sum (n : ℕ) : ∑ w : Fin n → Fin 3, weightW w = 1 := by
  simpa using lazy_cos (fun _ : Fin n => 0)

-- In each disjoint interval of length 3m take a reversed block of m columns
-- and a forward block of m sign positions overlapping it at one endpoint.
set_option maxHeartbeats 800000 in
lemma block_indices {n m r : ℕ} (h : 3 * m * r ≤ n) :
    ∃ s t : Fin r × Fin m → Fin n, Function.Injective s ∧ Function.Injective t ∧
      ∀ (b b' : Fin r) (a c : Fin m) (d : Fin (2 * m)),
      (d.val + (s (b',a)).val) % n = (t (b,c)).val ↔ b' = b ∧ d.val = a.val + c.val := by
  have hb (i : Fin r) : 3 * m * i.val + 3 * m ≤ n := by
    simpa [Nat.mul_succ] using (Nat.mul_le_mul_left (3*m) i.isLt).trans h
  have sep (i j : Fin r) (x : ℕ)
      (hi : 3*m*i.val ≤ x) (hi' : x < 3*m*i.val + 3*m)
      (hj : 3*m*j.val ≤ x) (hj' : x < 3*m*j.val + 3*m) : i = j := by
    rcases lt_trichotomy i.val j.val with hlt|he|hgt
    · have hh := Nat.mul_le_mul_left (3*m) hlt
      rw [Nat.mul_succ] at hh
      omega
    · exact Fin.ext he
    · have hh := Nat.mul_le_mul_left (3*m) hgt
      rw [Nat.mul_succ] at hh
      omega
  let s : Fin r × Fin m → Fin n := fun z =>
    ⟨3*m*z.1.val + (m - 1 - z.2.val), by have := hb z.1; omega⟩
  let t : Fin r × Fin m → Fin n := fun z =>
    ⟨3*m*z.1.val + (m - 1 + z.2.val), by have := hb z.1; omega⟩
  refine ⟨s,t, ?_, ?_, ?_⟩
  · rintro ⟨b,a⟩ ⟨b',a'⟩ e
    have he := congrArg Fin.val e
    dsimp [s] at he
    have he' := sep b b' (3*m*b.val+(m-1-a.val)) (by omega) (by omega) (by omega) (by omega)
    subst b'
    congr 1
    omega
  · rintro ⟨b,c⟩ ⟨b',c'⟩ e
    have he := congrArg Fin.val e
    dsimp [t] at he
    have he' := sep b b' (3*m*b.val+(m-1+c.val)) (by omega) (by omega) (by omega) (by omega)
    subst b'
    congr 1
    omega
  · intro b b' a c d
    dsimp [s,t]
    have := hb b'
    rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro he
      have he' := sep b b' (3*m*b.val+(m-1+c.val)) (by omega) (by omega) (by omega) (by omega)
      subst b'
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl,he⟩
      omega

lemma corr_phase {n k : ℕ} (v : Fin n → Bool) (w : Fin n → Fin 3) (F : Fin k → ℝ) :
    ∑ d, F d * (C v w d.val : ℝ) =
    ∑ j, (wval (w j) : ℝ) * ∑ d, F d * (entV v ((d.val + j.val) % n) : ℝ) := by
  unfold C
  simp_rw [← Fin.sum_univ_eq_sum_range]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp [entW, i.isLt, mul_left_comm]

-- Only pairs from a common block survive the second projection.
lemma expand_entry {n : ℕ} (hn : 0 < n) (v : Fin n → Bool) (j : ℕ) (x : ℝ) :
    x * (entV v (j % n) : ℝ) =
      ∑ i, (if j % n = i.val then x else 0) * (vval (v i) : ℝ) := by
  have hl := Nat.mod_lt j hn
  rw [Finset.sum_eq_single (⟨j%n,hl⟩ : Fin n)]
  · simp [entV, hl]
  · intro i _ hi
    have he : j % n ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [he]
  · simp

set_option maxHeartbeats 800000 in
lemma coeff_blocks {n m r : ℕ} (hn : 0 < n)
    (s t : Fin r × Fin m → Fin n)
    (hst : ∀ (b b' : Fin r) (a c : Fin m) (d : Fin (2 * m)),
      (d.val + (s (b',a)).val) % n = (t (b,c)).val ↔ b' = b ∧ d.val = a.val + c.val)
    (F : Fin (2*m) → ℝ) (T : Fin m → Fin m → ℝ)
    (hF : ∀ (c a : Fin m) (d : Fin (2*m)), d.val = a.val+c.val → F d = Real.pi * T c a)
    (g : Fin r → Fin m → Fin 3) :
    ∃ y : Fin n → ℝ,
      (∀ v : Fin n → Bool,
        (∑ b, ∑ a, (wval (g b a) : ℝ) *
          ∑ d, F d * (entV v ((d.val + (s (b,a)).val) % n) : ℝ)) =
        ∑ j, y j * (vval (v j) : ℝ)) ∧
      ∀ (b : Fin r) (c : Fin m), y (t (b,c)) =
        Real.pi * ∑ a, T c a * (wval (g b a) : ℝ) := by
  let y := fun j : Fin n => ∑ b, ∑ a, (wval (g b a) : ℝ) *
    ∑ d, if (d.val + (s (b,a)).val) % n = j.val then F d else 0
  refine ⟨y,?_,?_⟩
  · intro v
    unfold y
    simp_rw [expand_entry hn, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    conv_rhs => rw [Finset.sum_comm]
  · intro b c
    unfold y
    simp_rw [hst]
    rw [Finset.sum_eq_single b]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      let d : Fin (2*m) := ⟨a.val+c.val, by omega⟩
      rw [Finset.sum_eq_single d]
      · rw [if_pos ⟨rfl,rfl⟩, hF c a d rfl]
        ring
      · intro d' _ hd'
        rw [if_neg (fun e => hd' (Fin.ext e.2))]
      · simp
    · intro b' _ hb'
      simp [hb']
    · simp

-- Project twice. The first product is nonnegative, and for the second
-- product we may take absolute values. Then the blocks factor exactly.
lemma single_bounds {m : ℕ} (T : Fin m → Fin m → ℝ) :
    0 ≤ (∑ g : Fin m → Fin 3, weightW g *
      ∏ c, |Real.cos (Real.pi * ∑ a, T c a * (wval (g a) : ℝ))|) ∧
    (∑ g : Fin m → Fin 3, weightW g *
      ∏ c, |Real.cos (Real.pi * ∑ a, T c a * (wval (g a) : ℝ))|) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun g _ => mul_nonneg (weight_nonneg g)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · conv_rhs => rw [← weight_sum m]
    exact Finset.sum_le_sum fun g _ => mul_le_of_le_one_right (weight_nonneg g)
      (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _))

set_option maxHeartbeats 1600000 in
lemma block_bound {n m r : ℕ} (hn : 0 < n) (h : 3 * m * r ≤ n)
    (F : Fin (2*m) → ℝ) (T : Fin m → Fin m → ℝ)
    (hF : ∀ (c a : Fin m) (d : Fin (2*m)), d.val = a.val + c.val → F d = Real.pi * T c a) :
    (∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
      ((1/2 : ℝ)^n * weightW w) * Real.cos (∑ d, F d * (C v w d.val : ℝ))) ≤
    (∑ g : Fin m → Fin 3, weightW g *
      ∏ c, |Real.cos (Real.pi * ∑ a, T c a * (wval (g a) : ℝ))|)^r := by
  obtain ⟨s,t,hs,ht,hst⟩ := block_indices h
  let X := fun (v : Fin n → Bool) (j : Fin n) =>
    ∑ d, F d * (entV v ((d.val + j.val) % n) : ℝ)
  let B := fun g : Fin m → Fin 3 =>
    ∏ c, |Real.cos (Real.pi * ∑ a, T c a * (wval (g a) : ℝ))|
  let Z := fun (v : Fin n → Bool) (g : Fin r → Fin m → Fin 3) =>
    Real.cos (∑ b, ∑ a, (wval (g b a) : ℝ) * X v (s (b,a)))
  let p := (1/2 : ℝ)^n
  calc
    _ ≤ ∑ v : Fin n → Bool, p *
        ∑ g : Fin r → Fin m → Fin 3, (∏ b, weightW (g b)) * Z v g := by
      apply Finset.sum_le_sum
      intro v _
      simp_rw [mul_assoc, ← Finset.mul_sum, corr_phase]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [lazy_cos]
      refine (drop_prod s hs (fun j => (1 + Real.cos (X v j)) / 2) ?_ ?_).trans_eq ?_
      · intro j
        linarith [Real.neg_one_le_cos (X v j)]
      · intro j
        linarith [Real.cos_le_one (X v j)]
      · exact lazy_blocks (fun i => X v (s i))
    _ = ∑ g : Fin r → Fin m → Fin 3, (∏ b, weightW (g b)) *
        ∑ v : Fin n → Bool, p * Z v g := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ g : Fin r → Fin m → Fin 3, (∏ b, weightW (g b)) * ∏ b, B (g b) := by
      apply Finset.sum_le_sum
      intro g _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => weight_nonneg _)
      obtain ⟨y, hy, hy'⟩ := coeff_blocks hn s t hst F T hF g
      unfold Z X p
      simp_rw [hy]
      rw [sign_cos]
      refine (le_abs_self _).trans ?_
      rw [Finset.abs_prod]
      refine (drop_prod t ht (fun j => |Real.cos (y j)|) (fun _ => abs_nonneg _)
        (fun _ => Real.abs_cos_le_one _)).trans_eq ?_
      rw [Fintype.prod_prod_type]
      simp_rw [hy']
      rfl
    _ = _ := by
      have hh := Fintype.prod_sum (fun _ : Fin r => fun g : Fin m → Fin 3 => weightW g * B g)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib] at hh
      exact hh.symm

-- A difference of two independent frequencies gives a nonnegative kernel.
lemma sum_swap4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ v, ∑ w, ∑ l, ∑ u, f v w l u = ∑ l, ∑ u, ∑ v, ∑ w, f v w l u := by
  have hh := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x : α × β => fun y : γ × δ => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using hh

set_option maxHeartbeats 900000 in
lemma mean_bound {n k : ℕ} {G : Type} [Fintype G] [Nonempty G]
    (hk : (k : ℝ) ≤ (n : ℝ) / Real.logb 2 n)
    (f : G → Fin k → ℝ) (A : ℝ)
    (ha : ∀ l, (∑ u, ∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
      ((1/2 : ℝ)^n * weightW w) *
        Real.cos (∑ d, (f u d - f l d) * (C v w d.val : ℝ))) ≤
      (Fintype.card G : ℝ) * A) : prob n ≤ A := by
  classical
  let N := (Fintype.card G : ℝ)
  let p := fun w : Fin n → Fin 3 => (1/2 : ℝ)^n * weightW w
  have hN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ (mul_pos hN hN)
  calc
    _ ≤ ∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3, ∑ l : G, ∑ u : G,
        p w * Real.cos (∑ d, (f u d - f l d) * (C v w d.val : ℝ)) := by
      unfold prob
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
      split
      next h =>
        have hc (d : Fin k) : C v w d.val = 0 := h d.val
          ((Nat.cast_le.mpr d.isLt.le).trans hk)
        simp [hc, N, p]
        exact le_of_eq (by ring)
      next =>
        rw [mul_zero]
        simp_rw [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
        apply mul_nonneg (mul_nonneg (by positivity) (weight_nonneg _))
        rw [Finset.sum_comm]
        exact pos_cos fun u => ∑ d, f u d * (C v w d.val : ℝ)
    _ = ∑ l, ∑ u, ∑ v, ∑ w, p w *
        Real.cos (∑ d, (f u d - f l d) * (C v w d.val : ℝ)) := sum_swap4 _
    _ ≤ ∑ _l : G, N * A := Finset.sum_le_sum fun l _ => ha l
    _ = _ := by simp [N, mul_assoc]

-- Away from the lattice the cosine product is exponentially small.
lemma cos_round (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-2 * (x - round x)^2) := by
  have hπ := Real.pi_pos
  have he : |Real.cos (Real.pi * (x - round x))| = |Real.cos (Real.pi * x)| := by
    rw [mul_sub, mul_comm Real.pi (round x : ℝ), Real.cos_sub, Real.sin_int_mul_pi]
    rw [mul_zero, add_zero, abs_mul, Real.abs_cos_int_mul_pi, mul_one]
  have hl : |Real.pi * (x - round x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round x) hπ.le]
  rw [← he, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp hl))]
  refine (Real.cos_le_one_sub_mul_cos_sq (hl.trans (by linarith))).trans ?_
  refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
  field_simp
  ring

lemma cos_prod_round {m : ℕ} (x : Fin m → ℝ) :
    ∏ i, |Real.cos (Real.pi * x i)| ≤
      Real.exp (-2 * ∑ i, (x i - round (x i))^2) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => cos_round (x i))

lemma weight_max {m : ℕ} (g : Fin m → Fin 3) : weightW g ≤ Real.exp (-(m : ℝ)/2) := by
  calc
    _ ≤ ∏ _i : Fin m, (1/2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro i _
        split <;> norm_num
      · intro i _
        split <;> norm_num
    _ = Real.exp ((m : ℝ) * (-Real.log 2)) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      simp
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) m]

lemma w_small {m : ℕ} (g : Fin m → Fin 3) :
    ∑ i, (wval (g i) : ℝ)^2 ≤ (m : ℝ) := by
  have hb (t : Fin 3) : (wval t : ℝ)^2 ≤ 1 := by
    unfold wval
    split_ifs <;> norm_num
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb (g i))

lemma w_inj : Function.Injective wval := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

lemma cap_sum {ι : Type} [Fintype ι] (S : Finset ι) (f g : ι → ℝ) (B : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hs : ∀ i ∈ S, f i ≤ B) (ht : ∀ i ∉ S, f i ≤ g i) :
    ∑ i, f i ≤ S.card * B + ∑ i, g i := by
  classical
  calc
    _ ≤ ∑ i, ((if i ∈ S then B else 0) + g i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        exact (hs i hi).trans (le_add_of_nonneg_right (hg i))
      · rw [if_neg hi, zero_add]
        exact ht i hi
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp

lemma absorb_two {a b t : ℝ} (ht : 1 ≤ t) (ha : a ≤ -2*t) (hb : b ≤ -2*t) :
    Real.exp a + Real.exp b ≤ Real.exp (-t) := by
  calc
    _ ≤ Real.exp (-2*t) + Real.exp (-2*t) :=
      add_le_add (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hb)
    _ ≤ Real.exp (-2*t) * Real.exp t := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left ((show 2 ≤ t + 1 by linarith).trans
        (Real.add_one_le_exp t)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

-- Inject the remaining lazy vectors into short graph-lattice vectors.
set_option maxHeartbeats 1600000 in
lemma lattice_decay {m : ℕ} (hm : 100000000 ≤ m) (T : Fin m → Fin m → ℝ)
    (hcount : ∀ S : Finset ((Fin m → ℤ) × (Fin m → ℤ)),
        (∀ z ∈ S, (∑ i : Fin m, ((z.1 i : ℝ)^2 / 10000 +
          10000 * ((∑ j, T i j * (z.1 j : ℝ)) - z.2 i)^2)) ≤ (m : ℝ) / 5000) →
        (S.card : ℝ) ≤ Real.exp ((m : ℝ)/4)) :
    (∑ g : Fin m → Fin 3, weightW g *
      ∏ c, |Real.cos (Real.pi * ∑ a, T c a * (wval (g a) : ℝ))|) ≤
      Real.exp (-(m : ℝ) / 100000000) := by
  classical
  let x := fun (g : Fin m → Fin 3) (i : Fin m) => ∑ j, T i j * (wval (g j) : ℝ)
  let E := fun g => ∑ i, (x g i - round (x g i))^2
  let F := fun g => ∏ c, |Real.cos (Real.pi * x g c)|
  let t := (m : ℝ) / 100000000
  let A := Finset.univ.filter fun g => E g ≤ t
  let L := fun g : Fin m → Fin 3 => (fun j => wval (g j), fun i => round (x g i))
  have hi : Function.Injective L := by
    intro g g' h
    exact funext fun j => w_inj (congrFun (congrArg Prod.fst h) j)
  have hA : (A.card : ℝ) ≤ Real.exp ((m : ℝ)/4) := by
    rw [← Finset.card_image_of_injective A hi]
    apply hcount
    intro z hz
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
    have he : E g ≤ t := (Finset.mem_filter.mp hg).2
    change (∑ i, ((wval (g i) : ℝ)^2 / 10000 +
      10000 * (x g i - round (x g i))^2)) ≤ (m : ℝ) / 5000
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    unfold E t at he
    linarith [w_small g]
  have h1 : 1 ≤ t := by
    have hm' : (100000000 : ℝ) ≤ m := by exact_mod_cast hm
    unfold t
    linarith
  calc
    _ ≤ A.card * Real.exp (-(m : ℝ)/2) +
        ∑ g, weightW g * Real.exp (-2*t) := by
      apply cap_sum A (fun g => weightW g * F g)
      · exact fun g => mul_nonneg (weight_nonneg _) (Real.exp_pos _).le
      · intro g _
        exact (mul_le_of_le_one_right (weight_nonneg g)
          (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _))).trans
          (weight_max g)
      · intro g hg
        have he : t < E g := lt_of_not_ge fun he => hg
          (Finset.mem_filter.mpr ⟨Finset.mem_univ g,he⟩)
        exact mul_le_mul_of_nonneg_left ((cos_prod_round (x g)).trans
          (Real.exp_le_exp.mpr (by change -2 * E g ≤ -2 * t; linarith))) (weight_nonneg g)
    _ ≤ Real.exp ((m : ℝ)/4) * Real.exp (-(m : ℝ)/2) + Real.exp (-2*t) := by
      rw [← Finset.sum_mul, weight_sum, one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) _
    _ ≤ _ := by
      rw [← Real.exp_add, neg_div, neg_div]
      apply absorb_two h1
      · unfold t at *
        linarith
      · exact le_rfl

-- The sign change at degree m implements X^m = -1.
set_option maxHeartbeats 2400000 in
lemma grid_bound {n m r : ℕ} (hn : 0 < n) (hm : 100000000 ≤ m)
    (hk : ((2*m : ℕ) : ℝ) ≤ (n : ℝ) / Real.logb 2 n) (hr : 3 * m * r ≤ n)
    (h1 : H1)
    (hbad : let stable := fun (T : Fin m → Fin m → ℝ) =>
      ∀ k : ℕ, 0 < k → k ≤ 2*m → ∀ a b : Fin k → Fin m → ℤ,
        let y := fun i p => (∑ j, T p j * (a i j : ℝ)) - b i p
        let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
          ∑ p, ((a i p : ℝ) * a j p / 10000 + 10000 * y i p * y j p)
        0 < G.det → 1 ≤ G.det
    let q := (m+1)^2
    let T := fun (u l : Fin m → Fin q) (c a : Fin m) =>
      (if a.val + c.val < m then (1 : ℝ) else -1) *
      (((u (a+c)).val : ℝ) - (l (a+c)).val) / (q : ℝ)
    ∀ l : Fin m → Fin q, ∀ S : Finset (Fin m → Fin q),
      (∀ u ∈ S, ¬stable (T u l)) →
      (S.card : ℝ) ≤ (Fintype.card (Fin m → Fin q) : ℝ) *
        Real.exp (-(m : ℝ) * Real.log m / 4)) :
    prob n ≤ Real.exp (-(m : ℝ) * Real.log m / 4) +
        Real.exp ((r : ℝ) * (-(m : ℝ) / 100000000)) := by
  classical
  have hp : 0 < m := by omega
  let stable := fun (T : Fin m → Fin m → ℝ) =>
      ∀ k : ℕ, 0 < k → k ≤ 2*m → ∀ a b : Fin k → Fin m → ℤ,
        let y := fun i p => (∑ j, T p j * (a i j : ℝ)) - b i p
        let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
          ∑ p, ((a i p : ℝ) * a j p / 10000 + 10000 * y i p * y j p)
        0 < G.det → 1 ≤ G.det
  let q := (m+1)^2
  have : Nonempty (Fin q) := ⟨⟨0, by unfold q; positivity⟩⟩
  let T := fun (u l : Fin m → Fin q) (c a : Fin m) =>
      (if a.val + c.val < m then (1 : ℝ) else -1) *
      (((u (a+c)).val : ℝ) - (l (a+c)).val) / (q : ℝ)
  let f := fun (u : Fin m → Fin q) (d : Fin (2*m)) => Real.pi *
    ((if d.val < m then (1 : ℝ) else -1) *
      (u ⟨d.val % m, Nat.mod_lt _ hp⟩).val / (q : ℝ))
  let B := fun (u l : Fin m → Fin q) =>
    ∑ g : Fin m → Fin 3, weightW g *
       ∏ c, |Real.cos (Real.pi * ∑ a, T u l c a * (wval (g a) : ℝ))|
  apply mean_bound hk f
  intro l
  have step (u : Fin m → Fin q) :
      (∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
        ((1/2 : ℝ)^n * weightW w) *
          Real.cos (∑ d, (f u d - f l d) * (C v w d.val : ℝ))) ≤ (B u l)^r := by
    apply block_bound hn hr (fun d => f u d - f l d) (T u l)
    intro c a d hd
    have he : (⟨d.val % m, Nat.mod_lt _ hp⟩ : Fin m) = a + c := by
      apply Fin.ext
      change d.val % m = (a.val + c.val) % m
      rw [hd]
    unfold f T
    rw [he, hd]
    ring
  refine (Finset.sum_le_sum fun u _ => step u).trans ?_
  let S := Finset.univ.filter fun u => ¬stable (T u l)
  let E := Real.exp ((r : ℝ) * (-(m : ℝ) / 100000000))
  have hS : (S.card : ℝ) ≤ (Fintype.card (Fin m → Fin q) : ℝ) *
        Real.exp (-(m : ℝ) * Real.log m / 4) :=
    hbad l S fun _ hu => (Finset.mem_filter.mp hu).2
  have hsmall (u : Fin m → Fin q) (hu : u ∉ S) : (B u l)^r ≤ E := by
    have hs : stable (T u l) := by
      by_contra hc
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
    unfold E
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (single_bounds (T u l)).1
      (lattice_decay hm (T u l) (h1 m hp (T u l) hs)) _
  refine (cap_sum S (fun u => (B u l)^r) (fun _ => E) 1
    (fun _ => (Real.exp_pos _).le) ?_ hsmall).trans ?_
  · intro u _
    exact pow_le_one₀ (single_bounds (T u l)).1 (single_bounds (T u l)).2
  · rw [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
    exact add_le_add_left hS _

-- Choose a dyadic m on the scale n / log n.
open Filter

lemma eventually_large (M : ℕ) : ∀ᶠ n : ℕ in atTop,
    1200000000 ≤ (n : ℝ) ∧ 1 ≤ Real.log n ∧ (M : ℝ) ≤ Real.sqrt n ∧
    32 * Real.log n ≤ Real.sqrt n := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1/32 : ℝ) * ‖x ^ (1/2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound (by norm_num)
  filter_upwards [hn.eventually (eventually_ge_atTop (1200000000 : ℝ)),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_sqrt_atTop.comp hn).eventually (eventually_ge_atTop (M : ℝ)),
    hn.eventually hsmall] with n hN hlog hM hbound
  refine ⟨hN,hlog,hM,?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
  linarith [le_abs_self (Real.log (n:ℝ))]

set_option maxHeartbeats 900000 in
lemma choose_scale {n M : ℕ} (hN : 1200000000 ≤ (n : ℝ))
    (hlog : 1 ≤ Real.log n) (hM : (M : ℝ) ≤ Real.sqrt n)
    (hbound : 32 * Real.log n ≤ Real.sqrt n) :
    ∃ m r : ℕ, M ≤ m ∧ (∃ e : ℕ, m = 2^e) ∧
        ((2*m : ℕ) : ℝ) ≤ (n : ℝ) / Real.logb 2 n ∧ 3 * m * r ≤ n ∧
        (n : ℝ) ≤ 6 * m * r ∧ (n : ℝ) ≤ 64 * m * Real.log m := by
  have hn : 0 < (n : ℝ) := by linarith
  have hlog' : 0 < 16 * Real.log n := by linarith
  have hsq := Real.sq_sqrt hn.le
  have hroot : 1 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hscale : 1 ≤ (n:ℝ) / (16 * Real.log n) := by
    rw [le_div_iff₀ hlog']
    nlinarith
  obtain ⟨e,he,he'⟩ := exists_nat_pow_near hscale (show (1:ℝ) < 2 by norm_num)
  let m : ℕ := 2^e
  have hm : (m:ℝ) = 2^e := by simp [m]
  rw [pow_succ, ← hm, div_lt_iff₀ hlog'] at he'
  rw [← hm, le_div_iff₀ hlog'] at he
  have hl : Real.sqrt n ≤ m := by
    by_contra! hc
    have hle := mul_le_mul hbound hc.le (Nat.cast_nonneg m) (Real.sqrt_nonneg _)
    nlinarith
  have hmpos : 0 < m := by unfold m; positivity
  have hfit : 6*m ≤ n := by
    have : 6 * (m:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast this
  refine ⟨m,n / (3*m),Nat.cast_le.mp (hM.trans hl),⟨e,rfl⟩,?_,Nat.mul_div_le _ _,?_,?_⟩
  · rw [Real.logb, div_div_eq_mul_div, le_div_iff₀ (by linarith : 0 < Real.log n)]
    push_cast
    nlinarith [Real.log_two_gt_d9, mul_nonneg hn.le
      (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  · have hh := Nat.lt_div_mul_add (a := n) (by omega : 0 < 3*m)
    rw [Nat.mul_comm (n / (3*m)), Nat.mul_assoc] at hh
    have h' : n ≤ 6 * m * (n / (3*m)) := by rw [Nat.mul_assoc]; omega
    exact_mod_cast h'
  · have hlogm := Real.log_le_log (by linarith : 0 < Real.sqrt n) hl
    rw [Real.log_sqrt hn.le] at hlogm
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_208020.main := by
  intro h1 h2
  obtain ⟨M,hM⟩ := h2
  refine ⟨1200000000, by norm_num, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_large (max M 100000000)] with n hn
  obtain ⟨hn',hlog,hroot,hbound⟩ := hn
  obtain ⟨m,r,hmax,hpow,hk,hr,hfit,hvol⟩ := choose_scale hn' hlog hroot hbound
  obtain ⟨hm,hm'⟩ := max_le_iff.mp hmax
  have hp : 0 < n := Nat.cast_pos.mp (by linarith : 0 < (n:ℝ))
  refine (grid_bound hp hm' hk hr h1 (hM m hm hpow)).trans ?_
  have hdom : 1 ≤ (n:ℝ) / 1200000000 := by linarith
  refine (absorb_two hdom (by linarith) (by linarith)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end OMA.R_mo_208020_R2
