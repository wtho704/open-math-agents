import OMAStatements.S_oeis_a223499
/-!
# Counting three-column arrays colored by the triangular prism

The 54 admissible rows split into four classes. Their extension counts
give an inhomogeneous second-order recurrence, whose characteristic roots
are 7 plus or minus the square root of 39.

Source: https://oeis.org/A223499
Credit: @wtho704
-/
namespace OMA.GridGrowth
open OMA.S_oeis_a223499 Finset PowerSeries

private abbrev Row := Fin 6 × Fin 6 × Fin 6
private abbrev Valid {n : ℕ} (P : Row → Prop) (f : Fin n → Row) :=
  (∀ i, hrow (f i)) ∧ (∀ i j : Fin n, j.val = i.val+1 → ok (f i) (f j)) ∧
  ∀ i : Fin n, i.val = 0 → P (f i)

private abbrev Arrays (n : ℕ) (P : Row → Prop) := {f : Fin n → Row // Valid P f}
private abbrev Heads (P : Row → Prop) := {r : Row // hrow r ∧ P r}

private theorem valid_cons {n : ℕ} {P : Row → Prop} {r : Row} {f : Fin n → Row} :
    Valid P (Fin.cons r f) ↔ (hrow r ∧ P r) ∧ Valid (ok r) f := by
  constructor
  · rintro ⟨hh,hn,hp⟩
    refine ⟨⟨by simpa using hh 0, by simpa using hp 0 rfl⟩,
      fun i => by simpa using hh i.succ, ?_, ?_⟩
    · intro i j e
      simpa using hn i.succ j.succ (by simpa using e)
    · intro i e
      simpa using hn 0 i.succ (by simp [e])
  · rintro ⟨⟨hr,hp⟩,hh,hn,hf⟩
    refine ⟨Fin.cases (by simpa using hr) (fun i => by simpa using hh i), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · intro j
        refine Fin.cases (by simp) (fun l h => ?_) j
        simpa using hf l (by simpa using h)
      · intro j
        refine Fin.cases (by simp) (fun l h => ?_) j
        simpa using hn k l (by simpa using h)
    · intro i
      exact Fin.cases (by simp [hp]) (fun j => by simp) i

private def split {n : ℕ} (P : Row → Prop) :
    Arrays (n+1) P ≃ (Σ r : Heads P, Arrays n (ok r.val)) where
  toFun a := by
    have h := valid_cons.mp (show Valid P (Fin.cons (a.val 0) (Fin.tail a.val)) by
      rw [Fin.cons_self_tail]; exact a.property)
    exact ⟨⟨a.val 0,h.1⟩,⟨Fin.tail a.val,h.2⟩⟩
  invFun a := ⟨Fin.cons a.1.val a.2.val,valid_cons.mpr ⟨a.1.property,a.2.property⟩⟩
  left_inv a := Subtype.ext (Fin.cons_self_tail _)
  right_inv := by
    rintro ⟨⟨r,hr⟩,⟨f,hf⟩⟩
    rfl

private def count (n : ℕ) (P : Row → Prop) [DecidablePred P] : ℤ :=
  Fintype.card (Arrays n P)

private theorem advance (n : ℕ) (P : Row → Prop) [DecidablePred P] :
    count (n+1) P = ∑ r : Heads P, count n (ok r.val) := by
  simp only [count, Fintype.card_congr (split (n := n) P), Fintype.card_sigma,Nat.cast_sum]

private theorem empty (P : Row → Prop) [DecidablePred P] : count 0 P = 1 := by
  let e : Arrays 0 P ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    left_inv := fun _ => Subtype.ext (funext fun i => i.elim0)
    right_inv := fun _ => rfl }
  simp [count,Fintype.card_congr e]

private def initial (r : Row) : Prop := r.1 = 0
private instance : DecidablePred initial := fun _ => inferInstanceAs (Decidable (_ = _))

private theorem original (n : ℕ) : (a n : ℤ) = count n initial := by
  unfold a count
  rw [Fintype.card_subtype]
  rfl


/- The graph is two triangles joined by a matching. Separate a row by
whether its endpoints coincide and whether their edges cross the matching. -/
private def kind (r : Row) : Fin 4 :=
  if r.1 = r.2.2 then (if r.1.val/3 = r.2.1.val/3 then 0 else 1)
  else if r.1.val/3 = r.2.2.val/3 then 2 else 3

private def degree (r : Row) : ℤ :=
  match (kind r).val with
  | 0 => 14
  | 1 => 17
  | 2 => 9
  | _ => 13

private def bias (r : Row) : ℤ :=
  match (kind r).val with
  | 1 => 1
  | 2 => -1
  | _ => 0

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
private theorem local_checks : ∀ r : Row, hrow r →
    (∑ _ : Heads (ok r), (1 : ℤ)) = degree r ∧
    (∑ s : Heads (ok r), degree s.val) + 10 = 14 * degree r + bias r ∧
    (∑ s : Heads (ok r), bias s.val) = bias r := by decide +kernel

private theorem start_checks :
    (∑ _ : Heads initial, (1 : ℤ)) = 9 ∧
    (∑ r : Heads initial, degree r.val) = 115 ∧
    (∑ r : Heads initial, bias r.val) = -1 := by decide +kernel

private theorem one (r : Row) (h : hrow r) : count 1 (ok r) = degree r := by
  rw [advance 0]
  simpa only [empty] using (local_checks r h).1

private theorem row_rec (n : ℕ) (r : Row) (hr : hrow r) :
    count (n+2) (ok r) + 10 * count n (ok r) =
      14 * count (n+1) (ok r) + bias r := by
  induction n generalizing r with
  | zero =>
    rw [advance 1,empty,one r hr]
    have he : (∑ s : Heads (ok r), count 1 (ok s.val)) =
        ∑ s : Heads (ok r), degree s.val :=
      sum_congr rfl (fun s _ => one s.val s.property.1)
    rw [he]
    simpa using (local_checks r hr).2.1
  | succ n ih =>
    rw [advance (n+2),advance n,advance (n+1),← (local_checks r hr).2.2]
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun s _ => ih s.val s.property.1)

private theorem first : (a 1 : ℤ) = 9 := by
  rw [original,advance 0]
  simpa only [empty] using start_checks.1

private theorem second : (a 2 : ℤ) = 115 := by
  rw [original,advance 1]
  convert start_checks.2.1 using 1
  exact sum_congr rfl (fun r _ => one r.val r.property.1)

/-- All three-column arrays satisfy a second-order inhomogeneous recurrence. -/
theorem grid_recurrence (n : ℕ) :
    (a (n+3) : ℤ) + 10 * a (n+1) = 14 * a (n+2) - 1 := by
  simp only [original]
  rw [advance (n+2),advance n,advance (n+1),sub_eq_add_neg,← start_checks.2.2]
  simp only [mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun r _ => row_rec n r.val r.property.1)


private theorem series_of_recurrence (s : ℕ → ℚ) (h1 : s 1=9) (h2 : s 2=115)
    (rr : ∀ n : ℕ, s (n+3) + 10*s (n+1) = 14*s (n+2)-1) :
    PowerSeries.mk (fun n => if n=0 then 0 else s n) *
      ((1 - PowerSeries.X) * (1 - 14 * PowerSeries.X + 10 * PowerSeries.X ^ 2)) =
    PowerSeries.X * (9 - 20 * PowerSeries.X + 10 * PowerSeries.X ^ 2) := by
  let G := PowerSeries.mk (fun n => if n=0 then 0 else s n)
  let X : ℚ⟦X⟧ := PowerSeries.X
  have h3 : s 3 = 1519 := by
    have h := rr 0
    change s 3 + 10*s 1 = 14*s 2 - 1 at h
    rw [h1,h2] at h
    linarith
  change G * ((1-X)*(1-14*X+10*X^2)) = X*(9-20*X+10*X^2)
  calc
    _ = G - PowerSeries.C 15 * (G * X^1) + PowerSeries.C 24 * (G * X^2) -
        PowerSeries.C 10 * (G * X^3) := by simp only [map_ofNat]; ring
    _ = PowerSeries.C 9 * X^1 - PowerSeries.C 20 * X^2 + PowerSeries.C 10 * X^3 := by
      ext n
      simp only [X,G,map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_C,PowerSeries.coeff_mk]
      match n with
      | 0 | 1 | 2 | 3 => norm_num [h1,h2,h3]
      | k+4 =>
        have u := rr k
        have v := rr (k+1)
        simp (disch := omega) [
          show k+4-1=k+3 by omega,show k+4-2=k+2 by omega,show k+4-3=k+1 by omega]
        linarith only [u,v]
    _ = _ := by simp only [map_ofNat]; ring

private def numerator (t : ℝ) (n : ℕ) : ℝ :=
  13 + (13-2*t)*(7-t)^n + (7+t)^n*(13+2*t)

private theorem numerator_rec (t : ℝ) (ht : t^2=39) (n : ℕ) :
    numerator t (n+2) + 10*numerator t n = 14*numerator t (n+1) - 39 := by
  have hm : (7-t)^2+10=14*(7-t) := by nlinarith only [ht]
  have hp : (7+t)^2+10=14*(7+t) := by nlinarith only [ht]
  simp only [numerator,pow_add,pow_one]
  linear_combination (13-2*t)*(7-t)^n*hm + (7+t)^n*(13+2*t)*hp

private theorem numerators (t : ℝ) (ht : t^2=39) (n : ℕ) :
    39*(a (n+1) : ℝ) = numerator t (n+1) ∧
    39*(a (n+2) : ℝ) = numerator t (n+2) := by
  induction n with
  | zero =>
    have h1 : (a 1 : ℝ) = 9 := by exact_mod_cast first
    have h2 : (a 2 : ℝ) = 115 := by exact_mod_cast second
    change 39*(a 1 : ℝ) = numerator t 1 ∧ 39*(a 2 : ℝ) = numerator t 2
    rw [h1,h2]
    constructor <;> norm_num [numerator] <;> nlinarith only [ht]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have h : (a (n+3) : ℝ) + 10*a (n+1) = 14*a (n+2) - 1 := by
      exact_mod_cast grid_recurrence n
    linarith only [ih.1,ih.2,numerator_rec t ht (n+1),h]

end OMA.GridGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a223499.main := by
  constructor
  · apply OMA.GridGrowth.series_of_recurrence (fun n => (OMA.S_oeis_a223499.a n : ℚ))
    · exact_mod_cast OMA.GridGrowth.first
    · exact_mod_cast OMA.GridGrowth.second
    · intro n
      exact_mod_cast OMA.GridGrowth.grid_recurrence n
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    have h := (OMA.GridGrowth.numerators (Real.sqrt 39) (Real.sq_sqrt (by norm_num)) k).1
    apply (eq_div_iff (by norm_num)).2
    simpa [OMA.GridGrowth.numerator,mul_comm] using h
