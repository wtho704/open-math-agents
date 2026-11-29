import GridCounts

/-! Rigidity of the seams between independently chosen quadrant profiles. -/
namespace GridGluing
open GridProfile OMA.S_oeis_a395110

abbrev Bits (m : ℕ) := Fin m → Bool

def trace {m : ℕ} (b : Bits m) (i : ℕ) := profile m b i m
def rise {m : ℕ} (b : Bits m) (i : ℕ) := profile m b i m-profile m b i (m-1)

theorem rise_only_if (m : ℕ) (b : Bits m) {j : ℕ} (hj : j < m) (zero : b ⟨j,hj⟩=false) :
    rise b (j+1)=0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    let old := fun i : Fin m => b i.castSucc
    have g := profile_good m old
    by_cases last : b (Fin.last m)=true
    · have lt : j < m := by
        by_contra! no; have eq : j=m := by omega
        subst j; change b (Fin.last m)=false at zero; simp_all
      have prior := ih old lt zero
      dsimp only [rise] at prior ⊢
      simp only [profile,last,if_true,Nat.add_sub_cancel,clip,min_self,
        min_eq_left (show j+1 ≤ m+1 by omega),min_eq_left (show m ≤ m+1 by omega)]
      rw [left_form _ (by omega),left_form _ (by omega)]
      simp only [Nat.add_sub_cancel]; dsimp only [old] at prior; omega
    · simp only [rise,profile,last,Bool.false_eq_true,if_false,Nat.add_sub_cancel]
      rw [flat_y g _ (m+1) (by omega)]; ring

theorem trace_bend {m : ℕ} (b : Bits m) (j : ℕ) (lt : j < m) :
    2*trace b (j+1)-trace b j-trace b (j+2)=if b ⟨j,lt⟩ then 1 else 0 := profile_bits m b j lt

theorem last_slope {m : ℕ} (b : Bits (m+1)) :
    trace b (m+1)-trace b m=if b (Fin.last m) then 1 else 0 := by
  have e := trace_bend b m (by omega)
  have g := profile_good (m+1) b
  dsimp [trace] at e ⊢
  rw [g.flat (m+2) _ (by omega)] at e
  change _ = if b (Fin.last m) then 1 else 0 at e
  omega

/-- The lower Laplacian inequality seen from the second quadrant. -/
def Seam {m : ℕ} (p q : Bits m) :=
  ∀ j, j+1 < m →
  0 ≤ (2*trace q (j+1)-trace q j-trace q (j+2))+rise q (j+1)-(trace p (j+1)-trace q (j+1))

theorem seam_curve {m : ℕ} {p q : Bits m} (ok : Seam p q) {j : ℕ} (lt : j+1 < m)
    (pos : 0 < trace p (j+1)-trace q (j+1)) :
    2*(trace p (j+1)-trace q (j+1)) ≤ (trace p j-trace q j)+(trace p (j+2)-trace q (j+2)) := by
  have bq := trace_bend q j (by omega); have bp := trace_bend p j (by omega)
  have h := ok j lt
  cases z : q ⟨j,by omega⟩ with
  | false => rw [rise_only_if m q (by omega) z,z] at *; simp_all
             omega
  | true => rw [z] at bq; split at bp <;> simp_all <;> omega

theorem rises {m : ℕ} (d : ℕ → ℤ) (zero : d 0=0)
    (conv : ∀ j, j+1 < m → 0 < d (j+1) → 2*d (j+1) ≤ d j+d (j+2))
    (j : ℕ) (lt : j < m) (pos : 0 < d (j+1)) : d j < d (j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_contra! bad
    have old := ih (by omega) (by omega)
    have up := conv j (by omega) (by omega); change d (j+2) ≤ d (j+1) at bad; omega

theorem reaches_end {m : ℕ} (d : ℕ → ℤ) (zero : d 0=0)
    (conv : ∀ j, j+1 < m → 0 < d (j+1) → 2*d (j+1) ≤ d j+d (j+2))
    {t : ℕ} (pos : 0 < d t) (le : t ≤ m) : 0 < d m := by
  have positive (k : ℕ) (tk : t ≤ k) (km : k ≤ m) : 0 < d k := by
    induction k with
    | zero =>
      have e : t=0 := by omega
      simpa [e] using pos
    | succ k ih =>
      by_cases e : t=k+1
      · simpa [e] using pos
      have pk := ih (by omega) (by omega)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega : k≠0)
      change 0 < d (x+1) at pk
      have up := rises d zero conv x (by omega) pk
      have cv := conv x (by omega) pk; change 0 < d (x+2); change d x < d (x+1) at up; omega
  exact positive m le le_rfl

theorem zero_trace {m : ℕ} (p q : Bits m) : trace p 0-trace q 0=0 := by
  simp [trace,(profile_good m p).base,(profile_good m q).base]

theorem central_bit {m : ℕ} {p q : Bits (m+1)} (ok : Seam p q) (high : trace q (m+1)<trace p (m+1)) :
    trace p (m+1)-trace p m=1 := by
  have h := rises (m:=m+1) (fun i => trace p i-trace q i) (zero_trace p q)
    (fun _ => seam_curve ok) m (by omega) (by omega)
  have pp := last_slope p; have qq := last_slope q
  split at pp <;> split at qq <;> omega

theorem seam_equal {m : ℕ} {p q : Bits m} (both : Seam p q ∧ Seam q p) (center : trace p m=trace q m) :
    p=q := by
  have le (a b : Bits m) (ok : Seam a b) (e : trace a m=trace b m) (i : ℕ) (hi : i ≤ m) :
      trace a i ≤ trace b i := by
    by_contra! gt
    have h := reaches_end (m:=m) (fun j => trace a j-trace b j) (zero_trace a b)
      (fun _ => seam_curve ok) (t:=i) (by omega) hi
    omega
  have all (i : ℕ) : trace p i=trace q i := by
    by_cases hi : i ≤ m
    · exact le_antisymm (le p q both.1 center i hi) (le q p both.2 center.symm i hi)
    · dsimp [trace]; rw [(profile_good m p).flat i m (by omega),(profile_good m q).flat i m (by omega)]
      exact center
  funext j
  have ep := trace_bend p j.val j.isLt
  have eq := trace_bend q j.val j.isLt
  simp only [all] at ep
  cases hp : p j <;> cases hq : q j <;> simp_all

abbrev Corners (m : ℕ) := Bool → Bool → Bits m

/-- Gluing four profiles cannot create a new solution when all seam and center
Laplacian inequalities hold. Each quadrant may start with a different word. -/
theorem rigid_seams (m : ℕ) (p : Corners (m+1))
    (across : ∀ x y, Seam (p x (!y)) (p x y))
    (down : ∀ x y, Seam (p (!x) y) (p x y))
    (top : ∀ x y,
      2*(trace (p x y) (m+1)-trace (p x y) m)
        +(trace (p x y) (m+1)-trace (p x (!y)) (m+1))
        +(trace (p x y) (m+1)-trace (p (!x) y) (m+1)) ≤ 2) :
    ∀ x y, p x y=p false false := by
  classical
  let v (q : Bool × Bool) := trace (p q.1 q.2) (m+1)
  obtain ⟨⟨u,z⟩,_,mx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have upper (x y : Bool) : v (x,y) ≤ v (u,z) := mx _ (Finset.mem_univ _)
  have spread (x y : Bool) (eq : v (x,y)=v (u,z)) :
      v (x,!y)=v (u,z) ∧ v (!x,y)=v (u,z) := by
    have a := upper x (!y); have b := upper (!x) y
    have ma := top x y
    have reva : Seam (p x y) (p x (!y)) := by simpa using across x (!y)
    have revb : Seam (p x y) (p (!x) y) := by simpa using down (!x) y
    constructor
    · by_contra e
      have bit := central_bit reva (by change v (x,!y)<v (x,y); omega)
      change 2*(trace (p x y) (m+1)-trace (p x y) m)+(v (x,y)-v (x,!y))+(v (x,y)-v (!x,y)) ≤ 2 at ma
      omega
    · by_contra e
      have bit := central_bit revb (by change v (!x,y)<v (x,y); omega)
      change 2*(trace (p x y) (m+1)-trace (p x y) m)+(v (x,y)-v (x,!y))+(v (x,y)-v (!x,y)) ≤ 2 at ma
      omega
  have first := spread u z rfl
  have diag := (spread (!u) z first.2).1
  have eqv (x y : Bool) : v (x,y)=v (u,z) := by
    cases u <;> cases z <;> cases x <;> cases y <;> simp_all
  have sameX (x y : Bool) : p (!x) y=p x y := seam_equal
    ⟨down x y,by simpa using down (!x) y⟩ ((eqv (!x) y).trans (eqv x y).symm)
  have sameY (x y : Bool) : p x (!y)=p x y := seam_equal
    ⟨across x y,by simpa using across x (!y)⟩ ((eqv x (!y)).trans (eqv x y).symm)
  intro x y; cases x <;> cases y
  · rfl
  · exact sameY false false
  · exact sameX false false
  · exact (sameX false true).trans (sameY false false)

end GridGluing
#print axioms GridGluing.rigid_seams
