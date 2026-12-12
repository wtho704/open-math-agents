import OMAStatements.S_mo_509682

open OMA.S_mo_509682

variable {P R J : Type*}

private lemma required (K : P → Set J) (pre : R → P → P) (d : P → P → ℝ)
    (hd : Natural K pre d) : Preserves K pre := by
  intro r x y meet
  by_contra lost
  exact (hd.1 x y _ _ meet lost).not_ge (hd.2 r x y)

private noncomputable def cost (K : P → Set J) (x y : P) : ℝ := by
  classical
  exact if x = y then 0 else if Shares K x y then 1 else 2

private lemma costSelf (K : P → Set J) (x : P) : cost K x x = 0 := by simp [cost]

private lemma costUpper (K : P → Set J) (x y : P) : cost K x y ≤ 2 := by
  unfold cost
  split_ifs <;> norm_num

private lemma costLower (K : P → Set J) {x y : P} (h : x ≠ y) : 1 ≤ cost K x y := by
  unfold cost
  rw [if_neg h]
  split <;> norm_num

private lemma costClose {K : P → Set J} {x y : P} (h : Shares K x y) : cost K x y ≤ 1 := by
  simp only [cost, if_pos h]
  split <;> norm_num

private lemma costFar {K : P → Set J} (ne : ∀ x, (K x).Nonempty)
    {x y : P} (h : ¬ Shares K x y) : cost K x y = 2 := by
  have diff : x ≠ y := by
    rintro rfl
    obtain ⟨i, hi⟩ := ne x
    exact h ⟨i, hi, hi⟩
  simp [cost, diff, h]

private noncomputable abbrev mkCost (K : P → Set J) : PseudoMetricSpace P where
  dist := cost K
  dist_self := costSelf K
  dist_comm := by
    intro x y
    have swap : Shares K x y ↔ Shares K y x := by
      simp only [Shares, and_comm]
    by_cases a : x = y
    · subst y; rfl
    by_cases b : Shares K x y
    · simp [cost, a, Ne.symm a, b, swap.mp b]
    · simp [cost, a, Ne.symm a, b, mt swap.mpr b]
  dist_triangle := by
    intro x y z
    by_cases a : x = y
    · subst y; simp [costSelf]
    by_cases b : y = z
    · subst z; simp [costSelf]
    linarith only [costUpper K x z, costLower K a, costLower K b]

theorem OMA.solution : type_of% @OMA.S_mo_509682.main := by
  constructor
  · intro P R J K pre ne
    constructor
    · rintro ⟨m, nat⟩
      exact required K pre m.dist nat
    · intro hp
      refine ⟨mkCost K, ?_⟩
      change Natural K pre (cost K)
      constructor
      · intro x y u v h h'
        rw [costFar ne h']
        exact (costClose h).trans_lt (by norm_num)
      · intro r x y
        by_cases e : x = y
        · subst y; simp [costSelf]
        by_cases h : Shares K x y
        · exact (costClose (hp r x y h)).trans (costLower K e)
        · rw [costFar ne h]
          exact costUpper _ _ _
  · rintro ⟨m, nat⟩
    let x : Term := .inr (0, 1)
    let y : Term := .inr (0, 2)
    have shared : Shares keys x y := ⟨0, by simp [keys, x], by simp [keys, y]⟩
    have impossible := required keys specialize m.dist nat true x y shared
    simp [Shares, x, y, keys, specialize] at impossible
