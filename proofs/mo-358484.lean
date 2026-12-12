import OMAStatements.S_mo_358484

open OMA.S_mo_358484 Filter Topology

private lemma thinBelow (a b : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hb : ∀ n, 0 < b n) : ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, a (u n) < b n := by
  choose N hN using fun n => eventually_atTop.mp (ha.eventually_lt_const (hb n))
  let u : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (m + 1) (N (n + 1)))
  refine ⟨u, strictMono_nat_of_lt_succ (fun n => ?_), fun n => hN n (u n) ?_⟩
  · exact (Nat.lt_succ_self (u n)).trans_le (le_max_left _ _)
  · cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right (u n + 1) _

-- Swap each even index with a chosen odd one, leaving unused odds alone.
private lemma pairPerm (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ σ : Equiv.Perm ℕ, ∀ n, σ (2 * f n + 1) = 2 * n := by
  classical
  let p := fun i : ℕ => if i % 2 = 0 then 2 * f (i / 2) + 1
    else if h : ∃ n, 2 * f n + 1 = i then 2 * h.choose else i
  have even : ∀ n, p (2 * n) = 2 * f n + 1 := by
    intro n
    simp [p]
  have odd : ∀ n, p (2 * f n + 1) = 2 * n := by
    intro n
    have h : ∃ j, 2 * f j + 1 = 2 * f n + 1 := ⟨n, rfl⟩
    have e : h.choose = n := hf.injective (by have := h.choose_spec; omega)
    unfold p
    rw [if_neg (by omega), dif_pos h, e]
  have inv : Function.Involutive p := by
    intro i
    by_cases b : i % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n, i = 2 * n := ⟨i / 2, by omega⟩
      rw [even, odd]
    by_cases h : ∃ n, 2 * f n + 1 = i
    · obtain ⟨n, rfl⟩ := h
      rw [odd, even]
    have e : p i = i := by unfold p; rw [if_neg b, dif_neg h]
    rw [e, e]
  exact ⟨Function.Involutive.toPerm p inv, odd⟩

private lemma reindexTop {f : ℕ → ℕ} (h : Function.Injective f) : Tendsto f atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using h.tendsto_cofinite

theorem OMA.solution : type_of% @OMA.S_mo_358484.main := by
  intro Γ Λ _ _ _ P _ x y hxy g hg conv r hr lim
  let a := separation x y g
  have ha : ∀ n, 0 < a n := fun n =>
    dist_pos.mpr (fun e => hxy (smul_left_cancel (g n) e))
  constructor
  · have hl : Tendsto (fun n : ℕ => r (2 * n + 1)) atTop (𝓝 0) :=
      lim.comp (reindexTop (f := fun n => 2 * n + 1) (by intro i j h; dsimp at h; omega))
    obtain ⟨f, hf, h⟩ := thinBelow _ (fun n => a (2 * n) / (n + 1 : ℝ)) hl
      (fun n => div_pos (ha _) (by positivity))
    obtain ⟨σ, hσ⟩ := pairPerm f hf
    refine ⟨σ, fun n => hg _, conv.comp (reindexTop σ.injective), ?_⟩
    intro C N
    obtain ⟨m, hm⟩ := exists_nat_gt C
    let i := max m N
    have hi : i ≤ f i := hf.id_le i
    have hN : N ≤ i := le_max_right _ _
    have hm' : (m : ℝ) ≤ i := by exact_mod_cast (show m ≤ i from le_max_left _ _)
    refine ⟨2 * f i + 1, by omega, ?_⟩
    change C * r (2 * f i + 1) < a (σ (2 * f i + 1))
    rw [hσ]
    exact (mul_lt_mul_of_pos_right (show C < (i : ℝ) + 1 by linarith) (hr _)).trans
      (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)).mp (h i))
  · obtain ⟨φ, hφ, b⟩ := thinBelow _ r conv hr
    exact ⟨φ, hφ, fun n => hg _, conv.comp hφ.tendsto_atTop, b⟩
