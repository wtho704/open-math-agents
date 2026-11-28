import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2

/-!
The simple odd prime factors of a unitary perfect number form a forest.
An edge from p to q means q divides p + 1. The unitary divisor product
allows each simple odd prime q at most one parent. Bounds on the number
of leaves and the lengths of the chains give a bound on the total number
of prime factors.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1

/-- A finite directed forest has at most depth times leaf count vertices. -/
private theorem forest_card_le (R : ℕ → ℕ → Prop) [DecidableRel R]
    (P : Finset ℕ) (D : ℕ)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, R p q → R r q → p = r)
    (depth : ∀ chain : List ℕ, (∀ p ∈ chain, p ∈ P) →
      chain.IsChain R → chain.length ≤ D) :
    P.card ≤ D * (P.filter (fun p => ∀ q ∈ P, ¬ R p q)).card := by
  classical
  induction D generalizing P with
  | zero =>
      have empty : P = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have impossible := depth [p] (by simpa using hp) (by simp)
        simp at impossible
      simp [empty]
  | succ D ih =>
      let leaves := P.filter (fun p => ∀ q ∈ P, ¬ R p q)
      let trunk := P \ leaves
      have trunk_sub : trunk ⊆ P := Finset.sdiff_subset
      have child (p : ℕ) (hp : p ∈ trunk) : ∃ q ∈ P, R p q := by
        by_contra! none
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨trunk_sub hp, none⟩)
      -- A chain in the trunk can be extended by a child of its final vertex.
      have shorter (chain : List ℕ) (mem : ∀ p ∈ chain, p ∈ trunk)
          (chain_ok : chain.IsChain R) : chain.length ≤ D := by
        by_cases empty : chain = []
        · simp [empty]
        obtain ⟨q, hq, hrel⟩ := child (chain.getLast empty) (mem _ (List.getLast_mem empty))
        have extended : (chain ++ [q]).IsChain R := by
          apply chain_ok.append (by simp)
          simpa [List.getLast?_eq_some_getLast empty] using hrel
        have extended_mem (p : ℕ) (hp : p ∈ chain ++ [q]) : p ∈ P := by
          rcases List.mem_append.mp hp with hp | hp
          · exact trunk_sub (mem p hp)
          · simpa using (List.mem_singleton.mp hp) ▸ hq
        have bound := depth (chain ++ [q]) extended_mem extended
        simpa using bound
      let trunkLeaves := trunk.filter (fun p => ∀ q ∈ trunk, ¬ R p q)
      have children (p : ℕ) (hp : p ∈ trunkLeaves) : ∃ q ∈ leaves, R p q := by
        obtain ⟨hp', no_trunk_child⟩ := Finset.mem_filter.mp hp
        obtain ⟨q, hq, hrel⟩ := child p hp'
        refine ⟨q, ?_, hrel⟩
        by_contra hq'
        exact no_trunk_child q (Finset.mem_sdiff.mpr ⟨hq, hq'⟩) hrel
      -- The unique-parent property makes this choice injective on new leaves.
      let chooseChild (p : ℕ) := if hp : p ∈ trunkLeaves then (children p hp).choose else 0
      have chosen (p : ℕ) (hp : p ∈ trunkLeaves) :
          chooseChild p ∈ leaves ∧ R p (chooseChild p) := by
        simpa [chooseChild, hp] using (children p hp).choose_spec
      have leaf_card : trunkLeaves.card ≤ leaves.card := by
        apply Finset.card_le_card_of_injOn chooseChild
        · exact fun p hp => (chosen p hp).1
        · intro p hp r hr equal
          have hq := (Finset.mem_filter.mp (chosen p hp).1).1
          have hp' := trunk_sub ((Finset.mem_filter.mp hp).1)
          have hr' := trunk_sub ((Finset.mem_filter.mp hr).1)
          exact unique _ hq p hp' r hr' (chosen p hp).2 (equal.symm ▸ (chosen r hr).2)
      have trunk_card : trunk.card ≤ D * trunkLeaves.card :=
        ih trunk (fun q hq p hp r hr => unique q (trunk_sub hq) p (trunk_sub hp) r (trunk_sub hr))
          shorter
      change P.card ≤ (D + 1) * leaves.card
      calc
        P.card = trunk.card + leaves.card := (Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset _ _)).symm
        _ ≤ D * leaves.card + leaves.card :=
          Nat.add_le_add_right (trunk_card.trans (Nat.mul_le_mul_left D leaf_card)) _
        _ = (D + 1) * leaves.card := by ring

private theorem simple_exponent {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) {p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2 \ S) : n.factorization p = 1 := by
  obtain ⟨hp', hpS⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp'
  obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hpN
  have positive := prime.factorization_pos_of_dvd hn dvd
  have not_two : ¬ 2 ≤ n.factorization p := by
    intro exponent
    exact hpS ((hS p).mpr ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn).mpr exponent⟩)
  omega

private theorem unique_parent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    let P := n.primeFactors.erase 2 \ S
    ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p + 1 → q ∣ r + 1 → p = r := by
  dsimp only
  intro q hq p hp r hr left right
  by_contra unequal
  obtain ⟨hq', hqS⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2, hqN⟩ := Finset.mem_erase.mp hq'
  have hqPrime := Nat.prime_of_mem_primeFactors hqN
  have mem_full {x : ℕ} (hx : x ∈ n.primeFactors.erase 2 \ S) : x ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
  have both : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_full hp
    · exact mem_full hr
  have product_dvd :=
    Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) both
  rw [Finset.prod_pair unequal, simple_exponent hn.2.ne' hS hp, simple_exponent hn.2.ne' hS hr,
    pow_one, pow_one, add_comm 1 p, add_comm 1 r,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at product_dvd
  have twice : q ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul left right).trans product_dvd
  have coprime : (q ^ 2).Coprime 2 :=
    ((Nat.coprime_primes hqPrime Nat.prime_two).mpr hq2).pow_left _
  exact hqS ((hS q).mpr ⟨hqPrime, hq2, coprime.dvd_of_dvd_mul_left twice⟩)

/-- An elementary upper bound for a product when every factor has a common lower bound. -/
private theorem product_tail_bound {S : Finset ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hx : 0 < x) (hmin : ∀ p ∈ S, x ≤ f p) :
    x * (∏ p ∈ S, (f p + 1)) ≤ (x + (2 ^ S.card - 1)) * ∏ p ∈ S, f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hfa := hmin a (Finset.mem_insert_self a S)
      have hfpos : 1 ≤ f a := hx.trans_le hfa
      have bound := ih (fun p hp => hmin p (Finset.mem_insert_of_mem hp))
      let c : ℕ := 2 ^ S.card - 1
      have hc : 2 ^ S.card = c + 1 := by
        have : 0 < (2 : ℕ) ^ S.card := by positivity
        dsimp [c]
        omega
      have next : 2 ^ (S.card + 1) - 1 = 2 * c + 1 := by rw [pow_succ, hc]; omega
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, next]
      have hcw : c ≤ c * f a := by simpa using Nat.mul_le_mul_left c hfpos
      have local_bound : (x + c) * (f a + 1) ≤ (x + (2 * c + 1)) * f a := by
        calc
          (x + c) * (f a + 1) = (x + c) * f a + (x + c) := by ring
          _ ≤ (x + c) * f a + (f a + c * f a) :=
            Nat.add_le_add_left (Nat.add_le_add hfa hcw) _
          _ = (x + (2 * c + 1)) * f a := by ring
      calc
        x * ((f a + 1) * ∏ p ∈ S, (f p + 1)) =
            (x * ∏ p ∈ S, (f p + 1)) * (f a + 1) := by ring
        _ ≤ ((x + c) * ∏ p ∈ S, f p) * (f a + 1) := Nat.mul_le_mul_right _ bound
        _ = ((x + c) * (f a + 1)) * ∏ p ∈ S, f p := by ring
        _ ≤ ((x + (2 * c + 1)) * f a) * ∏ p ∈ S, f p :=
          Nat.mul_le_mul_right _ local_bound
        _ = (x + (2 * c + 1)) * (f a * ∏ p ∈ S, f p) := by ring

private theorem prime_power_caps (B d : ℕ) (f : ℕ → ℕ) :
    ∀ (S : Finset ℕ), S.card ≤ B → S.card ≤ d →
      (∀ p ∈ S, 0 < f p) → ∀ u v : ℕ, 0 < u →
      u * (∏ p ∈ S, (f p + 1)) = v * (∏ p ∈ S, f p) →
      ∀ p ∈ S, f p + 1 ≤ (2 ^ B * u) ^ (2 ^ d) := by
  classical
  induction d with
  | zero =>
      intro S _ hcard
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
      simp
  | succ d ih =>
      intro S hB hD hpos u v hu balance p hp
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S f ⟨p, hp⟩
      let c := (2 : ℕ) ^ S.card - 1
      let cap := (2 : ℕ) ^ B * u
      have positive := Finset.prod_pos hpos
      have strict : (∏ p ∈ S, f p) < ∏ p ∈ S, (f p + 1) :=
        Finset.prod_lt_prod_of_nonempty hpos (fun j _ => Nat.lt_succ_self _) ⟨i, hi⟩
      have uv : u + 1 ≤ v := by
        have grown := Nat.mul_lt_mul_of_pos_left strict hu
        rw [balance] at grown
        exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right grown)
      have scaled : f i * v ≤ (f i + c) * u := by
        apply Nat.le_of_mul_le_mul_right ?_ positive
        calc
          (f i * v) * ∏ p ∈ S, f p = f i * (v * ∏ p ∈ S, f p) := by ring
          _ = f i * (u * ∏ p ∈ S, (f p + 1)) := by rw [balance]
          _ = u * (f i * ∏ p ∈ S, (f p + 1)) := by ring
          _ ≤ u * ((f i + c) * ∏ p ∈ S, f p) :=
            Nat.mul_le_mul_left u (product_tail_bound (hpos i hi) hmin)
          _ = ((f i + c) * u) * ∏ p ∈ S, f p := by ring
      have least : f i ≤ c * u := by
        have hb := (Nat.mul_le_mul_left (f i) uv).trans scaled
        simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_le_add_iff_left] using hb
      have least_add : f i + 1 ≤ cap := by
        have hc : c + 1 = (2 : ℕ) ^ S.card := by
          have : 0 < (2 : ℕ) ^ S.card := by positivity
          dsimp [c]
          omega
        calc
          f i + 1 ≤ c * u + u := Nat.add_le_add least hu
          _ = (c + 1) * u := by ring
          _ = 2 ^ S.card * u := by rw [hc]
          _ ≤ cap := Nat.mul_le_mul_right u (pow_le_pow_right₀ (by decide) hB)
      by_cases hpi : p = i
      · subst p
        have cap_pos : 1 ≤ cap := Nat.succ_le_of_lt (by dsimp [cap]; positivity)
        calc
          f i + 1 ≤ cap := least_add
          _ = cap ^ 1 := (pow_one _).symm
          _ ≤ cap ^ (2 ^ (d + 1)) :=
            pow_le_pow_right₀ cap_pos (Nat.succ_le_of_lt (by positivity))
      let T := S.erase i
      have smaller : T.card < S.card := Finset.card_erase_lt_of_mem hi
      have hT : p ∈ T := Finset.mem_erase.mpr ⟨hpi, hp⟩
      have hbalance : (u * (f i + 1)) * (∏ p ∈ T, (f p + 1)) =
          (v * f i) * (∏ p ∈ T, f p) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Finset.mul_prod_erase S (fun j => f j + 1) hi,
          Finset.mul_prod_erase S f hi]
        exact balance
      have recur := ih T (smaller.le.trans hB) (by omega)
        (fun j hj => hpos j (Finset.mem_of_mem_erase hj))
        (u * (f i + 1)) (v * f i) (by positivity) hbalance p hT
      have square : 2 ^ B * (u * (f i + 1)) ≤ cap ^ 2 := by
        dsimp [cap] at least_add ⊢
        rw [← Nat.mul_assoc, pow_two]
        exact Nat.mul_le_mul_left _ least_add
      calc
        f p + 1 ≤ (2 ^ B * (u * (f i + 1))) ^ (2 ^ d) := recur
        _ ≤ (cap ^ 2) ^ (2 ^ d) := Nat.pow_le_pow_left square _
        _ = cap ^ (2 ^ (d + 1)) := by rw [← pow_mul, pow_succ' (2 : ℕ) d]


/-- An explicit version of the fixed-prime-count exponent bound. -/
theorem two_adic_cap {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.primeFactors.card ≤ r) : padicValNat 2 n ≤ r * 2 ^ r := by
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases hd : 2 ∣ n
  · have hp : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
    have positive (p : ℕ) (hp : p ∈ n.primeFactors) :
        0 < p ^ n.factorization p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have balance : 1 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) =
        2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [one_mul, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hn.2.ne']
      simpa only [add_comm] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
    have bound := prime_power_caps r r (fun p => p ^ n.factorization p)
      n.primeFactors hc hc positive 1 2 (by decide) balance 2 hp
    have power : 2 ^ n.factorization 2 ≤ 2 ^ (r * 2 ^ r) := by
      calc
        2 ^ n.factorization 2 ≤ 2 ^ n.factorization 2 + 1 := Nat.le_succ _
        _ ≤ 2 ^ (r * 2 ^ r) := by simpa only [mul_one, ← pow_mul] using bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- Bound the number of simple odd primes with no simple odd child. -/
def H1 : Prop := by
  classical
  exact ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    let P := n.primeFactors.erase 2 \ S
    (P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p + 1)).card ≤ B

/-- Bound the lengths of chains of simple odd prime factors. -/
def H2 : Prop :=
  ∀ K z : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    let P := n.primeFactors.erase 2 \ S
    ∀ chain : List ℕ, (∀ p ∈ chain, p ∈ P) →
      chain.IsChain (fun p q => q ∣ p + 1) → chain.length ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H2 := by
  classical
  intro leavesBound depthBound K z
  obtain ⟨B, hB⟩ := leavesBound K z
  obtain ⟨D, hD⟩ := depthBound K z
  let r := K + D * B + 1
  refine ⟨r * 2 ^ r, fun n hn hnonsq S hS hnot hK hz => ?_⟩
  let P := n.primeFactors.erase 2 \ S
  have leaves : (P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p + 1)).card ≤ B :=
    hB n hn hnonsq S hS hnot hK hz
  have depth := hD n hn hnonsq S hS hnot hK hz
  have simple_card : P.card ≤ D * B :=
    (forest_card_le (fun p q => q ∣ p + 1) P D (unique_parent hn hS) depth).trans
      (Nat.mul_le_mul_left D leaves)
  have full : n.primeFactors ⊆ insert 2 (S ∪ P) := by
    intro x hx
    by_cases hx2 : x = 2
    · exact Finset.mem_insert.mpr (Or.inl hx2)
    by_cases hxS : x ∈ S
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ hxS))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx2, hx⟩, hxS⟩)))
  have total : n.primeFactors.card ≤ K + D * B + 1 := calc
    n.primeFactors.card ≤ (insert 2 (S ∪ P)).card := Finset.card_le_card full
    _ ≤ (S ∪ P).card + 1 := Finset.card_insert_le _ _
    _ ≤ S.card + P.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ K + D * B + 1 := Nat.add_le_add_right (Nat.add_le_add hK simple_card) _
  exact two_adic_cap hn total

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1
