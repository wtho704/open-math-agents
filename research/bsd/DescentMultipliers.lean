import research.bsd.DescentSlope

/-!
The exact multiplier of primary descent at every level, its intrinsic limit,
and its invariance under maps with scalar duals. The descending torsion-image
argument generalizes @ilpoli's binary lemma in Left to Solve note 483510
and PR 116632 to arbitrary primes. @Cameron-Lyons proposed first-level
finiteness and coarse comparison in note 483172.
-/
namespace BSDDescentSlope
open BSDDescentTransport

variable (S : Type*) [AddCommGroup S] (p : ℕ)

/-- The order-p classes that admit an n-fold division by p. -/
def torsionImage (n : ℕ) : AddSubgroup S :=
  Tors S p ⊓ (nsmulAddMonoidHom (α := S) (p^n)).range

/-- The order-dividing-p classes which admit division by every p-power. -/
def persistentTorsion : AddSubgroup S := ⨅ n : ℕ, torsionImage S p n

private def torsionMap (n : ℕ) := (nsmulAddMonoidHom (α := S) (p^n)).comp (Tors S (p^(n+1))).subtype

private theorem torsionMap_range (n : ℕ) : (torsionMap S p n).range = torsionImage S p n := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨?_, ⟨(y:S),rfl⟩⟩
    change p • (p^n • (y:S)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  · rintro ⟨hx,⟨y,rfl⟩⟩
    refine ⟨⟨y,?_⟩,rfl⟩
    change p^(n+1) • y = 0
    rw [pow_succ',mul_smul]
    exact hx

theorem torsion_step (n : ℕ) :
    Nat.card (Tors S (p^(n+1))) = Nat.card (torsionImage S p n) * Nat.card (Tors S (p^n)) := by
  have incl : Tors S (p^n) ≤ Tors S (p^(n+1)) := by
    intro x hx
    change p^(n+1) • x = 0
    rw [pow_succ',mul_smul,show p^n • x = 0 from hx,smul_zero]
  have ker : (torsionMap S p n).ker = (Tors S (p^n)).addSubgroupOf (Tors S (p^(n+1))) := rfl
  have size : Nat.card (torsionMap S p n).ker = Nat.card (Tors S (p^n)) :=
    ker ▸ Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe incl).toEquiv
  have eq := (torsionMap S p n).ker.index_mul_card
  rw [AddSubgroup.index_ker, size, torsionMap_range] at eq
  exact eq.symm

private theorem image_anti : Antitone (torsionImage S p) := antitone_nat_of_succ_le fun n =>
  inf_le_inf_left _ (by
    rintro _ ⟨y,rfl⟩
    refine ⟨p • y, ?_⟩
    change p^n • (p • y) = p^(n+1) • y
    rw [← mul_smul,pow_succ])

private theorem image_finite [Finite (Tors S p)] (n : ℕ) : Finite (torsionImage S p n) :=
  Finite.of_injective (Set.inclusion (show torsionImage S p n ≤ Tors S p from inf_le_left))
    (Set.inclusion_injective _)

theorem torsion_finite [Finite (Tors S p)] (n : ℕ) : Finite (Tors S (p^n)) := by
  apply Nat.finite_of_card_ne_zero
  induction n with
  | zero =>
    have : Subsingleton (Tors S (p^0)) := ⟨fun x y => by
      apply Subtype.ext
      have hx : p^0 • (x:S) = 0 := x.property
      have hy : p^0 • (y:S) = 0 := y.property
      simpa using hx.trans hy.symm⟩
    simp
  | succ n ih =>
    have := image_finite S p n
    rw [torsion_step]
    exact Nat.mul_ne_zero Nat.card_pos.ne' ih

theorem torsionImage_stabilizes [Finite (Tors S p)] :
    ∃ N, ∀ n ≥ N, torsionImage S p n = persistentTorsion S p := by
  have (n : ℕ) := image_finite S p n
  let size (n : ℕ) := Nat.card (torsionImage S p n)
  have anti : Antitone size := fun _ _ h =>
    Nat.card_le_card_of_injective (Set.inclusion (image_anti S p h)) (Set.inclusion_injective _)
  obtain ⟨N,hN⟩ := Nat.sInf_mem (Set.range_nonempty size)
  have fixed (n : ℕ) (hn : N ≤ n) : torsionImage S p n = torsionImage S p N := by
    apply SetLike.coe_injective
    apply (Set.toFinite ((torsionImage S p N : AddSubgroup S) : Set S)).eq_of_subset_of_card_le (image_anti S p hn)
    change size N ≤ size n
    rw [hN]
    exact Nat.sInf_le (Set.mem_range_self n)
  have last : torsionImage S p N = persistentTorsion S p := by
    apply le_antisymm _ (iInf_le _ N)
    apply le_iInf
    intro j
    exact (fixed (max N j) (le_max_left _ _)).ge.trans (image_anti S p (le_max_right _ _))
  exact ⟨N,fun n hn => (fixed n hn).trans last⟩

private theorem persistent_prime_power (hp : p.Prime) [Finite (Tors S p)] :
    ∃ r : ℕ, Nat.card (persistentTorsion S p) = p^r := by
  obtain ⟨N,hN⟩ := torsionImage_stabilizes S p
  rw [← hN N le_rfl]
  have := image_finite S p N
  let : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p (Multiplicative (torsionImage S p N)) := by
    intro x
    refine ⟨1,?_⟩
    change p^1 • x.toAdd = 0
    apply Subtype.ext
    simpa using (show p • ((x.toAdd):S) = 0 from x.toAdd.property.1)
  exact pg.exists_card_eq

variable (A : Type*) [AddCommGroup A]

/-- No limit or unknown threshold appears in the exact multiplier at level n. -/
noncomputable def multiplier (n : ℕ) : ℕ :=
  (layerKernel A p n).index * Nat.card (torsionImage S p n)

/-- The intrinsic exponent requires only A/pA and S[p] to be finite. -/
noncomputable def exponent : ℕ :=
  Nat.log p (stableKernel A p).index + Nat.log p (Nat.card (persistentTorsion S p))

theorem count_step (n : ℕ) : count A S p (n+1) = multiplier S p A n * count A S p n := by
  unfold count multiplier
  rw [quotient_step,torsion_step]
  ac_rfl

/-- Each later multiplier divides every earlier multiplier, including before stabilization. -/
theorem multiplier_dvd {i j : ℕ} (h : i ≤ j) : multiplier S p A j ∣ multiplier S p A i := by
  apply Nat.mul_dvd_mul
  · apply AddSubgroup.index_dvd_of_le
    apply sup_le_sup_left
    intro x hx
    obtain ⟨k,hk⟩ := Nat.pow_dvd_pow p h
    change p^j • x = 0
    rw [hk,Nat.mul_comm,mul_smul,show p^i • x = 0 from hx,smul_zero]
  · exact AddSubgroup.card_dvd_of_le (image_anti S p h)

theorem multiplier_stabilizes (hp : p.Prime) [Finite (BSDDescentTransport.Quot A p)] [Finite (Tors S p)] :
    ∃ N, ∀ n ≥ N, multiplier S p A n = p ^ exponent S p A := by
  obtain ⟨M,hM⟩ := kernel_stabilizes A p
  obtain ⟨N,hN⟩ := torsionImage_stabilizes S p
  obtain ⟨a,ha⟩ := stableIndex_prime_power A p hp
  obtain ⟨b,hb⟩ := persistent_prime_power S p hp
  refine ⟨max M N, fun n h => ?_⟩
  unfold multiplier exponent
  rw [hM n ((le_max_left _ _).trans h),hN n ((le_max_right _ _).trans h),
    ha,hb,Nat.log_pow hp.one_lt,Nat.log_pow hp.one_lt,pow_add]

theorem count_growth (hp : p.Prime) [Finite (BSDDescentTransport.Quot A p)] [Finite (Tors S p)] :
    Grows p (exponent S p A) (count A S p) := by
  obtain ⟨N,hN⟩ := multiplier_stabilizes S p A hp
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · have := quotient_finite A p n
    have := torsion_finite S p n
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  · rw [count_step,hN n hn]

/-- Every finite descent level yields a certified upper bound for the eventual exponent. -/
theorem limit_dvd_multiplier (hp : p.Prime) [Finite (BSDDescentTransport.Quot A p)] [Finite (Tors S p)]
    (n : ℕ) : p ^ exponent S p A ∣ multiplier S p A n := by
  obtain ⟨N,hN⟩ := multiplier_stabilizes S p A hp
  rw [← hN (max N n) (le_max_left _ _)]
  exact multiplier_dvd S p A (le_max_right _ _)

variable {A S p} {B T : Type*} [AddCommGroup B] [AddCommGroup T]

/-- At finite first descent the intrinsic exponent is invariant under maps with scalar duals. -/
theorem exponent_eq_of_duals {u k : ℕ} (hp : p.Prime) (cop : u.Coprime p)
    (P : DualMaps A B (u*p^k)) (Q : DualMaps S T (u*p^k))
    [Finite (BSDDescentTransport.Quot A p)] [Finite (BSDDescentTransport.Quot B p)]
    [Finite (Tors S p)] [Finite (Tors T p)] :
    exponent S p A = exponent T p B := by
  have (n : ℕ) := quotient_finite A p n
  have (n : ℕ) := quotient_finite B p n
  have (n : ℕ) := torsion_finite S p n
  have (n : ℕ) := torsion_finite T p n
  exact growth_exponent_eq P Q cop hp.two_le (count_growth S p A hp) (count_growth T p B hp)

/-- Transfer the same witness and analytic order across equivalent analytic data. -/
theorem transport_witness {u k : ℕ} (hp : p.Prime) (cop : u.Coprime p)
    (P : DualMaps A B (u*p^k)) (Q : DualMaps S T (u*p^k))
    [Finite (BSDDescentTransport.Quot A p)] [Finite (BSDDescentTransport.Quot B p)]
    [Finite (Tors S p)] [Finite (Tors T p)] {W : Type*} {validA validB : W → ℕ → Prop}
    (common : ∀ L a, validA L a ↔ validB L a) (L : W) (a : ℕ) :
    (validA L a ∧ Grows p a (count A S p)) ↔ (validB L a ∧ Grows p a (count B T p)) := by
  have E := exponent_eq_of_duals hp cop P Q
  have uniq {X : ℕ → ℕ} {i j : ℕ} (hi : Grows p i X) (hj : Grows p j X) : i = j :=
    le_antisymm (growth_le (C:=1) hp.two_le hi hj (fun n => by simp))
      (growth_le (C:=1) hp.two_le hj hi (fun n => by simp))
  constructor
  · rintro ⟨v,g⟩
    exact ⟨(common L a).mp v, uniq g (count_growth S p A hp) ▸ E.symm ▸ count_growth T p B hp⟩
  · rintro ⟨v,g⟩
    exact ⟨(common L a).mpr v, uniq g (count_growth T p B hp) ▸ E ▸ count_growth S p A hp⟩

end BSDDescentSlope
