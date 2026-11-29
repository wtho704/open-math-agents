import research.bsd.DescentTransport
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Log

/-!
The quotient half of primary descent for an arbitrary abelian group.
Only the first quotient A/pA is assumed finite. Every successive ratio
is the index of pA + A[p^n], and the stationary ratio is the index of
pA + A[p^∞]. This identifies the exponent without finite generation.
-/
namespace BSDDescentSlope
open BSDDescentTransport

variable (A : Type*) [AddCommGroup A] (p : ℕ)

private abbrev image (t : ℕ) := (nsmulAddMonoidHom (α := A) t).range

def layerKernel (n : ℕ) : AddSubgroup A := image A p ⊔ Tors A (p^n)

def primaryTorsion : AddSubgroup A := ⨆ n : ℕ, Tors A (p^n)

def stableKernel : AddSubgroup A := image A p ⊔ primaryTorsion A p

private theorem tors_mono : Monotone (fun n : ℕ => Tors A (p^n)) :=
  monotone_nat_of_le_succ fun n x hx => by
    change p^n • x = 0 at hx
    change p^(n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]

private theorem kernel_mono : Monotone (layerKernel A p) :=
  fun _ _ h => sup_le_sup_left (tors_mono A p h) _

private def layerMap (n : ℕ) : A →+ BSDDescentTransport.Quot A (p^(n+1)) :=
  (QuotientAddGroup.mk' _).comp (nsmulAddMonoidHom (p^n))

private theorem layerMap_ker (n : ℕ) : (layerMap A p n).ker = layerKernel A p n := by
  ext x
  change (↑(p^n • x) : BSDDescentTransport.Quot A (p^(n+1))) = 0 ↔ x ∈ image A p ⊔ Tors A (p^n)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy⟩
    change p^(n+1) • y = p^n • x at hy
    refine ⟨p • y, ⟨y,rfl⟩, x - p • y, ?_, by abel⟩
    change p^n • (x - p • y) = 0
    rw [smul_sub, ← mul_smul, ← pow_succ, hy, sub_self]
  · rintro ⟨_,⟨y,rfl⟩,z,hz,rfl⟩
    change p^n • z = 0 at hz
    refine ⟨y, ?_⟩
    change p^(n+1) • y = p^n • (p • y + z)
    rw [smul_add, hz, add_zero, ← mul_smul, pow_succ]

private def levelMap (n : ℕ) : BSDDescentTransport.Quot A (p^(n+1)) →+ BSDDescentTransport.Quot A (p^n) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id A) (by
    rintro _ ⟨y,rfl⟩
    refine ⟨p • y, ?_⟩
    change p^n • (p • y) = p^(n+1) • y
    rw [← mul_smul,pow_succ])

private theorem levelMap_surj (n : ℕ) : Function.Surjective (levelMap A p n) := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact ⟨QuotientAddGroup.mk' _ y, rfl⟩

private theorem levelMap_ker (n : ℕ) : (levelMap A p n).ker = (layerMap A p n).range := by
  ext x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  constructor
  · intro hy
    change (↑y : BSDDescentTransport.Quot A (p^n)) = 0 at hy
    obtain ⟨z,rfl⟩ := (QuotientAddGroup.eq_zero_iff _).mp hy
    exact ⟨z,rfl⟩
  · rintro ⟨z,hz⟩
    rw [← hz]
    change (↑(p^n • z) : BSDDescentTransport.Quot A (p^n)) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩

/-- Valid at all levels, for every base, even when the groups are infinite
(with the usual convention for Nat.card). -/
theorem quotient_step (n : ℕ) :
    Nat.card (BSDDescentTransport.Quot A (p^(n+1))) =
      (layerKernel A p n).index * Nat.card (BSDDescentTransport.Quot A (p^n)) := by
  have h := (levelMap A p n).ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (levelMap_surj A p n),
    AddSubgroup.card_top, levelMap_ker, ← AddSubgroup.index_ker, layerMap_ker] at h
  exact h.symm

private theorem layerIndex_pos [Finite (BSDDescentTransport.Quot A p)] (n : ℕ) :
    0 < (layerKernel A p n).index := by
  apply Nat.pos_of_ne_zero
  exact ne_zero_of_dvd_ne_zero (Nat.card_pos (α := BSDDescentTransport.Quot A p)).ne'
    (AddSubgroup.index_dvd_of_le (show image A p ≤ layerKernel A p n from le_sup_left))

theorem quotient_finite [Finite (BSDDescentTransport.Quot A p)] (n : ℕ) :
    Finite (BSDDescentTransport.Quot A (p^n)) := by
  apply Nat.finite_of_card_ne_zero
  induction n with
  | zero =>
    have top : image A (p^0) = ⊤ := (AddSubgroup.eq_top_iff' _).mpr fun x => ⟨x, by change p ^ 0 • x = x; simp⟩
    change (image A (p^0)).index ≠ 0
    rw [top, AddSubgroup.index_top]
    decide
  | succ n ih =>
    rw [quotient_step]
    exact Nat.mul_ne_zero (layerIndex_pos A p n).ne' ih

/-- The finite-index increasing kernels eventually equal pA + A[p^∞]. -/
theorem kernel_stabilizes [Finite (BSDDescentTransport.Quot A p)] :
    ∃ N, ∀ n ≥ N, layerKernel A p n = stableKernel A p := by
  let size (n : ℕ) := (layerKernel A p n).index
  have anti : Antitone size := fun i j h =>
    Nat.le_of_dvd (layerIndex_pos A p i) (AddSubgroup.index_dvd_of_le (kernel_mono A p h))
  obtain ⟨N,hN⟩ := Nat.sInf_mem (Set.range_nonempty size)
  have fixed (n : ℕ) (hn : N ≤ n) : layerKernel A p n = layerKernel A p N := by
    have eq : size n = size N := le_antisymm (anti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
    have incl := kernel_mono A p hn
    apply le_antisymm _ incl
    apply AddSubgroup.relIndex_eq_one.mp
    apply Nat.eq_of_mul_eq_mul_right (layerIndex_pos A p n)
    rw [one_mul, AddSubgroup.relIndex_mul_index incl]
    exact eq.symm
  have last : stableKernel A p = layerKernel A p N := by
    apply le_antisymm
    · apply sup_le le_sup_left
      apply iSup_le
      intro j
      exact le_trans (show Tors A (p^j) ≤ layerKernel A p j from le_sup_right)
        ((kernel_mono A p (le_max_right N j)).trans (fixed (max N j) (le_max_left _ _)).le)
    · apply sup_le_sup_left
      exact le_iSup (fun n : ℕ => Tors A (p^n)) N
  exact ⟨N, fun n hn => (fixed n hn).trans last.symm⟩

/-- The stable quotient is elementary at p, and its size is a power of p. -/
theorem stableIndex_prime_power (hp : p.Prime) [Finite (BSDDescentTransport.Quot A p)] :
    ∃ r : ℕ, (stableKernel A p).index = p^r := by
  let W := A ⧸ stableKernel A p
  have : Finite W := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero
    (Nat.card_pos (α := BSDDescentTransport.Quot A p)).ne'
    (AddSubgroup.index_dvd_of_le (show image A p ≤ stableKernel A p from le_sup_left)))
  let : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p (Multiplicative W) := by
    intro x
    refine ⟨1, ?_⟩
    change p^1 • x.toAdd = 0
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective (stableKernel A p) x.toAdd
    rw [pow_one, ← hy, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((show image A p ≤ stableKernel A p from le_sup_left) ⟨y,rfl⟩)
  exact pg.exists_card_eq

/-- Exact intrinsic growth exponent assuming only finiteness of the first quotient. -/
theorem quotient_growth (hp : p.Prime) [Finite (BSDDescentTransport.Quot A p)] :
    Grows p (Nat.log p (stableKernel A p).index) (fun n => Nat.card (BSDDescentTransport.Quot A (p^n))) := by
  obtain ⟨N,hN⟩ := kernel_stabilizes A p
  obtain ⟨r,hr⟩ := stableIndex_prime_power A p hp
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · let := quotient_finite A p n
    exact Nat.card_pos.ne'
  · dsimp only
    rw [quotient_step, hN n hn, hr, Nat.log_pow hp.one_lt]

end BSDDescentSlope
