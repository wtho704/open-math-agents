import research.bsd.RationalDescent

/-! Removing, inserting, or changing finitely many Euler factors in the transfer
theorems. A factor may have poles or zeros elsewhere; it must be an analytic
unit at the central point and nonzero on the agreement half-plane. -/

open CategoryTheory TopRep BSDDescentTransport BSDDescentSlope
open BSDEllipticTransport BSDRationalDescent

namespace BSDEulerFactors

structure UnitFactor (U : ℂ → ℂ) : Prop where
  mero : Meromorphic U
  central : AnalyticAt ℂ U 1
  nonzero : U 1 ≠ 0
  right : ∀ z : ℂ, 3/2 < z.re → U z ≠ 0

theorem UnitFactor.one : UnitFactor (1 : ℂ → ℂ) :=
  ⟨fun _ => analyticAt_const.meromorphicAt,analyticAt_const,one_ne_zero,fun _ _ => one_ne_zero⟩

theorem UnitFactor.mul {U V : ℂ → ℂ} (hU : UnitFactor U) (hV : UnitFactor V) : UnitFactor (U*V) :=
  ⟨hU.mero.mul hV.mero,hU.central.mul hV.central,mul_ne_zero hU.nonzero hV.nonzero,
    fun z hz => mul_ne_zero (hU.right z hz) (hV.right z hz)⟩

theorem UnitFactor.inv {U : ℂ → ℂ} (h : UnitFactor U) : UnitFactor U⁻¹ :=
  ⟨h.mero.inv,h.central.inv h.nonzero,inv_ne_zero h.nonzero,fun z hz => inv_ne_zero (h.right z hz)⟩

theorem UnitFactor.prod {ι : Type*} (t : Finset ι) (U : ι → ℂ → ℂ)
    (h : ∀ i ∈ t, UnitFactor (U i)) : UnitFactor (∏ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [UnitFactor.one]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- In particular every local linear factor with |α| < q is permitted,
including the good-prime bound |α| = sqrt q and the bad-prime values ±1. -/
theorem localEulerUnit {q : ℝ} (hq : 1 < q) {α : ℂ} (ha : ‖α‖ < q) :
    UnitFactor (fun s : ℂ => 1 - α*(q:ℂ)^(-s)) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hq0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
  have analytic (z : ℂ) : AnalyticAt ℂ (fun s : ℂ => 1 - α*(q:ℂ)^(-s)) z := by
    simp only [Complex.cpow_def_of_ne_zero hq0]
    fun_prop
  have nz (z : ℂ) (hz : 1 ≤ z.re) : 1 - α*(q:ℂ)^(-z) ≠ 0 := by
    have bound : ‖(q:ℂ)^(-z)‖ ≤ q⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hqpos, Complex.neg_re]
      calc q^(-z.re) ≤ q^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hz)
           _ = q⁻¹ := Real.rpow_neg_one q
    have small : ‖α*(q:ℂ)^(-z)‖ < 1 := calc
      _ = ‖α‖ * ‖(q:ℂ)^(-z)‖ := norm_mul _ _
      _ ≤ ‖α‖ * q⁻¹ := mul_le_mul_of_nonneg_left bound (norm_nonneg _)
      _ < 1 := by rwa [← div_eq_mul_inv,div_lt_one hqpos]
    intro eq
    rw [← sub_eq_zero.mp eq,norm_one] at small
    exact (lt_irrefl _ small)
  exact ⟨fun z => (analytic z).meromorphicAt,analytic _,nz 1 (by simp),fun s hs => nz s (by linarith)⟩

private def continuation (F L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = F s

private theorem transfer {C D U L : ℂ → ℂ} (u : UnitFactor U)
    (h : ∀ s : ℂ, 3/2 < s.re → D s = U s * C s) (cont : continuation C L) :
    continuation D (U*L) ∧ meromorphicOrderAt (U*L) 1 = meromorphicOrderAt L 1 := by
  refine ⟨⟨u.mero.mul cont.1, fun s hs => ?_⟩, meromorphicOrderAt_mul_of_ne_zero u.central u.nonzero⟩
  exact (congrArg (U s * ·) (cont.2 s hs)).trans (h s hs).symm

private theorem reverseSeries {C D U : ℂ → ℂ} (u : UnitFactor U)
    (h : ∀ s : ℂ, 3/2 < s.re → D s = U s * C s) (s : ℂ) (hs : 3/2 < s.re) :
    C s = U⁻¹ s * D s := by
  rw [h s hs]
  exact (inv_mul_cancel_left₀ (u.right s hs) _).symm

/-- A finite change of Euler factors preserves the original weak BSD property
under geometric scalar duals. This also applies to non-finite meromorphic
corrections satisfying the same explicit conditions. -/
theorem weak_iff_of_factor {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {C D : WeierstrassCurve.Affine K} {m : ℕ} (hm : m ≠ 0)
    (f : C.galoisRepresentation ⟶ D.galoisRepresentation)
    (g : D.galoisRepresentation ⟶ C.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _)
    {U : ℂ → ℂ} (u : UnitFactor U)
    (h : ∀ s : ℂ, 3/2 < s.re → D.LSeries s = U s * C.LSeries s) :
    weakFor C ↔ weakFor D := by
  have ranks : Module.finrank ℤ C.Point = Module.finrank ℤ D.Point :=
    congrArg Cardinal.toNat (rank_eq_of_dual (pointDual _ f g fg gf) hm)
  constructor
  · rintro ⟨L,hL,a⟩
    obtain ⟨hL',ha⟩ := transfer u h hL
    exact ⟨U*L,hL',ha.trans (ranks ▸ a)⟩
  · rintro ⟨L,hL,a⟩
    obtain ⟨hL',ha⟩ := transfer u.inv (reverseSeries u h) hL
    exact ⟨U⁻¹*L,hL',ha.trans (ranks.symm ▸ a)⟩

private theorem growth_iff {A B S T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup S]
    [AddCommGroup T] [Finite (BSDDescentTransport.Quot A 2)] [Finite (BSDDescentTransport.Quot B 2)]
    [Finite (Tors S 2)] [Finite (Tors T 2)] {m : ℕ} (hm : m ≠ 0)
    (P : DualMaps A B m) (Q : DualMaps S T m) (a : ℕ) :
    Grows 2 a (count A S 2) ↔ Grows 2 a (count B T 2) := by
  obtain ⟨k,v,nv,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 2 (by decide)
  rw [Nat.mul_comm] at eq
  subst m
  have cop : v.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr nv).symm
  simpa using transport_witness Nat.prime_two cop P Q (validA := fun (_ : Unit) _ => True)
    (validB := fun (_ : Unit) _ => True) (fun _ _ => Iff.rfl) () a

/-- With the first descents finite, H3 witnesses transfer as L ↦ U*L or
L ↦ U⁻¹*L, preserving the same central order a. -/
theorem h3_iff_of_factor {C D : WeierstrassCurve.Affine ℚ} {m : ℕ} (hm : m ≠ 0)
    (f : C.galoisRepresentation ⟶ D.galoisRepresentation)
    (g : D.galoisRepresentation ⟶ C.galoisRepresentation)
    (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _)
    [Finite (BSDDescentTransport.Quot C.Point 2)] [Finite (BSDDescentTransport.Quot D.Point 2)]
    [Finite (Tors C.tateShafarevich 2)] [Finite (Tors D.tateShafarevich 2)]
    {U : ℂ → ℂ} (u : UnitFactor U)
    (h : ∀ s : ℂ, 3/2 < s.re → D.LSeries s = U s * C.LSeries s) (a : ℕ) :
    (∃ L, curveWitness C L a) ↔ (∃ L, curveWitness D L a) := by
  have grow := growth_iff hm (pointDual _ f g fg gf) (shaDual _ f g fg gf) a
  constructor
  · rintro ⟨L,hL,order,rec⟩
    obtain ⟨cont,preserve⟩ := transfer u h hL
    exact ⟨U*L,cont,preserve.trans order,grow.mp rec⟩
  · rintro ⟨L,hL,order,rec⟩
    obtain ⟨cont,preserve⟩ := transfer u.inv (reverseSeries u h) hL
    exact ⟨U⁻¹*L,cont,preserve.trans order,grow.mpr rec⟩

end BSDEulerFactors
