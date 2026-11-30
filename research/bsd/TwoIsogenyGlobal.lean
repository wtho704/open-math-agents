import research.bsd.TwoIsogenyEuler
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
Formal incomplete L-functions for the explicit degree-two isogeny over number
fields. Both global L-functions below are Mathlib's registered Dirichlet series.

The three residue-field lemmas are from Michael Stoll and the other contributors
to https://github.com/MichaelStollBayreuth/EllipticCurves at
c4c72f486112ab61eca3b1a69135ec06789897f8, Apache 2.0. This version uses
the copy in @carterleffen's merged absolute-convergence proof (blob
d2a2e046bc82bc8631d395689dc17d3f73e690a9). His norm/Northcott argument is
used below. Neither the finite-field trace comparison nor the comparison of
the two global Dirichlet series assumes the analytic BSD conjecture.
-/
open IsDedekindDomain WithZero

namespace BSDTwoIsogeny.Residue
open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := exists_valued_sub_lt_one v (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end BSDTwoIsogeny.Residue

namespace BSDTwoIsogeny

open WeierstrassCurve NumberField IsDedekindDomain HeightOneSpectrum ArithmeticFunction Filter

variable {K : Type*} [Field K] [NumberField K]

private theorem locally_unit (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ∉ v.asIdeal) :
    IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) x) := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
  exact (valuation_eq_one_iff_notMem _).mpr hx

noncomputable def placeFactor (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    ArithmeticFunction ℤ :=
  (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)

/-- Arithmetic-function image of the local polynomial, including at bad places. -/
noncomputable def placePolynomial (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    ArithmeticFunction ℤ :=
  ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    ((W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) : PowerSeries ℤ)

private theorem tower_baseChange {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] (W : WeierstrassCurve A) :
    (W.baseChange B).baseChange C = W.baseChange C := by
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map,← IsScalarTower.algebraMap_eq]

/-- Equality at the explicit finite-prime complement v ∤ 2b(a²−4b). -/
theorem placeFactor_eq (a b : 𝓞 K) (v : HeightOneSpectrum (𝓞 K))
    (hv : 2*b*(a^2-4*b) ∉ v.asIdeal) :
    placeFactor ((integralEquation a b).baseChange K) v =
      placeFactor ((integralEquation (-2*a) (a^2-4*b)).baseChange K) v := by
  let A := v.adicCompletionIntegers K
  let L := v.adicCompletion K
  let f := algebraMap (𝓞 K) A
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let _ : Finite (IsLocalRing.ResidueField A) :=
    Finite.of_equiv _ (Residue.residueFieldEquivAdicCompletionIntegers v (K := K)).toEquiv
  have good := locally_unit v hv
  change IsUnit (f (2*b*(a^2-4*b))) at good
  simp only [map_mul,map_sub,map_pow,map_ofNat,IsUnit.mul_iff] at good
  have eq := localEulerFactor_eq (K:=L) (f a) (f b) good.1.1 good.1.2 good.2
  let _ : IsScalarTower (𝓞 K) (v.adicCompletionIntegers K) (v.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun x => by rfl
  unfold placeFactor
  rw [tower_baseChange,tower_baseChange]
  rw [← tower_baseChange (B:=v.adicCompletionIntegers K) (C:=v.adicCompletion K) (integralEquation a b),
    ← tower_baseChange (B:=v.adicCompletionIntegers K) (C:=v.adicCompletion K) (integralEquation (-2*a) (a^2-4*b))]
  dsimp [f,A,L] at eq
  simpa only [WeierstrassCurve.baseChange,integralEquation_map,map_sub,map_mul,map_neg,map_pow,map_ofNat]
    using eq

/-- The reciprocal of every local polynomial is its registered local factor. -/
theorem placePolynomial_mul (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    placePolynomial W v * placeFactor W v = 1 := by
  unfold placePolynomial placeFactor WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [← map_mul, PowerSeries.mul_invOfUnit, map_one]
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private theorem weighted_stability (W : WeierstrassCurve K) (A : ArithmeticFunction ℤ) (n : ℕ) :
    ∀ᶠ T : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (A * ∏ v ∈ T, placeFactor W v) n = (A * W.LFunction) n := by
  classical
  let q (v : HeightOneSpectrum (𝓞 K)) := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have qnorm (v : HeightOneSpectrum (𝓞 K)) : q v = v.asIdeal.absNorm :=
    Nat.card_congr (Residue.residueFieldEquivAdicCompletionIntegers v (K:=K)).symm.toEquiv
  let _ : Northcott q := by
    apply Northcott.mk
    intro n
    simp only [qnorm]
    exact (Ideal.finite_setOfPred_absNorm_le n).preimage (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
  let F (v : HeightOneSpectrum (𝓞 K)) := (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  have h (j : ℕ) : ∀ᶠ T : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (∏ v ∈ T, placeFactor W v) j = W.LFunction j :=
    tendsTo_eulerProduct_ofPowerSeries q F (fun _ => by simp [F,WeierstrassCurve.localPowerSeries]) j
  have hev := (Filter.eventually_all_finset n.divisorsAntidiagonal).2 (fun j _ => h j.2)
  filter_upwards [hev] with T hT
  simp only [ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun j hj => by rw [hT j hj]

/-- Removing a finite set of Euler factors gives the same Dirichlet series
whenever the remaining local factors agree. Holds coefficient by coefficient. -/
theorem incomplete_eq {W V : WeierstrassCurve K} (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∉ S, placeFactor W v = placeFactor V v) :
    (∏ v ∈ S, placePolynomial W v) * W.LFunction =
      (∏ v ∈ S, placePolynomial V v) * V.LFunction := by
  classical
  have cancel (E : WeierstrassCurve K) (T : Finset (HeightOneSpectrum (𝓞 K))) (h : S ⊆ T) :
      (∏ v ∈ S, placePolynomial E v) * (∏ v ∈ T, placeFactor E v) =
        ∏ v ∈ T \ S, placeFactor E v := by
    rw [← Finset.prod_sdiff h]
    calc
      _ = (∏ v ∈ T \ S, placeFactor E v) * ∏ v ∈ S, (placePolynomial E v * placeFactor E v) := by
        rw [Finset.prod_mul_distrib]
        ac_rfl
      _ = _ := by simp [placePolynomial_mul]
  ext n
  obtain ⟨T,hT,hW,hV⟩ := ((eventually_ge_atTop S).and
    ((weighted_stability W (∏ v ∈ S, placePolynomial W v) n).and
    (weighted_stability V (∏ v ∈ S, placePolynomial V v) n))).exists
  rw [← hW,← hV,cancel W T hT,cancel V T hT]
  exact congrArg (fun f : ArithmeticFunction ℤ => f n)
    (Finset.prod_congr rfl (fun v hv => hs v (Finset.mem_sdiff.mp hv).2))

/-- Exactly the places containing 2b(a²−4b), with no conductor or minimality assumptions. -/
theorem two_isogeny_incomplete_eq (a b : 𝓞 K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v, v ∈ S ↔ 2*b*(a^2-4*b) ∈ v.asIdeal) ∧
      (∏ v ∈ S, placePolynomial ((integralEquation a b).baseChange K) v) *
          ((integralEquation a b).baseChange K).LFunction =
        (∏ v ∈ S, placePolynomial ((integralEquation (-2*a) (a^2-4*b)).baseChange K) v) *
          ((integralEquation (-2*a) (a^2-4*b)).baseChange K).LFunction := by
  classical
  let x := 2*b*(a^2-4*b)
  have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hd
  have fin : {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal}.Finite := by
    simp_rw [← valuation_lt_one_iff_mem (K:=K), valuation_lt_one_iff_dvd]
    apply Ideal.finite_factors
    simpa only [Submodule.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
  refine ⟨fin.toFinset, fun v => fin.mem_toFinset, incomplete_eq _ ?_⟩
  intro v hv
  apply placeFactor_eq
  exact fun h => hv (fin.mem_toFinset.mpr h)

end BSDTwoIsogeny
