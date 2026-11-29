import BarkerModel

namespace Barker065026
open Polynomial Set

noncomputable def P : ℤ[X] := X^3-2*X^2-4*X+2

def poly {K : Type*} [Ring K] (z : K) := z^3-2*z^2-4*z+2

def numer {K : Type*} [Ring K] (z : K) := 53932*z^2+57968*z-35792

def unitAt {K : Type*} [Ring K] (z : K) := z^2-3*z+1

theorem aeval_P {K : Type*} [CommRing K] (z : K) :
    aeval z P=poly z := by simp [P,poly,map_ofNat]

theorem P_monic : P.Monic := by
  unfold P
  monicity!

theorem P_irreducible : Irreducible P := by
  let I := Ideal.span ({(2:ℤ)} : Set ℤ)
  have prime : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr Int.prime_two
  have deg : P.degree=3 := by unfold P; compute_degree!
  apply Polynomial.irreducible_of_eisenstein_criterion prime
  · rw [P_monic.leadingCoeff]; change (1:ℤ) ∉ Ideal.span {(2:ℤ)}; rw [Ideal.mem_span_singleton]; decide
  · intro n hn; rw [deg] at hn
    have lt : n<3 := by exact_mod_cast hn
    change _ ∈ Ideal.span {(2:ℤ)}; rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [P,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_mul_X_pow',coeff_mul_X]
  · rw [deg]; decide
  · change P.coeff 0 ∉ (Ideal.span {(2:ℤ)})^2
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [P,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_mul_X_pow',coeff_mul_X]
  · exact P_monic.isPrimitive

theorem integer_relation {L : ℝ} (hl : poly L=0) {f : ℤ[X]} (hf : aeval L f=0) : P ∣ f := by
  let Q := Int.castRingHom ℚ
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P f P_monic.isPrimitive).mpr
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast P_monic.isPrimitive).mp P_irreducible
  have mp : P.map Q=minpoly ℚ L := minpoly.eq_of_irreducible_of_monic irr
    (by change aeval L (P.map (algebraMap ℤ ℚ))=0; rw [aeval_map_algebraMap,aeval_P,hl])
    (P_monic.map Q)
  change P.map Q ∣ f.map Q
  rw [mp]; apply minpoly.dvd
  change aeval L (f.map (algebraMap ℤ ℚ))=0
  rwa [aeval_map_algebraMap]

theorem transfer_root {L : ℝ} (hl : poly L=0) {f : ℤ[X]} (hf : aeval L f=0)
    {K : Type*} [CommRing K] (t : K) (ht : poly t=0) : aeval t f=0 := by
  obtain ⟨g,rfl⟩ := integer_relation hl hf
  rw [map_mul,aeval_P,ht,zero_mul]

theorem three_roots : ∃ L M N : ℝ, (3 < L ∧ L < 31/10) ∧ (-8/5 < M ∧ M < -3/2) ∧
    (2/5 < N ∧ N < 9/20) ∧ poly L=0 ∧ poly M=0 ∧ poly N=0 := by
  have c : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,sL,hL⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 31/10) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly 3) (poly (31/10)) by constructor <;> norm_num [poly])
  obtain ⟨M,sM,hM⟩ := intermediate_value_Ioo (by norm_num : (-8/5:ℝ) ≤ -3/2) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-8/5)) (poly (-3/2)) by constructor <;> norm_num [poly])
  obtain ⟨N,sN,hN⟩ := intermediate_value_Ioo' (by norm_num : (2/5:ℝ) ≤ 9/20) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (9/20)) (poly (2/5)) by constructor <;> norm_num [poly])
  exact ⟨L,M,N,sL,sM,sN,hL,hM,hN⟩

end Barker065026
