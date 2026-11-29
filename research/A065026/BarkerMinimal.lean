import BarkerGreedy
import PairGreedy

namespace BarkerMinimal
open Finset

/-- A nonzero six-by-six Hankel determinant gives minimal order on every
tail, since the nonzero final recurrence coefficient permits backward steps. -/
theorem shifts_independent (f : ℕ → ℕ) (base : ℕ)
    (rec : ∀ n,base ≤ n → (f (n+6):ℤ)+2*(f n:ℤ)=2*(f (n+4):ℤ)+4*(f (n+2):ℤ))
    (C : Fin 6 → Fin 6 → ℤ) (scale : ℤ) (nz : scale≠0)
    (inverse : ∀ u j : Fin 6,(∑ i : Fin 6,C u i*(f (base+i.val+j.val):ℤ)) =
      if u=j then scale else 0)
    (c : Fin 6 → ℚ) (N : ℕ) (zero : ∀ n,N ≤ n → (∑ j : Fin 6,c j*(f (n+j.val):ℚ))=0) :
    ∀ j,c j=0 := by
  let g (t : ℕ) : ℚ := ∑ j : Fin 6,c j*(f (base+t+j.val):ℚ)
  have relation (t : ℕ) : g (t+6)+2*g t=2*g (t+4)+4*g (t+2) := by
    simp only [g,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have rq := congrArg (fun z : ℤ => (z:ℚ)) (rec (base+t+j.val) (by omega))
    push_cast at rq
    rw [show base+(t+6)+j.val=base+t+j.val+6 by omega,
        show base+(t+4)+j.val=base+t+j.val+4 by omega,
        show base+(t+2)+j.val=base+t+j.val+2 by omega]
    linear_combination c j*rq
  have propagate (k : ℕ) (tail : ∀ t,k ≤ t → g t=0) : ∀ t,g t=0 := by
    induction k with
    | zero => exact fun t => tail t (Nat.zero_le _)
    | succ k ih =>
      apply ih; intro t ht
      by_cases later : k+1 ≤ t
      · exact tail t later
      have eq : t=k := by omega
      subst t
      have q := relation k
      rw [tail (k+6) (by omega),tail (k+4) (by omega),tail (k+2) (by omega)] at q
      linarith only [q]
  have rows (i : Fin 6) : (∑ j : Fin 6,c j*(f (base+i.val+j.val):ℚ))=0 :=
    propagate N (fun t ht => zero (base+t) (by omega)) i.val
  have inv (u j : Fin 6) : (∑ i : Fin 6,(C u i:ℚ)*(f (base+i.val+j.val):ℚ))=
      if u=j then (scale:ℚ) else 0 := by
    have eq := congrArg (fun z : ℤ => (z:ℚ)) (inverse u j)
    push_cast at eq
    split <;> simp_all
  intro u
  have killed : (scale:ℚ)*c u=0 := by
    calc
      _ = ∑ j : Fin 6,(if u=j then (scale:ℚ) else 0)*c j := by simp
      _ = ∑ j : Fin 6,(∑ i : Fin 6,(C u i:ℚ)*(f (base+i.val+j.val):ℚ))*c j := by simp only [inv]
      _ = ∑ i : Fin 6,(C u i:ℚ)*(∑ j : Fin 6,c j*(f (base+i.val+j.val):ℚ)) := by
        simp only [sum_mul,mul_sum]
        rw [sum_comm]; apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _; ring
      _ = 0 := by simp [rows]
  exact (mul_eq_zero.mp killed).resolve_left (by exact_mod_cast nz)

def barkerInverse (u i : Fin 6) : ℤ :=
  let arr : Array (Array ℤ) := #[#[-770812,-149096,-279048,-152190,171334,64976],#[-149096,-1820672,-152190,-599478,64976,385406],#[-279048,-152190,-41382,220260,42738,-55404],#[-152190,-599478,220260,-236310,-55404,139524],#[171334,64976,42738,-55404,-31810,11119],#[64976,385406,-55404,139524,11119,-85667]]
  (arr[u.val]?.getD #[])[i.val]?.getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem barker_minimal (c : Fin 6 → ℚ) (N : ℕ)
    (h : ∀ n,N ≤ n → (∑ j : Fin 6,c j*(Barker065026.b (n+j.val):ℚ))=0) :
    ∀ j,c j=0 := by
  apply shifts_independent Barker065026.b 17 Barker065026.b_step barkerInverse 21709584 (by decide) _ c N h
  decide +kernel

def pairInverse (u i : Fin 6) : ℤ :=
  let arr : Array (Array ℤ) := #[#[321572,75260,108476,26874,-68918,-16608],#[75260,751620,26874,252654,-16608,-160786],#[108476,26874,35702,4904,-22950,-4414],#[26874,252654,4904,85526,-4414,-54238],#[-68918,-16608,-22950,-4414,14680,3171],#[-16608,-160786,-4414,-54238,3171,34459]]
  (arr[u.val]?.getD #[])[i.val]?.getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem pair_minimal (c : Fin 6 → ℚ) (N : ℕ)
    (h : ∀ n,N ≤ n → (∑ j : Fin 6,c j*(BarkerPairs.b (n+j.val):ℚ))=0) :
    ∀ j,c j=0 := by
  apply shifts_independent BarkerPairs.b 11 BarkerPairs.b_step pairInverse 222612 (by decide) _ c N h
  decide +kernel

end BarkerMinimal
