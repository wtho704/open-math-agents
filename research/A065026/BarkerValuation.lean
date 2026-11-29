import BarkerReturn

namespace Barker065026

theorem six_step (n : ℕ) (lo : 17 ≤ n) :
    (b (n+18):ℤ)+8*(b n:ℤ)=26*(b (n+12):ℤ)+100*(b (n+6):ℤ) := by
  have h (t : ℕ) := b_step (n+t) (by omega)
  have h0 := h 0
  have h2 := h 2
  have h4 := h 4
  have h6 := h 6
  have h8 := h 8
  have h10 := h 10
  have h12 := h 12
  simp only [Nat.add_assoc,Nat.add_zero,Nat.reduceAdd] at h0 h2 h4 h6 h8 h10 h12
  linear_combination 4*h0+8*h2+20*h4-4*h6+8*h8+2*h10+h12

def scaledStream (a b c : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | 2 => c
  | k+3 => 13*scaledStream a b c (k+2)+25*scaledStream a b c (k+1)-scaledStream a b c k

def liftLevel (r : Fin 6) : ℕ := ([3,3,3,4,4,5]:List ℕ).getD r.val 0

def scaled (r : Fin 6) : ℕ → ℤ :=
  scaledStream (([2213,5389,6821,8318,10531,12835]:List ℤ).getD r.val 0)
    (([32491,79223,100285,122245,154736,188633]:List ℤ).getD r.val 0)
    (([477551,1164289,1473761,1796576,2274127,2772232]:List ℤ).getD r.val 0)

theorem six_scaled_eq (r : Fin 6) (k : ℕ) :
    (b (18+r.val+6*k):ℤ)=(2:ℤ)^(liftLevel r+k)*scaled r k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<3
    · exact (by decide +kernel : ∀ r : Fin 6,∀ j : Fin 3,
        (b (18+r.val+6*j.val):ℤ)=(2:ℤ)^(liftLevel r+j.val)*scaled r j.val) r ⟨k,small⟩
    let t := k-3
    have k_eq : k=t+3 := by dsimp [t]; omega
    rw [k_eq]
    have stride := six_step (18+r.val+6*t) (by omega)
    rw [show 18+r.val+6*t+18=18+r.val+6*(t+3) by omega,
      show 18+r.val+6*t+12=18+r.val+6*(t+2) by omega,
      show 18+r.val+6*t+6=18+r.val+6*(t+1) by omega,
      ih t (by omega),ih (t+1) (by omega),ih (t+2) (by omega)] at stride
    have step : scaled r (t+3)=13*scaled r (t+2)+25*scaled r (t+1)-scaled r t := rfl
    rw [step,←Nat.add_assoc,pow_add]
    simp only [←Nat.add_assoc (liftLevel r) t _,pow_add (2:ℤ) (liftLevel r+t)] at stride
    linear_combination stride

theorem scaled_odd (r : Fin 6) (hr : r.val<3) (k : ℕ) : scaled r k%2=1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<3
    · exact (by decide : ∀ r : Fin 6,r.val<3 → ∀ j : Fin 3,scaled r j.val%2=1) r hr ⟨k,small⟩
    let t:=k-3
    have eq : k=t+3 := by dsimp [t]; omega
    have step : scaled r k=13*scaled r (t+2)+25*scaled r (t+1)-scaled r t := eq ▸ rfl
    have a:=ih t (by omega); have b:=ih (t+1) (by omega); have c:=ih (t+2) (by omega)
    rw [step]; omega

theorem valuation_classes (r : Fin 6) (k : ℕ) :
    liftLevel r+k ≤ (b (18+r.val+6*k)).factorization 2 ∧
      (r.val<3 → (b (18+r.val+6*k)).factorization 2=liftLevel r+k) := by
  let v:=b (18+r.val+6*k)
  let h:=liftLevel r+k
  have positive : 0<v := lt_of_lt_of_le (by omega : 0<18+r.val+6*k) strict_b.le_apply
  have eq : (v:ℤ)=(2:ℤ)^h*scaled r k := six_scaled_eq r k
  have divides : (2:ℕ)^h ∣ v := by
    exact_mod_cast (show (2:ℤ)^h ∣ (v:ℤ) from ⟨_,eq⟩)
  have low := (Nat.prime_two.pow_dvd_iff_le_factorization positive.ne').mp divides
  refine ⟨low,?_⟩
  intro hr
  change v.factorization 2=h
  by_contra ne
  have next : h+1 ≤ v.factorization 2 := by omega
  obtain ⟨w,hw⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization positive.ne').mpr next
  have wz : (v:ℤ)=(2:ℤ)^(h+1)*(w:ℤ) := by exact_mod_cast hw
  rw [eq,pow_succ,mul_assoc] at wz
  have nz : (2:ℤ)^h≠0 := by positivity
  have even := mul_left_cancel₀ nz wz
  have odd := scaled_odd r hr k
  omega

end Barker065026
