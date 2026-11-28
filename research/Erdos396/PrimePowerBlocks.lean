import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Erdos396PrimePower

private abbrev f (p n : ℕ) := n.factorial.factorization p
private abbrev c (p n : ℕ) := n.centralBinom.factorization p

private theorem factorialStep (p n : ℕ) :
    f p (n + 1) = f p n + (n + 1).factorization p := by
  simp only [f, Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n)
    (Nat.factorial_ne_zero n), Finsupp.add_apply, Nat.add_comm]

private theorem factorialDiv {p : ℕ} (hp : p.Prime) (n : ℕ) :
    f p n = f p (n / p) + n / p := by
  have append (u r : ℕ) (hr : r < p) : f p (p * u + r) = f p u + u := by
    induction r with
    | zero => simpa using Nat.factorization_factorial_mul (n := u) hp
    | succ r ih =>
      have hd : ¬ p ∣ p * u + (r + 1) := by
        intro h
        exact (not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos r)
          ((Nat.dvd_add_iff_right (dvd_mul_right p u)).mpr h))) hr
      have hd' : ¬ p ∣ p * u + r + 1 := by simpa only [Nat.add_assoc] using hd
      rw [← Nat.add_assoc, factorialStep, ih (Nat.lt_of_succ_lt hr),
        Nat.factorization_eq_zero_of_not_dvd hd', Nat.add_zero]
  simpa only [Nat.div_add_mod] using append (n / p) (n % p) (Nat.mod_lt n hp.pos)

private theorem factorialBlock {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ w : ℕ, ∀ u i, i < p ^ e → f p (p ^ e * u + i) = f p u + w * u + f p i := by
  induction e with
  | zero =>
    refine ⟨0, fun u i hi => ?_⟩
    have hzero : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
    simp [hzero, f]
  | succ e ih =>
    obtain ⟨w, h⟩ := ih
    refine ⟨w + p ^ e, fun u i hi => ?_⟩
    have hlt : i / p < p ^ e := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hi)
    have hd : (p ^ (e + 1) * u + i) / p = p ^ e * u + i / p := by
      rw [pow_succ', Nat.mul_assoc, Nat.mul_add_div hp.pos]
    rw [factorialDiv hp (p ^ (e + 1) * u + i), hd, h _ _ hlt,
      factorialDiv hp i, Nat.add_mul]
    omega

private theorem centralVal (p n : ℕ) : c p n + 2 * f p n = f p (2 * n) := by
  have h : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial n n
  have hv := congrArg (fun x : ℕ => x.factorization p) h
  simp only [Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n)
    (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
    Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
    Finsupp.add_apply] at hv
  change n.centralBinom.factorization p + 2 * n.factorial.factorization p =
    (2 * n).factorial.factorization p
  omega

/-- Doubling across a base-`p` block boundary contributes only the valuation of `2*u+1`. -/
theorem centralBinomBlock {p e u i : ℕ} (hp : p.Prime) (hi : i < p ^ e) :
    (p ^ e * u + i).centralBinom.factorization p = u.centralBinom.factorization p +
      i.centralBinom.factorization p + if p ^ e ≤ 2 * i then (2 * u + 1).factorization p else 0 := by
  obtain ⟨w, h⟩ := factorialBlock hp e
  set q := p ^ e
  set a := (2 * i) / q
  set r := (2 * i) % q
  have hq : 0 < q := pow_pos hp.pos _
  have hr : r < q := Nat.mod_lt _ hq
  have hre : 2 * i = q * a + r := (Nat.div_add_mod _ _).symm
  have hd : 2 * (q * u + i) = q * (2 * u + a) + r := by
    rw [Nat.mul_add 2, hre]
    ring
  have ha : a ≤ 1 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
  have hfa : f p a = 0 := by
    rcases Nat.eq_zero_or_pos a with hzero | hpos
    · simp [f, hzero]
    · simp [f, le_antisymm ha (Nat.succ_le_of_lt hpos)]
  have hcorr : f p (2 * u + a) = f p (2 * u) +
      if q ≤ 2 * i then (2 * u + 1).factorization p else 0 := by
    by_cases hb : q ≤ 2 * i
    · have hpos : 1 ≤ a := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hb)
      rw [Nat.le_antisymm ha hpos, if_pos hb, factorialStep]
    · rw [show a = 0 from Nat.div_eq_of_lt (Nat.lt_of_not_ge hb), Nat.add_zero,
        if_neg hb, Nat.add_zero]
  have hn := centralVal p (q * u + i)
  have hu := centralVal p u
  have hoff := centralVal p i
  rw [hd, h (2 * u + a) r hr, h u i hi, hcorr,
    Nat.mul_add w (2 * u) a, Nat.mul_left_comm w 2 u] at hn
  rw [hre, h a r hr, hfa, zero_add] at hoff
  change c p (q * u + i) = c p u + c p i + _
  omega

private theorem noCarryOfDvd {d u : ℕ} (hd : 0 < d) (h : d ∣ 2 * u + 1) :
    u % d + u % d < d := by
  have hmod : (u % d + u % d + 1) % d = (2 * u + 1) % d := by
    rw [Nat.add_mod (u % d + u % d) 1 d, ← Nat.add_mod u u d,
      ← Nat.add_mod (u + u) 1 d, two_mul]
  obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd h))
  have hpos : 1 ≤ v := by
    cases v with
    | zero => simp at hv
    | succ v => exact Nat.succ_le_succ (Nat.zero_le _)
  have hle : v ≤ 1 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left d (show 2 ≤ v from hn)
    rw [Nat.mul_comm d 2, ← hv] at hm
    have hl := Nat.mod_lt u hd
    omega
  rw [le_antisymm hle hpos, Nat.mul_one] at hv
  omega

private theorem upperBlockBound {p : ℕ} (hp : p.Prime) (u : ℕ) :
    c p u + (2 * u + 1).factorization p ≤ Nat.log p (2 * u + 1) := by
  let b := Nat.log p (2 * u + 1) + 1
  let carries := (Finset.Ico 1 b).filter fun j => p ^ j ≤ u % p ^ j + u % p ^ j
  let powers := (Finset.Ico 1 b).filter fun j => p ^ j ∣ 2 * u + 1
  have hlog : Nat.log p (2 * u + 1) < b := Nat.lt_succ_self _
  have hlog' : Nat.log p (u + u) < b :=
    (Nat.log_mono_right (by omega)).trans_lt hlog
  have hc : c p u = carries.card := by
    simpa only [c, Nat.centralBinom_eq_two_mul_choose, two_mul] using
      Nat.factorization_choose' hp (n := u) (k := u) hlog'
  have hv : (2 * u + 1).factorization p = powers.card :=
    Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) (Nat.lt_pow_of_log_lt hp.one_lt hlog)
  have hdisjoint : Disjoint carries powers := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hpow
    exact (not_le_of_gt (noCarryOfDvd (pow_pos hp.pos j) (Finset.mem_filter.mp hpow).2))
      (Finset.mem_filter.mp hj).2
  rw [hc, hv, ← Finset.card_union_of_disjoint hdisjoint]
  calc
    (carries ∪ powers).card ≤ (Finset.Ico 1 b).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
    _ = Nat.log p (2 * u + 1) := by simp [b]

/-- After paying for the low-block carries, the upper block must be large enough for the rest. -/
theorem requiredHeight {p e u i : ℕ} (hp : p.Prime) (hi : i < p ^ e)
    (he : i.centralBinom.factorization p < e)
    (hdiv : p ^ e ∣ (p ^ e * u + i).centralBinom) :
    p ^ (e - i.centralBinom.factorization p) ≤ 2 * u + if p ^ e ≤ 2 * i then 1 else 0 := by
  have hval := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp hdiv
  rw [centralBinomBlock hp hi] at hval
  by_cases hcarry : p ^ e ≤ 2 * i
  · rw [if_pos hcarry] at hval ⊢
    have hneed : e - i.centralBinom.factorization p ≤
        u.centralBinom.factorization p + (2 * u + 1).factorization p := by omega
    exact Nat.pow_le_of_le_log (by omega) (hneed.trans (upperBlockBound hp u))
  · rw [if_neg hcarry, Nat.add_zero] at hval ⊢
    have hu : u ≠ 0 := by
      rintro rfl
      simp at hval
      omega
    have hlog : u.centralBinom.factorization p ≤ Nat.log p (2 * u) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_le_log
    have hneed : e - i.centralBinom.factorization p ≤ u.centralBinom.factorization p := by omega
    exact Nat.pow_le_of_le_log (Nat.mul_ne_zero (by decide) hu) (hneed.trans hlog)

/-- A necessary bound for each prime power dividing a term of an Erdős 396 witness. -/
theorem witnessPrimePowerBound {p e i k n : ℕ} (hp : p.Prime) (hi : i ≤ k)
    (hsmall : i < p ^ e) (he : i.centralBinom.factorization p < e)
    (hpower : p ^ e ∣ n - i) (hw : n.descFactorial (k + 1) ∣ n.centralBinom) :
    p ^ e * p ^ (e - i.centralBinom.factorization p) ≤
      2 * (n - i) + if p ^ e ≤ 2 * i then p ^ e else 0 := by
  have hin : i ≤ n := by
    by_contra! hn
    have hzero := Nat.descFactorial_eq_zero_iff_lt.mpr (show n < k + 1 by omega)
    rw [hzero] at hw
    exact Nat.centralBinom_ne_zero n (by simpa using hw)
  have hterm : n - i ∣ n.descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun j => n - j) (Finset.mem_range.mpr (by omega))
  have hdiv := hpower.trans (hterm.trans hw)
  obtain ⟨u, hu⟩ := hpower
  have hn : p ^ e * u + i = n := by omega
  rw [← hn] at hdiv
  have h := Nat.mul_le_mul_left (p ^ e) (requiredHeight hp hsmall he hdiv)
  rw [Nat.mul_add (p ^ e) (2 * u), Nat.mul_left_comm (p ^ e) 2 u, ← hu] at h
  by_cases hc : p ^ e ≤ 2 * i <;> simpa [hc] using h

theorem oddWitnessPrimePowerBound {p e i k n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hi : i ≤ k)
    (hsmall : 2 * i < p ^ e) (he : i.centralBinom.factorization p < e)
    (hpower : p ^ e ∣ n - i) (hw : n.descFactorial (k + 1) ∣ n.centralBinom) :
    p ^ e * (p ^ (e - i.centralBinom.factorization p) + 1) ≤ 2 * (n - i) := by
  have h := witnessPrimePowerBound hp hi (by omega) he hpower hw
  obtain ⟨u, hu⟩ := hpower
  rw [if_neg (not_le_of_gt hsmall), Nat.add_zero] at h
  rw [hu, Nat.mul_left_comm 2 (p ^ e) u] at h ⊢
  have hle := Nat.le_of_mul_le_mul_left h (pow_pos hp.pos _)
  obtain ⟨v, hv⟩ := (hp.odd_of_ne_two hodd).pow (n := e - i.centralBinom.factorization p)
  exact Nat.mul_le_mul_left _ (by omega)

end Erdos396PrimePower

#print axioms Erdos396PrimePower.centralBinomBlock
#print axioms Erdos396PrimePower.witnessPrimePowerBound
#print axioms Erdos396PrimePower.oddWitnessPrimePowerBound
