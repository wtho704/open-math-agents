import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-!
# Forced prime factors in the 257 branch of Erdős 1052

The parent proves that either 19 or 31 divides a candidate without 13. For a
large exponent of two both primes must occur, followed by 223 and
exactly one of 607 and 991. The proof bounds the products along prime paths
and uses the strict abundancy bound on every subset of the simple primes.
The parent’s residue for the exponent of two includes one smaller value, 8,
which is impossible by the 2-adic valuation of the same product. Among
exponents of 257 divisible by 32 only multiples of 1024 survive.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R1.Support

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- The Mersenne estimate is from PR #2626, as recorded in the merged 607-family reduction.
private theorem mersenne_small7 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

-- The Mersenne leaves: weights at 3, 7, 31, 127, then 8191, then the tail from 131071 on.
private theorem mersenne_bound7 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      4096 / 4095 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    calc ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q
        ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le)
            (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).2)
      _ ≤ ∏ q ∈ ({8191} : Finset ℕ), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun q hq => by
              have h8 := (hmemT q (Finset.mem_filter.mp hq).1).2
              have h8q : (8191 : ℚ) ≤ q := by exact_mod_cast h8
              exact div_nonneg (by linarith) (by linarith))
            (fun q (hq : q ∈ ({8191} : Finset ℕ)) _ => by
              have := Finset.mem_singleton.mp hq
              subst this
              norm_num)
      _ = 4096 / 4095 := by norm_num
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by norm_num))
    (mul_nonneg hnnA hnnB) hM

-- Adapted from close257 in PR #40289. For k up to 9 the only primes
-- of the form 2^k * 257 - 1 are 4111 and 16447.
set_option maxRecDepth 16384 in
private theorem sharper_close {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ)^24) * ((1+257^2)/(257^2)) *
      ((β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767))) * ((257^2/(257^2-3))*(4112/4110*((16448/16446)*(131584/131582))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L,hLP,hL,hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x :=
    fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767)) := by
    apply mersenne_bound7
    · exact fun x hx => (hP _ (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL,hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxn (hleaf x hxL c hc h2 hd ▸ hd))
    · exact fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩
    · exact h1
  have hZ : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    exact Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hBd x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hC : 0 ≤ β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767)) := by
    obtain ⟨h3,h7,h31,h127⟩ := h1
    positivity
  have hsplit : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767))) *
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hC
  have hcombined := hmain.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
  have htail := zleaves_two (s := 9) (q0 := 4111) (q1 := 16447) hz (by norm_num)
    (by norm_num) (by norm_num) (fun k hk h9 hp => by
      by_cases h4 : k = 4
      · subst k
        exact Or.inl (by norm_num)
      by_cases h6 : k = 6
      · subst k
        exact Or.inr (by norm_num)
      exfalso
      interval_cases k <;> first | omega | (norm_num at hp))
    (fun x hx => hP x (hLP hx)) hleaf
  refine table_close hm hcombined (by positivity) (kk_le (by norm_num) (le_refl 257) he) hC
    (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
    htail ?_
  norm_num at hnum ⊢
  exact hnum

-- Each table assumes that the primes in present occur and those in absent do not.
-- Reasons justify additional exclusions. A row (c,v,k) bounds the whole path above
-- c by v/1000000. Multipliers below k are checked individually. At or above k the
-- decreasing bound (p+1)/(p-1) suffices. The smaller list witnesses prime divisors
-- below c when a putative parent belongs to a different path.
private structure Table where
  present : List ℕ
  absent : List ℕ
  floor : ℕ
  reasons : List (ℕ × ℕ × ℕ)
  rows : List (ℕ × ℕ × ℕ)
  excluded : List ℕ
  smaller : List ℕ

private def major (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

-- A rule excludes p by abundance, closure, a square divisor, or a shared divisor.
private def validReason (t : Table) (old : List ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let (p,d,s) := row
  decide ((d=0 ∧ p<t.floor ∧ p∉t.present) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d ∣ p+1 ∧
      ((s=0 ∧ d∈old) ∨ (s=1 ∧ d*d ∣ p+1) ∨ (s∈t.present ∧ s≠p ∧ d∣s+1))))

private def validate (t : Table) (old : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (old = t.excluded)
  | r :: rs => validReason t old r && validate t (r.1 :: old) rs

private lemma ban_sound {P : Finset ℕ} (t : Table)
    (hyes : ∀ p ∈ t.present, p ∈ P) (hno : ∀ p ∈ t.absent, p ∉ P)
    (hfloor : ∀ p ∈ P, p ∉ t.present → t.floor ≤ p)
    (hclosed : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, d∣p+1 → d∈P)
    (hsquare : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, ¬d*d∣p+1)
    (hunique : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, ∀ q ∈ P,
      d∣p+1 → d∣q+1 → p=q)
    (hv : validate t t.absent t.reasons = true) : ∀ p ∈ t.excluded, p ∉ P := by
  suffices h : ∀ (rs : List (ℕ×ℕ×ℕ)) (ns : List ℕ), (∀ p ∈ ns, p ∉ P) →
      validate t ns rs = true → ∀ p ∈ t.excluded, p ∉ P from h t.reasons t.absent hno hv
  intro rs
  induction rs with
  | nil =>
    intro ns hn hv
    have he : ns = t.excluded := of_decide_eq_true hv
    rwa [← he]
  | cons r rs ih =>
    intro ns hn hv
    obtain ⟨p,d,s⟩ := r
    simp only [validate, Bool.and_eq_true, validReason, decide_eq_true_eq] at hv
    apply ih (p :: ns) _ hv.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro hp
      rcases hv.1 with ⟨_,hlt,hout⟩ | ⟨pr,h2,h257,hd,other⟩
      · exact (Nat.not_le_of_lt hlt) (hfloor q hp hout)
      · rcases other with ⟨_,ho⟩ | ⟨_,hs⟩ | ⟨hs,ne,hsd⟩
        · exact hn d ho (hclosed d pr h2 h257 q hp hd)
        · exact hsquare d pr h2 h257 q hp hs
        · exact ne (hunique d pr h2 h257 s (hyes s hs) q hp hsd hd)
    · exact hn q hq

private def fraction (rows : List (ℕ×ℕ×ℕ)) (p : ℕ) : ℕ × ℕ :=
  match rows.lookup p with
  | some (v,_) => (v,1000000)
  | none => (p+1,p-1)

private def weight (rows : List (ℕ×ℕ×ℕ)) (excluded : List ℕ) (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else
    match rows.lookup p with
    | some (v,_) => (v : ℚ)/1000000
    | none => major p

private lemma weight_frac {rows : List (ℕ×ℕ×ℕ)} {ex : List ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hn : p ∉ ex) : weight rows ex p = ((fraction rows p).1 : ℚ) / (fraction rows p).2 ∧
    0 < (fraction rows p).2 := by
  cases h : rows.lookup p with
  | none => simp [weight, fraction, hn, h, major, Nat.cast_sub (show 1≤p by omega), show 1<p by omega]
  | some r => obtain ⟨v,k⟩ := r; simp [weight, fraction, hn, h]

private lemma lookup_mem {c v k : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : l.lookup c = some (v,k)) : (c,v,k) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨b,a⟩ := a
    by_cases e : c=b
    · subst b
      have ha : a=(v,k) := by simpa [List.lookup] using h
      subst a
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using h))

-- The numerical test only needs one proper divisor to discard a composite integer.
private def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

private def composite (p : ℕ) : Bool :=
  decide (p < 2) || divisors.any (fun d => decide (1 < d ∧ d < p ∧ d ∣ p))

private lemma composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
  have hn : ¬ composite p = true := by
    simp only [composite, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rintro (h | ⟨d, _, h, hd, hdvd⟩)
    · exact (Nat.not_lt_of_ge hp.two_le) h
    · rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega
  cases h : composite p <;> simp_all

private def rowOK (t : Table) (excluded : List ℕ) (r : ℕ×ℕ×ℕ) : Bool :=
  let (c,v,k) := r
  let u := c*k-1
  decide (2 ≤ u ∧ 2 ≤ c ∧ (c+1)*1000000 ≤ c*v ∧ v*(c-1) ≤ (c+1)*1000000 ∧
    (c+1)*(u+1)*1000000 ≤ c*v*(u-1)) &&
  (List.range k).all (fun j =>
    let p := c*j-1
    decide ((c+1)*(fraction t.rows p).1*1000000 ≤ c*v*(fraction t.rows p).2) ||
    composite p || decide (p ∈ excluded) ||
    t.smaller.any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠257 ∧ q∣p+1)))

private lemma read_row (t : Table) (excluded : List ℕ) (c v k : ℕ)
    (ok : rowOK t excluded (c,v,k) = true) :
    2 ≤ c*k-1 ∧ (1+1/(c:ℚ) ≤ (v:ℚ)/1000000 ∧ (v:ℚ)/1000000 ≤ major c) ∧
    (1+1/(c:ℚ))*major (c*k-1) ≤ (v:ℚ)/1000000 ∧
    ∀ j : Fin k, let p := c*j.val-1
      p.Prime → p ∉ excluded →
      (∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → c≤q) →
      (1+1/(c:ℚ))*weight t.rows excluded p ≤ (v:ℚ)/1000000 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hu,hc,ha,hb,hd⟩,small⟩ := ok
  have hc' : (0:ℚ)<c := by exact_mod_cast (show 0<c by omega)
  have hc1 : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
  have hu' : (1:ℚ)<(↑(c*k-1):ℚ) := by exact_mod_cast (show 1<c*k-1 by omega)
  have hfactor : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
  rw [hfactor]
  refine ⟨hu,⟨?_,?_⟩,?_,?_⟩
  · rw [div_le_div_iff₀ hc' (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using ha : (c+1)*1000000 ≤ v*c)
  · unfold major
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have g : (v:ℚ)*(↑(c-1):ℚ) ≤ ((c:ℚ)+1)*1000000 := by exact_mod_cast hb
    simpa [Nat.cast_sub (show 1≤c by omega)] using g
  · let u := c*k-1
    change (((c:ℚ)+1)/c)*(((u:ℚ)+1)/((u:ℚ)-1)) ≤ (v:ℚ)/1000000
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc' (by dsimp [u]; linarith)) (by norm_num)]
    have g : ((c:ℚ)+1)*((u:ℚ)+1)*1000000 ≤ c*v*(↑(u-1):ℚ) := by exact_mod_cast hd
    rw [Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at g
    linarith only [g]
  · intro j p hp hout hmin
    have s := List.all_eq_true.mp small j.val (List.mem_range.mpr j.isLt)
    change (decide ((c+1)*(fraction t.rows p).1*1000000 ≤ c*v*(fraction t.rows p).2) ||
      composite p || decide (p ∈ excluded) ||
      t.smaller.any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠257 ∧ q∣p+1))) = true at s
    simp only [hout, composite_false hp, decide_false, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true] at s
    rcases s with s | ⟨q,_,hq⟩
    · obtain ⟨eqw,hpos⟩ := weight_frac (rows:=t.rows) hp.two_le hout
      rw [eqw,div_mul_div_comm,div_le_div_iff₀ (mul_pos hc' (by exact_mod_cast hpos)) (by norm_num)]
      have g : ((c:ℚ)+1)*(fraction t.rows p).1*1000000 ≤ (c:ℚ)*v*(fraction t.rows p).2 := by exact_mod_cast s
      linarith only [g]
    · exact False.elim ((Nat.not_le_of_lt hq.1) (hmin q hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2))

private lemma bounds {t : Table} {ex : List ℕ} (hok : t.rows.all (rowOK t ex) = true)
    {c : ℕ} (hc : 2≤c) (hn : c∉ex) :
    1+1/(c:ℚ) ≤ weight t.rows ex c ∧ weight t.rows ex c ≤ major c := by
  cases h : t.rows.lookup c with
  | none => simp only [weight, h, if_neg hn]; exact ⟨one_add_le_B hc,le_rfl⟩
  | some r =>
    obtain ⟨v,k⟩ := r
    simpa only [weight,if_neg hn,h] using
      (read_row t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))).2.1

private lemma edge {t : Table} {ex : List ℕ} (hok : t.rows.all (rowOK t ex) = true)
    {c p : ℕ} (hc : c∉ex) (hp : p.Prime) (hpout : p∉ex) (hd : c∣p+1)
    (hmin : ∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → c≤q)
    (hs : weight t.rows ex c ≠ major c) :
    (1+1/(c:ℚ))*weight t.rows ex p ≤ weight t.rows ex c := by
  cases h : t.rows.lookup c with
  | none => exact (hs (by simp [weight,hc,h])).elim
  | some r =>
    obtain ⟨v,k⟩ := r
    have row := read_row t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))
    obtain ⟨j,hj⟩ := hd
    have eqp : p=c*j-1 := by omega
    conv_rhs => simp only [weight,if_neg hc,h]
    by_cases hjk : j<k
    · simpa only [←eqp] using row.2.2.2 ⟨j,hjk⟩ (by simpa only [←eqp] using hp)
        (by simpa only [←eqp] using hpout) (by simpa only [←eqp] using hmin)
    · have hj' := Nat.mul_le_mul_left c (show k≤j by omega)
      have hb := B_anti (a:=c*k-1) row.1 (b:=p) (by omega)
      exact (mul_le_mul_of_nonneg_left ((bounds hok hp.two_le hpout).2.trans hb) (by positivity)).trans row.2.2.1

-- For an additional prime below the floor, its contribution would reach or exceed two.
private def floorOK (t : Table) : Bool :=
  let S := t.present.toFinset
  let u := ∏ s ∈ S, (s+1)
  let v := ∏ s ∈ S, s
  (List.range t.floor).all fun j => decide (2*(j*v) ≤ (j+1)*u)

private def passed (t : Table) : Bool :=
  let excluded := t.excluded
  let w := weight t.rows excluded
  validate t t.absent t.reasons && floorOK t && t.rows.all (rowOK t excluded) &&
    decide (1 ≤ w 3 ∧ 1 ≤ w 7 ∧ 1 ≤ w 31 ∧ 1 ≤ w 127) &&
    decide ((1 + 1/(2:ℚ)^24)*((1+257^2)/(257^2)) *
      ((w 3*w 7*w 31*w 127*(4096/4095*(32768/32767)))*((257^2/(257^2-3))*(4112/4110*((16448/16446)*(131584/131582))))) < 2)

private theorem impossible_table {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*∏ p ∈ P, (p+1)=2^(m+1)*257^e*∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (t : Table) (ht : passed t=true)
    (hy : ∀ q ∈ t.present, q ∈ P) (hn : ∀ q ∈ t.absent, q ∉ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c ∈ ({257}:Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨clos,_,unique,_,_,square,_,_⟩ := facts hP hK E
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨heq,hfloor⟩,hrows⟩,hleaf⟩,hnum⟩ := ht
  have floor_bound : ∀ p ∈ P, p ∉ t.present → t.floor ≤ p := by
    intro p hp hout
    by_contra! hl
    have bad := List.all_eq_true.mp hfloor p (List.mem_range.mpr hl)
    have sy : t.present.toFinset ⊆ P := fun q hq => hy q (List.mem_toFinset.mp hq)
    have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257^e)
      (by omega : 257^e ≤ 1+257^e) E (Finset.insert_subset hp sy)
    have houts : p ∉ t.present.toFinset := by simpa using hout
    rw [Finset.prod_insert houts, Finset.prod_insert houts] at ha
    exact (not_le_of_gt ha) (of_decide_eq_true bad)
  have out := ban_sound t hy hn floor_bound
    (fun d pr h2 h257 => clos d pr h2 (by simpa using h257))
    (fun d pr h2 h257 => square d pr h2 (by simpa using h257))
    (fun d pr h2 h257 => unique d pr h2 (by simpa using h257))
    heq
  have allowed (p : ℕ) (hp : p ∈ P) : p ∉ t.excluded := fun h => out p h hp
  apply sharper_close hP E hm he (weight t.rows (t.excluded))
  · exact fun p hp => bounds hrows (hP _ hp).1.two_le (allowed p hp)
  · intro p hp c hc hd hmin hs
    exact edge hrows (allowed c hc) (hP p hp).1 (allowed p hp) hd
      (fun q hq h2 h257 hdiv => hmin q hq h2 (by simpa using h257) hdiv) hs
  · exact hleaf
  · exact hnum

-- If 31 is present, 19 cannot be absent.
set_option maxRecDepth 20000 in
private def table1 : Table :=
  { present := [3, 5, 7, 31]
    absent := [2, 13, 19, 257]
    floor := 17
    reasons := [(29,3,5), (59,3,5), (1877,3,5), (41,3,5), (83,3,5), (97,7,1), (167,3,5), (181,13,0),
     (251,3,1), (293,7,1), (11,0,0), (307,11,0), (349,5,1), (5843,3,5), (761,3,5), (1523,3,5),
     (3301,13,0), (5333,3,5), (6857,3,1), (37,19,0), (9397,37,0), (10667,3,5), (12953,3,5)]
    rows := [(3,1637398,4), (5,1227981,18), (7,1148941,54), (31,1051749,4), (61,1018794,14),
     (79,1023242,3), (127,1008015,113), (157,1010362,4), (223,1005244,12), (313,1003877,10),
     (487,1002273,19), (1783,1000666,11), (2503,1000590,5)]
    excluded := [12953, 10667, 9397, 37, 6857, 5333, 3301, 1523, 761, 5843, 349, 307,
     11, 293, 251, 181, 167, 97, 83, 41, 1877, 59, 29, 2,
     13, 19, 257]
    smaller := [5, 7, 31] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked1 : passed table1 = true := by decide +kernel

-- If 19 is present without 31, then 37 must occur.
set_option maxRecDepth 20000 in
private def table2 : Table :=
  { present := [3, 5, 7, 19]
    absent := [2, 13, 31, 37, 257]
    floor := 26
    reasons := [(113,3,5), (1811,3,5), (3019,5,19), (3623,3,5), (227,3,5), (29,3,5), (41,3,5), (83,3,5),
     (97,7,1), (139,5,19), (167,3,5), (181,13,0), (251,3,1), (293,7,1), (11,0,0), (307,11,0),
     (349,5,1), (761,3,5), (1523,3,5), (2539,5,19), (3301,13,0), (5333,3,5), (6857,3,1), (7873,31,0),
     (9397,37,0), (10159,5,19), (10667,3,5), (12953,3,5), (14731,29,0), (61,31,0), (15493,61,0), (16001,3,1),
     (16763,3,5), (18287,3,1), (73,37,0), (18541,73,0)]
    rows := [(3,1696574,4), (5,1272363,8), (7,1148941,54), (19,1060227,15), (127,1007979,152),
     (151,1007130,27), (223,1005244,12), (1783,1000666,11)]
    excluded := [18541, 73, 18287, 16763, 16001, 15493, 61, 14731, 12953, 10667, 10159, 9397,
     7873, 6857, 5333, 3301, 2539, 1523, 761, 349, 307, 11, 293, 251,
     181, 167, 139, 97, 83, 41, 29, 227, 3623, 3019, 1811, 113,
     2, 13, 31, 37, 257]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked2 : passed table2 = true := by decide +kernel

-- With 19 and 37 but without 31, the prime 127 must occur.
set_option maxRecDepth 20000 in
private def table3 : Table :=
  { present := [3, 5, 7, 19, 37]
    absent := [2, 13, 31, 127, 257]
    floor := 86
    reasons := [(73,0,0), (443,3,5), (739,5,19), (887,3,5), (1109,3,5), (1553,3,5), (11,0,0), (1627,11,0),
     (1997,3,1), (2293,31,0), (2441,3,5), (2663,3,1), (43,0,0), (3181,43,0), (3329,3,1), (3847,13,0),
     (4217,3,5), (61,0,0), (4513,61,0), (67,0,0), (4957,67,0), (5179,5,19), (5623,19,37), (41,0,0),
     (6067,41,0), (6659,3,1), (6733,13,0), (7103,3,5), (97,7,1), (7177,97,0), (7547,3,5), (103,13,0),
     (7621,103,0), (59,0,0), (8731,59,0), (9323,3,1), (9397,127,0), (9619,5,19), (9767,3,5), (10211,3,5),
     (10433,3,5), (10729,5,19), (151,19,37), (11173,151,0), (11321,3,1), (79,0,0), (157,79,0), (11617,157,0),
     (11839,5,19), (11987,3,1), (12653,3,1), (89,3,1), (13171,89,0), (13763,3,5), (14207,3,5), (193,97,0),
     (14281,193,0), (14503,7,1), (101,3,5), (14947,101,0), (15391,13,0), (15761,3,5), (16057,31,0), (16427,37,1),
     (16649,3,1), (16871,3,5), (17093,3,5), (29,0,0), (17167,29,0), (17389,5,19), (17981,3,1), (18869,3,5),
     (83,0,0), (139,5,19), (167,3,5), (181,13,0), (251,3,1), (293,7,1), (307,11,0), (349,5,1)]
    rows := [(3,1730264,3), (5,1297630,6), (7,1148941,54), (19,1081283,4), (37,1027133,524),
     (223,1005244,12), (1783,1000666,11)]
    excluded := [349, 307, 293, 251, 181, 167, 139, 83, 18869, 17981, 17389, 17167,
     29, 17093, 16871, 16649, 16427, 16057, 15761, 15391, 14947, 101, 14503, 14281,
     193, 14207, 13763, 13171, 89, 12653, 11987, 11839, 11617, 157, 79, 11321,
     11173, 151, 10729, 10433, 10211, 9767, 9619, 9397, 9323, 8731, 59, 7621,
     103, 7547, 7177, 97, 7103, 6733, 6659, 6067, 41, 5623, 5179, 4957,
     67, 4513, 61, 4217, 3847, 3329, 3181, 43, 2663, 2441, 2293, 1997,
     1627, 11, 1553, 1109, 887, 739, 443, 73, 2, 13, 31, 127,
     257]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked3 : passed table3 = true := by decide +kernel

-- The alternative with 19, 37 and 127 but without 31 is impossible.
set_option maxRecDepth 20000 in
private def table4 : Table :=
  { present := [3, 5, 7, 19, 37, 127]
    absent := [2, 13, 31, 257]
    floor := 263
    reasons := [(73,0,0), (443,3,5), (739,5,19), (887,3,5), (1109,3,5), (1553,3,5), (11,0,0), (1627,11,0),
     (1997,3,1), (2293,31,0), (2441,3,5), (2663,3,1), (43,0,0), (3181,43,0), (3329,3,1), (3847,13,0),
     (4217,3,5), (61,0,0), (4513,61,0), (67,0,0), (4957,67,0), (5179,5,19), (5623,19,37), (41,0,0),
     (6067,41,0), (83,0,0), (97,0,0), (139,0,0), (167,0,0), (181,0,0), (223,0,0), (251,0,0),
     (293,7,1), (307,11,0), (349,5,1), (419,3,5), (433,31,0), (461,3,5), (503,3,1), (587,7,1),
     (601,43,0), (23,0,0), (643,23,0), (727,13,0), (769,5,19), (797,3,5), (29,0,0), (811,29,0),
     (839,3,5), (853,61,0), (881,3,1), (937,67,0), (1021,73,0), (1049,5,1), (1063,19,37), (1091,3,5),
     (1217,3,5), (1231,11,0), (1259,3,1), (1301,3,5), (1399,5,1), (1427,3,5), (53,0,0), (1483,53,0),
     (1511,3,1), (1567,7,1), (1609,5,19), (1637,3,1), (1693,11,1), (1721,3,5), (1847,3,5), (1861,7,1),
     (1889,3,1), (1931,3,5), (1973,3,5), (71,0,0), (1987,71,0), (2029,5,19), (2099,5,1), (151,0,0),
     (2113,151,0), (2141,3,1), (2239,5,19), (2267,3,1), (163,0,0), (2281,163,0), (2309,3,5), (2351,7,1),
     (2393,3,1), (2477,3,5), (2617,11,0), (2659,5,19), (761,3,5), (1523,3,5), (2539,5,19), (3301,13,0),
     (5333,3,5), (6857,3,1), (7873,31,0), (10159,5,19), (10667,3,5), (12953,3,5), (14731,29,0), (15493,61,0),
     (16001,3,1), (16763,3,5), (18287,3,1), (18541,73,0)]
    rows := [(3,1730606,3), (5,1297887,6), (7,1143711,383), (19,1081497,4), (37,1027336,180),
     (127,1007979,152), (1777,1000668,11)]
    excluded := [18541, 18287, 16763, 16001, 15493, 14731, 12953, 10667, 10159, 7873, 6857, 5333,
     3301, 2539, 1523, 761, 2659, 2617, 2477, 2393, 2351, 2309, 2281, 163,
     2267, 2239, 2141, 2113, 151, 2099, 2029, 1987, 71, 1973, 1931, 1889,
     1861, 1847, 1721, 1693, 1637, 1609, 1567, 1511, 1483, 53, 1427, 1399,
     1301, 1259, 1231, 1217, 1091, 1063, 1049, 1021, 937, 881, 853, 839,
     811, 29, 797, 769, 727, 643, 23, 601, 587, 503, 461, 433,
     419, 349, 307, 293, 251, 223, 181, 167, 139, 97, 83, 6067,
     41, 5623, 5179, 4957, 67, 4513, 61, 4217, 3847, 3329, 3181, 43,
     2663, 2441, 2293, 1997, 1627, 11, 1553, 1109, 887, 739, 443, 73,
     2, 13, 31, 257]
    smaller := [7, 37] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked4 : passed table4 = true := by decide +kernel

-- With 19 and 31, omitting 223 would force 433.
set_option maxRecDepth 20000 in
private def table5 : Table :=
  { present := [3, 5, 7, 19, 31]
    absent := [2, 13, 223, 257, 433]
    floor := 152
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,3,5), (379,5,19), (569,3,5), (683,3,1), (29,0,0),
     (41,0,0), (83,0,0), (97,0,0), (139,0,0), (167,3,5), (181,13,0), (251,3,1), (293,7,1),
     (11,0,0), (307,11,0), (349,5,1), (419,3,5), (461,3,5), (503,3,1), (587,7,1), (43,0,0),
     (601,43,0), (23,0,0), (643,23,0), (727,13,0), (769,5,19), (797,3,5), (811,29,0), (839,3,5),
     (61,0,0), (853,61,0), (881,3,1), (67,0,0), (937,67,0), (73,0,0), (1021,73,0), (1049,5,1),
     (1091,3,5), (1217,3,5), (1231,11,0), (1259,3,1), (1301,3,5), (1399,5,1), (1427,3,5), (53,0,0),
     (1483,53,0), (1511,3,1), (1553,3,5), (1567,7,1), (1609,5,19), (1637,3,1), (1693,11,1), (1721,3,5),
     (127,0,0), (1777,127,0), (557,3,1), (619,5,19), (743,3,5), (929,3,5)]
    rows := [(3,1689058,4), (5,1266726,8), (7,1144143,255), (19,1055530,39), (31,1033722,46),
     (607,1002668,4), (991,1001331,7), (1063,1001046,18), (1213,1000929,16)]
    excluded := [929, 743, 619, 557, 1777, 127, 1721, 1693, 1637, 1609, 1567, 1553,
     1511, 1483, 53, 1427, 1399, 1301, 1259, 1231, 1217, 1091, 1049, 1021,
     73, 937, 67, 881, 853, 61, 839, 811, 797, 769, 727, 643,
     23, 601, 43, 587, 503, 461, 419, 349, 307, 11, 293, 251,
     181, 167, 139, 97, 83, 41, 29, 683, 569, 379, 227, 151,
     113, 37, 2, 13, 223, 257, 433]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked5 : passed table5 = true := by decide +kernel

-- The alternative with 433 but without 223 is impossible.
set_option maxRecDepth 20000 in
private def table6 : Table :=
  { present := [3, 5, 7, 19, 31, 433]
    absent := [2, 13, 223, 257]
    floor := 235
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,0,0), (379,5,19), (569,3,5), (16981,7,433), (36389,3,5),
     (683,3,1), (29,0,0), (41,0,0), (83,0,0), (97,0,0), (139,0,0), (167,0,0), (181,0,0),
     (251,3,1), (293,7,1), (307,7,433), (349,5,1), (419,3,5), (48481,7,433), (461,3,5), (503,3,1),
     (587,7,1), (601,7,433), (643,7,433), (727,7,433), (61,0,0), (557,3,1), (619,5,19), (743,3,5),
     (929,3,5), (991,31,433), (1301,3,5), (1487,3,5), (1549,5,1), (2293,31,433), (2417,3,5), (2789,3,1),
     (2851,31,433), (3037,7,1), (3347,3,1), (3533,3,5), (3719,3,5), (3967,31,433), (4091,3,5), (4153,31,433),
     (4339,5,19), (4463,3,1), (4649,5,1), (5021,3,1), (5393,3,5), (5641,7,433), (5827,31,433), (6199,5,1),
     (6323,3,5), (6571,31,433), (7129,5,19), (7253,3,1), (7687,31,1), (7873,31,433), (8059,5,19), (8369,3,1),
     (8431,31,433), (8741,3,5), (8803,31,433), (9547,7,433), (9733,31,433), (9857,3,5), (10477,13,1), (10601,3,1),
     (10663,31,433), (10973,3,5), (11159,3,1), (11593,31,433), (11717,3,1), (11779,5,19), (11903,3,5), (12647,3,5),
     (13267,31,433), (13577,3,5), (13763,3,5), (14011,31,433), (14197,31,433), (14321,3,5), (14879,3,5), (15313,31,433),
     (15809,3,5), (16057,7,433), (16553,3,5), (16987,31,433), (17359,5,19), (17483,3,5), (17669,3,5), (18041,3,5),
     (18289,5,19), (18413,3,1), (18661,7,433), (19157,3,5), (19219,31,1), (19777,31,433), (19963,7,433), (20149,5,1),
     (20521,31,433), (20707,31,433), (21017,3,5), (22133,3,5), (22381,19,1), (22567,7,433), (22691,3,5), (22877,3,1),
     (23063,31,1), (23311,31,433), (23497,31,433), (23869,5,19), (23993,3,1), (24179,3,5), (24551,3,1), (24799,5,1),
     (24923,3,5), (25171,7,433), (25357,31,433), (25667,3,1), (26597,3,5), (26783,3,1), (27031,31,433), (27527,3,5),
     (27961,31,433), (28643,3,5), (29077,7,433), (29201,3,5), (29387,3,5), (29573,3,1), (29759,3,5), (30689,3,1),
     (30937,31,433), (31123,31,433), (31247,3,1), (31991,3,5), (32363,3,1), (32611,31,433), (32797,23,1), (32983,7,433),
     (33107,3,5), (33479,3,1), (33851,3,5), (34471,31,433), (34781,3,5), (34843,31,433), (35153,3,1), (35339,3,5),
     (35401,31,433), (35897,3,5), (36083,3,5), (36269,3,1), (37013,3,5), (37199,5,1), (37447,31,433), (37571,3,5),
     (37633,31,433), (38377,31,433), (38501,3,1), (38749,5,1), (38873,3,5), (39679,5,19), (39989,3,5), (40237,31,433),
     (40361,31,1), (40423,31,433), (40609,5,19), (41539,5,19), (41849,3,1), (41911,13,1), (42221,3,5), (42283,31,1),
     (42407,3,1), (42841,31,433), (43151,3,5), (43399,5,1), (44267,3,5), (44453,3,5), (44701,7,433), (44887,31,433),
     (45197,3,1), (45259,5,19), (45569,7,1), (45631,31,433), (45817,31,433), (46499,5,1), (46747,31,433), (46933,31,433),
     (47057,3,5), (47119,5,19), (47491,31,433), (48049,5,1), (48731,3,5), (49103,3,1), (49537,31,433), (50033,3,5),
     (50591,3,5), (50777,3,1), (50839,5,19), (51521,3,5), (127,0,0)]
    rows := [(3,1688585,4), (5,1266420,8), (7,1145928,107), (19,1055329,42), (31,1032298,1668),
     (433,1002665,14), (607,1002538,4), (1213,1000864,42), (3463,1000329,15)]
    excluded := [127, 51521, 50839, 50777, 50591, 50033, 49537, 49103, 48731, 48049, 47491, 47119,
     47057, 46933, 46747, 46499, 45817, 45631, 45569, 45259, 45197, 44887, 44701, 44453,
     44267, 43399, 43151, 42841, 42407, 42283, 42221, 41911, 41849, 41539, 40609, 40423,
     40361, 40237, 39989, 39679, 38873, 38749, 38501, 38377, 37633, 37571, 37447, 37199,
     37013, 36269, 36083, 35897, 35401, 35339, 35153, 34843, 34781, 34471, 33851, 33479,
     33107, 32983, 32797, 32611, 32363, 31991, 31247, 31123, 30937, 30689, 29759, 29573,
     29387, 29201, 29077, 28643, 27961, 27527, 27031, 26783, 26597, 25667, 25357, 25171,
     24923, 24799, 24551, 24179, 23993, 23869, 23497, 23311, 23063, 22877, 22691, 22567,
     22381, 22133, 21017, 20707, 20521, 20149, 19963, 19777, 19219, 19157, 18661, 18413,
     18289, 18041, 17669, 17483, 17359, 16987, 16553, 16057, 15809, 15313, 14879, 14321,
     14197, 14011, 13763, 13577, 13267, 12647, 11903, 11779, 11717, 11593, 11159, 10973,
     10663, 10601, 10477, 9857, 9733, 9547, 8803, 8741, 8431, 8369, 8059, 7873,
     7687, 7253, 7129, 6571, 6323, 6199, 5827, 5641, 5393, 5021, 4649, 4463,
     4339, 4153, 4091, 3967, 3719, 3533, 3347, 3037, 2851, 2789, 2417, 2293,
     1549, 1487, 1301, 991, 929, 743, 619, 557, 61, 727, 643, 601,
     587, 503, 461, 48481, 419, 349, 307, 293, 251, 181, 167, 139,
     97, 83, 41, 29, 683, 36389, 16981, 569, 379, 227, 151, 113,
     37, 2, 13, 223, 257]
    smaller := [7, 19] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked6 : passed table6 = true := by decide +kernel

-- With 19, 31 and 223, at least one of 607 and 991 must occur.
set_option maxRecDepth 20000 in
private def table7 : Table :=
  { present := [3, 5, 7, 19, 31, 223]
    absent := [2, 13, 257, 607, 991]
    floor := 477
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,0,0), (379,0,0), (569,3,5), (683,3,1), (797,3,5),
     (911,3,5), (1063,7,223), (17,0,0), (1291,17,0), (1367,3,1), (1481,3,5), (1709,3,1), (23,0,0),
     (1747,23,0), (1823,3,5), (1861,7,1), (2089,5,19), (29,0,0), (2203,29,0), (2393,3,1), (2621,3,5),
     (2659,5,19), (2887,19,1), (2963,3,5), (79,0,0), (3001,79,0), (3191,3,5), (3229,5,19), (11,0,0),
     (3343,11,0), (3457,7,223), (3533,3,5), (47,0,0), (3571,47,0), (3761,3,1), (3989,3,5), (53,0,0),
     (4027,53,0), (4217,3,5), (59,0,0), (4483,59,0), (4597,11,1), (4673,3,5), (4787,3,1), (5167,17,0),
     (139,0,0), (5281,139,0), (5471,3,1), (5623,37,0), (5737,151,0), (5813,3,1), (5851,7,223), (5927,3,5),
     (6079,5,19), (6269,3,5), (6421,13,1), (89,0,0), (6763,89,0), (6991,23,0), (7219,19,1), (193,0,0),
     (7333,193,0), (7523,3,1), (199,0,0), (7561,199,0), (7789,5,19), (211,0,0), (8017,211,0), (8093,3,5),
     (8663,19,1), (8929,5,19), (9043,7,223), (241,0,0), (9157,241,0), (9461,3,5), (9613,11,0), (9689,3,5),
     (9803,3,5), (10069,5,19), (10259,3,1), (10487,3,5), (10601,3,1), (10639,5,19), (283,0,0), (10753,283,0),
     (10867,11,0), (11057,3,5), (11171,7,1), (11399,5,1), (11437,7,223), (11551,19,1), (11779,5,19), (11969,3,1),
     (12007,79,0), (12197,3,5), (12539,3,5), (331,0,0), (12577,331,0), (12653,3,1), (12919,5,19), (13033,7,1),
     (13109,3,5), (173,0,0), (13147,173,0), (13337,3,1), (13451,3,5), (13679,3,1), (13831,7,223), (13907,3,5),
     (373,0,0), (14173,373,0), (14249,5,1), (14401,379,0), (14591,3,5), (14629,5,19), (15161,19,1), (15199,5,1),
     (15313,13,0), (15427,7,223), (409,0,0), (15541,409,0), (15731,3,1), (15959,3,5), (16073,3,1), (16111,53,0),
     (16187,3,5), (16301,3,5), (16339,5,19), (433,0,0), (16453,433,0), (16529,3,5), (109,0,0), (16567,109,0),
     (16871,3,5), (17099,3,1), (17137,11,0), (17327,19,1), (17669,3,5), (233,0,0), (17707,233,0), (17783,3,1),
     (18049,5,1), (18353,3,5), (19037,3,5), (19379,3,5), (19417,7,223), (19759,5,19), (19949,5,1), (20063,3,5),
     (20101,23,1), (20177,3,1), (269,0,0), (20443,269,0), (20747,3,5), (20899,5,1), (21013,7,223), (21089,3,5),
     (21317,3,5), (21773,3,5), (22039,5,19), (22153,11,0), (22229,3,1), (22343,7,1), (22381,19,1), (22571,3,1),
     (23027,3,5), (307,0,0), (613,307,0), (23293,613,0), (23369,3,5), (631,79,0), (23977,631,0), (317,0,0),
     (24091,317,0), (24281,3,1), (24509,3,5), (24547,19,1), (24623,3,1), (24851,3,5), (24889,5,19), (41,0,0),
     (83,0,0), (97,0,0), (167,0,0), (181,0,0), (64187,3,1), (3121,7,223), (251,0,0), (293,0,0),
     (349,0,0), (61,0,0), (557,3,1), (619,5,19), (743,3,5), (929,3,5), (1301,3,5), (1487,3,5),
     (1549,5,1), (2293,37,0), (2417,3,5), (2789,3,1), (2851,23,0), (3037,7,1), (3347,3,1), (3719,3,5),
     (4091,3,5), (67,0,0), (4153,67,0), (4339,5,19), (4463,3,1), (127,0,0)]
    rows := [(3,1684363,4), (5,1263267,8), (7,1148667,57), (19,1052716,1313), (31,1032704,150),
     (223,1005077,16), (1783,1000583,51), (3967,1000425,3), (7933,1000165,7), (19531,1000073,5)]
    excluded := [127, 4463, 4339, 4153, 67, 4091, 3719, 3347, 3037, 2851, 2789, 2417,
     2293, 1549, 1487, 1301, 929, 743, 619, 557, 61, 349, 293, 251,
     3121, 64187, 181, 167, 97, 83, 41, 24889, 24851, 24623, 24547, 24509,
     24281, 24091, 317, 23977, 631, 23369, 23293, 613, 307, 23027, 22571, 22381,
     22343, 22229, 22153, 22039, 21773, 21317, 21089, 21013, 20899, 20747, 20443, 269,
     20177, 20101, 20063, 19949, 19759, 19417, 19379, 19037, 18353, 18049, 17783, 17707,
     233, 17669, 17327, 17137, 17099, 16871, 16567, 109, 16529, 16453, 433, 16339,
     16301, 16187, 16111, 16073, 15959, 15731, 15541, 409, 15427, 15313, 15199, 15161,
     14629, 14591, 14401, 14249, 14173, 373, 13907, 13831, 13679, 13451, 13337, 13147,
     173, 13109, 13033, 12919, 12653, 12577, 331, 12539, 12197, 12007, 11969, 11779,
     11551, 11437, 11399, 11171, 11057, 10867, 10753, 283, 10639, 10601, 10487, 10259,
     10069, 9803, 9689, 9613, 9461, 9157, 241, 9043, 8929, 8663, 8093, 8017,
     211, 7789, 7561, 199, 7523, 7333, 193, 7219, 6991, 6763, 89, 6421,
     6269, 6079, 5927, 5851, 5813, 5737, 5623, 5471, 5281, 139, 5167, 4787,
     4673, 4597, 4483, 59, 4217, 4027, 53, 3989, 3761, 3571, 47, 3533,
     3457, 3343, 11, 3229, 3191, 3001, 79, 2963, 2887, 2659, 2621, 2393,
     2203, 29, 2089, 1861, 1823, 1747, 23, 1709, 1481, 1367, 1291, 17,
     1063, 911, 797, 683, 569, 379, 227, 151, 113, 37, 2, 13,
     257, 607, 991]
    smaller := [] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked7 : passed table7 = true := by decide +kernel

private theorem required_mem {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∉ P)
    (halt : 19 ∈ P ∨ 31 ∈ P) :
    19 ∈ P ∧ 31 ∈ P ∧ 223 ∈ P ∧ (607 ∈ P ∨ 991 ∈ P) := by
  have h2 : 2 ∉ P := fun hx => (hP 2 hx).2 rfl
  have case1 (d31 : 31 ∈ P) (d19 : 19 ∉ P) : False := by
    apply impossible_table hP E hm he table1 checked1
    · intro q hq
      change q ∈ ([3, 5, 7, 31] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 19, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have case2 (d19 : 19 ∈ P) (d31 : 31 ∉ P) (d37 : 37 ∉ P) : False := by
    apply impossible_table hP E hm he table2 checked2
    · intro q hq
      change q ∈ ([3, 5, 7, 19] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 31, 37, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have case3 (d19 : 19 ∈ P) (d37 : 37 ∈ P) (d31 : 31 ∉ P) (d127 : 127 ∉ P) : False := by
    apply impossible_table hP E hm he table3 checked3
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 37] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 31, 127, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have case4 (d19 : 19 ∈ P) (d37 : 37 ∈ P) (d127 : 127 ∈ P) (d31 : 31 ∉ P) : False := by
    apply impossible_table hP E hm he table4 checked4
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 37, 127] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 31, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have case5 (d19 : 19 ∈ P) (d31 : 31 ∈ P) (d223 : 223 ∉ P) (d433 : 433 ∉ P) : False := by
    apply impossible_table hP E hm he table5 checked5
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 31] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 223, 257, 433] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have case6 (d19 : 19 ∈ P) (d31 : 31 ∈ P) (d433 : 433 ∈ P) (d223 : 223 ∉ P) : False := by
    apply impossible_table hP E hm he table6 checked6
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 31, 433] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 223, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have case7 (d19 : 19 ∈ P) (d31 : 31 ∈ P) (d223 : 223 ∈ P) (d607 : 607 ∉ P) (d991 : 991 ∉ P) : False := by
    apply impossible_table hP E hm he table7 checked7
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 31, 223] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 257, 607, 991] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h19 : 19 ∈ P := by
    by_contra hn
    exact case1 (halt.resolve_left hn) hn
  have h31 : 31 ∈ P := by
    by_contra hn
    by_cases h37 : 37 ∈ P
    · by_cases h127 : 127 ∈ P
      · exact case4 h19 h37 h127 hn
      · exact case3 h19 h37 hn h127
    · exact case2 h19 hn h37
  have h223 : 223 ∈ P := by
    by_contra hn
    by_cases h433 : 433 ∈ P
    · exact case6 h19 h31 h433 hn
    · exact case5 h19 h31 hn h433
  refine ⟨h19, h31, h223, ?_⟩
  by_cases h607 : 607 ∈ P
  · exact Or.inl h607
  refine Or.inr ?_
  by_contra h991
  exact case7 h19 h31 h223 h607 h991

-- With m = 8, the required factors use up the available power of two.
-- If 19 occurs this determines P exactly, and its balance equation is inconsistent.
private theorem exponent_two_ne_eight {e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ 8 + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (8 + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (halt : 19 ∈ P ∨ 31 ∈ P) : False := by
  have hodd : (257 ^ e) % 2 = 1 := by simp [Nat.pow_mod]
  have h2 : 2 ∣ (2 ^ 8 + 1) * (1 + 257 ^ e) :=
    (show 2 ∣ 1 + 257 ^ e by omega).mul_left _
  have budget {S : Finset ℕ} (hs : S ⊆ P) : ¬ 512 ∣ ∏ s ∈ S, (s + 1) := by
    intro hd
    have hbig := hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun s => s + 1) hs)
    have h := mul_dvd_mul h2 hbig
    exact not_two_pow_dvd hP (by omega) E h
  rcases halt with h19 | h31
  · let S : Finset ℕ := {3,5,7,19}
    have sub : S ⊆ P := by
      intro r hr
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    have v : ∏ s ∈ S, (s+1) = 3840 := by decide +kernel
    have u : ∏ s ∈ S, s = 1995 := by decide +kernel
    have eq : P = S := Finset.Subset.antisymm (by
      intro q hq
      by_contra hn
      apply budget (Finset.insert_subset hq sub)
      rw [Finset.prod_insert hn, v]
      have heven : 2 ∣ q+1 := by
        obtain ⟨t, ht⟩ := (hP q hq).1.odd_of_ne_two (hP q hq).2
        omega
      exact mul_dvd_mul heven (by decide : 256 ∣ 3840)) sub
    rw [eq,v,u] at E
    omega
  · have sub : ({3,5,7,31} : Finset ℕ) ⊆ P := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    exact budget sub (by decide +kernel)

-- When e/d is odd, every prime factor of 257^d+1 must occur in P. For
-- d = 32, 64, 128, 256, 512 the indicated prime would reuse a divisor of
-- 5+1 or 19+1, either directly or through 23 dividing 7681+1.
private theorem exponent_lift {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h32 : 32 ∣ e) : 1024 ∣ e := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨clos, _, unique, _, _, _, source, _⟩ := facts hP hK E
  have no3 {q : ℕ} (ne : q ≠ 5) (hd : 3 ∣ q + 1) : q ∉ P :=
    fun hq => ne (unique 3 Nat.prime_three (by decide) (by decide) q hq 5 h5 hd (by decide))
  have no5 {q : ℕ} (ne : q ≠ 19) (hd : 5 ∣ q + 1) : q ∉ P :=
    fun hq => ne (unique 5 (by norm_num) (by decide) (by decide) q hq 19 h19 hd (by decide))
  have n7681 : 7681 ∉ P := fun hq => no3 (q := 23) (by decide) (by decide)
    (clos 23 (by norm_num) (by decide) (by decide) 7681 hq (by decide))
  have lift {d q : ℕ} (hd : d ∣ e) (pq : q.Prime) (q2 : q ≠ 2)
      (q257 : q ∉ ({257} : Finset ℕ)) (out : q ∉ P) (hq : q ∣ 257 ^ d + 1) : d * 2 ∣ e := by
    obtain ⟨k, rfl⟩ := hd
    rcases Nat.even_or_odd k with heven | hodd
    · obtain ⟨t, ht⟩ := heven
      exact ⟨t, by rw [ht]; ring⟩
    · have hpow : 257 ^ d + 1 ∣ 257 ^ (d * k) + 1 := by
        simpa only [pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow (257 ^ d) 1
      exact (out (source q pq q2 q257 (by simpa only [Nat.add_comm 1] using hq.trans hpow))).elim
  have d64 : 64 ∣ e := lift (d := 32) (q := 65537) h32 (by norm_num) (by decide) (by decide)
    (no3 (by decide) (by decide)) (by decide +kernel)
  have d128 : 128 ∣ e := lift (d := 64) (q := 769) d64 (by norm_num) (by decide) (by decide)
    (no5 (by decide) (by decide)) (by decide +kernel)
  have d256 : 256 ∣ e := lift (d := 128) (q := 7681) d128 (by norm_num) (by decide) (by decide)
    n7681 (by decide +kernel)
  have d512 : 512 ∣ e := lift (d := 256) (q := 25601) d256 (by norm_num) (by decide) (by decide)
    (no3 (by decide) (by decide)) (by decide +kernel)
  exact lift (d := 512) (q := 40961) d512 (by norm_num) (by decide) (by decide)
    (no3 (by decide) (by decide)) (by decide +kernel)

/-- The extra simple primes are at least 2223 in the 607 family and at least 920
in the 991 family. In particular the two survivors are mutually exclusive. -/
theorem forced_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (hm : 24 ≤ padicValNat 2 n ∨ padicValNat 2 n % 16 = 8)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬ 13 ∣ n) (halt : 19 ∣ n ∨ 31 ∣ n) :
    19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ (32 ∣ n.factorization 257 → 1024 ∣ n.factorization 257) ∧
    ((607 ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 257 →
      r ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ r) ∨
      (991 ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 257 →
      r ∉ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) → 920 ≤ r)) := by
  have hn := h.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  have hzsq := ((hS 257).mpr rfl).2.2
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn).mp hzsq
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 257 two_ne_zero).trans hzsq, hn⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_contra hbad
    exact hpz ((hS p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one h hzmem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have dvd_of_mem {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
  have mem_of_dvd {q : ℕ} (pq : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 257) (hq : q ∣ n) : q ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pq, hq, hn⟩⟩,
      fun h => hz (Finset.mem_singleton.mp h)⟩
  have h257 : 257 ∉ P := by simp [P]
  have toP {q : ℕ} (hprime : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 257) : q ∣ n → q ∈ P :=
    mem_of_dvd hprime h2 hz
  have m3 := toP (by norm_num) (by decide) (by decide) h3
  have m5 := toP (by norm_num) (by decide) (by decide) h5
  have m7 := toP (by norm_num) (by decide) (by decide) h7
  have altP := halt.imp (toP (by norm_num) (by decide) (by decide)) (toP (by norm_num) (by decide) (by decide))
  have hlarge : 24 ≤ padicValNat 2 n := by
    rcases hm with h | h
    · exact h
    by_contra! hlt
    have heq : padicValNat 2 n = 8 := by omega
    rw [heq] at E
    exact exponent_two_ne_eight hP E m3 m5 m7 altP
  obtain ⟨a,b,c,x⟩ := required_mem hP h257 E hlarge he m3 m5 m7 (fun hx => h13 (dvd_of_mem hx)) altP
  refine ⟨dvd_of_mem a, dvd_of_mem b, dvd_of_mem c, exponent_lift hP E m5 a, ?_⟩
  rcases x with hx | hx
  · refine Or.inl ⟨dvd_of_mem hx, ?_⟩
    intro r pr hd h2 hz hr
    have hsub : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hab := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257 ^ n.factorization 257)
      (by omega : 257 ^ n.factorization 257 ≤ 1 + 257 ^ n.factorization 257) E
      (Finset.insert_subset (toP pr h2 hz hd) hsub)
    have hu : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (s + 1) = 16735272960 := by decide +kernel
    have hv : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), s = 8371401045 := by decide +kernel
    rw [Finset.prod_insert hr, Finset.prod_insert hr, hu, hv] at hab
    omega
  · refine Or.inr ⟨dvd_of_mem hx, ?_⟩
    intro r pr hd h2 hz hr
    have hsub : ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) ⊆ P := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hab := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257 ^ n.factorization 257)
      (by omega : 257 ^ n.factorization 257 ≤ 1 + 257 ^ n.factorization 257) E
      (Finset.insert_subset (toP pr h2 hz hd) hsub)
    have hu : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), (s + 1) = 27304919040 := by decide +kernel
    have hv : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), s = 13667312085 := by decide +kernel
    rw [Finset.prod_insert hr, Finset.prod_insert hr, hu, hv] at hab
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R1.Support

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 257 →
      r ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ r) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 257 →
      r ∉ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) → 920 ≤ r) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, fun n h hS he hm h3 h5 h7 h13 halt => ?_⟩
  obtain ⟨h19,h31,h223,lift,cases⟩ := Support.forced_support h hS (Or.inr hm) h3 h5 h7 h13 halt
  have he1024 := Nat.mod_eq_zero_of_dvd (lift (Nat.dvd_of_mod_eq_zero he))
  rcases cases with ⟨h607, gap⟩ | ⟨h991, gap⟩
  · exact (ha n h hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h607 gap).trans (le_max_left A B)
  · exact (hb n h hS he1024 hm h3 h5 h7 h13 h19 h31 h223 h991 gap).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R1
