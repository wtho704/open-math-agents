import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3

/-!
# The repeated prime 23 in Erdős problem 1052

Each simple prime appears once on the right side of the unitary-divisor identity.
This bounds products along the chains obtained by following the least odd divisor
other than 23 of the next even number. The terminal primes have the form
`2^i * 23^j - 1`. The two-dimensional tail estimate adapts the argument of
@AlfredMelson in #42452. The finite path weights refine the proof on @wtho704's
previous 257 branch. All finite checks use kernel reduction. The three surviving small primes have
distinct bounds for every further prime. The exponent of two is twice an integer
whose prime divisors are at least 211 and are 1 or 3 modulo 8.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1.Support

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

private theorem telescope (t : ℚ) (ht : 5 < t) (F : ℕ → ℚ) (h0 : ∀ j, 0 ≤ F j)
    (hF : ∀ j, F j ≤ (t*23^j)/(t*23^j-4)) (k : ℕ) :
    ∏ j ∈ Finset.range k, F j ≤ t/(t-5) := by
  have hgt (j : ℕ) : 5 < t*23^j := by
    have hpow : (1:ℚ) ≤ 23^j := one_le_pow₀ (by norm_num)
    calc 5 < t := ht
         _ ≤ t*23^j := le_mul_of_one_le_right (by linarith) hpow
  have bound (n : ℕ) : (∏ j ∈ Finset.range n, F j) * (t*23^n/(t*23^n-5)) ≤ t/(t-5) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let x := t*(23:ℚ)^n
      have hx : 5 < x := hgt n
      have h23 : t*23^(n+1) = 23*x := by dsimp [x]; ring
      have hstep : x/(x-4) * ((23*x)/(23*x-5)) ≤ x/(x-5) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      rw [Finset.prod_range_succ, h23, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => h0 j)) ih
      exact (mul_le_mul_of_nonneg_right (hF n) (div_nonneg (by linarith) (by linarith))).trans hstep
  have hone : 1 ≤ t*23^k/(t*23^k-5) := by
    rw [le_div_iff₀ (by linarith [hgt k])]
    linarith
  exact (le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => h0 j) hone).trans (bound k)

private theorem smooth_tail (Q : Finset ℕ) (N J : ℕ) (hN : 5 ≤ N) (hJ : 5 < 23^J)
    (hge : ∀ q ∈ Q, N ≤ q)
    (hsm : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*23^j) :
    ∏ q ∈ Q, ((q:ℚ)+1)/((q:ℚ)-1) ≤
    (((N:ℚ)+1)/((N:ℚ)-3))^J * ((23:ℚ)^J/(23^J-5)) := by
  classical
  have hw : ∀ q : ℕ, ∃ i j : ℕ, q ∈ Q → q+1=2^i*23^j := by
    intro q
    by_cases h : q ∈ Q
    · obtain ⟨i,j,eq⟩ := hsm q h
      exact ⟨i,j,fun _ => eq⟩
    · exact ⟨0,0,fun hm => (h hm).elim⟩
  choose I V hIV using hw
  let F := fun j : ℕ => ∏ q ∈ Q.filter (fun q => V q=j), ((q:ℚ)+1)/((q:ℚ)-1)
  have h0 (j : ℕ) : 0 ≤ F j := by
    apply Finset.prod_nonneg
    intro q hq
    apply B_nonneg
    have := hge q (Finset.mem_filter.mp hq).1
    omega
  have fiber (j a : ℕ) (ha : 4 ≤ a)
      (hqa : ∀ q ∈ Q.filter (fun q => V q=j), a ≤ q) :
      F j ≤ ((a:ℚ)+1)/((a:ℚ)-3) := by
    apply tail_bound _ _ _ rfl ha hqa
    intro q hq r hr hqr
    obtain ⟨hqQ,hqj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrQ,hrj⟩ := Finset.mem_filter.mp hr
    have eq := hIV q hqQ
    have er := hIV r hrQ
    rw [hqj] at eq
    rw [hrj] at er
    have hle : I q < I r := by
      by_contra! h
      have h' := Nat.mul_le_mul_right (23^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      omega
    have h' := Nat.mul_le_mul_right (23^j) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hle))
    rw [pow_succ] at h'
    nlinarith only [eq, er, h']
  have hhigh (k : ℕ) : F (J+k) ≤ ((23:ℚ)^J*23^k)/((23:ℚ)^J*23^k-4) := by
    have hbig : 5 < (23:ℕ)^(J+k) := lt_of_lt_of_le hJ (Nat.pow_le_pow_right (by decide) (by omega))
    have H := fiber (J+k) (23^(J+k)-1) (by omega) (by
      intro q hq
      obtain ⟨hqQ,hqj⟩ := Finset.mem_filter.mp hq
      have eq := hIV q hqQ
      rw [hqj] at eq
      have hmul : 23^(J+k) ≤ 2^(I q)*23^(J+k) := by
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega)
    rw [Nat.cast_sub (by omega : 1 ≤ (23:ℕ)^(J+k))] at H
    push_cast at H
    rw [← pow_add]
    convert H using 1; ring
  let K := Q.sup V+1
  have hmap : ∀ q ∈ Q, V q ∈ Finset.range (J+K) := by
    intro q hq
    apply Finset.mem_range.mpr
    have := Finset.le_sup (f:=V) hq
    dsimp [K]; omega
  have eq := Finset.prod_fiberwise_of_maps_to hmap (fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1))
  change ∏ j ∈ Finset.range (J+K), F j = _ at eq
  rw [← eq, Finset.prod_range_add]
  have low : ∏ j ∈ Finset.range J, F j ≤ (((N:ℚ)+1)/((N:ℚ)-3))^J := by
    rw [← Finset.card_range J, ← Finset.prod_const]
    simpa using Finset.prod_le_prod (s:=Finset.range J) (fun j _ => h0 j)
      (fun j _ => fiber j N (by omega) (fun q hq => hge q (Finset.mem_filter.mp hq).1))
  have hi := telescope ((23:ℚ)^J) (by exact_mod_cast hJ) (fun k => F (J+k)) (fun k => h0 _) hhigh K
  have hNq : (5:ℚ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul low hi (Finset.prod_nonneg fun k _ => h0 _)
    (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem support_mem : ∀ {m e : ℕ} {P : Finset ℕ},
    (∀ p ∈ P, p.Prime ∧ p≠2) → 23 ∉ P →
    (2^m+1)*(1+23^e)*∏ p ∈ P, (p+1) = 2^(m+1)*23^e*∏ p ∈ P, p →
    40 ≤ m → 8 ≤ e → m%4=2 →
    ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) ⊆ P ∧ (16381 ∈ P ∨ 16921 ∈ P ∨ 16927 ∈ P) := by
  let smallLeaves : Finset ℕ :=
    {3, 7, 31, 127, 367, 1471, 4231, 8191, 16927, 94207, 131071, 194671, 524287, 1083391, 25745371, 69337087, 296071777, 411925951, 1109393407, 2147483647, 71001178111, 217908828607}

  let tailBound : ℚ :=
    (((1000000000000:ℚ)+1)/(1000000000000-3))^9 * ((23 : ℚ)^9/(23^9-5))

  -- A zero means that the entry needs no composite divisor witness.
  let leafDivisors : Array (Array ℕ) := #[
    #[0, 2, 2, 2, 2, 2, 2, 2, 2],
    #[0, 3, 7, 3, 359, 3, 0, 3, 7],
    #[0, 7, 3, 41, 3, 0, 3, 7, 3],
    #[0, 3, 0, 3, 31, 3, 7, 3, 14633],
    #[3, 0, 3, 0, 3, 7, 3, 19, 0],
    #[0, 3, 0, 3, 7, 3, 17, 3, 0],
    #[3, 0, 3, 7, 3, 0, 3, 0, 0],
    #[0, 3, 7, 3, 239, 3, 31, 3, 0],
    #[3, 7, 3, 269, 3, 19, 3, 7, 0],
    #[7, 3, 31, 3, 463, 3, 7, 0, 0],
    #[3, 11, 3, 11, 3, 7, 3, 0, 0],
    #[23, 3, 0, 3, 7, 3, 26161, 0, 0],
    #[3, 0, 3, 7, 3, 29, 3, 0, 0],
    #[0, 3, 7, 3, 31, 3, 0, 0, 0],
    #[3, 7, 3, 727, 3, 1013, 0, 0, 0],
    #[7, 3, 17, 3, 167, 3, 0, 0, 0],
    #[3, 19, 3, 20399, 3, 7, 0, 0, 0],
    #[0, 3, 0, 3, 7, 3, 0, 0, 0],
    #[3, 103, 3, 7, 3, 0, 0, 0, 0],
    #[0, 3, 7, 3, 257, 0, 0, 0, 0],
    #[3, 7, 3, 11, 3, 0, 0, 0, 0],
    #[7, 3, 0, 3, 103, 0, 0, 0, 0],
    #[3, 83, 3, 41, 0, 0, 0, 0, 0],
    #[47, 3, 17, 3, 0, 0, 0, 0, 0],
    #[3, 263, 3, 7, 0, 0, 0, 0, 0],
    #[31, 3, 7, 3, 0, 0, 0, 0, 0],
    #[3, 7, 3, 107, 0, 0, 0, 0, 0],
    #[7, 3, 0, 0, 0, 0, 0, 0, 0],
    #[3, 3673, 3, 0, 0, 0, 0, 0, 0],
    #[233, 3, 31, 0, 0, 0, 0, 0, 0],
    #[3, 11, 3, 0, 0, 0, 0, 0, 0],
    #[0, 3, 0, 0, 0, 0, 0, 0, 0],
    #[3, 7, 0, 0, 0, 0, 0, 0, 0],
    #[7, 3, 0, 0, 0, 0, 0, 0, 0],
    #[3, 19, 0, 0, 0, 0, 0, 0, 0],
    #[31, 3, 0, 0, 0, 0, 0, 0, 0],
    #[3, 0, 0, 0, 0, 0, 0, 0, 0],
    #[223, 0, 0, 0, 0, 0, 0, 0, 0],
    #[3, 0, 0, 0, 0, 0, 0, 0, 0],
    #[7, 0, 0, 0, 0, 0, 0, 0, 0]]

  have small_leaf {x i j : ℕ} (hx : x.Prime) (hlt : x < 1000000000000)
      (heq : x+1 = 2^i*23^j) : x ∈ smallLeaves := by
    have hi : i < 40 := by
      by_contra! bad
      have hi := Nat.pow_le_pow_right (by decide : 0<2) bad
      have hm := Nat.le_mul_of_pos_right (2^i) (pow_pos (by decide : 0<23) j)
      omega
    have hj : j < 9 := by
      by_contra! bad
      have hj := Nat.pow_le_pow_right (by decide : 0<23) bad
      have hm := Nat.le_mul_of_pos_left (23^j) (Nat.two_pow_pos i)
      omega
    have checked : ∀ a : Fin 40, ∀ b : Fin 9, let y := 2^a.val*23^b.val-1
        let t := (leafDivisors[a.val]!)[b.val]!
        1000000000000 ≤ y ∨ y < 2 ∨ y ∈ smallLeaves ∨ (1<t ∧ t<y ∧ t∣y) := by decide +kernel
    have row := checked ⟨i,hi⟩ ⟨j,hj⟩
    dsimp only at row
    rw [show 2^i*23^j-1=x by omega] at row
    rcases row with h | h | h | ⟨ht,hlt',hd⟩
    · omega
    · exact (Nat.not_lt_of_ge hx.two_le h).elim
    · exact h
    · rcases (Nat.dvd_prime hx).mp hd with eq | eq <;> omega

  have exclude {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2^m+1)*(1+23^e)*∏ p ∈ P, (p+1) = 2^(m+1)*23^e*∏ p ∈ P, p)
      (hm : 40 ≤ m) (he : 8 ≤ e) (w : ℕ → ℚ)
      (hb : ∀ p ∈ P, 1+1/(p:ℚ) ≤ w p ∧ w p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
      (hedge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({23} : Finset ℕ) → r ∣ p+1 → c ≤ r) →
        w c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*w p ≤ w c)
      (hw : ∀ x ∈ smallLeaves, 1 ≤ w x)
      (hnum : (1+1/(2:ℚ)^40)*((1+23^8)/(23^8))*
        ((∏ x ∈ smallLeaves, w x)*tailBound) < 2) : False := by
    classical
    have hz : Nat.Prime 23 := by decide
    have hK : ∀ c : ℕ, c.Prime → c ∣ 23^e → c ∈ ({23} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨L,sub,leaf,master⟩ := master_gen hP hK (by positivity) E w hb hedge
    have form (x : ℕ) (hx : x ∈ L) : ∃ i j : ℕ, x+1=2^i*23^j :=
      two_pow_mul_pow_of_odd_primes_eq (by omega) (fun c hc h2 hd => Finset.mem_singleton.mp (leaf x hx c hc h2 hd))
    have pos (x : ℕ) (hx : x ∈ L) : 0 ≤ w x := (show (0:ℚ) ≤ 1+1/(x:ℚ) by positivity).trans (hb x (sub hx)).1
    have smallSub : L.filter (fun x => x<1000000000000) ⊆ smallLeaves := by
      intro x hx
      obtain ⟨hl,lt⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,j,eq⟩ := form x hl
      exact small_leaf (hP x (sub hl)).1 lt eq
    have small := Finset.prod_le_prod_of_subset_of_one_le (f := w) smallSub
      (fun x hx => pos x (Finset.mem_filter.mp hx).1) (fun x hx _ => hw x hx)
    let Q := L.filter (fun x => ¬x<1000000000000)
    have big : ∏ x ∈ Q, w x ≤ tailBound := by
      have bound := smooth_tail Q 1000000000000 9 (by decide) (by decide)
        (fun q hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2)
        (fun q hq => form q (Finset.mem_filter.mp hq).1)
      exact (Finset.prod_le_prod (fun x hx => pos x (Finset.mem_filter.mp hx).1)
        (fun x hx => (hb x (sub (Finset.mem_filter.mp hx).1)).2)).trans (by change (∏ x ∈ Q, ((x:ℚ)+1)/((x:ℚ)-1)) ≤ tailBound; simpa only [tailBound, Nat.cast_ofNat] using bound)
    have small0 : 0 ≤ ∏ x ∈ smallLeaves, w x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hw x hx)
    have b0 : 0 ≤ ∏ x ∈ Q, w x := Finset.prod_nonneg fun x hx => pos x (Finset.mem_filter.mp hx).1
    have split := Finset.prod_filter_mul_prod_filter_not L (fun x => x<1000000000000) w
    rw [← split] at master
    apply table_close hm master (by positivity) (kk_le (by norm_num) (le_refl 23) he)
      (Finset.prod_nonneg fun x hx => pos x (Finset.mem_filter.mp hx).1) b0 big
    have hh : (∏ x ∈ L.filter (fun x => x<1000000000000), w x)*tailBound ≤ (∏ x ∈ smallLeaves, w x)*tailBound :=
      mul_le_mul_of_nonneg_right small (by norm_num [tailBound])
    norm_num1 at hh hnum ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity)) hnum

  -- Each table assumes that the primes in present occur and those in absent do not.
  -- Reasons justify additional exclusions. A row (c,v,k) bounds the whole path above
  -- c by v/1000000000. Multipliers below k are checked individually. At or above k the
  -- decreasing bound (p+1)/(p-1) suffices. The smaller list witnesses prime divisors
  -- below c when a putative parent belongs to a different path.
  let Table := List ℕ × List ℕ × ℕ × List (ℕ×ℕ×ℕ) × List (ℕ×ℕ×ℕ) × List ℕ × List ℕ
  let presentOf (t : Table) := t.1
  let absentOf (t : Table) := t.2.1
  let floorOf (t : Table) := t.2.2.1
  let reasonsOf (t : Table) := t.2.2.2.1
  let rowsOf (t : Table) := t.2.2.2.2.1
  let excludedOf (t : Table) := t.2.2.2.2.2.1
  let smallerOf (t : Table) := t.2.2.2.2.2.2

  let major (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

  -- A rule excludes p by abundance, closure, a square divisor, or a shared divisor.
  let validReason (t : Table) (old : List ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
    let (p,d,s) := row
    decide ((d=0 ∧ p<(floorOf t) ∧ p∉(presentOf t)) ∨
      (d.Prime ∧ d≠2 ∧ d≠23 ∧ d ∣ p+1 ∧
        ((s=2 ∧ d=5) ∨ (s=0 ∧ d∈old) ∨ (s=1 ∧ d*d ∣ p+1) ∨ (s∈(presentOf t) ∧ s≠p ∧ d∣s+1))))

  let validate (t : Table) (old : List ℕ) (rs : List (ℕ×ℕ×ℕ)) : Bool :=
    rs.foldr (fun r next old => validReason t old r && next (r.1::old))
      (fun old => decide (old = (excludedOf t))) old

  have ban_sound {P : Finset ℕ} (t : Table)
      (hyes : ∀ p ∈ (presentOf t), p ∈ P) (hno : ∀ p ∈ (absentOf t), p ∉ P)
      (hfloor : ∀ p ∈ P, p ∉ (presentOf t) → (floorOf t) ≤ p)
      (hclosed : ∀ d : ℕ, d.Prime → d≠2 → d≠23 → ∀ p ∈ P, d∣p+1 → d∈P)
      (hsquare : ∀ d : ℕ, d.Prime → d≠2 → d≠23 → ∀ p ∈ P, ¬d*d∣p+1)
      (hunique : ∀ d : ℕ, d.Prime → d≠2 → d≠23 → ∀ p ∈ P, ∀ q ∈ P,
        d∣p+1 → d∣q+1 → p=q)
      (no5 : ∀ p ∈ P, ¬5∣p+1)
      (hv : validate t (absentOf t) (reasonsOf t) = true) : ∀ p ∈ (excludedOf t), p ∉ P := by
    suffices h : ∀ (rs : List (ℕ×ℕ×ℕ)) (ns : List ℕ), (∀ p ∈ ns, p ∉ P) →
        validate t ns rs = true → ∀ p ∈ (excludedOf t), p ∉ P from h (reasonsOf t) (absentOf t) hno hv
    intro rs
    induction rs with
    | nil =>
      intro ns hn hv
      have he : ns = (excludedOf t) := of_decide_eq_true hv
      rwa [← he]
    | cons r rs ih =>
      intro ns hn hv
      obtain ⟨p,d,s⟩ := r
      simp only [validate, List.foldr_cons, Bool.and_eq_true, validReason, decide_eq_true_eq] at hv
      apply ih (p :: ns) _ hv.2
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · intro hp
        rcases hv.1 with ⟨_,hlt,hout⟩ | ⟨pr,h2,h23,hd,other⟩
        · exact (Nat.not_le_of_lt hlt) (hfloor q hp hout)
        · rcases other with ⟨_,rfl⟩ | ⟨_,ho⟩ | ⟨_,hs⟩ | ⟨hs,ne,hsd⟩
          · exact no5 q hp hd
          · exact hn d ho (hclosed d pr h2 h23 q hp hd)
          · exact hsquare d pr h2 h23 q hp hs
          · exact ne (hunique d pr h2 h23 s (hyes s hs) q hp hsd hd)
      · exact hn q hq

  let fraction (rows : List (ℕ×ℕ×ℕ)) (p : ℕ) : ℕ × ℕ :=
    match rows.lookup p with
    | some (v,_) => (v,1000000000)
    | none => (p+1,p-1)

  let weight (rows : List (ℕ×ℕ×ℕ)) (excluded : List ℕ) (p : ℕ) : ℚ :=
    if p ∈ excluded then 1 else
      match rows.lookup p with
      | some (v,_) => (v : ℚ)/1000000000
      | none => major p

  have weight_frac {rows : List (ℕ×ℕ×ℕ)} {ex : List ℕ} {p : ℕ} (hp : 2 ≤ p)
      (hn : p ∉ ex) : weight rows ex p = ((fraction rows p).1 : ℚ) / (fraction rows p).2 ∧
      0 < (fraction rows p).2 := by
    cases h : rows.lookup p with
    | none => simp [weight, fraction, hn, h, major, Nat.cast_sub (show 1≤p by omega), show 1<p by omega]
    | some r => obtain ⟨v,k⟩ := r; simp [weight, fraction, hn, h]

  have lookup_mem {c v k : ℕ} {l : List (ℕ × ℕ × ℕ)}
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
  let divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 281, 283, 293, 311, 317, 337, 349, 353, 379, 397, 401, 421, 431, 433, 457, 487, 491, 499, 509, 521, 547, 607, 617, 641, 677, 691, 743]

  let composite (p : ℕ) : Bool :=
    decide (p < 2) || divisors.any (fun d => decide (1 < d ∧ d < p ∧ d ∣ p))

  have composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
    have hn : ¬ composite p = true := by
      simp only [composite, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      rintro (h | ⟨d, _, h, hd, hdvd⟩)
      · exact (Nat.not_lt_of_ge hp.two_le) h
      · rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega
    cases h : composite p <;> simp_all

  let normalOK (t : Table) (excluded : List ℕ) (r : ℕ×ℕ×ℕ) : Bool :=
    let (c,v,k) := r
    let u := c*k-1
    decide (2 ≤ u ∧ 2 ≤ c ∧ (c+1)*1000000000 ≤ c*v ∧ v*(c-1) ≤ (c+1)*1000000000 ∧
      (c+1)*(u+1)*1000000000 ≤ c*v*(u-1)) &&
    (List.range k).all (fun j =>
      let p := c*j-1
      decide ((c+1)*(fraction (rowsOf t) p).1*1000000000 ≤ c*v*(fraction (rowsOf t) p).2) ||
      composite p || decide (p ∈ excluded) ||
      (smallerOf t).any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠23 ∧ q∣p+1)))

  have read_row (t : Table) (excluded : List ℕ) (c v k : ℕ)
      (ok : normalOK t excluded (c,v,k) = true) :
      2 ≤ c*k-1 ∧ (1+1/(c:ℚ) ≤ (v:ℚ)/1000000000 ∧ (v:ℚ)/1000000000 ≤ major c) ∧
      (1+1/(c:ℚ))*major (c*k-1) ≤ (v:ℚ)/1000000000 ∧
      ∀ j : Fin k, let p := c*j.val-1
        p.Prime → p ∉ excluded →
        (∀ q : ℕ, q.Prime → q≠2 → q≠23 → q∣p+1 → c≤q) →
        (1+1/(c:ℚ))*weight (rowsOf t) excluded p ≤ (v:ℚ)/1000000000 := by
    simp only [normalOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hu,hc,ha,hb,hd⟩,small⟩ := ok
    have hc' : (0:ℚ)<c := by exact_mod_cast (show 0<c by omega)
    have hc1 : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
    have hu' : (1:ℚ)<(↑(c*k-1):ℚ) := by exact_mod_cast (show 1<c*k-1 by omega)
    have hfactor : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
    rw [hfactor]
    refine ⟨hu,⟨?_,?_⟩,?_,?_⟩
    · rw [div_le_div_iff₀ hc' (by norm_num)]
      exact_mod_cast (by simpa [Nat.mul_comm] using ha : (c+1)*1000000000 ≤ v*c)
    · dsimp only [major]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have g : (v:ℚ)*(↑(c-1):ℚ) ≤ ((c:ℚ)+1)*1000000000 := by exact_mod_cast hb
      simpa [Nat.cast_sub (show 1≤c by omega)] using g
    · let u := c*k-1
      change (((c:ℚ)+1)/c)*(((u:ℚ)+1)/((u:ℚ)-1)) ≤ (v:ℚ)/1000000000
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc' (by dsimp [u]; linarith)) (by norm_num)]
      have g : ((c:ℚ)+1)*((u:ℚ)+1)*1000000000 ≤ c*v*(↑(u-1):ℚ) := by exact_mod_cast hd
      rw [Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at g
      linarith only [g]
    · intro j p hp hout hmin
      have s := List.all_eq_true.mp small j.val (List.mem_range.mpr j.isLt)
      change (decide ((c+1)*(fraction (rowsOf t) p).1*1000000000 ≤ c*v*(fraction (rowsOf t) p).2) ||
        composite p || decide (p ∈ excluded) ||
        (smallerOf t).any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠23 ∧ q∣p+1))) = true at s
      simp only [hout, composite_false hp, decide_false, Bool.or_false, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true] at s
      rcases s with s | ⟨q,_,hq⟩
      · obtain ⟨eqw,hpos⟩ := weight_frac (rows:=(rowsOf t)) hp.two_le hout
        rw [eqw,div_mul_div_comm,div_le_div_iff₀ (mul_pos hc' (by exact_mod_cast hpos)) (by norm_num)]
        have g : ((c:ℚ)+1)*(fraction (rowsOf t) p).1*1000000000 ≤ (c:ℚ)*v*(fraction (rowsOf t) p).2 := by exact_mod_cast s
        linarith only [g]
      · exact False.elim ((Nat.not_le_of_lt hq.1) (hmin q hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2))

  -- A known supplier to a simple prime is unique. Its row therefore costs one
  -- comparison even when the next possible unclassified prime is extremely large.
  let pinnedOK (t : Table) (ex : List ℕ) (c v : ℕ) : Bool :=
    decide (1+1/(c:ℚ) ≤ (v:ℚ)/1000000000 ∧ (v:ℚ)/1000000000 ≤ major c ∧
      (c = 5 ∨ (c.Prime ∧ c≠2 ∧ c≠23 ∧ ∃ y ∈ (presentOf t), c ∣ y+1 ∧
        (1+1/(c:ℚ))*weight (rowsOf t) ex y ≤ (v:ℚ)/1000000000)))

  let rowOK (t : Table) (ex : List ℕ) (r : ℕ×ℕ×ℕ) : Bool :=
    if r.2.2 = 0 then pinnedOK t ex r.1 r.2.1 else normalOK t ex r

  have row_bounds (t : Table) (ex : List ℕ) (c v k : ℕ)
      (ok : rowOK t ex (c,v,k) = true) :
      1+1/(c:ℚ) ≤ (v:ℚ)/1000000000 ∧ (v:ℚ)/1000000000 ≤ major c := by
    by_cases hk : k=0
    · simp only [rowOK, hk, if_true, pinnedOK, decide_eq_true_eq] at ok
      exact ⟨ok.1,ok.2.1⟩
    · exact (read_row t ex c v k (by simpa [rowOK,hk] using ok)).2.1

  have bounds {t : Table} {ex : List ℕ} (hok : (rowsOf t).all (rowOK t ex) = true)
      {c : ℕ} (hc : 2≤c) (hn : c∉ex) :
      1+1/(c:ℚ) ≤ weight (rowsOf t) ex c ∧ weight (rowsOf t) ex c ≤ major c := by
    cases h : (rowsOf t).lookup c with
    | none => simp only [weight, h, if_neg hn]; exact ⟨one_add_le_B hc,le_rfl⟩
    | some r =>
      obtain ⟨v,k⟩ := r
      simpa only [weight,if_neg hn,h] using
        row_bounds t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))

  have edge {P : Finset ℕ} {t : Table} {ex : List ℕ} (hok : (rowsOf t).all (rowOK t ex) = true)
      (donor : ∀ (c y p : ℕ), c.Prime → c≠2 → c≠23 → y ∈ (presentOf t) → c ∣ y+1 → c ∣ p+1 →
        p ∈ P → p=y) (no5 : ∀ p ∈ P, ¬5 ∣ p+1)
      {c p : ℕ} (hpP : p ∈ P) (hc : c∉ex) (hp : p.Prime) (hpout : p∉ex) (hd : c∣p+1)
      (hmin : ∀ q : ℕ, q.Prime → q≠2 → q≠23 → q∣p+1 → c≤q)
      (hs : weight (rowsOf t) ex c ≠ major c) :
      (1+1/(c:ℚ))*weight (rowsOf t) ex p ≤ weight (rowsOf t) ex c := by
    cases h : (rowsOf t).lookup c with
    | none => exact (hs (by simp [weight,hc,h])).elim
    | some r =>
      obtain ⟨v,k⟩ := r
      have ok := List.all_eq_true.mp hok _ (lookup_mem h)
      by_cases hk : k=0
      · simp only [rowOK,hk,if_true,pinnedOK,decide_eq_true_eq] at ok
        rcases ok.2.2 with eq | ⟨pr,h2,h23,y,hy,hdvd,hle⟩
        · exact (no5 p hpP (eq ▸ hd)).elim
        · have hpy := donor c y p pr h2 h23 hy hdvd hd hpP
          simpa only [hpy,weight,if_neg hc,h] using hle
      have row := read_row t ex c v k (by simpa [rowOK,hk] using ok)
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
  let floorOK (t : Table) : Bool :=
    let S := (presentOf t).toFinset
    let u := ∏ s ∈ S, (s+1)
    let v := ∏ s ∈ S, s
    decide (u ≤ 2*v ∧ ((floorOf t)-1)*(2*v-u) ≤ u)

  let passed (t : Table) : Bool :=
    let excluded := (excludedOf t)
    let w := weight (rowsOf t) excluded
    validate t (absentOf t) (reasonsOf t) && floorOK t && (rowsOf t).all (rowOK t excluded) &&
      decide (∀ x ∈ smallLeaves, 1 ≤ w x) &&
      decide ((1+1/(2:ℚ)^40)*((1+23^8)/(23^8))*((∏ x ∈ smallLeaves, w x)*tailBound)<2)

  have impossible_table {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2^m+1)*(1+23^e)*∏ p ∈ P, (p+1)=2^(m+1)*23^e*∏ p ∈ P, p)
      (hm : 40 ≤ m) (he : 8 ≤ e) (no5 : ∀ p ∈ P, ¬5∣p+1) (t : Table) (ht : passed t=true)
      (hy : ∀ q ∈ (presentOf t), q ∈ P) (hn : ∀ q ∈ (absentOf t), q ∉ P) : False := by
    have hz : Nat.Prime 23 := by norm_num
    have hK : ∀ c : ℕ, c.Prime → c ∣ 23^e → c ∈ ({23}:Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨clos,_,unique,_,_,square,_,_⟩ := facts hP hK E
    simp only [passed, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨heq,hfloor⟩,hrows⟩,hleaf⟩,hnum⟩ := ht
    have floor_bound : ∀ p ∈ P, p ∉ (presentOf t) → (floorOf t) ≤ p := by
      intro p hp hout
      by_contra! hl
      let U := ∏ s ∈ (presentOf t).toFinset, (s+1)
      let V := ∏ s ∈ (presentOf t).toFinset, s
      have f : U ≤ 2*V ∧ ((floorOf t)-1)*(2*V-U) ≤ U := of_decide_eq_true hfloor
      have hle := (Nat.mul_le_mul_right (2*V-U) (show p ≤ (floorOf t)-1 by omega)).trans f.2
      have eq : U+(2*V-U)=2*V := by omega
      have bad : 2*(p*V) ≤ (p+1)*U := by nlinarith only [hle,congrArg (p*·) eq]
      have sy : (presentOf t).toFinset ⊆ P := fun q hq => hy q (List.mem_toFinset.mp hq)
      have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 23^e)
        (by omega : 23^e ≤ 1+23^e) E (Finset.insert_subset hp sy)
      have houts : p ∉ (presentOf t).toFinset := by simpa using hout
      rw [Finset.prod_insert houts, Finset.prod_insert houts] at ha
      exact (not_le_of_gt ha) bad
    have out := ban_sound t hy hn floor_bound
      (fun d pr h2 h23 => clos d pr h2 (by simpa using h23))
      (fun d pr h2 h23 => square d pr h2 (by simpa using h23))
      (fun d pr h2 h23 => unique d pr h2 (by simpa using h23))
      no5 heq
    have allowed (p : ℕ) (hp : p ∈ P) : p ∉ (excludedOf t) := fun h => out p h hp
    refine exclude hP E hm he (weight (rowsOf t) (excludedOf t)) ?_ ?_ hleaf hnum
    · exact fun p hp => bounds hrows (hP _ hp).1.two_le (allowed p hp)
    · intro p hp c hc hd hmin hs
      apply edge hrows (fun d y u pr h2 h23 hy' hd1 hd2 hu =>
        unique d pr h2 (by simpa using h23) u hu y (hy y hy') hd2 hd1) no5 hp (allowed c hc) (hP p hp).1 (allowed p hp) hd
        (fun q hq h2 h23 hdiv => hmin q hq h2 (by simpa using h23) hdiv) hs



  -- Exclude the support containing 3, 5 and missing 7.
  let table0 : Table :=
    ([3, 5],
      [2, 7, 23],
      5,
      [],
      [(3,1600000000,0), (5,1200000000,0)],
      [2, 7, 23],
      [])

  have checked0 : passed table0 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7 and missing 13.
  let table1 : Table :=
    ([3, 5, 7],
      [2, 13, 23],
      11,
      [(41,3,5), (83,3,5), (97,7,1), (139,5,2), (167,3,5), (181,13,0), (761,3,5)],
      [(3,1600000000,0), (5,1200000000,0), (7,1154627627,29), (31,1058578588,3), (61,1023076132,6),
       (127,1010386359,7)],
      [761, 181, 167, 139, 97, 83, 41, 2, 13, 23],
      [])

  have checked1 : passed table1 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13 and missing 103.
  let table2 : Table :=
    ([3, 5, 7, 13],
      [2, 23, 103],
      65,
      [(181,7,13), (233,3,1), (311,3,5), (337,13,1), (389,5,2), (467,3,1), (11,0,0), (571,11,0), (701,3,1),
       (727,7,13), (857,3,5), (17,0,0), (883,17,0), (1013,13,1), (1039,5,2), (1091,3,5), (43,0,0),
       (1117,43,0), (1429,5,2), (1481,3,5), (1559,5,2), (1637,3,1), (67,17,0), (1741,67,0), (1871,3,1),
       (1949,5,2), (31,0,0), (761,3,5), (1523,3,5), (1777,7,13), (2539,5,2), (5333,3,5), (6857,3,1),
       (7873,31,0), (4397,3,5)],
      [(3,1600000000,0), (5,1200000000,0), (7,1232010376,0), (13,1078009079,153), (127,1008089422,74),
       (367,1004515932,4), (733,1001576839,13), (1471,1000891917,7), (1663,1000813430,6)],
      [4397, 7873, 6857, 5333, 2539, 1777, 1523, 761, 31, 1949, 1871, 1741, 67, 1637, 1559, 1481, 1429,
       1117, 43, 1091, 1039, 1013, 883, 17, 857, 727, 701, 571, 11, 467, 389, 337, 311, 233, 181, 2, 23,
       103],
      [13])

  have checked2 : passed table2 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103 and missing 367.
  let table3 : Table :=
    ([3, 5, 7, 13, 103],
      [2, 23, 367],
      171,
      [(617,3,5), (31,0,0), (127,0,0)],
      [(3,1600000000,0), (5,1200000000,0), (7,1246209845,0), (13,1090433614,0), (103,1012545498,7)],
      [127, 31, 617, 2, 23, 367],
      [])

  have checked3 : passed table3 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103, 367 and missing 733.
  let table4 : Table :=
    ([3, 5, 7, 13, 103, 367],
      [2, 23, 733],
      320,
      [(617,3,5), (4937,3,5), (14813,3,1), (19751,3,5), (21397,13,103), (39503,3,5), (41149,5,2), (37,0,0),
       (60901,37,0), (65839,5,2), (88883,3,1), (90529,5,2), (29,0,0), (95467,29,0), (31,0,0), (127,0,0),
       (8807,3,5), (70457,3,5), (15413,3,5), (20593,7,13), (44129,5,2), (19,0,0), (55897,19,0), (61781,3,5),
       (70607,3,5), (79433,3,1), (88259,5,2)],
      [(3,1600000000,0), (5,1200000000,0), (7,1244275576,0), (13,1088741129,0), (103,1010973905,16),
       (367,1002848346,45), (823,1001235175,122), (1471,1000699917,68), (8191,1000221248,3),
       (11743,1000105263,9), (16381,1000081152,7), (16927,1000079183,6)],
      [88259, 79433, 70607, 61781, 55897, 19, 44129, 20593, 15413, 70457, 8807, 127, 31, 95467, 29, 90529,
       88883, 65839, 60901, 37, 41149, 39503, 21397, 19751, 14813, 4937, 617, 2, 23, 733],
      [])

  have checked4 : passed table4 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103, 367, 733 and missing 823.
  let table5 : Table :=
    ([3, 5, 7, 13, 103, 367, 733],
      [2, 23, 823],
      569,
      [(617,3,5), (2677,13,103), (3089,5,2), (4943,3,5), (37,0,0), (7621,37,0), (9887,3,5), (10093,7,1),
       (10711,13,103), (11329,5,2), (14419,5,2), (14831,3,1), (16067,3,5), (79,0,0), (16273,79,0),
       (17509,5,2), (31,0,0), (127,0,0), (4397,3,5), (26387,3,1), (11,0,0), (32251,11,0), (39581,3,1),
       (41047,7,13), (17,0,0), (49843,17,0), (57173,3,5), (76231,13,103), (80629,5,2), (83561,3,5),
       (29,0,0), (85027,29,0), (87959,5,2), (92357,3,1), (20593,7,13), (44129,5,2), (19,0,0), (55897,19,0),
       (61781,3,5), (70607,3,5), (79433,3,1), (88259,5,2)],
      [(3,1600000000,0), (5,1200000000,0), (7,1242859854,0), (13,1087502372,0), (103,1009823631,171),
       (367,1004113409,0), (733,1001384839,133), (1471,1000699917,68), (8191,1000221248,3),
       (13183,1000095961,8), (16381,1000081152,7), (16927,1000079183,6)],
      [88259, 79433, 70607, 61781, 55897, 19, 44129, 20593, 92357, 87959, 85027, 29, 83561, 80629, 76231,
       57173, 49843, 17, 41047, 39581, 32251, 11, 26387, 4397, 127, 31, 17509, 16273, 79, 16067, 14831,
       14419, 11329, 10711, 10093, 9887, 7621, 37, 4943, 3089, 2677, 617, 2, 23, 823],
      [])

  have checked5 : passed table5 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103, 367, 733, 823 and missing 4231.
  let table6 : Table :=
    ([3, 5, 7, 13, 103, 367, 733, 823],
      [2, 23, 4231],
      1840,
      [(4937,3,5), (14813,3,1), (19751,3,5), (21397,13,103), (39503,3,5), (41149,5,2), (37,0,0),
       (60901,37,0), (65839,5,2), (88883,3,1), (90529,5,2), (29,0,0), (95467,29,0), (31,0,0), (127,0,0),
       (4397,3,5), (26387,3,1), (11,0,0), (32251,11,0), (39581,3,1), (41047,7,13), (17,0,0), (49843,17,0),
       (57173,3,5), (76231,13,103), (80629,5,2), (83561,3,5), (85027,29,0), (87959,5,2), (92357,3,1),
       (1471,0,0)],
      [(3,1600000000,0), (5,1200000000,0), (7,1244253422,0), (13,1088721744,0), (103,1010955905,0),
       (367,1004113409,0), (733,1001384839,133), (823,1001235175,122), (8191,1000221248,3),
       (16381,1000081152,7), (16927,1000079183,6)],
      [1471, 92357, 87959, 85027, 83561, 80629, 76231, 57173, 49843, 17, 41047, 39581, 32251, 11, 26387,
       4397, 127, 31, 95467, 29, 90529, 88883, 65839, 60901, 37, 41149, 39503, 21397, 19751, 14813, 4937, 2,
       23, 4231],
      [])

  have checked6 : passed table6 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103, 367, 733, 823, 4231 and missing 8191.
  let table7 : Table :=
    ([3, 5, 7, 13, 103, 367, 733, 823, 4231],
      [2, 23, 8191],
      3255,
      [(4937,3,5), (14813,3,1), (19751,3,5), (21397,13,103), (39503,3,5), (41149,5,2), (37,0,0),
       (60901,37,0), (65839,5,2), (88883,3,1), (90529,5,2), (29,0,0), (95467,29,0), (67,0,0), (110281,67,0),
       (73,0,0), (120157,73,0), (123449,5,2), (11,0,0), (144847,11,0), (148139,5,2), (153077,3,5), (47,0,0),
       (154723,47,0), (164599,5,2), (167891,3,5), (172829,5,2), (184351,7,13), (192581,3,1), (217271,3,5),
       (227147,3,5), (139,0,0), (228793,139,0), (246899,5,2), (157,0,0), (258421,157,0), (261713,3,5),
       (163,0,0), (268297,163,0), (276527,3,5), (43,0,0), (283111,43,0), (288049,5,2), (296279,5,2),
       (316031,3,5), (199,0,0), (327553,199,0), (345659,5,2), (365411,3,5), (229,0,0), (376933,229,0),
       (386809,5,2), (390101,3,5), (395039,5,2), (406561,13,103), (424667,3,5), (131,0,0), (431251,131,0),
       (441127,67,0), (277,0,0), (455941,277,0), (459233,3,1), (464171,3,5), (475693,17,1), (488861,3,1),
       (307,0,0), (505321,307,0), (523427,3,5), (533303,3,1), (534949,5,2), (548117,3,1), (559639,5,2),
       (562931,3,1), (572807,3,5), (587621,3,5), (597497,11,1), (599143,7,13), (373,0,0), (613957,373,0),
       (617249,5,2), (622187,3,1), (637001,3,1), (397,0,0), (653461,397,0), (656753,3,5), (31,0,0),
       (127,0,0), (4397,3,5), (26387,3,1), (32251,11,0), (39581,3,1), (41047,7,13), (17,0,0), (49843,17,0),
       (57173,3,5), (76231,13,103), (80629,5,2), (83561,3,5), (85027,29,0), (87959,5,2), (92357,3,1),
       (98221,67,0), (123143,3,5), (127541,3,5), (131939,5,2), (136337,3,5), (137803,47,0), (145133,3,1),
       (149531,3,5), (153929,5,2), (109,0,0), (159793,109,0), (164191,7,13), (59,0,0), (172987,59,0),
       (175919,5,2), (180317,3,5), (190579,5,2), (194977,7,13), (197909,5,2), (203773,139,0), (216967,37,0),
       (252151,43,0), (255083,3,5), (277073,3,1), (299063,3,5), (307859,5,2), (321053,3,5), (322519,5,2),
       (334247,3,5), (340111,29,0), (61,0,0), (357703,61,0), (370897,11,0), (379693,7,13), (388489,5,2),
       (400217,3,5), (413411,3,5), (435401,3,1), (439799,5,2), (472051,7,13), (474983,3,1), (337,0,0),
       (494041,337,0), (498439,5,2), (349,0,0), (511633,349,0), (179,0,0), (524827,179,0), (549749,5,2),
       (562943,3,5), (564409,5,2), (97,0,0), (568807,97,0), (1471,0,0), (101561,3,5), (406247,3,5),
       (440101,13,103), (507809,5,2), (565241,3,5)],
      [(3,1600000000,0), (5,1200000000,0), (7,1244232172,0), (13,1088703150,0), (103,1010938639,0),
       (367,1004096262,0), (733,1001367739,785), (823,1001218075,809), (4231,1000426786,3),
       (8461,1000189490,4), (16921,1000070392,11), (16927,1000062083,40), (94207,1000013621,8),
       (131071,1000010635,6), (135367,1000010393,5), (194671,1000008143,4)],
      [565241, 507809, 440101, 406247, 101561, 1471, 568807, 97, 564409, 562943, 549749, 524827, 179,
       511633, 349, 498439, 494041, 337, 474983, 472051, 439799, 435401, 413411, 400217, 388489, 379693,
       370897, 357703, 61, 340111, 334247, 322519, 321053, 307859, 299063, 277073, 255083, 252151, 216967,
       203773, 197909, 194977, 190579, 180317, 175919, 172987, 59, 164191, 159793, 109, 153929, 149531,
       145133, 137803, 136337, 131939, 127541, 123143, 98221, 92357, 87959, 85027, 83561, 80629, 76231,
       57173, 49843, 17, 41047, 39581, 32251, 26387, 4397, 127, 31, 656753, 653461, 397, 637001, 622187,
       617249, 613957, 373, 599143, 597497, 587621, 572807, 562931, 559639, 548117, 534949, 533303, 523427,
       505321, 307, 488861, 475693, 464171, 459233, 455941, 277, 441127, 431251, 131, 424667, 406561,
       395039, 390101, 386809, 376933, 229, 365411, 345659, 327553, 199, 316031, 296279, 288049, 283111, 43,
       276527, 268297, 163, 261713, 258421, 157, 246899, 228793, 139, 227147, 217271, 192581, 184351,
       172829, 167891, 164599, 154723, 47, 153077, 148139, 144847, 11, 123449, 120157, 73, 110281, 67,
       95467, 29, 90529, 88883, 65839, 60901, 37, 41149, 39503, 21397, 19751, 14813, 4937, 2, 23, 8191],
      [])

  have checked7 : passed table7 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191 and missing 8461.
  let table8 : Table :=
    ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191],
      [2, 23, 8461],
      5402,
      [(4937,0,0), (14813,3,1), (19751,3,5), (21397,13,103), (39503,3,5), (41149,5,2), (37,0,0),
       (60901,37,0), (65839,5,2), (88883,3,1), (90529,5,2), (29,0,0), (95467,29,0), (67,0,0), (110281,67,0),
       (73,0,0), (120157,73,0), (123449,5,2), (11,0,0), (144847,11,0), (148139,5,2), (153077,3,5), (47,0,0),
       (154723,47,0), (164599,5,2), (167891,3,5), (172829,5,2), (184351,7,13), (192581,3,1), (217271,3,5),
       (227147,3,5), (139,0,0), (228793,139,0), (246899,5,2), (157,0,0), (258421,157,0), (261713,3,5),
       (163,0,0), (268297,163,0), (276527,3,5), (43,0,0), (283111,43,0), (288049,5,2), (296279,5,2),
       (316031,3,5), (199,0,0), (327553,199,0), (345659,5,2), (365411,3,5), (229,0,0), (376933,229,0),
       (386809,5,2), (390101,3,5), (395039,5,2), (406561,13,103), (424667,3,5), (131,0,0), (431251,131,0),
       (441127,67,0), (277,0,0), (455941,277,0), (459233,3,1), (464171,3,5), (475693,17,1), (488861,3,1),
       (307,0,0), (505321,307,0), (523427,3,5), (533303,3,1), (534949,5,2), (548117,3,1), (559639,5,2),
       (562931,3,1), (572807,3,5), (587621,3,5), (597497,11,1), (599143,7,13), (373,0,0), (613957,373,0),
       (617249,5,2), (622187,3,1), (637001,3,1), (397,0,0), (653461,397,0), (656753,3,5), (31,0,0),
       (127,0,0), (4397,0,0), (26387,3,1), (32251,11,0), (39581,3,1), (41047,7,13), (17,0,0), (49843,17,0),
       (57173,3,5), (76231,13,103), (80629,5,2), (83561,3,5), (85027,29,0), (87959,5,2), (92357,3,1),
       (98221,67,0), (123143,3,5), (127541,3,5), (131939,5,2), (136337,3,5), (137803,47,0), (145133,3,1),
       (149531,3,5), (153929,5,2), (109,0,0), (159793,109,0), (164191,7,13), (59,0,0), (172987,59,0),
       (175919,5,2), (180317,3,5), (190579,5,2), (194977,7,13), (197909,5,2), (203773,139,0), (216967,37,0),
       (252151,43,0), (255083,3,5), (277073,3,1), (299063,3,5), (307859,5,2), (321053,3,5), (322519,5,2),
       (334247,3,5), (340111,29,0), (61,0,0), (357703,61,0), (370897,11,0), (379693,7,13), (388489,5,2),
       (400217,3,5), (413411,3,5), (435401,3,1), (439799,5,2), (472051,7,13), (474983,3,1), (337,0,0),
       (494041,337,0), (498439,5,2), (349,0,0), (511633,349,0), (179,0,0), (524827,179,0), (549749,5,2),
       (562943,3,5), (564409,5,2), (97,0,0), (568807,97,0), (1471,0,0), (59233,7,13), (76157,3,1),
       (327619,5,2), (393143,3,5), (491429,5,2), (19,0,0), (622477,19,0), (101561,3,5), (406247,3,5),
       (440101,13,103), (507809,5,2), (565241,3,5)],
      [(3,1600000000,0), (5,1200000000,0), (7,1244232172,0), (13,1088703150,0), (103,1010938639,0),
       (367,1004096262,0), (733,1001367739,785), (823,1001218075,809), (4231,1000247646,42),
       (8191,1000187046,4), (16381,1000064052,41), (16927,1000062083,40), (94207,1000013621,8),
       (131071,1000010635,6), (135391,1000010392,5), (194671,1000008143,4)],
      [565241, 507809, 440101, 406247, 101561, 622477, 19, 491429, 393143, 327619, 76157, 59233, 1471,
       568807, 97, 564409, 562943, 549749, 524827, 179, 511633, 349, 498439, 494041, 337, 474983, 472051,
       439799, 435401, 413411, 400217, 388489, 379693, 370897, 357703, 61, 340111, 334247, 322519, 321053,
       307859, 299063, 277073, 255083, 252151, 216967, 203773, 197909, 194977, 190579, 180317, 175919,
       172987, 59, 164191, 159793, 109, 153929, 149531, 145133, 137803, 136337, 131939, 127541, 123143,
       98221, 92357, 87959, 85027, 83561, 80629, 76231, 57173, 49843, 17, 41047, 39581, 32251, 26387, 4397,
       127, 31, 656753, 653461, 397, 637001, 622187, 617249, 613957, 373, 599143, 597497, 587621, 572807,
       562931, 559639, 548117, 534949, 533303, 523427, 505321, 307, 488861, 475693, 464171, 459233, 455941,
       277, 441127, 431251, 131, 424667, 406561, 395039, 390101, 386809, 376933, 229, 365411, 345659,
       327553, 199, 316031, 296279, 288049, 283111, 43, 276527, 268297, 163, 261713, 258421, 157, 246899,
       228793, 139, 227147, 217271, 192581, 184351, 172829, 167891, 164599, 154723, 47, 153077, 148139,
       144847, 11, 123449, 120157, 73, 110281, 67, 95467, 29, 90529, 88883, 65839, 60901, 37, 41149, 39503,
       21397, 19751, 14813, 4937, 2, 23, 8461],
      [])

  have checked8 : passed table8 = true := by decide +kernel

  -- Exclude the support containing 3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461 and missing 16381, 16921, 16927.
  let table9 : Table :=
    ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461],
      [2, 23, 16381, 16921, 16927],
      14937,
      [(4937,0,0), (14813,0,0), (19751,3,5), (21397,13,103), (39503,3,5), (41149,5,2), (37,0,0),
       (60901,37,0), (65839,5,2), (88883,3,1), (90529,5,2), (29,0,0), (95467,29,0), (67,0,0), (110281,67,0),
       (73,0,0), (120157,73,0), (123449,5,2), (11,0,0), (144847,11,0), (148139,5,2), (153077,3,5), (47,0,0),
       (154723,47,0), (164599,5,2), (167891,3,5), (172829,5,2), (184351,7,13), (192581,3,1), (217271,3,5),
       (227147,3,5), (139,0,0), (228793,139,0), (246899,5,2), (157,0,0), (258421,157,0), (261713,3,5),
       (163,0,0), (268297,163,0), (276527,3,5), (43,0,0), (283111,43,0), (288049,5,2), (296279,5,2),
       (316031,3,5), (199,0,0), (327553,199,0), (345659,5,2), (365411,3,5), (229,0,0), (376933,229,0),
       (386809,5,2), (390101,3,5), (395039,5,2), (406561,13,103), (424667,3,5), (131,0,0), (431251,131,0),
       (441127,67,0), (277,0,0), (455941,277,0), (459233,3,1), (464171,3,5), (475693,17,1), (488861,3,1),
       (307,0,0), (505321,307,0), (523427,3,5), (533303,3,1), (534949,5,2), (548117,3,1), (559639,5,2),
       (562931,3,1), (572807,3,5), (587621,3,5), (597497,11,1), (599143,7,13), (373,0,0), (613957,373,0),
       (617249,5,2), (622187,3,1), (637001,3,1), (397,0,0), (653461,397,0), (656753,3,5), (31,0,0),
       (127,0,0), (4397,0,0), (26387,3,1), (32251,11,0), (39581,3,1), (41047,7,13), (17,0,0), (49843,17,0),
       (57173,3,5), (76231,13,103), (80629,5,2), (83561,3,5), (85027,29,0), (87959,5,2), (92357,3,1),
       (98221,67,0), (123143,3,5), (127541,3,5), (131939,5,2), (136337,3,5), (137803,47,0), (145133,3,1),
       (149531,3,5), (153929,5,2), (109,0,0), (159793,109,0), (164191,7,13), (59,0,0), (172987,59,0),
       (175919,5,2), (180317,3,5), (190579,5,2), (194977,7,13), (197909,5,2), (203773,139,0), (216967,37,0),
       (252151,43,0), (255083,3,5), (277073,3,1), (299063,3,5), (307859,5,2), (321053,3,5), (322519,5,2),
       (334247,3,5), (340111,29,0), (61,0,0), (357703,61,0), (370897,11,0), (379693,7,13), (388489,5,2),
       (400217,3,5), (413411,3,5), (435401,3,1), (439799,5,2), (472051,7,13), (474983,3,1), (337,0,0),
       (494041,337,0), (498439,5,2), (349,0,0), (511633,349,0), (179,0,0), (524827,179,0), (549749,5,2),
       (562943,3,5), (564409,5,2), (97,0,0), (568807,97,0), (1471,0,0), (101531,3,5), (118453,7,13),
       (152297,3,1), (169219,5,2), (355361,3,5), (626113,37,0), (163819,5,2), (196583,3,5), (565241,3,5)],
      [(3,1600000000,0), (5,1200000000,0), (7,1244232172,0), (13,1088703150,0), (103,1010938639,0),
       (367,1004096262,0), (733,1001367739,785), (823,1001218075,809), (4231,1000357575,0),
       (8191,1000130617,29), (8461,1000121195,79), (94207,1000013621,8), (131071,1000010635,6),
       (194671,1000008143,4)],
      [565241, 196583, 163819, 626113, 355361, 169219, 152297, 118453, 101531, 1471, 568807, 97, 564409,
       562943, 549749, 524827, 179, 511633, 349, 498439, 494041, 337, 474983, 472051, 439799, 435401,
       413411, 400217, 388489, 379693, 370897, 357703, 61, 340111, 334247, 322519, 321053, 307859, 299063,
       277073, 255083, 252151, 216967, 203773, 197909, 194977, 190579, 180317, 175919, 172987, 59, 164191,
       159793, 109, 153929, 149531, 145133, 137803, 136337, 131939, 127541, 123143, 98221, 92357, 87959,
       85027, 83561, 80629, 76231, 57173, 49843, 17, 41047, 39581, 32251, 26387, 4397, 127, 31, 656753,
       653461, 397, 637001, 622187, 617249, 613957, 373, 599143, 597497, 587621, 572807, 562931, 559639,
       548117, 534949, 533303, 523427, 505321, 307, 488861, 475693, 464171, 459233, 455941, 277, 441127,
       431251, 131, 424667, 406561, 395039, 390101, 386809, 376933, 229, 365411, 345659, 327553, 199,
       316031, 296279, 288049, 283111, 43, 276527, 268297, 163, 261713, 258421, 157, 246899, 228793, 139,
       227147, 217271, 192581, 184351, 172829, 167891, 164599, 154723, 47, 153077, 148139, 144847, 11,
       123449, 120157, 73, 110281, 67, 95467, 29, 90529, 88883, 65839, 60901, 37, 41149, 39503, 21397,
       19751, 14813, 4937, 2, 23, 16381, 16921, 16927],
      [])

  have checked9 : passed table9 = true := by decide +kernel

  -- One exclusion at each forced prime and a final exclusion when all three alternatives are absent.
  intro m e P hP hz E hm he hm4
  have ⟨h3,h5,no5,_⟩ := setup5 hP (by decide : Nat.Prime 23) (by decide) E hm4
  have h2 : 2 ∉ P := fun h => (hP 2 h).2 rfl
  have h7 : 7 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table0 checked0
    · intro q hq
      change q ∈ ([3, 5] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 7, 23] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h13 : 13 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table1 checked1
    · intro q hq
      change q ∈ ([3, 5, 7] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 23] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h103 : 103 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table2 checked2
    · intro q hq
      change q ∈ ([3, 5, 7, 13] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 103] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h367 : 367 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table3 checked3
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 367] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h733 : 733 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table4 checked4
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103, 367] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 733] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h823 : 823 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table5 checked5
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103, 367, 733] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 823] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h4231 : 4231 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table6 checked6
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103, 367, 733, 823] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 4231] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h8191 : 8191 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table7 checked7
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 8191] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  have h8461 : 8461 ∈ P := by
    by_contra hn
    apply impossible_table hP E hm he no5 table8 checked8
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 8461] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  refine ⟨?_,?_⟩
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · by_contra! h
    obtain ⟨hA,hB,hC⟩ := h
    apply impossible_table hP E hm he no5 table9 checked9
    · intro q hq
      change q ∈ ([3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 23, 16381, 16921, 16927] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

set_option maxRecDepth 10000 in
private lemma binary_large {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^m+1)*(1+23^e)*∏ p ∈ P, (p+1) = 2^(m+1)*23^e*∏ p ∈ P, p)
    (hm : m%4=2) : 40 ≤ m := by
  have hz : Nat.Prime 23 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23^e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨cl,roots,_,_,square,_,_,_⟩ := facts hP hK E
  obtain ⟨h3,h5,no5,only5⟩ := setup5 hP hz (by decide +kernel) E hm
  have odd23 : (23^e)%2=1 := by simp [Nat.pow_mod]
  have budget (S : Finset ℕ) (sub : S ⊆ P) : ¬ 2^(m+1) ∣ ∏ p ∈ S, (p+1) := by
    intro bad
    have h2 : 2 ∣ (2^m+1)*(1+23^e) := (show 2 ∣ 1+23^e by omega).mul_left _
    have big := mul_dvd_mul h2 (bad.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) sub))
    exact not_two_pow_dvd hP (by omega) E (by simpa only [pow_succ' 2 (m+1)] using big)
  by_contra! small
  have cases : m=2 ∨ m=6 ∨ m=10 ∨ m=14 ∨ m=18 ∨ m=22 ∨ m=26 ∨ m=30 ∨ m=34 ∨ m=38 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply budget {3,5} _ (by decide +kernel)
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h3,h5⟩
  · have h13 := roots 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h7 := cl 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 h13 (by decide +kernel)
    apply budget {3,5,7,13} _ (by decide +kernel)
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h3,h5,h7,h13⟩
  · exact square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h29 := roots 29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have := only5 29 h29 (by decide +kernel); omega
  · have h37 := roots 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h19 := cl 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 37 h37 (by decide +kernel)
    exact no5 19 h19 (by decide +kernel)
  · have h397 := roots 397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h199 := cl 199 (by decide +kernel) (by decide +kernel) (by decide +kernel) 397 h397 (by decide +kernel)
    exact no5 199 h199 (by decide +kernel)
  · have h53 := roots 53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have := only5 53 h53 (by decide +kernel); omega
  · exact square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h137 := roots 137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have := only5 137 h137 (by decide +kernel); omega
  · exact no5 229 (roots 229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

private lemma prime_gap {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+23^e)*∏ p ∈ P, (p+1) = 2^(m+1)*23^e*∏ p ∈ P, p)
    (hb : ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) ⊆ P) (hq : q ∈ P) (sel : q = 16381 ∨ q = 16921 ∨ q = 16927)
    (hp : p ∈ P) (hout : p ∉ insert q ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)) : (if q=16381 then 169430 else if q=16921 then 127385 else 127046) ≤ p := by
  have sub : insert p (insert q ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)) ⊆ P := Finset.insert_subset hp (Finset.insert_subset hq hb)
  have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity) (by omega) E sub
  rw [Finset.prod_insert hout, Finset.prod_insert hout] at ha
  rcases sel with rfl | rfl | rfl
  · have num : ∏ t ∈ insert 16381 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), (t+1) = 299026198158362856700715728896 := by decide +kernel
    have den : ∏ t ∈ insert 16381 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), t = 149513981529240357937632951135 := by decide +kernel
    rw [num, den] at ha
    change 169430 ≤ p
    omega
  · have num : ∏ t ∈ insert 16921 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), (t+1) = 308883001174204386588298838016 := by decide +kernel
    have den : ∏ t ∈ insert 16921 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), t = 154442712987990726858109222035 := by decide +kernel
    rw [num, den] at ha
    change 127385 ≤ p
    omega
  · have num : ∏ t ∈ insert 16927 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), (t+1) = 308992521207713736920383094784 := by decide +kernel
    have den : ∏ t ∈ insert 16927 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), t = 154497476670865730957225625045 := by decide +kernel
    rw [num, den] at ha
    change 127046 ≤ p
    omega

private lemma no_23_seed (m : ℕ) : ¬ 23 ∣ 2^m+1 := by
  intro hd
  have eq : (2 : ZMod 23)^m+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^m+1) 23).mpr hd
  have per : (2 : ZMod 23)^11 = 1 := by decide +kernel
  nth_rw 1 [← Nat.mod_add_div m 11] at eq
  rw [pow_add, pow_mul, per, one_pow, mul_one] at eq
  have checked : ∀ i : Fin 11, (2 : ZMod 23)^i.val+1 ≠ 0 := by decide +kernel
  exact checked ⟨m%11,Nat.mod_lt _ (by decide)⟩ eq

private lemma lift_seed {m r : ℕ} (hr : r ∣ m/2) (odd : r%2=1) (hm : m%4=2) :
    2^(2*r)+1 ∣ 2^m+1 := by
  have half : m/2 ∣ m := ⟨2, by omega⟩
  have rem := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four
    (hr.trans half) odd hm
  simpa only [Nat.add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=2) rem

-- For divisors 5 or 7 modulo 8, one Aurifeuillean factor is 2 modulo 3 and coprime to 10.
private lemma bad_factor {r : ℕ} (res : r%8=5 ∨ r%8=7) :
    ∃ q : ℕ, q ∣ 2^(2*r)+1 ∧ q%3=2 ∧ ¬5∣q ∧ ¬2∣q := by
  let k := r/8
  have ha : (2^(4*k))%15=1 := by
    rw [pow_mul]
    simpa only using (Nat.pow_mod (2^4) k 15).trans (by simp)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 2^(4*k) = 15*b+1 :=
    ⟨2^(4*k)/15, by omega⟩
  rcases res with h | h
  · have ex : 2*r=(4*k)*4+10 := by dsimp [k]; omega
    refine ⟨7200*b^2+1080*b+41, ⟨7200*b^2+840*b+25, ?_⟩, ?_, ?_, ?_⟩
    · rw [ex, pow_add, pow_mul, hb]
      ring
    all_goals omega
  · have ex : 2*r=(4*k)*4+14 := by dsimp [k]; omega
    refine ⟨28800*b^2+3600*b+113, ⟨28800*b^2+4080*b+145, ?_⟩, ?_, ?_, ?_⟩
    · rw [ex, pow_add, pow_mul, hb]
      ring
    all_goals omega


private lemma binary_factors {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+23^e)*∏ p ∈ P, (p+1) = 2^(m+1)*23^e*∏ p ∈ P, p)
    (hm : m%4=2) (hb : ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) ⊆ P) (hq : q∈P) (sel : q=16381 ∨ q=16921 ∨ q=16927)
    {r : ℕ} (pr : r.Prime) (dr : r ∣ m/2) : 211 ≤ r ∧ (r%8=1 ∨ r%8=3) := by
  let S := ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ)
  let avoid := insert 16381 (insert 16921 (insert 16927 S))
  have hz : Nat.Prime 23 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23^e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,root,_,used,_,_,_,_⟩ := facts hP hK E
  obtain ⟨_,_,_,only5⟩ := setup5 hP hz (by decide) E hm
  have odd : r % 2 = 1 := Nat.odd_iff.mp (pr.odd_of_ne_two (by rintro rfl; omega))
  have lift := lift_seed dr odd hm
  have blocked (a : ℕ) (ha : a%3=2) (h5 : ¬5∣a) (h2 : ¬2∣a) (hd : a∣2^m+1) : False := by
    obtain ⟨c,hc,dc,hc3⟩ := o25_exists_prime_two_mod_three ha
    have c2 : c≠2 := fun he => h2 (he ▸ dc)
    have c23 : c≠23 := fun he => no_23_seed m (he ▸ dc.trans hd)
    have hcP := root c hc c2 (by simpa only [Finset.mem_singleton] using c23) (dc.trans hd)
    have c5 := only5 c hcP (by omega)
    exact h5 (c5 ▸ dc)
  have res : r%8≠5 ∧ r%8≠7 := by
    have bad (h : r%8=5 ∨ r%8=7) : False := by
      obtain ⟨a,ha,h3,h5,h2⟩ := bad_factor h
      exact blocked a h3 h5 h2 (ha.trans lift)
    exact ⟨fun h => bad (Or.inl h),fun h => bad (Or.inr h)⟩
  refine ⟨?_,by omega⟩
  by_contra! little
  have gap (c : ℕ) (cp : c∈P) (low : c<127046) (outside : c∉avoid) : False := by
    have out : c∉insert q S := by
      simp only [avoid, Finset.mem_insert, not_or] at outside
      rcases sel with rfl | rfl | rfl <;> simp only [Finset.mem_insert,not_or] <;> tauto
    have floor := prime_gap hP E hb hq sel cp out
    rcases sel with rfl | rfl | rfl
    · change 169430 ≤ c at floor
      omega
    · change 127385 ≤ c at floor
      omega
    · change 127046 ≤ c at floor
      omega
  have seed (p : ℕ) (prime : p.Prime) (p2 : p≠2) (hd : p∣2^(2*r)+1) : p∈P := by
    have p23 : p≠23 := fun h => no_23_seed m (h ▸ hd.trans lift)
    exact root p prime p2 (by simpa using p23) (hd.trans lift)
  have seedGap (p : ℕ) (prime : p.Prime) (num : p≠2 ∧ p<127046 ∧ p∉avoid)
      (hd : p∣2^(2*r)+1) : False := gap p (seed p prime num.1 hd) num.2.1 num.2.2
  -- Cover the remaining small primes, then exhibit their incompatible seed factors.
  have cover : ∀ i : Fin 211, i.val.Prime → i.val≠2 → i.val%8≠5 → i.val%8≠7 →
      i.val ∈ ([3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193] : List ℕ) := by decide +kernel
  have cases := cover ⟨r,little⟩ pr (show r≠2 from by rintro rfl; omega) res.1 res.2
  change r ∈ ([3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193] : List ℕ) at cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact used 13 (by decide) (by decide) (by decide) ((by decide +kernel : 13 ∣ 2^(2*3)+1).trans lift)
      103 (hb (by decide +kernel)) (by decide)
  · exact seedGap 397 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 137 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 229 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 10169 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 173 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 1181 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 269 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 293 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 997 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 1069 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 389 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 857 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 58309 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact blocked 269665073 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((by decide +kernel : 269665073 ∣ 2^(2*131)+1).trans lift)
  · have hp := seed 189061 (by norm_num) (by decide) (by decide +kernel)
    exact gap 94531 (child 94531 (by norm_num) (by decide) (by decide +kernel) 189061 hp (by decide +kernel))
      (by decide) (by decide +kernel)
  · exact seedGap 557 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact seedGap 653 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact blocked 31815461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((by decide +kernel : 31815461 ∣ 2^(2*179)+1).trans lift)
  · exact seedGap 773 (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1.Support

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1

open Finset Support
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- All small prime factors of a candidate and the restrictions on the exponent of two.
The conclusion also proves uniqueness among the three possible additional primes. -/
theorem prime_factor_classification {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (he : 2048 ∣ n.factorization 23)
    (hm : padicValNat 2 n % 4 = 2) :
    let S : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461}
    (∀ p∈S, p∣n) ∧
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 2 → 211 ≤ r ∧ (r%8=1 ∨ r%8=3)) ∧
    422 ≤ padicValNat 2 n ∧
    ∃ q : ℕ, (q=16381 ∨ q=16921 ∨ q=16927) ∧ q∣n ∧
      (∀ t∈({16381,16921,16927} : Finset ℕ), t∣n → t=q) ∧
      ∀ p : ℕ, p.Prime → p∣n → p≠2 → p≠23 → p∉insert q S →
        (if q=16381 then 169430 else if q=16921 then 127385 else 127046) ≤ p := by
  have pr : Nat.Prime 23 := by decide
  have hn0 := hn.2.ne'
  obtain ⟨dvd23, simple⟩ := simple_of_unique_repeated hn0 rep
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨pr,dvd23,hn0⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({23} : Finset ℕ))
  let S : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461}
  have absent : 23 ∉ P := by simp [P]
  have binary := binary_large hP E hm
  have epos := pr.factorization_pos_of_dvd hn0 dvd23
  have ege := Nat.le_of_dvd epos he
  obtain ⟨base, options⟩ := support_mem hP absent E binary (by omega : 8 ≤ n.factorization 23) hm
  have factor (p : ℕ) (hp : p∈P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have allBase : ∀ p∈S, p∣n := fun p hp => factor p (base hp)
  have details (q : ℕ) (hq : q∈P) (sel : q=16381 ∨ q=16921 ∨ q=16927) :
      (∀ p : ℕ, p.Prime → p∣n → p≠2 → p≠23 → p∉insert q S →
        (if q=16381 then 169430 else if q=16921 then 127385 else 127046) ≤ p) ∧
      (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 2 → 211 ≤ r ∧ (r%8=1 ∨ r%8=3)) ∧
      422 ≤ padicValNat 2 n := by
    have rough := fun r (hr : Nat.Prime r) (hd : r ∣ padicValNat 2 n / 2) =>
      binary_factors hP E hm base hq sel hr hd
    have positive : 1 < padicValNat 2 n / 2 := by omega
    have least := Nat.minFac_dvd (padicValNat 2 n / 2)
    have ge := (rough _ (Nat.minFac_prime (by omega)) least).1
    have le := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n / 2) least
    refine ⟨?_, rough, by omega⟩
    intro p prime dp p2 p23 pout
    have hp : p ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨prime,dp,hn0⟩⟩,by simpa using p23⟩
    exact prime_gap hP E base hq sel hp pout
  obtain ⟨q, sel, hq⟩ : ∃ q : ℕ, (q=16381 ∨ q=16921 ∨ q=16927) ∧ q∈P := by
    rcases options with h | h | h
    · exact ⟨16381,Or.inl rfl,h⟩
    · exact ⟨16921,Or.inr (Or.inl rfl),h⟩
    · exact ⟨16927,Or.inr (Or.inr rfl),h⟩
  obtain ⟨gap,rough,lower⟩ := details q hq sel
  refine ⟨allBase,rough,lower,q,sel,factor q hq,?_,gap⟩
  intro t ht dt
  by_contra ne
  have props : t.Prime ∧ t≠2 ∧ t≠23 ∧ t∉S ∧ t<127046 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel,by decide⟩
  have out : t∉insert q S := by simp only [Finset.mem_insert,not_or]; exact ⟨ne,props.2.2.2.1⟩
  have g := gap t props.1 dt props.2.1 props.2.2.1 out
  have lo : 127046 ≤ (if q=16381 then 169430 else if q=16921 then 127385 else 127046) :=
    by rcases sel with rfl | rfl | rfl <;> decide
  have lt := props.2.2.2.2
  omega

/-- Uniform boundedness when 16381 is the additional small prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → 16381 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 23 →
      p ∉ insert 16381 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) → 169430 ≤ p) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 2 → 211 ≤ r ∧ (r % 8 = 1 ∨ r % 8 = 3)) →
    422 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

/-- Uniform boundedness when 16921 is the additional small prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → 16921 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 23 →
      p ∉ insert 16921 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) → 127385 ≤ p) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 2 → 211 ≤ r ∧ (r % 8 = 1 ∨ r % 8 = 3)) →
    422 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

/-- Uniform boundedness when 16927 is the additional small prime. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → 16927 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 23 →
      p ∉ insert 16927 ({3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) → 127046 ≤ p) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 2 → 211 ≤ r ∧ (r % 8 = 1 ∨ r % 8 = 3)) →
    422 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), fun n hn rep he h20 h28 hm => ?_⟩
  obtain ⟨base,rough,lower,q,sel,dq,_,gap⟩ := prime_factor_classification hn rep he hm
  rcases sel with rfl | rfl | rfl
  · exact (hA n hn rep he h20 h28 hm base dq gap rough lower).trans (le_max_left _ _)
  · exact (hB n hn rep he h20 h28 hm base dq gap rough lower).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC n hn rep he h20 h28 hm base dq gap rough lower).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1
