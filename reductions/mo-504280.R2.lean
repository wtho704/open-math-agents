import OMAStatements.S_mo_504280

/-!
# Short intervals of products with disjoint digit sets

For a window of length b^k, separate products with a factor below b^k
from products with both factors at least b^k. We can optimize the two
counts in entirely different windows and need no compatibility between
the locations of their offsets.

For the small factors, use the observation in desk note 824265 that
the cofactor is confined to a short interval. We count by injecting
offsets into pairs consisting of the smaller factor and a suffix of
the cofactor. Counting both alphabets for the large factors
then gives a power bound on run length in terms of the endpoint.

For the stronger geometric_endpoint bound we group the factor using fewer
digits by its leading digits on the cube-root scale. A small determinant
forces each group onto a line. A group with > 4k points has a primitive
direction (u,-v) with k²uv ≤ 12L, where L is the interval width. Counting
all parallel lines before summing over directions bounds the total number
of points in these groups by a constant times L*(log L)^2/k.
For q < r with floor(b/2)^r < b^q a run of length b^(qn) must therefore
end at or beyond b^(3rn) for large n. In particular, at b=7 the last
integer E in any sufficiently long run of length L satisfies E^10 > L^53.

Source: https://mathoverflow.net/questions/504280
Credit: @wtho704
-/

namespace OMA.R_mo_504280_R2

open Finset OMA.S_mo_504280 Filter

/-- All k-digit suffixes of numbers avoiding a prescribed nonzero digit. -/
private theorem avoid_one {b d : ℕ} (hb : 1 < b) (hd : 0 < d) (hlt : d < b) (k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (b-1)^k ∧ ∀ n, d ∉ Nat.digits b n → n % b^k ∈ S := by
  induction k with
  | zero => exact ⟨{0}, by simp, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨S,hs,cover⟩ := ih
    let D := (range b).erase d
    refine ⟨(D ×ˢ S).image (fun p => p.1 + b * p.2), ?_, ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product, show D.card = b - 1 from by
        rw [show D = (range b).erase d from rfl, card_erase_of_mem (mem_range.mpr hlt), card_range],
        pow_succ']
      exact Nat.mul_le_mul_left _ hs
    intro n h
    have both : n % b ≠ d ∧ d ∉ Nat.digits b (n / b) := by
      by_cases hn : n = 0
      · simp [hn, hd.ne]
      rw [Nat.digits_eq_cons_digits_div hb hn, List.mem_cons, not_or] at h
      exact ⟨Ne.symm h.1, h.2⟩
    refine mem_image.mpr ⟨(n % b, n / b % b^k), mem_product.mpr
      ⟨mem_erase.mpr ⟨both.1,mem_range.mpr (Nat.mod_lt _ (by omega))⟩,cover _ both.2⟩, ?_⟩
    rw [pow_succ']
    simpa only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] using
      Nat.mod_add_div (n % (b * b^k)) b

/-- A single list of possible suffixes, regardless of which digit was omitted. -/
private theorem avoid_some {b : ℕ} (hb : 1 < b) (k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ b * (b-1)^k ∧
      ∀ n, (∃ d, 0 < d ∧ d < b ∧ d ∉ Nat.digits b n) → n % b^k ∈ S := by
  have aux (d : ℕ) : ∃ T : Finset ℕ, T.card ≤ (b-1)^k ∧
      ∀ n, 0 < d → d < b → d ∉ Nat.digits b n → n % b^k ∈ T := by
    by_cases h : 0 < d ∧ d < b
    · obtain ⟨T,ht,c⟩ := avoid_one hb h.1 h.2 k
      exact ⟨T,ht,fun n _ _ => c n⟩
    exact ⟨∅,by simp,fun _ hd lt => (h ⟨hd,lt⟩).elim⟩
  choose T count cover using aux
  refine ⟨(range b).biUnion T,card_biUnion_le.trans ?_,?_⟩
  · simpa using sum_le_card_nsmul (range b) (fun d => (T d).card) ((b-1)^k) (fun d _ => count d)
  rintro n ⟨d,hd,lt,h⟩
  exact mem_biUnion.mpr ⟨d,mem_range.mpr lt,cover d n hd lt h⟩

private theorem missing {b x y : ℕ} (hb : 1 < b) (hy : 1 < y)
    (h : List.Disjoint (Nat.digits b x) (Nat.digits b y)) :
    ∃ d, 0 < d ∧ d < b ∧ d ∉ Nat.digits b x := by
  have hy' : y ≠ 0 := by omega
  have hl : Nat.digits b y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hy'
  have hm := List.getLast_mem hl
  exact ⟨_,Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b hy'),Nat.digits_lt_base hb hm,
    fun hx => h hx hm⟩

/-- Split according to the leading position of the small factor. At position j,
the factor x and the last k-j digits of y determine the offset uniquely. -/
theorem small_count {b k s : ℕ} (hb : 1 < b) (T : Finset ℕ)
    (sub : T ⊆ range (b^k))
    (rep : ∀ i ∈ T, ∃ x y, 1 < x ∧ 1 < y ∧ x < b^k ∧ x*y = s+i ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y)) :
    T.card ≤ k * (b^2 * (b-1)^(k+1)) := by
  choose S count cover using avoid_some hb
  let W := fun j : ℕ => S (j+1) ×ˢ S (k-j)
  have size : ((range k).biUnion W).card ≤ k * (b^2 * (b-1)^(k+1)) := by
    refine card_biUnion_le.trans ?_
    have h (j : ℕ) (hj : j ∈ range k) : (W j).card ≤ b^2 * (b-1)^(k+1) := by
      rw [show W j = _ from rfl, card_product]
      refine (Nat.mul_le_mul (count _) (count _)).trans (le_of_eq ?_)
      rw [mul_mul_mul_comm, ← pow_add, pow_two, show j+1+(k-j) = k+1 by
        have := mem_range.mp hj; omega]
    simpa using sum_le_card_nsmul (range k) (fun j => (W j).card) _ h
  choose! x y hx hy bound prod disj using rep
  let j (i : ℕ) := Nat.log b (x i)
  let code (i : ℕ) := (x i, y i % b^(k-j i))
  refine (card_le_card_of_injOn (t := (range k).biUnion W) code ?_ ?_).trans size
  · intro i hi
    have lt := (Nat.log_lt_iff_lt_pow hb (show x i ≠ 0 by have := hx i hi; omega)).mpr (bound i hi)
    refine mem_biUnion.mpr ⟨j i,mem_range.mpr lt,mem_product.mpr ⟨?_,?_⟩⟩
    · have h := cover (j i+1) (x i) (missing hb (hy i hi) (disj i hi))
      rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self hb (x i))] at h
      exact h
    · exact cover _ (y i) (missing hb (hx i hi) (disj i hi).symm)
  intro i hi l hl e
  have ex : x i = x l := congrArg Prod.fst e
  have ej : j i = j l := by simp [j,ex]
  have ey : y i % b^(k-j i) = y l % b^(k-j l) := congrArg Prod.snd e
  rw [← ej] at ey
  have he : y i ≡ y l [MOD b^(k-j i)] := ey
  have pe := he.mul_left' (x i)
  rw [prod i hi, ex, prod l hl] at pe
  have nz : x l ≠ 0 := by have := hx l hl; omega
  have lt : j l < k := (Nat.log_lt_iff_lt_pow hb nz).mpr (bound l hl)
  have scale : b^k ≤ x l * b^(k-j i) := by
    rw [ej]
    calc
      b^k = b^(j l) * b^(k-j l) := by rw [← pow_add,Nat.add_sub_of_le lt.le]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_log_le_self b nz)
  have hi' := mem_range.mp (sub hi)
  have hl' := mem_range.mp (sub hl)
  have := pe.le_of_lt_add (by omega)
  have := pe.symm.le_of_lt_add (by omega)
  omega

/-- If two alphabets have at most b letters between them and two words have
at most 4m positions between them, one of the word spaces is small. -/
private theorem word_space {a c i j b m : ℕ} (hb : 1 < b) (ha : a+c ≤ b)
    (hij : i+j ≤ 4*m) (pos : 0 < i+j) :
    a^i ≤ (b*b/4)^m ∨ c^j ≤ (b*b/4)^m := by
  have ac : a*c ≤ b*b/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith [sq_nonneg ((a:ℤ)-c),Nat.mul_le_mul ha ha]
  have ij : i*j ≤ m*(i+j) := by
    have h := Nat.mul_le_mul_right (i+j) hij
    nlinarith [sq_nonneg ((i:ℤ)-j)]
  have hp : 0 < b*b/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith
  have bound : min (a^i) (c^j) ≤ (b*b/4)^m := by
    apply (Nat.pow_le_pow_iff_left pos.ne').mp
    rw [pow_add, ← pow_mul]
    calc
      _ ≤ (a^i)^j * (c^j)^i := by
        rw [mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left _ _) _)
          (Nat.pow_le_pow_left (min_le_right _ _) _)
      _ = (a*c)^(i*j) := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm j i]
      _ ≤ (b*b/4)^(i*j) := Nat.pow_le_pow_left ac _
      _ ≤ _ := Nat.pow_le_pow_right hp ij
  exact min_le_iff.mp bound

private theorem words (b : ℕ) (D : Finset ℕ) (i : ℕ) :
    ∃ W : Finset ℕ, W.card ≤ D.card^i ∧ ∀ l : List ℕ,
      l.length = i → (∀ d ∈ l, d ∈ D) → Nat.ofDigits b l ∈ W := by
  induction i with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro l hl _
    simp [List.length_eq_zero_iff.mp hl]
  | succ i ih =>
    obtain ⟨S,hs,h⟩ := ih
    refine ⟨(D ×ˢ S).image (fun p => p.1 + b*p.2),card_image_le.trans ?_,?_⟩
    · rw [card_product,pow_succ']
      exact Nat.mul_le_mul_left _ hs
    rintro (_ | ⟨d,l⟩) hl hd
    · simp at hl
    simp only [List.length_cons,Nat.succ.injEq] at hl
    exact mem_image.mpr ⟨(d,Nat.ofDigits b l),mem_product.mpr
      ⟨hd _ List.mem_cons_self,h l hl (fun e he => hd _ (List.mem_cons_of_mem _ he))⟩,
      Nat.ofDigits_cons.symm⟩

private theorem candidates {b : ℕ} (hb : 1 < b) (m : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (2^b * (4*m+1)) * (b*b/4)^m ∧
      ∀ x y, 1 < x → 1 < y → x*y < b^(4*m-1) →
        List.Disjoint (Nat.digits b x) (Nat.digits b y) → x ∈ S ∨ y ∈ S := by
  let C := (b*b/4)^m
  choose W size cover using words b
  let I := (range b).powerset ×ˢ range (4*m+1)
  let U := I.filter fun p => p.1.card^p.2 ≤ C
  let T := fun p : Finset ℕ × ℕ => W p.1 p.2
  refine ⟨U.biUnion T,card_biUnion_le.trans ?_,?_⟩
  · have h (p) (hp : p ∈ U) : (T p).card ≤ C := (size _ _).trans (mem_filter.mp hp).2
    refine (sum_le_card_nsmul U (fun p => (T p).card) C h).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp [I]))
  have entry (z : ℕ) (hz : (Nat.digits b z).length ≤ 4*m)
      (hc : (Nat.digits b z).toFinset.card^(Nat.digits b z).length ≤ C) :
      z ∈ U.biUnion T := by
    let l := Nat.digits b z
    refine mem_biUnion.mpr ⟨(l.toFinset,l.length),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr ?_,mem_range.mpr (Nat.lt_succ_of_le hz)⟩,hc⟩,?_⟩
    · intro d hd
      exact mem_range.mpr (Nat.digits_lt_base hb (List.mem_toFinset.mp hd))
    have hw := cover l.toFinset l.length l rfl (fun _ h => List.mem_toFinset.mpr h)
    simpa only [T,l,Nat.ofDigits_digits] using hw
  intro x y hx hy hxy dis
  have len : (Nat.digits b x).length + (Nat.digits b y).length ≤ 4*m := by
    have lo := Nat.mul_le_mul (Nat.pow_log_le_self b (show x ≠ 0 by omega))
      (Nat.pow_log_le_self b (show y ≠ 0 by omega))
    rw [← pow_add] at lo
    have h := (Nat.pow_lt_pow_iff_right hb).mp (lo.trans_lt hxy)
    rw [Nat.length_digits b x hb (by omega),Nat.length_digits b y hb (by omega)]
    omega
  have pos : 0 < (Nat.digits b x).length + (Nat.digits b y).length := by
    rw [Nat.length_digits b x hb (by omega)]
    omega
  have sizes : (Nat.digits b x).toFinset.card + (Nat.digits b y).toFinset.card ≤ b := by
    rw [← card_union_of_disjoint (List.disjoint_toFinset_iff_disjoint.mpr dis)]
    apply le_trans _ (card_range b).le
    apply card_le_card
    intro d hd
    rcases mem_union.mp hd with h|h <;>
      exact mem_range.mpr (Nat.digits_lt_base hb (List.mem_toFinset.mp h))
  exact (word_space hb sizes len pos).imp (entry x (by omega)) (entry y (by omega))

/-- If both factors are at least the width of the window, then every
particular factor occurs at most once in it. Either factor can encode
the offset, so take the one coming from the smaller space of words. -/
theorem large_count {b k m s : ℕ} (hb : 1 < b) (T : Finset ℕ)
    (sub : T ⊆ range (b^k))
    (rep : ∀ i ∈ T, ∃ x y, 1 < x ∧ 1 < y ∧ b^k ≤ x ∧ b^k ≤ y ∧
      x*y = s+i ∧ x*y < b^(4*m-1) ∧ List.Disjoint (Nat.digits b x) (Nat.digits b y)) :
    T.card ≤ (2^b * (4*m+1)) * (b*b/4)^m := by
  obtain ⟨S,count,cover⟩ := candidates hb m
  have key (i : ℕ) (hi : i ∈ T) : ∃ d ∈ S, b^k ≤ d ∧ d ∣ s+i := by
    obtain ⟨x,y,hx,hy,lx,ly,h,top,dis⟩ := rep i hi
    rw [← h]
    rcases cover x y hx hy top dis with h|h
    · exact ⟨x,h,lx,dvd_mul_right _ _⟩
    · exact ⟨y,h,ly,dvd_mul_left _ _⟩
  choose! d mem low dvd using key
  refine (card_le_card_of_injOn (t := S) d (fun _ hi => mem _ hi) ?_).trans count
  intro i hi j hj e
  have dj := dvd j hj
  rw [← e] at dj
  have mod : s+i ≡ s+j [MOD d i] :=
    (Nat.dvd_iff_mod_eq_zero.mp (dvd i hi)).trans (Nat.dvd_iff_mod_eq_zero.mp dj).symm
  have h := low i hi
  have hi' := mem_range.mp (sub hi)
  have hj' := mem_range.mp (sub hj)
  have := mod.le_of_lt_add (by omega)
  have := mod.symm.le_of_lt_add (by omega)
  omega

/-- Separate a set of offsets into small and large witnesses, counting
each offset just once even when it admits both kinds of factorization. -/
private theorem split_offsets {b k s : ℕ} (T : Finset ℕ)
    (cute : ∀ i ∈ T, IsCute b (s+i)) :
    ∃ A B : Finset ℕ, A ⊆ T ∧ B ⊆ T ∧ T.card = A.card+B.card ∧
      (∀ i ∈ A, ∃ x y, 1 < x ∧ 1 < y ∧ x < b^k ∧ x*y = s+i ∧
        List.Disjoint (Nat.digits b x) (Nat.digits b y)) ∧
      (∀ i ∈ B, ∃ x y, 1 < x ∧ 1 < y ∧ b^k ≤ x ∧ b^k ≤ y ∧ x*y = s+i ∧
        List.Disjoint (Nat.digits b x) (Nat.digits b y)) := by
  classical
  let P (i : ℕ) := ∃ x y, 1 < x ∧ 1 < y ∧ x < b^k ∧ x*y = s+i ∧
    List.Disjoint (Nat.digits b x) (Nat.digits b y)
  refine ⟨T.filter P,T.filter (fun i => ¬P i),filter_subset _ _,filter_subset _ _,
    (card_filter_add_card_filter_not ..).symm,fun _ h => (mem_filter.mp h).2,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  obtain ⟨x,y,hx,hy,p,h⟩ := cute i hi
  exact ⟨x,y,hx,hy,le_of_not_gt (fun lt => hn ⟨x,y,hx,hy,lt,p,h⟩),
    le_of_not_gt (fun lt => hn ⟨y,x,hy,hx,lt,(mul_comm y x).trans p,h.symm⟩),p,h⟩

/-- A bound uniform in the position of the interval. The first term depends
only on the width. The second is polynomial in m times floor(b²/4)^m for
products below b^(4m-1). -/
theorem short_interval {b k m s : ℕ} (hb : 1 < b) (T : Finset ℕ) (sub : T ⊆ range (b^k))
    (cute : ∀ i ∈ T, IsCute b (s+i)) (top : ∀ i ∈ T, s+i < b^(4*m-1)) :
    T.card ≤ k * (b^2 * (b-1)^(k+1)) + (2^b * (4*m+1)) * (b*b/4)^m := by
  obtain ⟨A,B,a,c,e,hA,hB⟩ := split_offsets (k := k) T cute
  rw [e]
  refine Nat.add_le_add (small_count hb A (a.trans sub) hA)
    (large_count (s := s) hb B (c.trans sub) ?_)
  intro i hi
  obtain ⟨x,y,hx,hy,lx,ly,p,h⟩ := hB i hi
  exact ⟨x,y,hx,hy,lx,ly,p,p.symm ▸ top i (c hi),h⟩

private theorem exponential {a b : ℕ} (h : a < b) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * k * a^k < b^k := by
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : (a:ℝ) / b < 1 := (div_lt_one hb).mpr (by exact_mod_cast h)
  have ht := (tendsto_self_mul_const_pow_of_lt_one (by positivity) hr).const_mul (C:ℝ)
  filter_upwards [ht.eventually_lt_const (show (C:ℝ)*0 < 1 by simp)] with k hk
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity), ← mul_assoc] at hk
  exact_mod_cast hk

/-- For any positive r,q with floor(b²/4)^r < b^q, sufficiently long
runs of length L = b^(q*n) have last member at least b^(4*r*n-1).
For example, at b = 7 one can take r = 3, q = 4, giving L³/7. -/
theorem endpoint_growth {b r q : ℕ} (hb : 1 < b) (hq : 0 < q)
    (rate : (b*b/4)^r < b^q) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (∀ i < b^(q*n), IsCute b (s+i)) →
      b^(4*r*n-1) < s + b^(q*n) := by
  have h1 := exponential (show b-1 < b by omega) (2*b^2*(b-1))
  obtain ⟨K,hK⟩ := eventually_atTop.1 h1
  have h2 := exponential rate (2*2^b*(4*r+1))
  filter_upwards [eventually_ge_atTop (K+1),h2] with n hn hn'
  intro s run
  by_contra! top
  have bound := short_interval (s := s) (k := q*n) (m := r*n) hb
    (range (b^(q*n))) (by exact fun _ h => h) (fun i h => run i (mem_range.mp h))
    (by
      intro i hi
      rw [← mul_assoc]
      exact (Nat.add_lt_add_left (mem_range.mp hi) s).trans_le top)
  rw [card_range] at bound
  have short : 2 * (q*n * (b^2 * (b-1)^(q*n+1))) < b^(q*n) := by
    have big : K ≤ q*n := le_trans (by omega : K ≤ n) (Nat.le_mul_of_pos_left _ hq)
    convert hK (q*n) big using 1
    rw [pow_succ]
    ring
  have long : 2 * ((2^b * (4*(r*n)+1)) * (b*b/4)^(r*n)) < b^(q*n) := by
    rw [pow_mul (b*b/4),pow_mul b q n]
    refine lt_of_le_of_lt ?_ hn'
    rw [← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [← mul_assoc, mul_assoc (2*2^b)]
    apply Nat.mul_le_mul_left
    rw [add_mul,one_mul,mul_assoc]
    omega
  omega

/-- Packing distinct integers on a line. -/
private lemma spread {α : Type} (s : Finset α) (e : α → ℤ) (d : ℤ)
    (hne : s.Nonempty)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |e i - e j|) :
    ∃ i ∈ s, ∃ j ∈ s, ((s.card:ℤ)-1)*d ≤ e i - e j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image e hne
    by_cases ht : (s.erase i).Nonempty
    · have hsub := erase_subset i s
      obtain ⟨p,hp,q,hq,h⟩ := ih (s.erase i) (erase_ssubset hi) ht
        (fun p hp q hq => hsep p (hsub hp) q (hsub hq))
      have he := hsep i hi p (hsub hp) (mem_erase.mp hp).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hmax p (hsub hp)))] at he
      have hc : 1 ≤ s.card := card_pos.mpr hne
      rw [card_erase_of_mem hi,Int.natCast_sub hc] at h
      exact ⟨i,hi,q,hsub hq,by push_cast at h; linarith only [h,he]⟩
    have hc := card_erase_of_mem hi
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty] at hc
    have ho := card_pos.mpr hne
    exact ⟨i,hi,i,hi,by rw [show s.card = 1 by omega]; simp⟩

private lemma near_count (s : Finset ℕ) (e : ℕ → ℤ) {d : ℤ} (hd : 0 < d)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |e i - e j|) (k : ℕ) (x : ℤ) :
    (s.filter (fun i => |e i - x| < k*d)).card ≤ 2*k := by
  let z := s.filter fun i => |e i - x| < k*d
  change z.card ≤ _
  by_contra! hc
  have hn : z.Nonempty := card_pos.mp (by omega)
  have hs : z ⊆ s := filter_subset _ _
  obtain ⟨i,hi,j,hj,h⟩ := spread z e d hn (fun i hi j hj => hsep i (hs hi) j (hs hj))
  have h₁ := (abs_lt.mp (mem_filter.mp hi).2).2
  have h₂ := (abs_lt.mp (mem_filter.mp hj).2).1
  have hk : 2*(k:ℤ) ≤ (z.card:ℤ)-1 := by omega
  linarith only [h,h₁,h₂,mul_le_mul_of_nonneg_right hk hd.le]

/-- For many points on one line write e = vx-uy, d = uv. Since the
intercept vx+uy is fixed, e² varies by at most 4dL. Three separated
values put the whole group close to a tangent. -/
private lemma tangent_group (s : Finset ℕ) (e : ℕ → ℤ) {d L : ℤ} {k : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hs : 4*k < s.card)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |e i - e j|)
    (hvar : ∀ i ∈ s, ∀ j ∈ s, |e i ^ 2 - e j ^ 2| ≤ 4*d*L) :
    (∀ i ∈ s, k*|e i| ≤ 6*L) ∧ (k:ℤ)^2*d ≤ 12*L := by
  let Z (i : ℕ) := s.filter fun j => |e j - e i| < k*d
  have hz (i) : (Z i).card ≤ 2*k := near_count s e hd hsep k (e i)
  have far (i : ℕ) : ∃ j ∈ s, k*d ≤ |e j - e i| := by
    obtain ⟨j,hj,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (Z i).card < s.card by have := hz i; omega)
    exact ⟨j,hj,le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj,h⟩)⟩
  have plus (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (h : k*d ≤ |e j - e i|) :
      k*|e j + e i| ≤ 4*L := by
    have h' := hvar j hj i hi
    rw [sq_sub_sq,abs_mul] at h'
    apply le_of_mul_le_mul_left _ hd
    have := (mul_le_mul_of_nonneg_left h (abs_nonneg (e j + e i))).trans h'
    linarith only [this]
  have he (i : ℕ) (hi : i ∈ s) : k*|e i| ≤ 6*L := by
    obtain ⟨j,hj,hij⟩ := far i
    have hu : (Z i ∪ Z j).card < s.card := by
      have h₀ := card_union_le (Z i) (Z j)
      have h₁ := hz i
      have h₂ := hz j
      omega
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card hu
    rw [mem_union] at hn
    have hip : k*d ≤ |e p - e i| :=
      le_of_not_gt fun h => hn (Or.inl (mem_filter.mpr ⟨hp,h⟩))
    have hjp : k*d ≤ |e p - e j| :=
      le_of_not_gt fun h => hn (Or.inr (mem_filter.mpr ⟨hp,h⟩))
    have absum : 2*|e i| ≤ |e j+e i| + |e p+e i| + |e p+e j| := by
      cases le_total 0 (e i) with
      | inl h =>
        rw [abs_of_nonneg h]
        linarith only [le_abs_self (e j+e i), le_abs_self (e p+e i),neg_le_abs (e p+e j)]
      | inr h =>
        rw [abs_of_nonpos h]
        linarith only [neg_le_abs (e j+e i), neg_le_abs (e p+e i),le_abs_self (e p+e j)]
    linarith only [mul_le_mul_of_nonneg_left absum (Int.natCast_nonneg k),
      plus i j hi hj hij, plus i p hi hp hip, plus j p hj hp hjp]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j,hj,hij⟩ := far i
  refine ⟨he,?_⟩
  have h := hij.trans (abs_sub (e j) (e i))
  linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k),he i hi,he j hj]

private lemma line_size (s : Finset ℕ) (e : ℕ → ℤ) {d L : ℤ}
    (hd : 0 < d) (hL : 0 < L) (hsmall : d ≤ 12*L)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |e i - e j|)
    (hvar : ∀ i ∈ s, ∀ j ∈ s, |e i ^ 2 - e j ^ 2| ≤ 4*d*L) :
    (s.card:ℤ)^2*d ≤ 1200*L := by
  by_cases hn : s.card ≤ 4
  · have h : (s.card:ℤ)^2 ≤ 4^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
    linarith only [hL,hsmall,mul_le_mul_of_nonneg_right h hd.le]
  let r := s.card / 5
  have hr : 0 < r := by unfold r; omega
  have h := (tangent_group s e hd hr (by unfold r; omega) hsep hvar).2
  have hl : (s.card:ℤ) ≤ 10*r := by unfold r; omega
  have ht := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [h,mul_le_mul_of_nonneg_right ht hd.le]

/-- Distinct intercepts have spacing at least 1, so that their squares
are well separated when the interval starts beyond L³. -/
private lemma intercept_count (A : Finset ℤ) {d L : ℤ} {k : ℕ}
    (hd : 0 < d) (hL : 0 < L) (hk : 0 < k)
    (hsmall : (k:ℤ)^2*d ≤ 12*L)
    (hlow : ∀ a ∈ A, 0 ≤ a ∧ 4*d*L^3 ≤ a^2)
    (hwidth : ∀ a ∈ A, ∀ b ∈ A, (k:ℤ)^2*(a^2-b^2) ≤ 84*L^2) :
    (k:ℤ)^2*d*(A.card:ℤ)^2 ≤ 8000*L := by
  by_cases h1 : A.card ≤ 1
  · have h : (A.card:ℤ)^2 ≤ 1^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) _
    linarith only [hL,hsmall,mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℤ)^2*d by positivity)]
  obtain ⟨a,ha,b,hb,h⟩ := spread A id 1 (card_pos.mp (by omega))
    (fun x _ y _ h => Int.one_le_abs (sub_ne_zero.mpr h))
  simp only [id_eq,mul_one] at h
  obtain ⟨ha₀,ha'⟩ := hlow a ha
  have hb₀ := (hlow b hb).1
  have hc : (A.card:ℤ) * a ≤ 2 * (a^2-b^2) := by
    have hgap : (A.card:ℤ) ≤ 2*(a-b) := by omega
    have hab : 0 ≤ a-b := by omega
    linarith only [mul_le_mul_of_nonneg_right hgap ha₀,mul_nonneg hab hb₀]
  have hk₁ : (k:ℤ) ≤ (k:ℤ)^2 := by
    have h₁ : (1:ℤ) ≤ k := by omega
    nlinarith
  have hx : (k:ℤ)*A.card*a ≤ 168*L^2 := by
    have he := mul_le_mul hk₁ hc (show 0 ≤ (A.card:ℤ)*a by positivity) (sq_nonneg _)
    linarith only [he,hwidth a ha b hb]
  have hz := pow_le_pow_left₀ (by positivity) hx 2
  have hh := mul_le_mul_of_nonneg_left ha' (sq_nonneg ((k:ℤ)*A.card))
  apply le_of_mul_le_mul_right _ (show 0 < L^3 by positivity)
  linarith only [hz,hh,show 0 ≤ L^4 by positivity]

private lemma parallel_count (S : Finset ℕ) (e c : ℕ → ℤ) {d L : ℤ} {k : ℕ}
    (hd : 0 < d) (hL : 0 < L) (hk : 0 < k)
    (hsmall : (k:ℤ)^2*d ≤ 12*L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → d ≤ |e i - e j|)
    (hlow : ∀ i ∈ S, 0 ≤ c i ∧ 4*d*L^3 ≤ c i^2)
    (hvar : ∀ i ∈ S, ∀ j ∈ S, c i^2 - c j^2 ≤ e i^2 - e j^2 + 4*d*L)
    (hnear : ∀ i ∈ S, k*|e i| ≤ 6*L) :
    (k:ℤ)*d*S.card ≤ 3200*L := by
  by_cases hn : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; simp; omega
  let A := S.image c
  have h1 : (1:ℤ) ≤ k := by omega
  have hd' : d ≤ 12*L := by
    have hsq : (1:ℤ) ≤ (k:ℤ)^2 := by nlinarith
    exact le_trans (le_mul_of_one_le_left hd.le hsq) hsmall
  have ht : (k:ℤ)^2*d*(A.card:ℤ)^2 ≤ 8000*L := by
    apply intercept_count A hd hL hk hsmall
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hlow i hi
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have he := pow_le_pow_left₀ (by positivity) (hnear i hi) 2
    rw [mul_pow,sq_abs] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hvar i hi j hj) (sq_nonneg (k:ℤ)),
      mul_le_mul_of_nonneg_right hsmall hL.le, mul_nonneg (sq_nonneg (k:ℤ)) (sq_nonneg (e j))]
  let F (a : ℤ) := S.filter (fun i => c i = a)
  obtain ⟨a,ha,hmax⟩ := A.exists_max_image (fun z => (F z).card) (hn.image c)
  have hu : (S.card:ℤ) ≤ (A.card:ℤ)*(F a).card := by
    have hc : S.card ≤ A.card * (F a).card := by
      rw [card_eq_sum_card_fiberwise (f := c) (t := A) (s := S)
        (fun i hi => mem_image_of_mem c hi)]
      simpa only [smul_eq_mul] using sum_le_card_nsmul A (fun z => (F z).card) (F a).card hmax
    exact_mod_cast hc
  have hf : ((F a).card:ℤ)^2*d ≤ 1200*L := by
    apply line_size (F a) e hd hL hd'
    · intro i hi j hj
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      exact hsep i hi j hj (hi'.trans hj'.symm)
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have h := hvar i hi j hj
    have h' := hvar j hj i hi
    rw [hi',hj'] at h h'
    exact abs_le.mpr ⟨by linarith only [h],by linarith only [h']⟩
  have hx := mul_le_mul ht hf (by positivity) (by positivity)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (sq_nonneg ((k:ℤ)*d))
  by_contra! h
  have hlt := pow_lt_pow_left₀ h (by positivity) (show 2 ≠ 0 by decide)
  linarith only [hx,hs,hlt,sq_nonneg L]

/-- A short leading interval gives a small error in the tangent equation. -/
private lemma tangent_error {H x y u v : ℤ} (hH : 0 < H)
    (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : x*y ≤ H^3) (hc : 4*H*u ≤ x)
    (he : |(x+u)*(y-v)-x*y| < H) : |y*u-x*v| < 2*H := by
  have h₁ : x*v ≤ y*u + H := by
    linarith only [(abs_lt.mp he).1,mul_nonneg hu hv]
  have h₂ : 4*H*(x*v) ≤ 5*H^3 := by
    have hh : H^2 ≤ H^3 := by
      exact pow_le_pow_right₀ (show 1 ≤ H by omega) (by decide)
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*H by positivity),
      mul_le_mul_of_nonneg_right hc hy,ht,hh]
  have h₃ : u*v ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*H^2*x by positivity)
    linarith only [mul_le_mul hc h₂ (show 0 ≤ 4*H*(x*v) by positivity) hx.le,
      show 0 ≤ H^3*x by positivity]
  have h := abs_lt.mp he
  exact abs_lt.mpr ⟨by linarith [mul_nonneg hu hv], by linarith⟩

private lemma zero_area {x y u v p q H : ℤ}
    (hu : 0 < u) (hp : 0 ≤ p) (hx : 0 < x)
    (ha : 4*H*u ≤ x) (hb : 4*H*p ≤ x)
    (h₁ : |y*u-x*v| < 2*H) (h₂ : |y*p-x*q| < 2*H) :
    u*q = p*v := by
  apply sub_eq_zero.mp
  apply Int.abs_lt_one_iff.mp
  apply lt_of_mul_lt_mul_left _ hx.le
  rw [mul_one, ← abs_of_pos hx, ← abs_mul]
  rw [show x*(u*q-p*v) = p*(y*u-x*v) - u*(y*p-x*q) by ring]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hu,abs_of_nonneg hp]
  rw [abs_of_pos hx]
  linarith only [mul_lt_mul_of_pos_left h₂ hu, mul_le_mul_of_nonneg_left h₁.le hp,ha,hb]

private lemma decreasing {s L : ℕ} {x y : ℕ → ℕ} {i j : ℕ}
    (hi : i < L) (hj : j < L) (hpi : x i*y i = s+i) (hpj : x j*y j = s+j)
    (hxi : L ≤ x i) (hyi : L ≤ y i) (hle : x i ≤ x j) (hne : i ≠ j) :
    x i < x j ∧ y j < y i := by
  have h₁ : x i ≠ x j := by
    intro h
    have hmod : s+i ≡ s+j [MOD x i] := by
      rw [← hpi, ← hpj, ← h]
      exact (Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right _ _)).trans
        (Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right _ _)).symm
    have := hmod.le_of_lt_add (by omega)
    have := hmod.symm.le_of_lt_add (by omega)
    omega
  have hlt : x i < x j := by omega
  refine ⟨hlt,?_⟩
  by_contra! h
  have h₂ := Nat.mul_le_mul (show x i + 1 ≤ x j by omega) h
  rw [Nat.succ_mul] at h₂
  omega

private lemma prefix_line {s H L : ℕ} {x y : ℕ → ℕ} (S : Finset ℕ)
    (hs : 1 < S.card) (hH : 0 < H) (hL : L ≤ H) (ht : s+L ≤ H^3)
    (hsub : ∀ i ∈ S, i < L)
    (hxy : ∀ i ∈ S, L ≤ x i ∧ L ≤ y i ∧ x i * y i = s+i)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, 4*H*(x j - x i) ≤ x i) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ∃ c : ℤ, ∀ j ∈ S, (v:ℤ)*x j + u*y j = c := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image x (card_pos.mp (by omega))
  obtain ⟨j,hj,hne⟩ := S.exists_mem_ne hs i
  obtain ⟨hi₁,hi₂,hpi⟩ := hxy i hi
  have hde (p) (hp : p ∈ S) (hne : i ≠ p) :=
    decreasing (hsub i hi) (hsub p hp) hpi (hxy p hp).2.2 hi₁ hi₂ (hmin p hp) hne
  obtain ⟨hj₁,hj₂⟩ := hde j hj hne.symm
  let a := x j - x i
  let b := y i - y j
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have ha : 0 < a := Nat.sub_pos_of_lt hj₁
  have hb : 0 < b := Nat.sub_pos_of_lt hj₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hH' : (0:ℤ) < H := by exact_mod_cast hH
  have hx : (0:ℤ) < x i := by have := hsub i hi; omega
  have step (p) (hp : p ∈ S) :
      0 ≤ (x p:ℤ)-x i ∧ 4*(H:ℤ)*(x p - (x i:ℤ)) ≤ x i ∧
      |(y i:ℤ)*(x p - (x i:ℤ)) - x i * (y i - (y p:ℤ))| < 2*H := by
    have hl := hmin p hp
    have hy : y p ≤ y i := by
      by_cases e : i = p
      · exact e ▸ le_rfl
      exact (hde p hp e).2.le
    have hc := hclose i hi p hp
    have hc' : 4*(H:ℤ)*(x p - (x i:ℤ)) ≤ x i := by
      rw [← Int.natCast_sub hl]
      exact_mod_cast hc
    have h₁ := hsub i hi
    have h₂ := hsub p hp
    have hpp := (hxy p hp).2.2
    refine ⟨by omega,hc',tangent_error hH' hx (by positivity) (by omega) (by omega) ?_ hc' ?_⟩
    · exact_mod_cast (show x i*y i ≤ H^3 by omega)
    rw [add_sub_cancel, sub_sub_cancel, ← Nat.cast_mul, ← Nat.cast_mul, hpi, hpp]
    exact abs_lt.mpr ⟨by omega, by omega⟩
  refine ⟨u,v,Nat.div_gcd_pos_of_pos_left b ha,Nat.div_gcd_pos_of_pos_right a hb,
    Nat.coprime_div_gcd_div_gcd hg,(v:ℤ)*x i + u*y i,?_⟩
  intro p hp
  have he := zero_area (show 0 < (x j:ℤ)-x i by omega) (step p hp).1 hx
    (step j hj).2.1 (step p hp).2.1 (step j hj).2.2 (step p hp).2.2
  have hgu : (g:ℤ)*u = (x j:ℤ)-x i := by
    rw [← Int.natCast_sub hj₁.le]
    exact_mod_cast (show g*u = a from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
  have hgv : (g:ℤ)*v = (y i:ℤ)-y j := by
    rw [← Int.natCast_sub hj₂.le]
    exact_mod_cast (show g*v = b from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
  rw [← hgu, ← hgv] at he
  apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
  linarith only [he]

private lemma direction_data {s L : ℕ} {x y : ℕ → ℕ} (T : Finset ℕ)
    (hsub : ∀ i ∈ T, i < L) (hxy : ∀ i ∈ T, L ≤ x i ∧ L ≤ y i ∧ x i*y i = s+i)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) :
    let c (i : ℕ) := (v:ℤ)*x i + u*y i
    let e (i : ℕ) := (v:ℤ)*x i - u*y i
    let d := (u:ℤ)*v
    (∀ i ∈ T, ∀ j ∈ T, c i = c j → i ≠ j → d ≤ |e i - e j|) ∧
    (∀ i ∈ T, c i^2 = e i^2 + 4*d*(s+i:ℤ)) ∧
    (∀ i ∈ T, ∀ j ∈ T, c i^2 - c j^2 ≤ e i^2 - e j^2 + 4*d*L) := by
  intro c e d
  have hd : 0 < d := by unfold d; positivity
  have he (i) (hi : i ∈ T) : c i^2 = e i^2 + 4*d*(s+i:ℤ) := by
    have h : (x i:ℤ)*y i = s + (i:ℤ) := by exact_mod_cast (hxy i hi).2.2
    rw [← h]
    unfold c e d
    ring
  refine ⟨?_,he,?_⟩
  · intro i hi j hj ec hn
    have h₀ : e i - e j ≠ 0 := by
      intro h
      have a := he i hi
      rw [ec,sub_eq_zero.mp h] at a
      have h' : d * (i:ℤ) = d * (j:ℤ) := by linarith only [a,he j hj]
      exact hn (Int.ofNat_inj.mp (mul_left_cancel₀ hd.ne' h'))
    apply Int.le_abs_of_dvd h₀
    unfold c at ec
    have h : (u:ℤ) ∣ (v:ℤ)*((x i:ℤ)-x j) := by
      refine ⟨(y j:ℤ)-y i,?_⟩
      linarith only [ec]
    obtain ⟨z,hz⟩ := hc.isCoprime.dvd_of_dvd_mul_left h
    refine ⟨2*z,?_⟩
    unfold e d
    linarith only [ec,congrArg (fun w : ℤ => (v:ℤ)*w) hz]
  intro i hi j hj
  rw [he i hi,he j hj]
  have h : (i:ℤ) ≤ (j:ℤ)+L := by have := hsub i hi; omega
  linarith only [mul_le_mul_of_nonneg_left h hd.le]

/-- A group of more than 4k points with a common prefix has a primitive
direction (u,-v) with uv ≤ 12L/k², and every point is close to tangency. -/
private lemma crowded_prefix {s H L k : ℕ} {x y : ℕ → ℕ} (S : Finset ℕ)
    (hs : 4*k < S.card) (hk : 0 < k) (hH : 0 < H) (hL : L ≤ H) (ht : s+L ≤ H^3)
    (hsub : ∀ i ∈ S, i < L)
    (hxy : ∀ i ∈ S, L ≤ x i ∧ L ≤ y i ∧ x i * y i = s+i)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, 4*H*(x j - x i) ≤ x i) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ k^2*(u*v) ≤ 12*L ∧
      ∀ i ∈ S, k*|(v:ℤ)*x i - u*y i| ≤ 6*L := by
  obtain ⟨u,v,hu,hv,hc,b,hb⟩ := prefix_line S (by omega) hH hL ht hsub hxy hclose
  obtain ⟨hsep,_,hvar⟩ := direction_data S hsub hxy hu hv hc
  let e (i : ℕ) := (v:ℤ)*x i - u*y i
  let d := (u:ℤ)*v
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      e i^2 - e j^2 ≤ 4*d*L := by
    have h' := hvar j hj i hi
    dsimp only at h'
    rw [hb i hi,hb j hj] at h'
    unfold e d
    linarith only [h']
  obtain ⟨he,hd⟩ := tangent_group S e (d := d) (L := L) (by unfold d; positivity) hk hs
    (fun i hi j hj => hsep i hi j hj ((hb i hi).trans (hb j hj).symm))
    (fun i hi j hj => abs_le.mpr ⟨by linarith only [h j hj i hi],h i hi j hj⟩)
  unfold d at hd
  exact ⟨u,v,hu,hv,hc,by exact_mod_cast hd,he⟩

private lemma slope_count {s L k : ℕ} {x y : ℕ → ℕ} (T : Finset ℕ)
    (hl : 0 < L) (hk : 0 < k) (hs : L^3 ≤ s)
    (hsub : ∀ i ∈ T, i < L) (hxy : ∀ i ∈ T, L ≤ x i ∧ L ≤ y i ∧ x i*y i = s+i)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    (hsmall : k^2*(u*v) ≤ 12*L)
    (hnear : ∀ i ∈ T, k*|(v:ℤ)*x i - u*y i| ≤ 6*L) :
    k*(u*v)*T.card ≤ 3200*L := by
  let c (i : ℕ) := (v:ℤ)*x i + u*y i
  let e (i : ℕ) := (v:ℤ)*x i - u*y i
  let d := (u:ℤ)*v
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hsep,he,hvar⟩ := direction_data T hsub hxy hu hv hc
  have hlow (i) (hi : i ∈ T) : 0 ≤ c i ∧ 4*d*(L:ℤ)^3 ≤ c i^2 := by
    refine ⟨by unfold c; positivity,?_⟩
    unfold c
    rw [he i hi]
    have h : (L:ℤ)^3 ≤ s+(i:ℤ) := by exact_mod_cast (hs.trans (Nat.le_add_right s i))
    exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left h (by positivity))
  have h := parallel_count T e c (L := L) hd (by positivity) hk
    (by unfold d; exact_mod_cast hsmall) hsep hlow hvar hnear
  unfold d at h
  exact_mod_cast h

private lemma harmonic_blocks {b : ℕ} (hb : 1 < b) (n : ℕ) :
    ∑ u ∈ Ico 1 (b^n), (1:ℝ)/u ≤ n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < b^n := by positivity
    rw [← sum_Ico_consecutive (fun u => (1:ℝ)/u) (show 1 ≤ b^n from hn)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)), Nat.cast_succ,add_mul,one_mul]
    refine add_le_add ih ?_
    have h := sum_le_card_nsmul (Ico (b^n) (b^(n+1))) (fun i => (1:ℝ)/i)
      (1/(b:ℝ)^n) (fun i hi => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp hi).1))
    rw [nsmul_eq_mul, Nat.card_Ico] at h
    refine h.trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),mul_comm (b:ℝ),← pow_succ]
    exact_mod_cast Nat.sub_le _ _

private lemma sum_directions {b k L : ℕ} (hb : 1 < b) (n : ℕ)
    (W : ℕ × ℕ → Finset ℕ)
    (hW : ∀ u v : ℕ, k*(u*v)*(W (u,v)).card ≤ 3200*L) :
    k * (((Ico 1 (b^n)) ×ˢ (Ico 1 (b^n))).biUnion W).card ≤ 3200*L*(n*b)^2 := by
  let A := Ico 1 (b^n)
  have h := harmonic_blocks hb n
  have hpos : 0 ≤ ∑ i ∈ A, (1:ℝ)/i := sum_nonneg fun _ _ => by positivity
  have hsq := pow_le_pow_left₀ hpos h 2
  rw [sq, sum_mul_sum] at hsq
  apply le_trans (Nat.mul_le_mul_left k card_biUnion_le)
  have aux : (k:ℝ) * (∑ z ∈ A ×ˢ A, ((W z).card:ℝ)) ≤ 3200*L*((n:ℝ)*b)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 3200*L))
    rw [sum_product,mul_sum,mul_sum]
    apply sum_le_sum
    intro u hu
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro v hv
    have hu' : 0 < u := (mem_Ico.mp hu).1
    have hv' : 0 < v := (mem_Ico.mp hv).1
    rw [div_mul_div_comm,one_mul, ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact_mod_cast hW u v
  exact_mod_cast aux

/-- The contribution of small groups costs 4k per prefix. The large
groups together cost only a harmonic sum over primitive directions. -/
private lemma prefix_bound {α : Type} [DecidableEq α]
    {s L H k b n : ℕ} {x y : ℕ → ℕ} (T : Finset ℕ) (C : Finset α) (f : ℕ → α)
    (hb : 1 < b) (hl : 0 < L) (hk : 0 < k) (hs : L^3 ≤ s)
    (hL : L ≤ H) (ht : s+L ≤ H^3) (hn : 12*L < b^n)
    (hsub : ∀ i ∈ T, i < L) (hxy : ∀ i ∈ T, L ≤ x i ∧ L ≤ y i ∧ x i*y i = s+i)
    (hf : ∀ i ∈ T, f i ∈ C)
    (hclose : ∀ i ∈ T, ∀ j ∈ T, f i = f j → 4*H*(x j - x i) ≤ x i) :
    k * T.card ≤ k * (C.card * (4*k)) + 3200*L*(n*b)^2 := by
  let G (z : α) := T.filter (fun i => f i = z)
  let V (z : α) := if (G z).card ≤ 4*k then G z else ∅
  let W (p : ℕ × ℕ) := T.filter (fun i =>
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧ k^2*(p.1*p.2) ≤ 12*L ∧
    k*|(p.2:ℤ)*x i - p.1*y i| ≤ 6*L)
  have hV : (C.biUnion V).card ≤ C.card*(4*k) := by
    apply card_biUnion_le.trans
    have h (z : α) (_ : z ∈ C) : (V z).card ≤ 4*k := by
      unfold V
      split <;> simp_all only [card_empty, Nat.zero_le]
    simpa only [smul_eq_mul] using sum_le_card_nsmul C (fun z => (V z).card) (4*k) h
  have hW (u v : ℕ) : k*(u*v)*(W (u,v)).card ≤ 3200*L := by
    by_cases he : (W (u,v)).Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]; omega
    obtain ⟨i,hi⟩ := he
    obtain ⟨_,hu,hv,hc,hsmall,_⟩ := mem_filter.mp hi
    exact slope_count (W (u,v)) hl hk hs (fun i h => hsub i (mem_filter.mp h).1)
      (fun i h => hxy i (mem_filter.mp h).1) hu hv hc hsmall
      (fun i h => (mem_filter.mp h).2.2.2.2.2)
  let A := Ico 1 (b^n)
  have hcov : T ⊆ (C.biUnion V) ∪ ((A ×ˢ A).biUnion W) := by
    intro i hi
    have hig : i ∈ G (f i) := mem_filter.mpr ⟨hi,rfl⟩
    by_cases h : (G (f i)).card ≤ 4*k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨f i,hf i hi,by simpa only [V,if_pos h]⟩)
    have hgt : 4*k < (G (f i)).card := lt_of_not_ge h
    obtain ⟨u,v,hu,hv,hc,hsmall,hnear⟩ := crowded_prefix (G (f i)) hgt hk (hl.trans_le hL) hL ht
      (fun p hp => hsub p (mem_filter.mp hp).1) (fun p hp => hxy p (mem_filter.mp hp).1)
      (fun p hp q hq => hclose p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
    have hprod : u*v < b^n := lt_of_le_of_lt
      ((Nat.le_mul_of_pos_left _ (pow_pos hk 2)).trans hsmall) hn
    have huA : u ∈ A := mem_Ico.mpr ⟨hu,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hv) hprod⟩
    have hvA : v ∈ A := mem_Ico.mpr ⟨hv,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hu) hprod⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨huA,hvA⟩,
      mem_filter.mpr ⟨hi,hu,hv,hc,hsmall,hnear i hig⟩⟩)
  have hsize := (card_le_card hcov).trans (card_union_le _ _)
  apply le_trans (Nat.mul_le_mul_left k hsize)
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left k hV) (sum_directions hb n W hW)
private lemma quotient_alphabet {b x d : ℕ} (hb : 1 < b) (j : ℕ)
    (hd : d ∈ Nat.digits b (x / b^j)) : d ∈ Nat.digits b x := by
  induction j generalizing x with
  | zero => simpa using hd
  | succ j ih =>
    by_cases he : x = 0
    · simp [he] at hd
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hd
    rw [Nat.digits_def' hb (Nat.pos_of_ne_zero he)]
    exact List.mem_cons_of_mem _ (ih hd)

/-- Leading digits with a position tag. The retained prefix has at most
m+3 digits and its cylinder has relative width at most 1/(4 b^m). -/
private lemma leading_codes {b : ℕ} (hb : 1 < b) (m : ℕ) :
    ∃ (C : Finset (ℕ × ℕ)) (f : ℕ → ℕ × ℕ),
      C.card ≤ (3*m+1) * (2^b*(m+4)*(b/2)^(m+3)) ∧
      (∀ x : ℕ, 0 < x → x < (b^m)^3 → (Nat.digits b x).toFinset.card ≤ b/2 → f x ∈ C) ∧
      ∀ x z, 0 < x → f x = f z → 4*b^m*(z-x) ≤ x := by
  let j (x : ℕ) := Nat.log b x - (m+2)
  let f (x : ℕ) := (j x, x / b^(j x))
  choose W count cover using words b
  let I := (range b).powerset ×ˢ range (m+4)
  let J := I.filter fun p => p.1.card ≤ b/2
  let U (p : Finset ℕ × ℕ) := W p.1 p.2
  refine ⟨range (3*m+1) ×ˢ J.biUnion U, f, ?_, ?_, ?_⟩
  · rw [card_product,card_range]
    refine Nat.mul_le_mul_left _ (card_biUnion_le.trans ?_)
    have h (p : Finset ℕ × ℕ) (hp : p ∈ J) : (U p).card ≤ (b/2)^(m+3) := by
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      have h := mem_range.mp (mem_product.mp hp).2
      exact (count p.1 p.2).trans ((Nat.pow_le_pow_left hc _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    refine (sum_le_card_nsmul J (fun p => (U p).card) _ h).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp [I]))
  · intro x hx ht hsmall
    let l := Nat.digits b (x / b^(j x))
    have hlen : l.length < m+4 := by
      by_cases he : x / b^(j x) = 0
      · simp [l,he]
      have h : x / b^(j x) < b^(m+3) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
        exact (Nat.lt_pow_succ_log_self hb x).trans_le
          (Nat.pow_le_pow_right (by omega) (by unfold j; omega))
      have hh := (Nat.log_lt_iff_lt_pow hb he).mpr h
      unfold l
      rw [Nat.length_digits _ _ hb he]
      omega
    have hsub : l.toFinset ⊆ (Nat.digits b x).toFinset := by
      intro d hd
      exact List.mem_toFinset.mpr (quotient_alphabet hb (j x) (List.mem_toFinset.mp hd))
    have hr : l.toFinset ⊆ range b := by
      intro d hd
      exact mem_range.mpr (Nat.digits_lt_base hb (List.mem_toFinset.mp hd))
    rw [← pow_mul] at ht
    have hs := (Nat.log_lt_iff_lt_pow hb hx.ne').mpr ht
    refine mem_product.mpr ⟨mem_range.mpr (show j x < 3*m+1 by unfold j; omega),?_⟩
    refine mem_biUnion.mpr ⟨(l.toFinset,l.length),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr hr,mem_range.mpr hlen⟩,(card_le_card hsub).trans hsmall⟩,?_⟩
    have hw := cover l.toFinset l.length l rfl (fun _ h => List.mem_toFinset.mpr h)
    simpa only [f,U,l,Nat.ofDigits_digits] using hw
  intro x z hx he
  have h₁ : j x = j z := congrArg Prod.fst he
  have h₂ : x / b^(j x) = z / b^(j z) := congrArg Prod.snd he
  rw [← h₁] at h₂
  by_cases hj : j x = 0
  · simp [hj] at h₂
    simp [h₂]
  have hq : z - x < b^(j x) := by
    have h0 : 0 < b^(j x) := by positivity
    have h := Nat.mod_lt z (show 0 < b^(j x) by positivity)
    have h' := Nat.mod_add_div z (b^(j x))
    have h'' := Nat.mul_div_le x (b^(j x))
    rw [← h₂] at h'
    omega
  have h4 : 4 ≤ b^2 := by nlinarith
  calc
    _ ≤ b^2 * b^m * b^(j x) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) hq.le
    _ = b^(Nat.log b x) := by rw [← pow_add,← pow_add]; congr 1; unfold j at *; omega
    _ ≤ x := Nat.pow_log_le_self _ hx.ne'

/-- A factor pair can always be oriented with the smaller alphabet first. -/
private lemma orient {b L n : ℕ} (hb : 1 < b)
    (rep : ∃ x y, 1 < x ∧ 1 < y ∧ L ≤ x ∧ L ≤ y ∧ x*y = n ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y)) :
    ∃ x y, (Nat.digits b x).toFinset.card ≤ b/2 ∧ L ≤ x ∧ L ≤ y ∧ x*y = n := by
  obtain ⟨x,y,_,_,hx,hy,p,h⟩ := rep
  have hc : (Nat.digits b x).toFinset.card + (Nat.digits b y).toFinset.card ≤ b := by
    rw [← card_union_of_disjoint (List.disjoint_toFinset_iff_disjoint.mpr h)]
    apply le_trans _ (card_range b).le
    apply card_le_card
    intro d hd
    rcases mem_union.mp hd with h|h <;>
      exact mem_range.mpr (Nat.digits_lt_base hb (List.mem_toFinset.mp h))
  by_cases ha : (Nat.digits b x).toFinset.card ≤ b/2
  · exact ⟨x,y,ha,hx,hy,p⟩
  exact ⟨y,x,by omega,hy,hx,(mul_comm y x).trans p⟩

/-- A second uniform bound for the large-factor part. The prefix width
uses the cube root of the upper endpoint. The free parameter k controls
how many points are allowed per prefix before charging the whole line. -/
theorem cubic_count {b a m s k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (hs : (b^a)^3 ≤ s) (hl : a ≤ m) (ht : s+b^a ≤ (b^m)^3)
    (T : Finset ℕ) (sub : T ⊆ range (b^a))
    (rep : ∀ i ∈ T, ∃ x y, 1 < x ∧ 1 < y ∧ b^a ≤ x ∧ b^a ≤ y ∧ x*y = s+i ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y)) :
    k*T.card ≤ k*((3*m+1)*(2^b*(m+4)*(b/2)^(m+3))*(4*k)) +
      3200*b^a*((a+4)*b)^2 := by
  have hL : 0 < b^a := by positivity
  choose! x y hc hx hy he using (fun i hi => orient hb (rep i hi))
  obtain ⟨C,f,hC,hf,hclose⟩ := leading_codes hb m
  have hn : 12*b^a < b^(a+4) := by
    rw [pow_add,mul_comm 12]
    exact Nat.mul_lt_mul_of_pos_left ((show 12 < 2^4 by decide).trans_le
      (Nat.pow_le_pow_left hb _)) hL
  have key (i : ℕ) (hi : i ∈ T) : f (x i) ∈ C := by
    refine hf _ (hL.trans_le (hx i hi)) ?_ (hc i hi)
    have hle := Nat.le_mul_of_pos_right (x i) (hL.trans_le (hy i hi))
    rw [he i hi] at hle
    exact hle.trans_lt ((Nat.add_lt_add_left (mem_range.mp (sub hi)) s).trans_le ht)
  have h := prefix_bound (x := x) (y := y) T C (fun i => f (x i)) hb hL hk hs
    (Nat.pow_le_pow_right (by omega) hl) ht hn (fun i hi => mem_range.mp (sub hi))
    (fun i hi => ⟨hx i hi,hy i hi,he i hi⟩) key
    (fun i hi j _ he => hclose (x i) (x j) (hL.trans_le (hx i hi)) he)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)) _)

private lemma polynomial_exponential {a b : ℕ} (h : a < b) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * n^4 * a^n < b^n := by
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : (a:ℝ) / b < 1 := (div_lt_one hb).mpr (by exact_mod_cast h)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by positivity) hr).const_mul (C:ℝ)
  filter_upwards [ht.eventually_lt_const (show (C:ℝ)*0 < 1 by simp)] with n hn
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity), ← mul_assoc] at hn
  exact_mod_cast hn

private lemma terminal_windows {b r q : ℕ} (hb : 1 < b) (hq : 0 < q) (hr : q < r)
    (rate : (b/2)^r < b^q) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (b^(q*n))^3 ≤ s →
      (∀ i < b^(q*n), IsCute b (s+i)) → (b^(r*n))^3 < s + b^(q*n) := by
  have h1 := exponential (show b-1 < b by omega) (4*b^2*(b-1))
  obtain ⟨K,hK⟩ := eventually_atTop.1 h1
  let D := 12800*((q+4)*b)^2
  let P := (3*r+1) * (2^b*(r+4)*(b/2)^3)
  have h2 := polynomial_exponential rate (16*D*P)
  filter_upwards [eventually_ge_atTop (K+1),h2] with n hn hn'
  intro s hs run
  by_contra! ht
  let k := 12800*((q*n+4)*b)^2
  let C := (3*(r*n)+1)*(2^b*(r*n+4)*(b/2)^(r*n+3))
  have hk : 0 < k := by unfold k; positivity
  have hl : k ≤ D*n^2 := by
    have hk₁ : q*n+4 ≤ (q+4)*n := by rw [add_mul]; omega
    have hk₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_right b hk₁) 2
    refine (Nat.mul_le_mul_left 12800 hk₂).trans ?_
    unfold D
    exact le_of_eq (by ring)
  have hC : C ≤ P*n^2*((b/2)^r)^n := by
    have ha : 3*(r*n)+1 ≤ (3*r+1)*n := by rw [add_mul,one_mul,mul_assoc]; omega
    have hc : r*n+4 ≤ (r+4)*n := by rw [add_mul]; omega
    unfold C P
    refine (Nat.mul_le_mul ha
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^b) hc))).trans ?_
    rw [pow_add,pow_mul]
    exact le_of_eq (by ring)
  have he : 16*k*C < b^(q*n) := by
    rw [pow_mul]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hl) hC) ?_
    refine lt_of_eq_of_lt ?_ hn'
    ring
  obtain ⟨A,B,hA,hB,hcard,repA,repB⟩ := split_offsets (s := s) (k := q*n)
    (range (b^(q*n))) (fun i hi => run i (mem_range.mp hi))
  rw [card_range] at hcard
  have ha : 4*A.card < b^(q*n) := by
    have hbig : K ≤ q*n := le_trans (by omega : K ≤ n) (Nat.le_mul_of_pos_left _ hq)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (small_count hb A hA repA)) ?_
    refine lt_of_eq_of_lt ?_ (hK (q*n) hbig)
    rw [pow_succ]
    ring
  have h := cubic_count hb hk hs (Nat.mul_le_mul_right n hr.le) ht B hB repB
  have hB' : 4*B.card < 2*b^(q*n) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    have h' : k*B.card ≤ k*(C*(4*k)) + 3200*b^(q*n)*((q*n+4)*b)^2 := h
    have hk' : k = 12800*((q*n+4)*b)^2 := rfl
    linarith only [h', Nat.mul_lt_mul_of_pos_left he hk, congrArg (fun z => z*b^(q*n)) hk']
  omega

/-- For every q < r with floor(b/2)^r < b^q, sufficiently long runs
of length b^(qn) end at or beyond b^(3rn). Use nested terminal
subintervals to remove the lower bound on s from the line count. -/
theorem geometric_endpoint {b r q : ℕ} (hb : 1 < b) (hq : 0 < q) (hr : q < r)
    (rate : (b/2)^r < b^q) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (∀ i < b^(q*n), IsCute b (s+i)) →
      (b^(r*n))^3 < s+b^(q*n) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (terminal_windows hb hq hr rate)
  let K := A+q+1
  have step (n : ℕ) (hn : K ≤ n) :
      ∀ s : ℕ, (b^(r*K))^3 < s+b^(q*n) → (∀ i < b^(q*n), IsCute b (s+i)) →
      (b^(r*n))^3 < s+b^(q*n) := by
    induction n,hn using Nat.le_induction with
    | base => exact fun _ h _ => h
    | succ n hn ih =>
      intro s top run
      have hle : b^(q*n) ≤ b^(q*(n+1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left q (by omega))
      let t := s + (b^(q*(n+1)) - b^(q*n))
      have he : t+b^(q*n) = s+b^(q*(n+1)) := by unfold t; omega
      have hprev : (b^(r*n))^3 < s+b^(q*(n+1)) := by
        rw [← he]
        apply ih t (by omega)
        intro i hi
        convert run (b^(q*(n+1)) - b^(q*n) + i) (by omega) using 1
        unfold t
        omega
      have hgap : q*(n+1)+1 ≤ r*n := by
        have h := Nat.mul_le_mul_right n (show q+1 ≤ r by omega)
        rw [add_mul,one_mul] at h
        rw [mul_add,mul_one]
        unfold K at hn
        omega
      have hscale : 2*(b^(q*(n+1)))^3 ≤ (b^(r*n))^3 := by
        rw [← pow_mul, ← pow_mul]
        calc
          _ ≤ b * b^(q*(n+1)*3) := Nat.mul_le_mul_right _ hb
          _ = b^(q*(n+1)*3+1) := (pow_succ' _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 0 < b^(q*(n+1)) := by positivity
      have hc : b^(q*(n+1)) ≤ (b^(q*(n+1)))^3 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hpos (show 1 ≤ 3 by decide)
      exact hA (n+1) (by unfold K at hn; omega) s (by omega) run
  filter_upwards [eventually_ge_atTop (K+r*K*3+1)] with n hn
  intro s run
  apply step n (by omega) s _ run
  rw [← pow_mul]
  have h := Nat.le_mul_of_pos_left n hq
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right hb (show r*K*3 < q*n by omega))
    (Nat.le_add_left _ _)

/-- A concrete consequence for arbitrary lengths in the first base without
a congruence obstruction. The last member exceeds length^5.3 for all sufficiently large lengths. -/
theorem base_seven_run :
    ∀ᶠ L : ℕ in atTop, ∀ s : ℕ, (∀ i < L, IsCute 7 (s+i)) →
      L^53 < (s+L-1)^10 := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (geometric_endpoint (b := 7) (q := 13) (r := 23)
    (by decide) (by decide) (by decide) (by decide +kernel))
  filter_upwards [eventually_ge_atTop (7^(13*(A+689)))] with L hL
  intro s run
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  let n := Nat.log 7 L / 13
  have hn : A+689 ≤ n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 13)).mpr
    rw [mul_comm]
    exact (Nat.le_log_of_pow_le (by decide) hL)
  have hlow : 7^(13*n) ≤ L :=
    (Nat.pow_le_pow_right (by decide : 0 < 7) (Nat.mul_div_le (Nat.log 7 L) 13)).trans
      (Nat.pow_log_le_self 7 hL'.ne')
  have hhigh : L < 7^(13*(n+1)) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 7) L).trans_le
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have hp := hA n (by omega) s (fun i hi => run i (hi.trans_le hlow))
  have he : (7^(23*n))^3 ≤ s+L-1 := by omega
  calc
    L^53 < (7^(13*(n+1)))^53 := Nat.pow_lt_pow_left hhigh (by decide)
    _ ≤ ((7^(23*n))^3)^10 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (s+L-1)^10 := Nat.pow_le_pow_left he _

/-- The short-factor contribution is uniformly negligible. -/
def H1 : Prop := ∀ b : ℕ, 1 < b → ∀ L : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ (s : ℕ) (A : Finset ℕ),
    A ⊆ range (b^k) →
    (∀ i ∈ A, ∃ x y, 1 < x ∧ 1 < y ∧ x < b^k ∧ x*y = s+i ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y)) →
    L * (A.card + 1) ≤ b^k

/-- The two maxima sum to at least the width infinitely often in one base.
The short and long factors can use unrelated windows and overlapping offsets. -/
def H2 : Prop := ∃ b : ℕ, 1 < b ∧ ∀ K : ℕ, ∃ k ≥ K, ∃ (s t : ℕ) (A B : Finset ℕ),
    0 < t ∧ A ⊆ range (b^k) ∧ B ⊆ range (b^k) ∧ b^k ≤ A.card + B.card ∧
    (∀ i ∈ A, ∃ x y, 1 < x ∧ 1 < y ∧ x < b^k ∧ x*y = s+i ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y)) ∧
    (∀ i ∈ B, ∃ x y, 1 < x ∧ 1 < y ∧ b^k ≤ x ∧ b^k ≤ y ∧ x*y = t+i ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y))

theorem uniform_sparsity : H1 := by
  intro b hb L
  obtain ⟨K,hK⟩ := eventually_atTop.1 (exponential (show b-1 < b by omega)
    (2*L*b^2*(b-1)))
  refine ⟨K+1,?_⟩
  intro k hk s A sub rep
  have count := small_count hb A sub rep
  have hp : 0 < k * (b^2 * (b-1)^(k+1)) := by
    have : 0 < b-1 := by omega
    have : 0 < k := by omega
    positivity
  calc
    _ ≤ L * (2 * (k * (b^2 * (b-1)^(k+1)))) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*L*b^2*(b-1)*k*(b-1)^k := by rw [pow_succ]; ring
    _ ≤ b^k := (hK k (by omega)).le

/-- A window missing at most r places contains a block of length L if it
can accommodate r+1 disjoint blocks of that length. -/
private theorem full_block {L r n : ℕ} {B : Finset ℕ} (h : L * (r+1) ≤ n)
    (sub : B ⊆ range n) (hn : n ≤ r+B.card) :
    ∃ j : ℕ, ∀ i < L, j*L+i ∈ B := by
  by_contra! no
  choose f hf miss using no
  have bound (j : ℕ) (hj : j ∈ range (r+1)) : j*L + f j < n := by
    have t := Nat.mul_le_mul_right L (mem_range.mp hj)
    rw [Nat.succ_mul,mul_comm (r+1)] at t
    have := hf j
    omega
  have inj : (range (r+1)).card ≤ (range n \ B).card := by
    apply card_le_card_of_injOn (fun j => j*L + f j)
    · intro j hj
      exact mem_sdiff.mpr ⟨mem_range.mpr (bound j hj),miss j⟩
    intro i _ j _ e
    have div (u : ℕ) : (u*L+f u)/L = u := by
      rw [mul_comm,Nat.mul_add_div (by have := hf u; omega),Nat.div_eq_of_lt (hf u),add_zero]
    exact (div i).symm.trans ((congrArg (fun x => x/L) e).trans (div j))
  rw [card_range,card_sdiff_of_subset sub,card_range] at inj
  omega

/-- In fact the resulting run can be required to avoid every prescribed
finite collection of factors. -/
theorem escape (sparse : H1) (compare : H2) :
    ∃ b : ℕ, 1 < b ∧ ∀ L D : ℕ, ∃ start : ℕ, 0 < start ∧
      ∀ i < L, ∃ x y, 1 < x ∧ 1 < y ∧ D < x ∧ D < y ∧ x*y = start+i ∧
        List.Disjoint (Nat.digits b x) (Nat.digits b y) := by
  obtain ⟨b,hb,windows⟩ := compare
  refine ⟨b,hb,?_⟩
  intro L D
  obtain ⟨K,hK⟩ := sparse b hb L
  obtain ⟨k,hk,s,t,A,B,ht,a,c,tot,hA,hB⟩ := windows (K+D)
  have big : D < b^k := lt_of_le_of_lt (by omega : D ≤ k) (Nat.lt_pow_self hb)
  obtain ⟨j,hj⟩ := full_block (hK k (by omega) s A a hA) c tot
  refine ⟨t+j*L,by omega,?_⟩
  intro i hi
  obtain ⟨x,y,hx,hy,lx,ly,p,h⟩ := hB _ (hj i hi)
  exact ⟨x,y,hx,hy,big.trans_le lx,big.trans_le ly,p.trans (add_assoc _ _ _).symm,h⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_504280.main := by
  intro sparse compare
  obtain ⟨b,hb,all⟩ := escape sparse compare
  refine ⟨b,hb,?_⟩
  intro L
  obtain ⟨s,hs,cover⟩ := all L 0
  refine ⟨s,hs,?_⟩
  intro i hi
  obtain ⟨x,y,hx,hy,_,_,p,h⟩ := cover i hi
  exact ⟨x,y,hx,hy,p,h⟩

/-- No strength is lost by separating the two extremal counts. -/
theorem exact_comparison : (type_of% @OMA.S_mo_504280.main) ↔ H2 := by
  refine ⟨?_,main uniform_sparsity⟩
  rintro ⟨b,hb,run⟩
  refine ⟨b,hb,?_⟩
  intro k
  obtain ⟨s,hs,all⟩ := run (b^k)
  obtain ⟨A,B,a,c,e,hA,hB⟩ := split_offsets (b := b) (k := k) (s := s)
    (range (b^k)) (fun i hi => all i (mem_range.mp hi))
  exact ⟨k,le_rfl,s,s,A,B,hs,a,c,(card_range _).symm.le.trans e.le,hA,hB⟩

end OMA.R_mo_504280_R2
