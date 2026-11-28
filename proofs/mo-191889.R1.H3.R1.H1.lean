import OMAReductions.R_mo_191889_R1_H3_R1
import Mathlib

/-!
# Cofactor 313 in the powerful fourth-power census

The primitive Gaussian multiplier of norm 313 is represented by 13 + 12i.
Its square is 25 + 312i. A signed cubic chart reduces the size-limited
equation to eight congruence classes of parameter pairs modulo 48. Sixteen
prime tests exclude all 439,857,152 pairs in the enclosing rectangles.

The Gaussian factorization and the periodic table checker are the lemmas of
the parent reduction. The final theorem uses only the upper bound on b, the
coprimality of x and y, and the fourth-power equation from its first step.
-/

namespace OMA.Cofactor313
private theorem not_four {x y : ℕ} (hc : x.Coprime y) : ¬ 4 ∣ x^4+y^4 := by
  intro h
  have tab : ∀ i j : Fin 4, (i.val^4+j.val^4)%4 = 0 →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide
  have congr := ((Nat.mod_modEq x 4).pow 4).add ((Nat.mod_modEq y 4).pow 4)
  have h0 : ((x%4)^4+(y%4)^4)%4 = 0 := congr.trans h.modEq_zero_nat
  obtain ⟨hx,hy⟩ := tab ⟨x%4, Nat.mod_lt _ (by decide)⟩ ⟨y%4, Nat.mod_lt _ (by decide)⟩ h0
  change (x%4)%2 = 0 at hx
  change (y%4)%2 = 0 at hy
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)] at hx
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  rw [show x.gcd y = 1 from hc] at hd
  norm_num at hd

private theorem prime_residue {x y p : ℕ} (hc : x.Coprime y) (hp : p.Prime)
    (hne : p ≠ 2) (hd : p ∣ x^4+y^4) : p%8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^4+y^4) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
    have gd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx)
      ((ZMod.natCast_eq_zero_iff y p).mp hy)
    rw [show x.gcd y = 1 from hc] at gd
    exact hp.not_dvd_one gd
  let u := (x : ZMod p) / y
  have hu4 : u^4 = -1 := by
    change ((x : ZMod p) / y)^4 = -1
    rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
    linear_combination hz
  have hu8 : u^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,hu4]; norm_num
  have hnot : u^4 ≠ 1 := by
    rw [hu4]
    intro he
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
    have := hp.two_le
    omega
  have hd8 := orderOf_dvd_of_pow_eq_one hu8
  have hd4 : ¬ orderOf u ∣ 4 := fun h => hnot (orderOf_dvd_iff_pow_eq_one.mp h)
  have order : orderOf u = 8 := by
    have le := Nat.le_of_dvd (by decide : 0 < 8) hd8
    generalize hh : orderOf u = m at *
    interval_cases m <;> norm_num at *
  have une : u ≠ 0 := by intro h; simp [h] at hu8
  have div := ZMod.orderOf_dvd_card_sub_one une
  rw [order] at div
  obtain ⟨j,hj⟩ := div
  have := hp.two_le
  omega

private theorem gunit_fourth (u : GaussianIntˣ) : (u:GaussianInt)^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (show (-1:ℤ)≤0 by decide) (u:GaussianInt)).mpr u.isUnit
  generalize eq : (u:GaussianInt)=v at h ⊢
  obtain ⟨a,b⟩ := v
  change a*a-(-1)*b*b=1 at h
  have al : -1≤a := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ -a-2 by omega) (show 0≤ -a+2 by omega)]
  have ah : a≤1 := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ a-2 by omega) (show 0≤ a+2 by omega)]
  have bl : -1≤b := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ -b-2 by omega) (show 0≤ -b+2 by omega)]
  have bh : b≤1 := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ b-2 by omega) (show 0≤ b+2 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

private theorem quartic_coprime {x y b z : ℕ} (hc : x.Coprime y) (hb : Odd b)
    (he : x^4+y^4=b*z^2) :
    let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
    IsCoprime a (star a) := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  let i : GaussianInt := ⟨0,1⟩
  change IsCoprime a (star a)
  have hz : Odd z := by
    rcases Nat.even_or_odd z with ev|od
    · have h4 : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) 2
      exact (not_four hc (he ▸ dvd_mul_of_dvd_right h4 b)).elim
    · exact od
  have plus : a+star a=2*(x:GaussianInt)^2 := by
    ext <;> simp [a,star,pow_two]
    ring
  have minus : (-i)*(a-star a)=2*(y:GaussianInt)^2 := by
    ext <;> simp [a,i,star,pow_two]
    ring
  have prod : a*star a=((b*z^2:ℕ):GaussianInt) := by
    rw [← he,Zsqrtd.natCast_val]
    ext <;> simp [a,star] <;> ring
  have cps := ((hc.pow_left 2).pow_right 2).isCoprime.map (Int.castRingHom GaussianInt)
  have oddN := Nat.coprime_two_left.mpr (hb.mul (hz.pow (n:=2)))
  have cp2 := oddN.isCoprime.map (Int.castRingHom GaussianInt)
  simp only [Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast] at cps
  change IsCoprime (2:GaussianInt) ((b*z^2:ℕ):GaussianInt) at cp2
  apply IsRelPrime.isCoprime
  intro d da dc
  have dx := plus ▸ dvd_add da dc
  have dy := minus ▸ dvd_mul_of_dvd_right (dvd_sub da dc) (-i)
  have d2 : d ∣ 2 := by
    obtain ⟨j,k,eq⟩ := cps
    have ds := dvd_add (dvd_mul_of_dvd_left dx j) (dvd_mul_of_dvd_left dy k)
    convert ds using 1
    linear_combination -2*eq
  exact cp2.isRelPrime d2 (prod ▸ dvd_mul_of_dvd_left da _)

private theorem quartic_norm (x y : ℕ) :
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt).norm = ((x^4+y^4 : ℕ):ℤ) := by
  simp [Zsqrtd.norm]
  ring

/-- A scalar square in a primitive Gaussian norm can be removed as a Gaussian square. -/
private theorem strip_norm_square {a : GaussianInt} {b z : ℕ}
    (cp : IsCoprime a (star a)) (hz : 0<z) (he : a.norm=(b:ℤ)*(z:ℤ)^2) :
    ∃ B W : GaussianInt, a=B*W^2 ∧ B.norm=b ∧ W.norm=z := by
  have prod : a*star a=(b:GaussianInt)*(z:GaussianInt)^2 := by
    rw [← Zsqrtd.norm_eq_mul_conj, he]
    push_cast
    rfl
  have scalar : (z:GaussianInt)^2 ∣ a*star a := prod ▸ dvd_mul_left _ _
  obtain ⟨d,e,da,ec,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (z:GaussianInt) (by decide : 2≠0)).trans scalar)
  have sd : star d ∣ star a := map_dvd (starRingEnd GaussianInt) da
  have se : star e ∣ a := by
    have h := map_dvd (starRingEnd GaussianInt) ec
    simpa only [starRingEnd_apply,star_star] using h
  have rev : (z:GaussianInt)=star e*star d := by
    simpa only [star_natCast,star_mul] using congrArg star hde
  have cpd := cp.of_isCoprime_of_dvd_left da
  have cpe := cp.of_isCoprime_of_dvd_left se
  have dse : d ∣ star e :=
    (cpd.of_isCoprime_of_dvd_right sd).dvd_of_dvd_mul_right
      (rev ▸ hde.symm ▸ dvd_mul_right d e)
  have sed : star e ∣ d :=
    (cpe.of_isCoprime_of_dvd_right ec).dvd_of_dvd_mul_right
      (hde ▸ rev.symm ▸ dvd_mul_right (star e) (star d))
  have en : d.norm=e.norm := by
    simpa using Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ)≤0)
      (associated_of_dvd_dvd dse sed)
  have normZ := congrArg Zsqrtd.norm hde
  rw [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,←en] at normZ
  have dn : d.norm=(z:ℤ) := (sq_eq_sq₀ (GaussianInt.norm_nonneg d) (by positivity)).mp
    (by simpa [pow_two] using normZ.symm)
  have d2 : d^2 ∣ a := cpd.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (hde ▸ dvd_mul_right d e) 2).trans scalar)
  obtain ⟨B,hab⟩ := d2
  have n := congrArg Zsqrtd.norm hab
  simp only [Zsqrtd.norm_mul,pow_two,dn,he] at n
  have bn : B.norm=(b:ℤ) := by
    have zz : (z:ℤ)*(z:ℤ)≠0 := by positivity
    exact mul_right_cancel₀ zz (by linear_combination -n)
  exact ⟨B,d,hab.trans (mul_comm _ _),bn,dn⟩

private theorem cube_of_norm {a : GaussianInt} {b : ℕ} (hc : IsCoprime a (star a))
    (hn : a.norm=(b:ℤ)^3) : ∃ B : GaussianInt, a=B^3 ∧ B.norm=b := by
  have prod : a*star a=(b:GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    push_cast
    rfl
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hc prod
  let B := d*(u:GaussianInt)^3
  have cube : a=B^3 := by
    rw [←hu]
    dsimp [B]
    rw [mul_pow]
    have e := gunit_fourth u
    calc d^3*(u:GaussianInt) = d^3*(((u:GaussianInt)^4)^2*(u:GaussianInt)) := by rw [e]; ring
         _ = d^3*((u:GaussianInt)^3)^3 := by ring
  refine ⟨B,cube,(Odd.strictMono_pow (by decide : Odd 3)).injective ?_⟩
  rw [← hn,cube]
  simp [pow_succ]

/-- The condition b ∣ z gives the stronger factorization with Gaussian exponents 3 and 2. -/
private theorem powerful_descent {b k x y : ℕ} (hb : Odd b) (hk : 0<k) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*k^2) :
    ∃ B W : GaussianInt, (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
      B.norm=b ∧ W.norm=k := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have cp : IsCoprime a (star a) :=
    quartic_coprime hc hb (he.trans (by ring : b^3*k^2=b*(b*k)^2))
  have hn : a.norm=((b^3:ℕ):ℤ)*(k:ℤ)^2 := by
    rw [quartic_norm,he]
    push_cast
    rfl
  obtain ⟨D,W,eq,dn,wn⟩ := strip_norm_square cp hk hn
  have da : D ∣ a := eq ▸ dvd_mul_right _ _
  have dc : star D ∣ star a := map_dvd (starRingEnd GaussianInt) da
  obtain ⟨B,cube,bn⟩ := cube_of_norm
    ((cp.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right dc) (by simpa using dn)
  exact ⟨B,W,eq.trans (by rw [cube]),bn,wn⟩

/-- Doubling a bit pattern preserves every residue from the first period. -/
private theorem extend_bits (p : ℕ) (seed : ℕ) (k i : ℕ) (hi : i<p*2^k)
    (hit : seed.testBit (i%p)=true) :
    (Nat.rec (motive:=fun _ => ℕ) seed (fun k w => w ||| (w <<< (p*2^k))) k).testBit i=true := by
  induction k generalizing i with
  | zero => simpa [Nat.mod_eq_of_lt (by simpa using hi : i<p)] using hit
  | succ k ih =>
    simp only [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i<p*2^k
    · exact Or.inl (ih i h hit)
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      refine ⟨by simp;omega,ih _ ?_ ?_⟩
      · have eq : p*2^(k+1)=p*2^k+p*2^k := by ring
        omega
      · have eq : (i-p*2^k)%p=i%p := by
          calc (i-p*2^k)%p = (i-p*2^k+p*2^k)%p := (Nat.add_mul_mod_self_left _ _ _).symm
               _ = i%p := by rw [Nat.sub_add_cancel (by omega)]
        rwa [eq]

/-- Pack one full row period. The bit index is width times row plus column. -/
private theorem period_bit (w : ℕ) (f : ℕ → ℕ) (n i j : ℕ) (hi : i<n) (hj : j<w)
    (h : (f i).testBit j=true) :
    (Nat.rec (motive:=fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1<<<w)-1)) <<< (w*r))) n).testBit
      (w*i+j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact Or.inl (ih lt)
    · right
      have clip : ((1<<<w)-1).testBit j=true := by
        simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega),by rw [show w*i+j-w*i=j by omega,Nat.testBit_and,h,clip];rfl⟩

private theorem sheet_bit (w p k : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i<p*2^k) (hj : j<w)
    (h : (f (i%p)).testBit j=true) :
    let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1<<<w)-1)) <<< (w*r))) p
    (Nat.rec (motive:=fun _ => ℕ) base (fun h v => v ||| (v <<< ((w*p)*2^h))) k).testBit (w*i+j)=true := by
  intro base
  have hp : 0<p := by by_contra! e; simp [show p=0 by omega] at hi
  have bound (t N : ℕ) (lt : t<N) : w*t+j<w*N := calc
    w*t+j < w*t+w := Nat.add_lt_add_left hj _
    _ = w*(t+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lt
  have eq : (w*i+j)%(w*p)=w*(i%p)+j := by
    have de : w*i+j = (w*(i%p)+j)+(w*p)*(i/p) := by
      calc w*i+j = w*(i%p+p*(i/p))+j := by rw [Nat.mod_add_div]
           _ = _ := by ring
    rw [de,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound _ _ (Nat.mod_lt _ hp))]
  apply extend_bits
  · simpa only [Nat.mul_assoc] using bound _ _ hi
  · rw [eq]; exact period_bit w f p _ j (Nat.mod_lt _ hp) hj h

/-- A row containing every column except possibly one needs a single
residue check. For any other row, check every column omitted by its mask. -/
private theorem sparse_row_covers (p row j : ℕ) (pass : ℕ → Bool) (hj : j<p) (hit : pass j=true) :
    let clip := (1<<<p)-1
    let missing := (clip-row).log2
    let entry (c : ℕ) := row.testBit c || !(pass c)
    (if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry) = true →
      row.testBit j=true := by
  intro clip missing entry ok
  by_cases eq : (row ||| (1<<<missing))=clip
  · rw [if_pos (beq_iff_eq.mpr eq)] at ok
    by_cases same : j=missing
    · subst j
      simpa only [entry,hit,Bool.not_true,Bool.or_false] using ok
    · have full : clip.testBit j=true := by
        simpa only [clip,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      have other : ((1:ℕ)<<<missing).testBit j=false := by
        simp [Nat.shiftLeft_eq,Ne.symm same]
      simpa only [←eq,Nat.testBit_or,other,Bool.or_false] using full
  · rw [if_neg (fun e => eq (beq_iff_eq.mp e))] at ok
    have t := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    simpa only [entry,hit,Bool.not_true,Bool.or_false] using t

/-- Check the two cubics modulo each prime. The rectangular certificate intersects
periodic masks in strips of 256 rows and requires each intersection to be zero. -/
theorem grid_sieve (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ))
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := (code >>> (p*i)) &&& ((1 <<< p)-1)
    let valid (g : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let (p,inv,k,v,sq,code) := g
      decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) &&
      (List.range p).all (fun z => sq.testBit (z^2%p)) &&
      (List.range p).all (fun i =>
        let row := seed code p i
        let clip := (1<<<p)-1
        let missing := (clip-row).log2
        let entry (j : ℕ) :=
          let a := res (F i (48*(j:ℤ))) p
          let b := res (G i (48*(j:ℤ))) p
          row.testBit j || !(decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b)
        if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry)
    let sheets (c : ℤ × ℤ) := gates.map (fun g =>
      let (p,inv,k,v,_,code) := g
      let wave (i : ℕ) :=
        let s := seed code p (res (48*(i:ℤ)+c.1-origin) p)
        (Nat.rec (motive:=fun _ => ℕ) s (fun h t => t ||| (t <<< (p*2^h))) k) >>> res ((c.2-origin)*inv) p
      let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r t => t ||| ((wave r &&& ((1<<<width)-1)) <<< (width*r))) p
      (p,Nat.rec (motive:=fun _ => ℕ) base (fun h t => t ||| (t <<< ((width*p)*2^h))) v))
    let plane (c : ℤ × ℤ) (lo : ℕ) := (sheets c).foldl (fun bits g =>
      bits &&& (g.2 >>> (width*(lo%g.1)))) ((1 <<< (width*height))-1)
    0<height → gates.all valid=true →
    (∀ c ∈ classes, (List.range (width/height+1)).all (fun t => plane c (height*t) == 0)=true) →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2=F m n → Y^2=G m n → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False := by
  intro F G res seed valid sheets plane tall good empty m n X Y cop ex ey c cm i j hi hj me ne
  have reduced (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0<p) : res a p<p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0:ℤ)<p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ) ≡ a [ZMOD (p:ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  let lo := height*(i/height)
  let r := i%height
  have split : r+lo=i := Nat.mod_add_div _ _
  have rh : r<height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets c, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true := by
    intro g member
    obtain ⟨⟨p,inv,k,v,sq,code⟩,mem,rfl⟩ := List.mem_map.mp member
    have test := List.all_eq_true.mp good _ mem
    change (decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) && _ && _)=true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨pp,cover,vcover,inverse⟩,quadratic⟩,table⟩ := test
    have hp : 0<p := by omega
    let off := res ((c.2-origin)*inv) p
    let col := (j+off)%p
    have shift : (48:ℤ)*(inv:ℤ) ≡ 1 [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48*inv ≡ 1 [MOD p] from inverse.trans (Nat.mod_eq_of_lt pp).symm)
    have left : (res m p : ℤ) ≡ m [ZMOD (p:ℤ)] := congr _ hp
    have right : 48*(col:ℤ) ≡ n [ZMOD (p:ℤ)] := by
      have base : (col:ℤ) ≡ (j:ℤ)+(off:ℤ) [ZMOD (p:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have s := (congr ((c.2-origin)*inv) hp).mul_left 48
      have t := shift.mul_left (c.2-origin)
      have o : (48:ℤ)*off ≡ c.2-origin [ZMOD (p:ℤ)] := by
        calc (48:ℤ)*off ≡ 48*((c.2-origin)*inv) [ZMOD (p:ℤ)] := s
             _ = (c.2-origin)*(48*inv) := by ring
             _ ≡ (c.2-origin)*1 [ZMOD (p:ℤ)] := t
             _ = c.2-origin := by ring
      calc (48:ℤ)*col ≡ 48*((j:ℤ)+off) [ZMOD (p:ℤ)] := base.mul_left 48
           _ = 48*(j:ℤ)+48*off := by ring
           _ ≡ 48*(j:ℤ)+(c.2-origin) [ZMOD (p:ℤ)] := o.add_left _
           _ = n := by rw [ne];ring
    have u := (left.pow 3).sub (((left.mul (right.pow 2)).mul_left 3))
    have vcong := (((left.pow 2).mul right).mul_left 3).sub (right.pow 3)
    have f : F (res m p) (48*(col:ℤ)) ≡ F m n [ZMOD (p:ℤ)] := by
      dsimp only [F]; convert (u.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have g' : G (res m p) (48*(col:ℤ)) ≡ G m n [ZMOD (p:ℤ)] := by
      dsimp only [G]; convert (u.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z^2 [ZMOD (p:ℤ)]) : sq.testBit (res a p)=true := by
      have h := List.all_eq_true.mp quadratic (res Z p) (List.mem_range.mpr (small Z hp))
      have eq : (res Z p)^2%p=res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod,Nat.cast_pow,reduced a hp] using w
      simpa only [eq] using h
    rw [←ex] at f
    rw [←ey] at g'
    have nonzero : res (F (res m p) (48*(col:ℤ))) p≠0 ∨
        res (G (res m p) (48*(col:ℤ))) p≠0 := by
      by_contra! h
      have div {a Z : ℤ} (hz : res a p=0) (e : a ≡ Z^2 [ZMOD (p:ℤ)]) : p∣Z.natAbs^2 := by
        have z : a%(p:ℤ)=0 := by rw [←reduced a hp,hz];rfl
        have d : (p:ℤ) ∣ Z^2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z^2%(p:ℤ)=a%(p:ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 f) (div h.2 g')) ((cop.pow_left 2).pow_right 2)
    let pass (j : ℕ) :=
      let a := res (F (res m p) (48*(j:ℤ))) p
      let b := res (G (res m p) (48*(j:ℤ))) p
      decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b
    have actual : pass col=true := by
      simp only [pass,nonzero,decide_true,sqhit X f,sqhit Y g',Bool.true_and]
    have cell := sparse_row_covers p (seed code p (res m p)) col pass (Nat.mod_lt _ hp) actual
      (List.all_eq_true.mp table _ (List.mem_range.mpr (small m hp)))
    let wave (t : ℕ) := (Nat.rec (motive:=fun _ => ℕ) (seed code p (res (48*(t:ℤ)+c.1-origin) p))
      (fun h w => w ||| (w <<< (p*2^h))) k) >>> off
    have index : (lo%p+r)%p=i%p := by rw [Nat.mod_add_mod, Nat.add_comm lo r,split]
    have hitrow : (wave ((lo%p+r)%p)).testBit j=true := by
      have cong : (48:ℤ)*(i%p:ℕ)+c.1-origin ≡ m [ZMOD (p:ℤ)] := by
        rw [me]
        exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).mul_left 48).add_right c.1).sub_right _
      have same : res (48*(i%p:ℕ)+c.1-origin) p=res m p := congrArg Int.toNat cong
      dsimp only [wave]
      rw [index,same,Nat.testBit_shiftRight]
      apply extend_bits
      · have := small ((c.2-origin)*inv) hp
        dsimp only [off];omega
      · simpa only [col,Nat.add_comm] using cell
    have lim : lo%p+r < p*2^v := by have := Nat.mod_lt lo hp;omega
    have b := sheet_bit width p v wave (lo%p+r) j lim hj hitrow
    rw [Nat.testBit_shiftRight,show width*(lo%p)+(width*r+j)=width*(lo%p+r)+j by ring]
    exact b
  have all (gs : List (ℕ × ℕ)) (v : ℕ) (hv : v.testBit (width*r+j)=true)
      (h : ∀ g ∈ gs, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true) :
      (gs.foldl (fun bits g => bits &&& (g.2 >>> (width*(lo%g.1)))) v).testBit (width*r+j)=true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      apply ih
      · simp only [Nat.testBit_and,hv,h _ List.mem_cons_self,Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have pos : width*r+j<width*height := calc
    width*r+j < width*r+width := Nat.add_lt_add_left hj _
    _ = width*(r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rh
  have alive : (plane c lo).testBit (width*r+j)=true := all _ _
    (by simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true pos) hit
  have cleared := List.all_eq_true.mp (empty c cm) (i/height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  rw [beq_iff_eq.mp cleared] at alive
  simp at alive

/-- Each coordinate is smaller in magnitude than a strict bound for the Euclidean norm. -/
private theorem signed_coordinate {u v h : ℤ} (hp : 0<h) (small : u^2+v^2<h^2) :
    -h<u ∧ u<h := by
  constructor
  · by_contra! he
    nlinarith [sq_nonneg v,mul_nonneg (show 0≤ -u-h by omega) (show 0≤ -u+h by omega)]
  · by_contra! he
    nlinarith [sq_nonneg v,mul_nonneg (show 0≤u-h by omega) (show 0≤u+h by omega)]

/-- A common divisor of the coordinates of W would divide the two square
coordinates of B³W². This also removes the axial representations at k=17². -/
private theorem multiplier_primitive {e f u v : ℤ} {x y : ℕ} (hc : x.Coprime y)
    (xx : (x:ℤ)^2=(e^2-f^2)*u-(2*e*f)*v) (yy : (y:ℤ)^2=(2*e*f)*u+(e^2-f^2)*v) :
    e.natAbs.Coprime f.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp de df
  obtain ⟨a,ea⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr de)
  obtain ⟨c,fc⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr df)
  have dx : (p:ℤ) ∣ (x:ℤ)^2 :=
    ⟨(p:ℤ)*((a^2-c^2)*u-2*a*c*v),by rw [xx,ea,fc];ring⟩
  have dy : (p:ℤ) ∣ (y:ℤ)^2 :=
    ⟨(p:ℤ)*(2*a*c*u+(a^2-c^2)*v),by rw [yy,ea,fc];ring⟩
  have x2 : p∣x^2 := by exact_mod_cast dx
  have y2 : p∣y^2 := by exact_mod_cast dy
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow x2) (hp.dvd_of_dvd_pow y2)) hc

/-- The four sign and conjugation choices for W² give one chart, after
rotating B and, when needed, interchanging x and y. -/
private theorem fixed_cubic_chart (k h : ℕ) (A D : ℤ) (pos : 0<k) (hp : 0<h)
    (bound : (k:ℤ)<(h:ℤ)^2)
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      (e^2-f^2,2*e*f) ∈ [(-A,D),(A,-D),(-A,-D),(A,D)])
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) ∧
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := powerful_descent odd pos hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=(k:ℤ) := by simpa [Zsqrtd.norm,pow_two] using wn
  have boundE := signed_coordinate (by exact_mod_cast hp) (qr ▸ bound)
  have boundF := signed_coordinate (u:=f) (v:=e) (h:=(h:ℤ)) (by exact_mod_cast hp) (by rw [add_comm,qr]; exact bound)
  let i : Fin (2*h+1) := ⟨(e+h).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(f+h).toNat,by omega⟩
  have ei : (i.val:ℤ)-h=e := by dsimp [i];omega
  have fj : (j.val:ℤ)-h=f := by dsimp [j];omega
  have choices := forms i j
  dsimp only at choices
  rw [ei,fj] at choices
  have candidates := choices qr (multiplier_primitive hc xx yy)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at candidates
  rcases candidates with ⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩ <;> rw [er,fr] at xx yy
  · exact ⟨m,n,x,y,norm,by simpa using hc,xx,by linear_combination yy⟩
  · exact ⟨-m,-n,x,y,by linear_combination norm,by simpa using hc,
      by linear_combination xx,by linear_combination yy⟩
  · exact ⟨-n,-m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩
  · exact ⟨n,m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩

/-- The separate square tests modulo 16 and 9 give the chart classes modulo 48. -/
theorem cubic_classes (A D : ℤ) (c16 c3 classes : List (ℤ × ℤ)) :
    let point (p : ℕ) (a c : ZMod p) : Prop :=
      (∃ X : ZMod p, X^2=(-A:ZMod p)*(a^3-3*a*c^2)-(D:ZMod p)*(3*a^2*c-c^3)) ∧
      (∃ Y : ZMod p, Y^2=(D:ZMod p)*(a^3-3*a*c^2)-(A:ZMod p)*(3*a^2*c-c^3))
    (∀ a c : ZMod 16, point 16 a c → (a^2+c^2).val%2=1 → ((a.val:ℤ),(c.val:ℤ)) ∈ c16) →
    (∀ a c : ZMod 9, point 9 a c → (a^2+c^2).val%3≠0 → ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ c3) →
    (∀ a c : Fin 48, ((a.val:ℤ)%16,(c.val:ℤ)%16) ∈ c16 → ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ c3 →
      ((a.val:ℤ),(c.val:ℤ)) ∈ classes) →
    ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes := by
  intro point t16 t9 crt b m n X Y odd d3 bn ex ey
  have P (p : ℕ) : point p m n := by
    refine ⟨⟨(X:ZMod p),?_⟩,⟨(Y:ZMod p),?_⟩⟩
    · simpa using congrArg (fun z : ℤ => (z:ZMod p)) ex
    · simpa using congrArg (fun z : ℤ => (z:ZMod p)) ey
  have hn (p : ℕ) : (m:ZMod p)^2+(n:ZMod p)^2=(b:ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z:ZMod p)) bn
  have h16 := t16 _ _ (P 16)
  have h9 := t9 _ _ (P 9)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast,Nat.cast_ofNat] at h16 h9
  have r16 := h16 (by omega)
  have r3 := h9 (by omega)
  have lift (t : ℤ) : ((t%48).toNat:ℤ)=t%48 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have take (t : ℤ) : (t%48).toNat<48 := by have := lift t;omega
  have t := crt ⟨_,take m⟩ ⟨_,take n⟩
  simp only [lift] at t
  apply t
  · simpa only [Int.emod_emod_of_dvd _ (by decide : (16:ℤ)∣48)] using r16
  · simpa only [Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣48),
      Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣9)] using r3

/-- An empty signed Gaussian grid excludes the entire stated norm range. -/
theorem exclude_fixed_cofactor (k B h width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<k ∧ 0<h ∧ (k:ℤ)<(h:ℤ)^2 ∧ 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧
      2*(origin:ℤ)=48*(width:ℤ))
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      (e^2-f^2,2*e*f) ∈ [(-A,D),(A,-D),(-A,-D),(A,D)])
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    {b x y : ℕ} (bound : b≤B) (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2) : False := by
  obtain ⟨kp,hp,kh,op,bo,omod,wide⟩ := dims
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev|od
    · have d := even_iff_two_dvd.mp ev
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b%3≠0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3≠0)
    exact (by decide : 3%8≠1) (prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨m,n,X,Y,bn,xy,ex,ey⟩ := fixed_cubic_chart k h A D kp hp kh forms odd cop he
  have cs := residues (Nat.odd_iff.mp odd) unit bn ex ey
  have bb : (b:ℤ)<(origin:ℤ)^2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin:ℤ)<v ∧ v<(origin:ℤ)) :
      ∃ i : ℕ, i<width ∧ v=48*(i:ℤ)+v%48-origin := by
    let i := ((v+origin)/48).toNat
    have vi : (i:ℤ)=(v+origin)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (signed_coordinate (by exact_mod_cast op) (bn ▸ bb))
  obtain ⟨j,hj,nj⟩ := index n (signed_coordinate (v:=m) (h:=(origin:ℤ)) (by exact_mod_cast op)
    (by rw [add_comm,bn];exact bb))
  exact grid m n X Y xy ex ey (m%48,n%48) cs i j hi hj mi nj

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-313 range using W=13+12i. -/
theorem no_cofactor_313 {b x y : ℕ} (bound : b≤31589416896) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*313^2) : False := by
  let classes : List (ℤ × ℤ) := [(1,8),(1,20),(25,8),(25,20),(28,23),(28,47),(40,23),(40,47)]
  refine exclude_fixed_cofactor 313 31589416896 18 7406 177744 (-25) 312 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-25) 312 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,11,6,0x17,0x16b3017804080),
      (11,3,10,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,10,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,9,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,9,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,8,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,8,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,8,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,8,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,8,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,8,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x4c08407014220145c42113114402843004226680020044e001281140402000022458848605450851a44842882b0200000d1520490740814119606a004400d026024241606006049b488330025da0098314004508443580000a51c08010bae0520b10272022035808c0140a00329086040100034019500d00408100324900e18509470a02800d209084092020421060448224809040861940200811003080341802809100d807e022194407814128690528218280114200187600040408011c221a00012285004002821210354040031882814040883c0c048347c0800f26801094c00493a94a522100c0036040a9da99064004930102b1540a448040110b2280212c5058002006004553840a0814148a40332308d382084808278a0d3001a512652a8201611420208101a0800668300e024a0f4114a040a31f02106310462411803b088e008226023c440010100028d00880e01980601921318b6108480004c04144a40820080a242232104c001b1921902000274301088228a83270018506048100001ca1a0934208823488232890042123530393610c100022961ba00180c0234102a200208400b550bb800000000000000),
      (67,7,7,3,0x359c281ba27ebc653,0x9a06095c81b840a01028084200c804a02103000410801680a861001907c2c4c8910140800011480023e184640a705434c00a47004040c800a008403802468141080201f0e0820088d0193212425d104134701446818b01000010090402500000831206844c0105d0008100a400ce2b08c456e040001488099e41c0844324138842d42004a8cca0448660c5b209840001d0304204240415201e00baa3914040000416104222230090c60006488a61b60888da001881c963120d20280a6596a4048235040c1800df8610905a28a00a58948192832d00d40886a28081007908180808029040111082000068c54600027520a8499a0002221a21828004300340031d020008000c0481138c0800400250f0841838a24681120840b00002864396c09886054108125933502847350200187d0706008406b10044a809203401100010140403444ade360098858074a40124d400031d90012000940100c4214c1000904602008a00093068001981020020910421020120814425000450100421009012c284120321153a423861000022470014304028082860a4007681d5898030480a0010814004581040802542200192ca80a0041000160090001880015091b94106980203864109d044029278122708a5140d514cc101810aa8080004009320002082101222091c057021858282038852003814ed008ba842818890008a2140018002200488b1b49789084018860004c2810c1202c2100b3982a41519840250a8e504a3050846002080801359c281ba27ebc652)]
    apply grid_sieve (-25) 312 7406 177744 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- A fourth-power sum has only thirteen residue classes modulo 17.
With 17 not dividing k, this retains thirteen of the seventeen norm residues. -/
theorem sum_residues_mod_seventeen {b k x y : ℕ} (eqn : x^4 + y^4 = b^3*k^2) :
    (b^3*k^2)%17 ∈ [0,1,2,3,4,5,8,9,12,13,14,15,16] := by
  have tab : ∀ i j : ZMod 17, (i^4 + j^4).val ∈ [0,1,2,3,4,5,8,9,12,13,14,15,16] := by
    decide +kernel
  have cast : (x : ZMod 17)^4 + (y : ZMod 17)^4 = ((b^3*k^2 : ℕ) : ZMod 17) := by
    simpa using congrArg (fun n : ℕ => (n : ZMod 17)) eqn
  have result := tab x y
  rwa [cast,ZMod.val_natCast] at result

/-- This conditional test combines with the four tests in the parent
reduction to retain 4914 residue classes for b modulo 512720. -/
theorem norm_count_mod_seventeen (k : ℕ) (unit : k%17 ≠ 0) :
    ((List.range 17).filter (fun i => decide ((i^3*(k%17)^2)%17 ∈
      [0,1,2,3,4,5,8,9,12,13,14,15,16]))).length = 13 := by
  have tab : ∀ j : Fin 17, j.val ≠ 0 → ((List.range 17).filter (fun i =>
      decide ((i^3*j.val^2)%17 ∈ [0,1,2,3,4,5,8,9,12,13,14,15,16]))).length = 13 := by
    decide +kernel
  exact tab ⟨k%17,Nat.mod_lt _ (by decide)⟩ unit

/-- Any remaining candidate has cofactor at least 337. The uppermost part of
the norm range belongs to that cofactor alone. -/
theorem parameter_bounds_after_313 {b z x y : ℕ} (bhi : b ≤ 1456256357804)
    (hx : 0 < x) (hy : 0 < y) (cop : x.Coprime y) (hz : b ∣ z)
    (eqn : x^4 + y^4 = b*z^2) (cut : b*z^2 < 3088257489493360278725196965477359217) :
    ∃ k, z = b*k ∧ 337 ≤ k ∧ b ≤ 30071232849 ∧ (29155558369 < b → k = 337) := by
  obtain ⟨k, hk, _, _, bound, _, next, later⟩ :=
    OMA.R_mo_191889_R1_H3_R1.parameter_bounds_after_small_cofactors bhi hx hy cop hz eqn cut
  have ne : k ≠ 313 := by
    rintro rfl
    apply no_cofactor_313 (bound.trans (by decide)) cop
    calc
      x^4 + y^4 = b*z^2 := eqn
      _ = b^3*313^2 := by rw [hk]; ring
  obtain ⟨lower, upper⟩ := next ne
  refine ⟨k, hk, lower, upper, ?_⟩
  intro high
  by_contra different
  exact (Nat.not_lt_of_ge (later ne different)) high

end OMA.Cofactor313

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1.H1 := by
  intro b x y _ upper _ _ _ _ _ _ _ cop equation _
  exact OMA.Cofactor313.no_cofactor_313 (upper.trans (by decide)) cop equation
