import OMAReductions.R_mo_191889_R1_H3_R1
import Mathlib

/-!
# Cofactor 313 in the powerful fourth-power census

The primitive Gaussian multiplier of norm 313 is represented by 13 + 12i.
Its square is 25 + 312i. A signed cubic chart reduces the size-limited
equation to eight congruence classes of parameter pairs modulo 48. Sixteen
prime tests exclude all 439,857,152 pairs in the enclosing rectangles.

The Gaussian factorization and the periodic table checker are the lemmas of
the parent reduction. For cofactors from 337 through 697, additional certificates exclude every admissible value. At 697 two primitive Gaussian multipliers contribute separate charts. Twelve further certificates exhaust the admissible cofactors through 1049. For moduli 337, 449, 641 and 881 the sieve computes each row directly from its single missing residue. All other gates use their packed tables.

The final theorem uses only the upper bound on b, the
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
theorem grid_sieve_with_rows (decode : ℕ → ℕ → ℕ → ℕ) (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ))
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := decode code p i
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

/-- A packed table supplies the residue rows for the original sieve interface. -/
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
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False :=
  grid_sieve_with_rows (fun code p i : ℕ => (code >>> (p*i)) &&& ((1 <<< p)-1)) realNeg cross width origin height classes gates

/-- A short code c < p omits the single residue j = c*i modulo p on row i.
All other codes store the full table. The sieve checks every allowed square residue. -/
private def linearOrPackedRow (code p i : ℕ) : ℕ :=
  if code < p then ((1 <<< p)-1) - (1 <<< ((code*i)%p)) else (code >>> (p*i)) &&& ((1 <<< p)-1)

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
private theorem fixed_cubic_charts (k h : ℕ) (charts : List (ℤ × ℤ)) (pos : 0<k) (hp : 0<h)
    (bound : (k:ℤ)<(h:ℤ)^2)
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      ∃ c ∈ charts, (e^2-f^2,2*e*f) ∈ [(-c.1,c.2),(c.1,-c.2),(-c.1,-c.2),(c.1,c.2)])
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ c ∈ charts, ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-c.1)*(m^3-3*m*n^2)-c.2*(3*m^2*n-n^3) ∧
      Y^2=c.2*(m^3-3*m*n^2)-c.1*(3*m^2*n-n^3) := by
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
  obtain ⟨⟨A,D⟩,mem,candidates⟩ := choices qr (multiplier_primitive hc xx yy)
  refine ⟨(A,D),mem,?_⟩
  dsimp only at candidates ⊢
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

/-- A congruence certificate covers a bounded signed chart. -/
private theorem no_point_in_box (B width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧ 2*(origin:ℤ)=48*(width:ℤ))
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    {b : ℕ} {m n X Y : ℤ} (bound : b≤B) (odd : Odd b) (unit : b%3≠0)
    (bn : m^2+n^2=(b:ℤ)) (xy : X.natAbs.Coprime Y.natAbs)
    (ex : X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3))
    (ey : Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3)) : False := by
  obtain ⟨op,bo,omod,wide⟩ := dims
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

/-- Every primitive representation of k must land in one of the listed charts.
This also applies when k is a product with several Gaussian factorizations. -/
private theorem exclude_chart_cover (k h : ℕ) (charts : List (ℤ × ℤ))
    (kp : 0<k) (hp : 0<h) (kh : (k:ℤ)<(h:ℤ)^2)
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs → ∃ c ∈ charts,
      (e^2-f^2,2*e*f) ∈ [(-c.1,c.2),(c.1,-c.2),(-c.1,-c.2),(c.1,c.2)])
    {b x y : ℕ} (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2)
    (ban : ∀ c ∈ charts, ∀ m n X Y : ℤ, Odd b → b%3≠0 → m^2+n^2=(b:ℤ) →
      X.natAbs.Coprime Y.natAbs → X^2=(-c.1)*(m^3-3*m*n^2)-c.2*(3*m^2*n-n^3) →
      Y^2=c.2*(m^3-3*m*n^2)-c.1*(3*m^2*n-n^3) → False) : False := by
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
  obtain ⟨c,mem,m,n,X,Y,bn,xy,ex,ey⟩ := fixed_cubic_charts k h charts kp hp kh forms odd cop he
  exact ban c mem m n X Y odd unit bn xy ex ey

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
  refine exclude_chart_cover k h [(A,D)] kp hp kh ?_ cop he ?_
  · intro i j
    dsimp only
    intro norm prim
    exact ⟨(A,D),by simp,forms i j norm prim⟩
  · intro c mem m n X Y odd unit bn xy ex ey
    simp only [List.mem_singleton] at mem
    subst c
    exact no_point_in_box B width origin A D classes ⟨op,bo,omod,wide⟩ residues grid
      bound odd unit bn xy ex ey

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

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-337 range using W=16+9i. -/
theorem no_cofactor_337 {b x y : ℕ} (bound : b≤30071232873) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*337^2) : False := by
  let classes : List (ℤ × ℤ) := [(0,17),(0,41),(7,0),(7,20),(7,32),(7,36),(12,17),(12,41),(15,20),(15,32),(16,9),(16,17),(16,33),(16,41),(28,9),(28,17),(28,33),(28,41),(31,0),(31,20),(31,32),(31,36),(39,20),(39,32)]
  refine exclude_fixed_cofactor 337 30071232873 19 7226 173424 (-175) 288 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-175) 288 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(0,2),(1,0),(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,11,6,0x17,0x88605a00c8e8),
      (11,3,10,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,10,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,9,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,8,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,8,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,8,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,8,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,8,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,8,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44),
      (337,330,5,1,0x1ef3a93e235c7ae0602cdb84ea66f514b41137868b7b4587b220b4a2bd995c876cd0181d78eb11f2573df,25),
      (79,28,7,3,0x130b409e755186fd2f37,0x4813118401011842e018904081a509036a1000a04004218546100f861040c1029a22408144112252a0c42a9000c408110a0a1080003aa40b409118020018462310824d2016007001880c41c4860618402004440988995148a1046c08503004c4c122000016066464040c0e8c024c0122c800208085e449344080024809344a808084200209689214048f0342405101118ca504040800bd08200b404a00f1c40c02d0040208a00e88b02024a088909830224496108091840005a1c02100183c58284093020518c006020314c4886060080008013c003e34381420424600608428d304300412502001240cfa48081502a018030058120e5061053092884822200430301400a81c4844e2022a2060920488000c206b8cc400a61810108602850085b02c32089109000901cff308000086018100006288004d7300402e8038250030004407245c81501200702204512a203100a8402c40280512d220658024a0069046024844b210231486011840409841140108e200e90142010040023010c7b94c8021080021c2855211488400481039008213a43249c8780820340a040a0501021509241004a140b0604002aa02c802a105d8001144023a0062aa222224081224389680081680110000ac00188d1523228218012c3ba20c2000209088800c866405203182811108a44482016a088411048690408a0820d2401c2102130700410c42c400e220d14460068a80280d2009182a024442030bd20090801bd0002110640400142843040a32e00e0606019500828034c0d05090200a4416214880001409e28108044b5a00206091c520845005248102400c0c50712421848001705f5505a0408000000e02a05550020437108a8294044840022a305000980b249252248000c80d48041b82080da820039088380401c0405c01431108098482221700068002d82033006181029c010220444890822cd212031c0010500200fc02740a3491480a04124c20098a600802014042188e181a450481a00c05091061200010e141604c00e0eb4210012b30800188424400c0420cd004998a088081280ab2a0882c25006cf4bf618aae7902d0c8)]
    apply grid_sieve_with_rows linearOrPackedRow (-175) 288 7226 173424 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-353 range using W=17+8i. -/
theorem no_cofactor_353 {b x y : ℕ} (bound : b≤29155558436) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*353^2) : False := by
  let classes : List (ℤ × ℤ) := [(0,23),(0,47),(9,32),(9,44),(17,0),(17,12),(17,32),(17,44),(20,15),(20,23),(20,39),(20,47),(32,15),(32,23),(32,39),(32,47),(33,32),(33,44),(36,23),(36,47),(41,0),(41,12),(41,32),(41,44)]
  refine exclude_fixed_cofactor 353 29155558436 19 7116 170784 (-225) 272 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-225) 272 [(0,7),(0,15),(1,0),(1,12),(4,7),(4,15),(9,0),(9,12)] [(0,2),(2,0),(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,10,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,10,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,9,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,9,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,8,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,8,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,8,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,8,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,8,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0xc8010a1840204a189145490a0300283462009100a300419005280a0200c808440ca80604121a227018011460d04604a04a202006b100c1c0900a120008b142c488081058a20048207a2d0526004004791906080730100019428329162881900402d078824823208212120314140440120000d1c01a28120030018b40582cc0161891a0080a42089480310014c140c0200108a446310404206810428cd044000044440500d10008b434d5682099a300050200a3400228c1a0000208a6116184048808a00043a022101402c0580851020241026102602870000536a230a0840d780914c2081411030bd004308a510124e14084c87200842015830d2b61f0000400700002484c800680c110a020fa43100114222c21301a84128808ea440d1083181c226a12114202118144848202882490210a6470201d201c800121c45332ba0020103601a044180058188310120b48024d2000000b5260604500f0000015aa8029a03402101a04008c84314816005130aec11008010d80102a49618040819824002848d0116022e240b4018080198c111039010c85320042ac8b41181308c60108000614a08c40140404ed1800000000000000)]
    apply grid_sieve (-225) 272 7116 170784 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-401 range using W=20+1i. -/
theorem no_cofactor_401 {b x y : ℕ} (bound : b≤26779856942) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*401^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,1),(4,25),(7,28),(7,40),(31,28),(31,40),(40,1),(40,25)]
  refine exclude_fixed_cofactor 401 26779856942 21 6820 163680 (-399) 40 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-399) 40 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,10,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,10,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,9,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,8,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,8,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,8,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,8,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,8,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x209035000b10840ea4180c35040106c28c002810101020010a80c1e41000c182420050a8200258328044c21a00100a0f8018114001dd05052018844824040c300640a802a5209c0a84063608e00a88200459e110000521000524240b04021839446ca65080021044202c6081202020a14408280c4440412002041032a31489410a0416a20121e40a4002408002020b10840619104480125d004100010280b11093104409089b2406110800020c812e1a542848882841201234418040020e6000060212138044884440082800302cc8501c40086010928a86080118b28010704c145010912088a684024091b1ec00b0481043102428011d2841884000012108770510c43201648001020200540c00d1c8d2091a0800e208a6004310ccc002a4cb4b04c4a008014080120a10402c1285064062848740231081b5150822001b4049d811402016206400a10000a82c801020a0084b0ce1480792420000903180151500404810c8852214000b80c05003204c300464030aa002c00810b601001a2ac0200034046014d81c5238620306001420050210667c0c901a4810a811800311c0212c80400002443c42721225d49de7c1846d44),
      (61,14,7,3,0x1713e6940a59f23b,0x8080204824915380000402240019008a040847040348880420b021063a01900f010602588808000014814080040b00050000002002d02b002000008002002ac192840880a80090008800100888002800022000c7202487000a004a80302cac021081180853701012201447800890a49010882203808841102690000620040090801880400002180001cd4684510202020240021801055ec00090200000000619129c01004898411100004c00804400410108082090000238308840002c84a0806002008042008002c02818608ae20c4800000002022110109000000121200004400601800800c0300110000242400000048404422020000000091833a8830c0a01a0000021008020030086909a000108860e0000048208084041001100801900004c410c8900401ca40c3000000002048201bd50400c2001202020204510b15940000c200001008c0084801002300024b204410880e02208840492848800f1140224040765080c4084201a9a0600a900280070920261800220000a0008880400088004800e808810a4c1aa000000800002006a05a0020000005000681000814094000048088d2030407804c02e30420682100889601071081028004c001220100004e544920902008088ec196bf5a60dc4)]
    apply grid_sieve (-399) 40 6820 163680 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-409 range using W=20+3i. -/
theorem no_cofactor_409 {b x y : ℕ} (bound : b≤26429500932) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*409^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,17),(4,41),(7,8),(7,44),(31,8),(31,44),(40,17),(40,41)]
  refine exclude_fixed_cofactor 409 26429500932 21 6774 162576 (-391) 120 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-391) 120 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,10,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,10,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,9,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,9,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,8,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,8,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,8,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,8,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,8,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,8,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,8,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1091209e0830180c000a406a508a803500b25481108091800630810cc9a21d291c28001068600800a618422882d08100088289d584a4286040000c80d4618a0100289c822491803208010c090502a8001c0095a9018048284a17680800030019290049111041410092164511a281012209b042a82440a2421221460ee005810602628098005658120000c20d9608011ba92010920a2c108079051144056b100360112d04000f081008d03000642080f008900404b8ac01a427c0004182b2802389003470c00c8c901439072202160611030518849a4242a00988008044e0121063002012461000c1803218a1020a4000479510004800b81402202c582018c459304018802039c12182a2003b00104009c8a04104340a013012501049048680400830800c500c920e485885011340058a01c10800c4020d2844010441204c04150e2a001000222a1808c0194c686e40070041203d0c488080600a0480a03801430538a409f0124411500c146a2040402091409e0d28280250100001019325521119041c4202111c412844a50041480500098c480220885a12c1080248000d504a041290481474383000062200000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x3060410480000c40088804c0168032000b0000c8d00141001c4002284420040002185800244212088068022422244252046008802100800000072916990400000068d5004110083331048200310015082450a00011001000312504460043004d02020002800501840c810004242018250002887008121000014400c04009482d300021198420220230008101202884a0810350a0002880020408c009806100c4802190280000b0200080000669005ba08042041208968042440005044203000600101b41201c1904144000090500408040021c0078c026042076420002113813032002200002200260640e4420002137021032018f001c20010081005048000114104c1c02416c040030006021105000112100b4882410210082ed004b30000080020680000a04c20091804300c801881020008a000285604082908a024040800620220210cc4200065a09480101801140000424080708a000520c02121000409810c05000a00020205900610031105246000400440002851208540046002090466608044100558b000000104cb44a700000008042008803102521122212200b0088242112000d0c20001002110a20011c0041400589800068002600b40190088801180000904103060000000000000000)]
    apply grid_sieve (-391) 120 6774 162576 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-433 range using W=17+12i. -/
theorem no_cofactor_433 {b x y : ℕ} (bound : b≤25443639690) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*433^2) : False := by
  let classes : List (ℤ × ℤ) := [(1,8),(1,20),(25,8),(25,20),(28,23),(28,47),(40,23),(40,47)]
  refine exclude_fixed_cofactor 433 25443639690 21 6648 159552 (-145) 408 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-145) 408 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,10,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,10,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,9,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,9,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,8,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,8,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,8,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,8,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,8,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,7,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x41082050a005002000a862c028bec4040031c0030400003068401000818414500400110208a0a40865b2298228088620210080094e0a22228a604846c0097000000012a1485e07940010c0f912215006c2100020089000cc9058c280d6b40182990a0109141d8a0440421042041080008a0c0001b20084001802401c400230a0a46a8946800800822104204ca090000210148202c20408020420084824228804040010ce026481c8ca028705624c014388000702a000120c0010080008114a3014086ca40000000903408804090001806012001812001438b2c001064f0980a2e4032524c16a185049314a4000a440162d9a2380c66ac4402053948282c0000021800010001901908888438b0554223409dc41c24001d3017510041320ee410090090545c08cbd5104000014501018201e91580a8a80c2404e08d4990cc801b606a409130040508404200c42c0404010d000105804a0984c28e600005a240220020890080130310010185e33282c0a0100b004d001402000d4040c587344051501420028100010018c43903638c142daacc4880002c96b243304168201100062040108901f61a702b0088005d49de7c1846d44)]
    apply grid_sieve (-145) 408 6648 159552 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-449 range using W=20+7i. -/
theorem no_cofactor_449 {b x y : ℕ} (bound : b≤24835539988) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*449^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,1),(4,9),(4,25),(4,33),(7,12),(7,24),(7,28),(7,40),(15,28),(15,40),(24,1),(24,25),(31,12),(31,24),(31,28),(31,40),(36,1),(36,25),(39,28),(39,40),(40,1),(40,9),(40,25),(40,33)]
  refine exclude_fixed_cofactor 449 24835539988 22 6568 157632 (-351) 280 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-351) 280 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(0,1),(1,0),(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,10,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,9,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,8,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,8,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,8,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,8,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,8,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,7,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x120201400690224cf81012831004191c2800200a03419100304c2c0250237010222004080b40a4d310005c80c0160804f00501810017511842a083001246418200584448aa42118808d070602288e40240402313040412b002424705a3042102100402458cb0252504d084001082438e07400800a804251010840108382d4c90a880402d10000ad09010ac101121118000e023821042116cc80200481021a7120022084246689041611088280098106b4449804a9008121104461a0302006090c020011d88054054c00003211840ca8120c01943001160044280a98f08118324800388281a880868000c270d84d102158124038302404112019b84010016989604201c020aa40902100a604424800520bd0a01a089067000e006290c44484b02c0a14c3206901010210f210410800c74200229505221529019159880200135c600c1900281410a0042251002c4822320420104a83814196b2440002822c810005904268c0408102015141805c50582004b01c10234800038988d42001849a0840e002280448950451423d0601420224e1020100257c0450024c20e0568082190800608a415002601d4850446000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0xe26bc94871e50b18252504600e511a4f6a18c448abf244aced11860b7d14bc1946af2b30134bb2018c0d500c86120444242312b0b1b4280824007b520c60eed9ec2a8501709050439b28260914c82d000b30e902632ef442dc341c3418037e48dd869b6d1b059502cd3f0d65049723555287eb3c240c703dc7160054035c2da3a00689908c821a32040405a6f28717a9cc547893a0f58aca6388a40508760468a990182e449b5cf90038c8026e16382d87418c220000b9b29f9c048c1b82d09dd0104e808a0c2c4a5946c825c7762c110283681072862c54d020038312880233522453814140e51225662008a460e00205951a30a7040b60a0441a2771d209b14d291a982880b90405dc81a0ec18901cfca6ee80002218c170da0e343b20098e00479d6c913a0c04cacb103708501288e129a8d782e48f1519caf470a7b2d01090262c209884c8b002e2da1d6015001471de0718121e6bf0a55562749053587e59a054d06c5b6cb0dd893f600c161c161da117ba63304b8668005a099448320a6ce10504834050aa1bcdbb8338256f0012080a16c686a462121110243098055818c026a964066a7ab14c1e945f6830c45b9a9127ea89118c2b79ac453803105252086853c70949eb23b713e6940a59f23a),
      (449,290,4,1,0x1b7caad226739d7564a1b87b1f88ec99f093200a3a50eb285feb4307b7830b5fe8535c29714013243e64dc47e37876149abae739912d54fb7,123)]
    apply grid_sieve_with_rows linearOrPackedRow (-351) 280 6568 157632 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-457 range using W=21+4i. -/
theorem no_cofactor_457 {b x y : ℕ} (bound : b≤24544849173) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*457^2) : False := by
  let classes : List (ℤ × ℤ) := [(8,7),(8,31),(17,4),(17,40),(41,4),(41,40),(44,7),(44,31)]
  refine exclude_fixed_cofactor 457 24544849173 22 6528 156672 (-425) 168 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-425) 168 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,10,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,9,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,9,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,8,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,8,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,8,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,8,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,7,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x209035000b10840ea4180c35040106c28c002810101020010a80c1e41000c182420050a8200258328044c21a00100a0f8018114001dd05052018844824040c300640a802a5209c0a84063608e00a88200459e110000521000524240b04021839446ca65080021044202c6081202020a14408280c4440412002041032a31489410a0416a20121e40a4002408002020b10840619104480125d004100010280b11093104409089b2406110800020c812e1a542848882841201234418040020e6000060212138044884440082800302cc8501c40086010928a86080118b28010704c145010912088a684024091b1ec00b0481043102428011d2841884000012108770510c43201648001020200540c00d1c8d2091a0800e208a6004310ccc002a4cb4b04c4a008014080120a10402c1285064062848740231081b5150822001b4049d811402016206400a10000a82c801020a0084b0ce1480792420000903180151500404810c8852214000b80c05003204c300464030aa002c00810b601001a2ac0200034046014d81c5238620306001420050210667c0c901a4810a811800311c0212c80400002443c42721225d49de7c1846d44)]
    apply grid_sieve (-425) 168 6528 156672 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-521 range using W=20+11i. -/
theorem no_cofactor_521 {b x y : ℕ} (bound : b≤22491203008) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*521^2) : False := by
  let classes : List (ℤ × ℤ) := [(8,9),(8,17),(8,33),(8,41),(15,8),(15,44),(20,9),(20,17),(20,33),(20,41),(23,8),(23,12),(23,24),(23,44),(24,17),(24,41),(36,17),(36,41),(39,8),(39,44),(47,8),(47,12),(47,24),(47,44)]
  refine exclude_fixed_cofactor 521 22491203008 23 6250 150000 (-279) 440 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-279) 440 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(0,2),(2,0),(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,10,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,9,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,9,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,8,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,8,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,8,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,8,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x2201a81cb0df0122100408c00110082d0419849ad26800022466ab6850638d813846300100010280085015140459c346040560008050016401a0100a0682998f430100118190020122080088048b40000ce2864320a403410001610040406846008404214040191204ac0db002661325620e4048602a2a03512f00830101450000041157a6207454120120104ee099040115d019700048704772058885541a3842222130130001000030800000682825394080446acc60388b368d0044a0004a519241430ad064949804e8a0321e4c100069a385000903000900c0300012040220581200000004a6c205018a51020002010006090000a81c000238500648d41c280a627024c80e6100040402288482420084080204086808250108000120a6408410882002002c522ac4a0a188004700480300042009b000060a2000210408410840440a370512100a13283005ad6028634126600122008001086c01508913e06100053c0f4250a900000001d2006c4240ca28888a0e52002010808c2202883289b4c204a0a2081100040145043020010042c18000041800718004046fa28068c2a000801400a1408210422b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x1206045010a02080000400d49260012108a02004a800450430c001a18440005401208080400d2120482080446030080400c2040c4250010010010a91a48110002003885144219040311020204500185048012a000014010b41024240c8183006800024080248501201c0100141440000d0502983040011440010d08400008082125a111128400064280002150280004b0a00850c04220a102000f80110060184080007468002012200044000278889822804005822100c002040386450202040403100a08000f08111050041125000024010288207180240704282240020280132230021400142006226400a02001220a10701200c70208a04012000052441005044408780008280460101020205130e0102001804220d00100a20c888f20001100022402000b170000810c03004400f80020428221018508028690000a05420000a1300010a44442d2420808000108584001144001060ca050580001141400401c02405092008120000b0060c098121204168401400002a4009050c0051020204460104c2114508e00200044092c4a8400400400521181021801008060311008209024258010080824015000110c2c001861051000a9002028842400324958010000082028405103024000000000000000)]
    apply grid_sieve (-279) 440 6250 150000 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-569 range using W=20+13i. -/
theorem no_cofactor_569 {b x y : ℕ} (bound : b≤21207834396) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*569^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,1),(4,25),(7,28),(7,40),(31,28),(31,40),(40,1),(40,25)]
  refine exclude_fixed_cofactor 569 21207834396 24 6068 145632 (-231) 520 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-231) 520 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,10,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,9,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,8,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,8,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,8,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,8,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,8,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,8,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x8909c84784480000402690807118003102a1024b012607ccc108140085000c1808c38947036500c4058000806a8b00100da102006800aa1804c4018640980140603a0005089422610240401515003181200008493c0250e61a4200a081002682a00010a004c08d0080510372405b0008821515b02118805c2428c04c14290680410a090020500200a4641a5a64a800666118400ca208e0020b12096271600605400808100024d0098461141dc210900000423042971002848118410241a006f1b12048042ca220912101450641c10029a310020c2a292100c200470142668180028200444224403909080c0000ce080040304589009042822242854b0e9026080002110c049b22120441192111a028100010401749002441130c04211a0808002048004a04f09008ad040a10522518a9810408009040444602820450a080809020c68084410800214ca6c4538308041a048494001094000110f34400822a00e20d8c042a072094a802a04c018604048244230094141770005103003e0a01000b0864402983480082a140084830600104f0602a1000810101028006286c100415860304ae04211a00158120822b62183e7b92ba),
      (101,40,6,2,0x1391b7f0d30552a832c3fb6273,0x87092880ca00cc00e28070cd8a10038800014098070016409224008120e10822900242128e0082821184110066e80086b140f3002200c01c21052521a510c0000002018ef910287225c10052a0220000812c2e80860c0265c9c40084142132402000011240d124b48040b02830c86081048409480521c224171090000098ba020200024490000298912c12402c10861050a98202080620840c81809041a3882443418c198144401f02043441d020c0851815022c0003220640801809440008020994231a173418202c16001202002d9014df530408040a0400014b840310a05c8022d47a0813009820017100125c01208214446306c8212100300d81eb022418c0009e20081409445052406068aca58102812600040882609922881404a508a82835520182012022289010a881988000508a66d25131020981090044901c088411828c542040109012d210020006c0b1140028a7801073400416351010800600282004ad8080481874022203012860025190e50c42211c0010631984e806108018c08a8402a0040140d5401c01444828403082d84dc4e044004240118320420008280214004130215156c820c34062541c4024080a0612000493c80822945042005904205182e4205c4840a804846201c40293312a24040501000c12000e08d61008c0b5100010a8200801d2403401084801811508c9400682002141054022001d808501f30000a0e824012140900f3080820940a10d8890184252304e0003469027044604200020860a2045e001014aa8c8552011400a190602060484704880808c500d1008188b44e0104a0003218581010a401492500990002e1442423c01320c00874620148e40000c0c3b108004880088249049c904920880089000846e181804013894023170801826401e2101143a0004c805249401284041d0c2600029040391688c08045005188080890710903020304c6801440255098aa9404003d10028308200021031107204b16010390625210c0488d84281482000867804814240120b82800067c05080dc0022015041420020b00149885440c0090840160125c008020a8400045681880435883800241800405010122a4664e011c02310900a81091d0213a0c502104d00210514a20809e480002430280812011c152301618209b5454206410014200a0804210260c4012100110391d90d8086010a0911401c015581401102a010a8818c0084300b90cc6304001c4221185384c520030a00602220170c090080da90020a003000840456341001670400f28a00144681b000200425a4048401021518a0c410881c0491044840c820464525b3288500008cc08a84048a22024020c025560a0a8852901408a24c83208810003240a040d29a8b0301250511481408023c80018c12206bc0d80600424209b06311142082401d24004740020c8064082f1522009d02846010e940001028140810657d9404da00202400341a020c16742c6214c820080010480c0081302260001a20540c58818205c11610207c011140cc18c1611208e2c10480c098108030082020ca850430841a01241a448ca0000491200020202e8c80000484741221c25009481094408309860a068100969245810440000201264214108011c9d320183080ba1a4080002202a50841d2270a044fb8c0200000018452c25250421c01802200678146b0800bb3004410c420a08028a4212004a208438240801224813400700c81400008e00428dd8700a380198029808a4870801391b7f0d30552a832c3fb6272)]
    apply grid_sieve (-231) 520 6068 145632 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-577 range using W=24+1i. -/
theorem no_cofactor_577 {b x y : ℕ} (bound : b≤21011350089) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*577^2) : False := by
  let classes : List (ℤ × ℤ) := [(23,4),(23,16),(32,1),(32,25),(44,1),(44,25),(47,4),(47,16)]
  refine exclude_fixed_cofactor 577 21011350089 25 6040 144960 (-575) 48 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-575) 48 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,10,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,9,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,8,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,8,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,8,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,8,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,8,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,8,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x408082554561480005a35023468800456020e308a022041c24200f0484c8105c064984481148328800c520c812dc04a00480b20a0a400ac4849014840c216504e802304e48900009c8117032050a0500c84200540812501bc07404b428a02c02a0204a3148511002100350a0141f40200a10c4641b3014481409030a6c115422000991a82002c8940445320685a8c2045000ac0a110c2c36420203cc0704060184040800c8e031b1810218184728060510029b0884381120840808e4588182c42928e4020a4202001203a51a5910033be002210048809180cd02c80406406430224082646701240041092c381146980019d08818000c0bc0e00366a8b11022086010870408100482cd41928041620159802510127020a2d0210486b0d4100141b22802180191605900409e8210262831c404c08c20166400209244824680585112208685004c3880159641019143440841a8020086844962069100108085a242262c7000971201a08627140a00054003d2c210c2152a90000042c23958d0801c084008d190380854014c30c010a90111c0cf122808052105a40868010d10c2240a260232058a0b0002c1c6022b62183e7b92ba)]
    apply grid_sieve (-575) 48 6040 144960 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-593 range using W=23+8i. -/
theorem no_cofactor_593 {b x y : ℕ} (bound : b≤20631685335) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*593^2) : False := by
  let classes : List (ℤ × ℤ) := [(17,32),(17,44),(20,23),(20,47),(32,23),(32,47),(41,32),(41,44)]
  refine exclude_fixed_cofactor 593 20631685335 25 5986 143664 (-465) 368 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-465) 368 [(0,7),(0,15),(1,0),(1,12),(4,7),(4,15),(9,0),(9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,10,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,9,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,8,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,8,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,8,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,8,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,8,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,8,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1001042005aa85dc0030180468205430860800114b0dd120084246a607269a104411a4411940902000039434111454193800c2832040004e8602111190826000d8c90c9481040101448430842400026020a03300c03242631680800146804407001044c047888000231208c01d84474081463e0420c621807012507a08a4041020341000cd0932954100b08a10104f141a60034a019918469c10426a7081410282914e282c001003002200802216450042449808158aa0522408153b5320c800d4a52910806001be4d002129800927e060241a3e04004063105028081100014109081aa02044340002450a0083b00020204008e1043050022840032203c0a0943482912201b00fc0443288018401a0c014120810c32804010021083022411240001a412108124048070c284a38501601a008102006494302008001a00ca0118028140065209058813901101ac14a381002175c0a002284221ac000066004bb401306320b03003024da454008801a04c0482483a040a08cb030560400001a2a402a28428d224214440000448b1090c02270009408a02008600844cd00040a2e2108988a20140981080e028440000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4)]
    apply grid_sieve (-465) 368 5986 143664 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-601 range using W=24+5i. -/
theorem no_cofactor_601 {b x y : ℕ} (bound : b≤20448189116) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*601^2) : False := by
  let classes : List (ℤ × ℤ) := [(23,4),(23,16),(32,1),(32,25),(44,1),(44,25),(47,4),(47,16)]
  refine exclude_fixed_cofactor 601 20448189116 25 5960 143040 (-551) 240 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-551) 240 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,10,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,9,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,8,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,8,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,8,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,8,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x801300ea428223104321000c11482a28012610702b4049c20402004af8028a11e8300a10101c0045008912a0c46a1000c24d0420382046900007120c02e282c100258d18081020402a294116408002c8210702832d6488000241119021008256821400844a200589ae30060c80140a520322b31004003a100114a82910a0421e420821001e050a619034808000c521888909604500d04483380070c08849000a417a60105520481080502002d312c084038120208900cdc209a2042b024807044043400061386c306490007105035002214054c7840902418032860022a600001908c20658040023b100a80a230d0181003048530095201024220c414004c0835a220848cd12082c22040810d389001104208422d990040089088c0007011c10015a1202158202a64854402016880a2021080210705c703a0040054021a09a108002104868020122c6581290848e0b46084204011898202095801e0c04511c80480824552108c4046800248c830400b08800ba88c215041802c1009e00a03020526988002e4062e02044400810168801826160128113850004014068327c08094188020ca40402800d20449800000000000000),
      (71,37,7,3,0x1164729716b1d977f,0x4704081081d040020810bd80180040030060050849100042920a80010845514280014a0e024002066900004a000019026092412320485101a2580501103b88022100401099330102880c430002820e025e20841000000c22108068820852217e209020820801c3028614038601420594200555704019810081c406b3824c00002c0741828040408024a4838280100838882b094431009d0004426002503a0505160400408020a430441154040068120300944204461d010024a3c8c20214caea0600609102e0341008173a09a8068042240a40880020a42005080812a030a5c8160001188c889b0a000ea002920002452010a809414a2382a01c24040028210740a8041ad800a0022004410500286e4420b445182012a042200410c40461259206aa04284420c80d42c0c00465a8c980b00420e519221102088012b2041c80002200193830940840310116003208029008200d200078d10c31451a21019310029000208692147480800c1e059010840012183603f9200610980a002390026a72040a04011a506100084c436208002481012004de82a7102181c4021725086407414c40221c4020300405303c19011002004008240064108622001380006704c09300aa06b04491f06029342020aa8c04c25090420b504502648200005446084240682400300cd25b990488230246e00262410a3058102440014002215204900a980020811424101a0730a39462001003465140080050890f1c0b2850027a09081300228c481c9064042938882042cd034204000904c428188040314d81624434140a3236010c13610c084066a41a4a214008b804285040085b18a6605c33402c8a24818042506b4880e5820210800000000000000000)]
    apply grid_sieve (-551) 240 5960 143040 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-617 range using W=19+16i. -/
theorem no_cofactor_617 {b x y : ℕ} (bound : b≤20093136061) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*617^2) : False := by
  let classes : List (ℤ × ℤ) := [(17,32),(17,44),(20,23),(20,47),(32,23),(32,47),(41,32),(41,44)]
  refine exclude_fixed_cofactor 617 20093136061 25 5908 141792 (-105) 608 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-105) 608 [(0,7),(0,15),(1,0),(1,12),(4,7),(4,15),(9,0),(9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,10,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,9,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,8,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,8,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,8,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,8,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,7,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0xc7068001a0a3409880c8a048861161002c204b410940202891e60711012a1006186500542038131620042070021635388684000012a9508610869780054000a051c8c20b0091d2001c68c8848b4202100112c08d2442c200802b04204585130104d3500238640142c20891143402c482449208004cd008620640471828c81082f20401340d13003080289b050010561ac24108168a081c9011480335008d04029305668240102041c2100c2088111a2acd800e07a06000302217300032c51038692104004901cc4c820488184c04c040268166031202240108800fb9801134b14b8090008084a0804e2928468302344e2020420910384221b2801140c029c4303081031b180e260020404300c041c067808084d8686110a06a001440862b42c0994440522680082b1320008855106ca1812050245019b04c4610a00805f0500a1580108011142518a4080a80680a285a405c07b0149020540084260140a140981d102720001224e418802e414d08604250124246a004a0a09a02400a4076902609460022982510244324c07410264241e008487040880a218e080d440022c588158b4000250d45548202045d49de7c1846d44),
      (61,14,7,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4)]
    apply grid_sieve (-105) 608 5908 141792 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-641 range using W=25+4i. -/
theorem no_cofactor_641 {b x y : ℕ} (bound : b≤19588408310) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*641^2) : False := by
  let classes : List (ℤ × ℤ) := [(8,23),(8,47),(17,8),(17,20),(41,8),(41,20),(44,23),(44,47)]
  refine exclude_fixed_cofactor 641 19588408310 26 5832 139968 (-609) 200 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-609) 200 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,10,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,9,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,8,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,8,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,8,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,8,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,7,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x13a4210591409001040806a18c20144118092a8d408084045a053185041060a01301b14a000091026144000f2a104340108213c0404a10044010ecd05508051853002022110907088100b888182e800000f84050420854840124844004504980102883102504503400c5c88220890524a0dc082440100022c6c8441624100040242018b341a0c00202c0076a3820021740c40988ca2a001402cd010003a0c294a88112682890a0000900008404000f22b816581e60420200b4043240c4804070351402461841900381052882f22004359094080811c0888018880842580162060462090020082c1006a2023000b092043243000481028d005800c01201922210855ca596300c401014000500040405ce8a0910400224118904210180c06a0065028004c52009400004293310a13610405810818604228b8064100212004845415188010002b96018018064420110a0388289237ac0010106022001719380403084054108826428f0010b422000d102081002453210a0382600209601a61401010480072380989814840a2406450070000c0290a1088c002810602c85000120c0126561a20253840102420245d49de7c1846d44),
      (641,414,4,1,0x1b7daa9a27231e7471f9707d0ee0a995bc1beb49ec11ead852b2a002331a599a6e814f3bb768c20fb7c10c5bb773ca05d966696331001535286d5e20de4b5f60f6a6541dc2f83a7e38b9e313916556fb7,344)]
    apply grid_sieve_with_rows linearOrPackedRow (-609) 200 5832 139968 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-673 range using W=23+12i. -/
theorem no_cofactor_673 {b x y : ℕ} (bound : b≤18962450420) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*673^2) : False := by
  let classes : List (ℤ × ℤ) := [(1,8),(1,20),(25,8),(25,20),(28,23),(28,47),(40,23),(40,47)]
  refine exclude_fixed_cofactor 673 18962450420 26 5738 137712 (-385) 552 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-385) 552 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,10,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,8,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,8,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,8,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,8,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,8,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,8,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,7,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x8909c84784480000402690807118003102a1024b012607ccc108140085000c1808c38947036500c4058000806a8b00100da102006800aa1804c4018640980140603a0005089422610240401515003181200008493c0250e61a4200a081002682a00010a004c08d0080510372405b0008821515b02118805c2428c04c14290680410a090020500200a4641a5a64a800666118400ca208e0020b12096271600605400808100024d0098461141dc210900000423042971002848118410241a006f1b12048042ca220912101450641c10029a310020c2a292100c200470142668180028200444224403909080c0000ce080040304589009042822242854b0e9026080002110c049b22120441192111a028100010401749002441130c04211a0808002048004a04f09008ad040a10522518a9810408009040444602820450a080809020c68084410800214ca6c4538308041a048494001094000110f34400822a00e20d8c042a072094a802a04c018604048244230094141770005103003e0a01000b0864402983480082a140084830600104f0602a1000810101028006286c100415860304ae04211a00158120822b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x2821450008200010401189590b000000aa200008001444080c04180804102440022089000083c2444208240300108400480841818d091009c0009019080000020c3085081200064150e3000400090194c012421000803024042404248012400880024104008600001c0308050040400c0202d82000043800000f0a5800a8000244225002c4400500c4002120000014948400508142800002a84e00044c009840814050200020180e0866008048980006681005804000e0800400a04402025404193880088402081010448081200410042b00c221300020410e892290000ac0020820005d80dd0002082001a80004a248b8410200064221806a10040002408091040408a01088008e4c101120201102801000a3800100d0040b30000c8900803308300c020002050140c10c801910003908a00000a140850010949400000242009180500111a005221120000a800d285800000e1000020da020180101005008601c00003080104120008801240092101210120600801421240194c04800100063854130002008508618200000284c048001c8044858c0c1080900108400601208211121a0800048822001120410080c1018081114000800022a808000684d48c401000002080051420a3713e6940a59f23a)]
    apply grid_sieve (-385) 552 5738 137712 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- The Gaussian multiplier 21+16i gives this component of the cofactor-697 search. -/
private theorem no_chart_697_21 {b : ℕ} {m n X Y : ℤ} (bound : b≤18524620330)
    (odd : Odd b) (unit : b%3≠0) (bn : m^2+n^2=(b:ℤ)) (xy : X.natAbs.Coprime Y.natAbs)
    (ex : X^2=185*(m^3-3*m*n^2)-672*(3*m^2*n-n^3))
    (ey : Y^2=672*(m^3-3*m*n^2)+185*(3*m^2*n-n^3)) : False := by
  let classes : List (ℤ × ℤ) := [(17,16),(17,28),(20,7),(20,31),(32,7),(32,31),(41,16),(41,28)]
  refine no_point_in_box 18524620330 5672 136128 (-185) 672 classes (by decide) ?_ ?_ bound odd unit bn xy (by simpa using ex) (by simpa [sub_neg_eq_add] using ey)
  · apply cubic_classes (-185) 672 [(0,7),(0,15),(1,0),(1,12),(4,7),(4,15),(9,0),(9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,10,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,9,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,8,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,8,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,8,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,8,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,8,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,7,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000),
      (71,37,7,3,0x1164729716b1d977f,0x48c101c051088758000890c070210a89f0c000809e0212670c8a800200c0632070aa88820462721004d108805200820a4a80697411561488210c0201004e4282000e8022722002352936400094280a40c0040838948435208100bc840c80034082083324000a608e884211c008434c83010001813914031040c00442142b4c0c4008c00c3a741006420e82020000418002a8acc08820000405318c432514313c00028cc004c34306b020d820081288c2101103045048c01160006821000047d840300400ad20c003000d4404224a05252e3020090090960808a9012c928c2921528000c01000884c3c02b0c100828281c00905690110081209411c0c68168040380c0110246d1050281001c20105003403a407443f3003000214112030002341012038922022382940202006401090089300445404602808029208918d03c808b11528800604b22905500828028c42d0010a421005e601201014650086207168060080e8281081062201810821290005809a110107220282861a280820081ee8a4090002800601a80911600282990010028044512c885800e48102020308103a08922e069046001124a261c80980a60490012022618041962860800900041c41813061244050046904019104408290000444050ae2a2c06810d00570022403100d04010843a1048e60815080804120101519936253000240010e20419a2101580050c81112070a1001044d4a28d0800981022402002084441026914909800003d80402a3081020021c01432109120295101007558d0080a01130000854304129048005820002a4259041201421400619114c0402040605400e4900404012009061825580010849088840490f7ee9b8d68e94e26880)]
    apply grid_sieve (-185) 672 5672 136128 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- The Gaussian multiplier 24+11i gives this component of the cofactor-697 search. -/
private theorem no_chart_697_24 {b : ℕ} {m n X Y : ℤ} (bound : b≤18524620330)
    (odd : Odd b) (unit : b%3≠0) (bn : m^2+n^2=(b:ℤ)) (xy : X.natAbs.Coprime Y.natAbs)
    (ex : X^2=455*(m^3-3*m*n^2)-528*(3*m^2*n-n^3))
    (ey : Y^2=528*(m^3-3*m*n^2)+455*(3*m^2*n-n^3)) : False := by
  let classes : List (ℤ × ℤ) := [(23,4),(23,16),(32,1),(32,25),(44,1),(44,25),(47,4),(47,16)]
  refine no_point_in_box 18524620330 5672 136128 (-455) 528 classes (by decide) ?_ ?_ bound odd unit bn xy (by simpa using ex) (by simpa [sub_neg_eq_add] using ey)
  · apply cubic_classes (-455) 528 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,10,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,9,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,9,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,8,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,8,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,8,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,8,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,8,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,8,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,7,3,0x4351b2753df,0x640b8c400022a0281c124a40b0010100022004ac448500821063b40410449000c510001a010b1208222c0c082008544a084400910a02e28c008bb804000ca09001003818c139098412048100802281c62047482c1022006804240650104c00c0432200601918104645410c4045026b03206c0000198640040288404545682240b1054022340043a000a12930c0008841100905c3004960030314041142032000e80a0be002c142020628109512424126050b82400208144a0891002002b928b0290018528200c0054853806480a0148009411000011625bc1811180980050390923108041e6d000504802184838d08000149401630189423144508489a20121302850004616b1800470302997bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1046200a0202768e118c0210000c29100215645a08c091822207202190a771205a00c0400cc8005091a022c041524b0c02040cc1d822010021b0020218a40b0028985468042034080119000000ad54014d00016a4c0c08a01e0905a40126900000883000b031062195d0010081b00da403900024388a724810853238100c2302890904051040e11350908a1011011d4881a21062111610980d4209614041f486200228124264003406086c3e0000800e00190042100ac18694a20249c2810990a088185e8021845081af01229841023800029b51185044048204c204c05080a01602c04288910114000874044001045308b0c200014680045183402b4104cd18002810a01a200116869b466822000022220c62080840d020860a0601000845224841129006200296600b0c48d00404240060031680b0009000068e00d1404242406282808801683c412411904506522c51032008304039808000caa0a4c008008f23282c510024103d14001162858910103588060e0480509a08c094094404010d11380c008a3050108819500c08220c802940501006068c40122014600c48a2a48501801590021430804094000000000000000),
      (89,13,7,2,0x1b3c3b902a6b59502770f37,0x16015811610200c024b202845002844520862c70042210021587c540384c1180200240e42280b90040c06430097704220020801203a4c0502a0092844d0a55406440000ea8411112888c2100248090408152c010b180291506005201160a3ac801a9100404545c20403a3082801089020d0084071081aa80128c423198888104b180c04144000c200c29402159091500540353912048040424861103031420002842b8c208580706284a0100264c19c800a40288128212c5a40007410a028244100a260c5801109514ee200050516422440022206846406740100842021d11090038a0800b0005834266100b662201004822568481050a4035230110808178c0381e0507810181088480410905c6106421010c4114006009ca1802094899044088960000002c00380b0fc2b3008014c4358604b008490028022b400094d02257404060223e06c03002008a1100e8143904080008b9cc606000a0d2910a4b92000402209042700511c218161100a20c0a3181000411a8900c13604000a0b6600aaa00a20002f013809a40400c0803189859860242000d084497860208e1d1703080800044206424284010588180581f10810488510240d06000705ec8080081080552091202558007c6290400009f01388120a0a0014a43b9c00210460190800482013470d8b2108204088102084268d87164020900084c031042001cee12940028282408e407c8000104a31f000d520244825500840800809bd07000305812045089040847c0d00c08d04010a12130211000080860745c3882030f491085800212030cd0c8c60081801012c80e407a00022802aa80336828001036418048ac4100040c62818228044340c21c4500721048220100024e92844a58280030319ce880008104e140b80442880200601b03e220301017522059480016a200a004908069030d61194008066a1f8680e001a000000348881104c8948200c29c803001441184042130431d0484100908840c040f0503c0e018f4080844062560128504090b52209004022336804332160d0006800828e0048445c20210804017301310b022200112213450500023b945484400d183228041120a02841700012d1a420a408a0128009cc19320040290a30700d08218ea10a00021460604430921010090244e560150054484d42014a1802180011410180c69040888cc62118a400aac0847010805820488400a0862e01021d151010044ac009ae283440250030544a00c68401a5408104809200421888a444410ab80001130155285910a4802a050192e0240082002210774806130181004e80a21381200200c4190e0151f0d420042210071a30825110a00510a0269201802043440d40340000000000000000000000)]
    apply grid_sieve (-455) 528 5672 136128 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- For 17·41, both primitive multipliers, 21+16i and 24+11i, have empty charts. -/
theorem no_cofactor_697 {b x y : ℕ} (bound : b≤18524620330) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*697^2) : False := by
  let charts : List (ℤ × ℤ) := [(-185,672),(-455,528)]
  refine exclude_chart_cover 697 27 charts (by decide) (by decide) (by decide)
    (by decide +kernel) cop he ?_
  intro c mem m n X Y odd unit bn xy ex ey
  simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · apply no_chart_697_21 bound odd unit bn xy
    · simpa using ex
    · simpa [sub_neg_eq_add] using ey
  · apply no_chart_697_24 bound odd unit bn xy
    · simpa using ex
    · simpa [sub_neg_eq_add] using ey

private theorem census_cap {b k B K : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217)
    (le : K≤k) (cut : 3088257489493360278725196965477359217 ≤ (B+1)^3*K^2) : b≤B := by
  by_contra! h
  have lower := Nat.mul_le_mul (Nat.pow_le_pow_left (show B+1≤b by omega) 3) (Nat.pow_le_pow_left le 2)
  omega

/-- Check the small gap at the top of a cofactor's size bound against a
necessary condition P. Larger cofactors already have the sharper bound. -/
private theorem filtered_cap {b k K B S : ℕ} {P : ℕ → ℕ → Prop}
    (small : b^3*k^2<3088257489493360278725196965477359217) (le : K≤k) (hit : P b k)
    (coarse : 3088257489493360278725196965477359217≤(B+1)^3*K^2)
    (next : 3088257489493360278725196965477359217≤(S+1)^3*(K+1)^2)
    (gap : ∀ i : Fin (B-S), ¬P (S+1+i.val) K) : b≤S := by
  by_cases eq : k=K
  · subst k
    have old := census_cap small le coarse
    by_contra! h
    let i : Fin (B-S) := ⟨b-(S+1),by omega⟩
    have atB : S+1+i.val=b := by dsimp [i];omega
    exact gap i (by rw [atB];exact hit)
  · exact census_cap small (K:=K+1) (by omega) next

/-- The size cutoff covers the full verified range of all cofactors in the list. -/
theorem cofactor_exclusions_through_697 {b k x y : ℕ} (known : k ∈ [337,353,401,409,433,449,457,521,569,577,593,601,617,641,673,697])
    (cop : x.Coprime y) (eqn : x^4+y^4=b^3*k^2)
    (small : b^3*k^2<3088257489493360278725196965477359217) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_cofactor_337 (census_cap small (le_refl 337) (by decide)) cop eqn
  · exact no_cofactor_353 (census_cap small (le_refl 353) (by decide)) cop eqn
  · exact no_cofactor_401 (census_cap small (le_refl 401) (by decide)) cop eqn
  · exact no_cofactor_409 (census_cap small (le_refl 409) (by decide)) cop eqn
  · exact no_cofactor_433 (census_cap small (le_refl 433) (by decide)) cop eqn
  · exact no_cofactor_449 (census_cap small (le_refl 449) (by decide)) cop eqn
  · exact no_cofactor_457 (census_cap small (le_refl 457) (by decide)) cop eqn
  · exact no_cofactor_521 (census_cap small (le_refl 521) (by decide)) cop eqn
  · exact no_cofactor_569 (census_cap small (le_refl 569) (by decide)) cop eqn
  · exact no_cofactor_577 (census_cap small (le_refl 577) (by decide)) cop eqn
  · exact no_cofactor_593 (census_cap small (le_refl 593) (by decide)) cop eqn
  · exact no_cofactor_601 (census_cap small (le_refl 601) (by decide)) cop eqn
  · exact no_cofactor_617 (census_cap small (le_refl 617) (by decide)) cop eqn
  · exact no_cofactor_641 (census_cap small (le_refl 641) (by decide)) cop eqn
  · exact no_cofactor_673 (census_cap small (le_refl 673) (by decide)) cop eqn
  · exact no_cofactor_697 (census_cap small (le_refl 697) (by decide)) cop eqn

set_option maxRecDepth 16000 in
/-- Every remaining large-parameter candidate has cofactor at least 761.
The next thresholds localize the largest remaining norms in two fixed cofactors. -/
theorem parameter_bounds_after_697 {b z x y : ℕ} (bhi : b≤1456256357804)
    (hx : 0<x) (hy : 0<y) (cop : x.Coprime y) (hz : b∣z)
    (hsum : x^4+y^4=b*z^2) (cut : b*z^2<3088257489493360278725196965477359217) :
    ∃ k, z=b*k ∧ 761≤k ∧ b≤17470877953 ∧
      (k≠761 → 769≤k ∧ b≤17349499073) ∧ (k≠761 → k≠769 → b≤16772796801) := by
  obtain ⟨k,hk,_,kpr,bound,filters,next,_⟩ :=
    OMA.R_mo_191889_R1_H3_R1.parameter_bounds_after_small_cofactors bhi hx hy cop hz hsum cut
  have val : b*z^2=b^3*k^2 := by rw [hk];ring
  rw [val] at hsum cut
  have not313 : k≠313 := by
    rintro rfl
    exact no_cofactor_313 (bound.trans (by decide)) cop hsum
  have k337 := (next not313).1
  have tiers : k=761 ∨ k=769 ∨ 809≤k := by
    by_cases lt : k<809
    · have tab : ∀ i : Fin 809, 337≤(i:ℕ) → (∀ p ∈ (i:ℕ).primeFactors, p%8=1) →
          (i:ℕ) ∈ [337,353,401,409,433,449,457,521,569,577,593,601,617,641,673,697] ∨ (i:ℕ)=761 ∨ (i:ℕ)=769 := by decide +kernel
      rcases tab ⟨k,lt⟩ k337 kpr with h|h|h
      · exact (cofactor_exclusions_through_697 h cop hsum cut).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · omega
  let P (b k : ℕ) : Prop := b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
    (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] ∧
    (b^3*k^2)%17 ∈ [0,1,2,3,4,5,8,9,12,13,14,15,16]
  have hit : P b k := ⟨filters.1,filters.2.1,filters.2.2.1,filters.2.2.2,sum_residues_mod_seventeen hsum⟩
  have cap761 (lo : 761≤k) : b≤17470877953 := filtered_cap (P:=P) (B:=17470877955)
    cut lo hit (by decide) (by decide) (by decide +kernel)
  have cap769 (lo : 769≤k) : b≤17349499073 := filtered_cap (P:=P) (B:=17349499120)
    cut lo hit (by decide) (by decide) (by decide +kernel)
  have cap809 (lo : 809≤k) : b≤16772796801 := filtered_cap (P:=P) (B:=16772796842)
    cut lo hit (by decide) (by decide) (by decide +kernel)
  exact ⟨k,hk,by omega,cap761 (by omega),fun h => ⟨by omega,cap769 (by omega)⟩,
    fun h j => cap809 (by omega)⟩

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-761 range using W=20+19i. -/
theorem no_cofactor_761 {b x y : ℕ} (bound : b≤17470877955) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*761^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,1),(4,25),(7,28),(7,40),(31,28),(31,40),(40,1),(40,25)]
  refine exclude_fixed_cofactor 761 17470877955 28 5508 132192 (-39) 760 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-39) 760 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,8,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,8,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,8,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,7,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1046200a0202768e118c0210000c29100215645a08c091822207202190a771205a00c0400cc8005091a022c041524b0c02040cc1d822010021b0020218a40b0028985468042034080119000000ad54014d00016a4c0c08a01e0905a40126900000883000b031062195d0010081b00da403900024388a724810853238100c2302890904051040e11350908a1011011d4881a21062111610980d4209614041f486200228124264003406086c3e0000800e00190042100ac18694a20249c2810990a088185e8021845081af01229841023800029b51185044048204c204c05080a01602c04288910114000874044001045308b0c200014680045183402b4104cd18002810a01a200116869b466822000022220c62080840d020860a0601000845224841129006200296600b0c48d00404240060031680b0009000068e00d1404242406282808801683c412411904506522c51032008304039808000caa0a4c008008f23282c510024103d14001162858910103588060e0480509a08c094094404010d11380c008a3050108819500c08220c802940501006068c40122014600c48a2a48501801590021430804094000000000000000)]
    apply grid_sieve (-39) 760 5508 132192 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-769 range using W=25+12i. -/
theorem no_cofactor_769 {b x y : ℕ} (bound : b≤17349499120) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*769^2) : False := by
  let classes : List (ℤ × ℤ) := [(1,8),(1,20),(25,8),(25,20),(28,23),(28,47),(40,23),(40,47)]
  refine exclude_fixed_cofactor 769 17349499120 28 5490 131760 (-481) 600 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-481) 600 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,8,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,8,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,8,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,8,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,8,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,8,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44)]
    apply grid_sieve (-481) 600 5490 131760 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-809 range using W=28+5i. -/
theorem no_cofactor_809 {b x y : ℕ} (bound : b≤16772796842) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*809^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,1),(4,25),(7,28),(7,40),(31,28),(31,40),(40,1),(40,25)]
  refine exclude_fixed_cofactor 809 16772796842 29 5398 129552 (-759) 280 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-759) 280 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,8,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,8,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,8,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,8,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,7,3,0x4351b2753df,0x640b8c400022a0281c124a40b0010100022004ac448500821063b40410449000c510001a010b1208222c0c082008544a084400910a02e28c008bb804000ca09001003818c139098412048100802281c62047482c1022006804240650104c00c0432200601918104645410c4045026b03206c0000198640040288404545682240b1054022340043a000a12930c0008841100905c3004960030314041142032000e80a0be002c142020628109512424126050b82400208144a0891002002b928b0290018528200c0054853806480a0148009411000011625bc1811180980050390923108041e6d000504802184838d08000149401630189423144508489a20121302850004616b1800470302997bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x540e4408088010c9a6a9b900828040a00e1040100640208c8109010e0000010005611136043c0b07b8884822889221000144024c91e0b0811894964400a080320100124ae184f0114c4c6983570223010100408892300a408c0a88a041b35c3b0c921660486200400400422c3700008c22f0000018508c40120501c00048c003dbc49023010104a180418482484244220260000c610a1020100a0720820814d00003d4800209606b8a4407c4a815112c8410002b014260102c04101000052b354e04014040000a109200900018610002a38028818024001d084703bca51084b0496014f4298cb10212c1a8446a62c6ca0160428b0028607258e84060c8010280920501100182854005131402d0c5814380aaa56440a310707827464106b82082c08fc6502b800006400083810519d28983626620101c620d5a1241490de211008d1a1c08900424324040443800001918044885801c60095c0b8a004124a006c00180a282120200a222847605104b70221000e9424006080290a2538222c49430a54002044021100c4f20b4692244504cc50c50434a915e318020590c8301054809110800641ded400150925d49de7c1846d44)]
    apply grid_sieve (-759) 280 5398 129552 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-857 range using W=29+4i. -/
theorem no_cofactor_857 {b x y : ℕ} (bound : b≤16140511236) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*857^2) : False := by
  let classes : List (ℤ × ℤ) := [(1,4),(1,40),(25,4),(25,40),(28,7),(28,31),(40,7),(40,31)]
  refine exclude_fixed_cofactor 857 16140511236 30 5294 127056 (-825) 232 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-825) 232 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,8,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,8,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,8,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,8,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,7,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1212a94a8808003c7124211982010118a810510830a6958094080900b6b31060380700392a46049801d0894042d80104c43140c34c015780010c12003620a8aa12181410506254201152002013d44125014041382412383c434800948804324c1228000668500e8590348046e88201292f126020a2102eb410150788400400c8410960a1136040568301851493644388a0213006086713200b0007c00a831612f0242a920300c940a208c64bd00004030411100030091ee5448d2a419204200b85061095cc10c412105901364800eb0000c11c08b8f164005420c714060508a80002640cb02b08190a88e000006930c280204118a200052051cc4801242ad41a8182148406249181d20733541220860020012e610004c200d18627021100902242400b8602812902444a048714888d140802c2b6180000d711380201410202480088da0e09c128102202d16470824395008521882000724908072a88e22700864d002088d60a850012b60c90141503122002c8a3984002591701a01a0862800419a09802c4485260082800740e264210060104901f0a014414223070488ec110444c100c1c02508891015096000000000000000)]
    apply grid_sieve (-825) 232 5294 127056 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-881 range using W=25+16i. -/
theorem no_cofactor_881 {b x y : ℕ} (bound : b≤15846033223) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*881^2) : False := by
  let classes : List (ℤ × ℤ) := [(0,23),(0,47),(9,32),(9,44),(17,0),(17,12),(17,32),(17,44),(20,15),(20,23),(20,39),(20,47),(32,15),(32,23),(32,39),(32,47),(33,32),(33,44),(36,23),(36,47),(41,0),(41,12),(41,32),(41,44)]
  refine exclude_fixed_cofactor 881 15846033223 30 5246 125904 (-369) 800 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-369) 800 [(0,7),(0,15),(1,0),(1,12),(4,7),(4,15),(9,0),(9,12)] [(0,2),(2,0),(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,8,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,8,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,8,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,8,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x209035000b10840ea4180c35040106c28c002810101020010a80c1e41000c182420050a8200258328044c21a00100a0f8018114001dd05052018844824040c300640a802a5209c0a84063608e00a88200459e110000521000524240b04021839446ca65080021044202c6081202020a14408280c4440412002041032a31489410a0416a20121e40a4002408002020b10840619104480125d004100010280b11093104409089b2406110800020c812e1a542848882841201234418040020e6000060212138044884440082800302cc8501c40086010928a86080118b28010704c145010912088a684024091b1ec00b0481043102428011d2841884000012108770510c43201648001020200540c00d1c8d2091a0800e208a6004310ccc002a4cb4b04c4a008014080120a10402c1285064062848740231081b5150822001b4049d811402016206400a10000a82c801020a0084b0ce1480792420000903180151500404810c8852214000b80c05003204c300464030aa002c00810b601001a2ac0200034046014d81c5238620306001420050210667c0c901a4810a811800311c0212c80400002443c42721225d49de7c1846d44),
      (61,14,7,3,0x1713e6940a59f23b,0x143020541030a834005000402c0820040100250c28a800018b210002c34a02a900004a81202820299400008800018910830010500602200d484200000a9000208508a288e0000002180d0200a00021090c01880412030902025301022c830200608440403064100240d2a2880000c22828000b8220808a20a06400b250040000440a602888800008584a0001c0680102848408210214140020044013162010160c08802644010006102218024220000684820884080801a0705030240028788002401600004000a18a21420880a01900282044800c188040001500c0a002489040100222200401048920028180540001008c180091020a004c028088214228c280010000340120008f0a001206050702c0080810882090b0000221200c2204300040113200881834040234640110020014142042081090a0400b01c000290d080000888a03281100001005268013028228808220e8000a0a21800008a2a58120041306010110830020609a20406520204860241008c018484200028020580c2000000388a28850820004a80000210958022030050400608448c00008800014ca020a0240a900004aa02961a0004268c0000a8a185200401002081a01000500160a860415020614000000000000000000),
      (881,569,3,1,0x1b3d2f9823bf1e41356a3ef95eb58159289de2207ab7ba19dba73cde50599b4862425e8ab0207111ab376cba2e301e0b8e7b61e96e82ceb5cd05da5e1b79c741e031d174dbb3562238103545e909184b666829ecf3976e6177b578111ee4526a06b5ea7df15ab209e3f71067d2f37,834),
      (71,37,7,3,0x1164729716b1d977f,0x1e1240422212421000354830c12009004040124e00540c0408040651130c0050850090413484a80008340024129041854200019100a02016355c010115280912109850070800810218a804037800003212512c810444208008048810320021628a564410010a1c09110261400350108b30408e100048001948d933150100904020215020ce2410b8421004160118048801d4016102c068a8ea140444000128204411300412c401404490c19030470400120020c28d304030c8809001240ca0320270c8a491000c412c0e89220b81021808081024e003422691444028010013282800d11202b00c0028001204a2ef020082028b0c2828089c10110b2034001290821030088c10210282e0200c02d1c08c2014c50100900cf401084a1001684628028201541289a40c00229511a202781631220928020280c405444019220121004c008080528388808923809010588001809105080018019f845c04b80580141008700102814116c48110060380402d02c60710520902011012d41200702828201061a807864220010060002950928629269012a2020d21201200818e94940a488404560018006096a0040180437c40001082c000d1006241441811010862290200836081ac185864006628000791851498463194040000822066a2a80030400008082e084c0105cb8600620046065a8508440060411805139030001018265842007108422e20ca0004998208205800260427a0102095842523820400604a028520004d9295880089c8802e0008284e401008061082250d5105d2c02a4a082009402211640109c8c408222aa1c098c06008002a261cc9080f20200061f22a1081c0612200035c22114070106240001164729716b1d977e)]
    apply grid_sieve_with_rows linearOrPackedRow (-369) 800 5246 125904 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-929 range using W=23+20i. -/
theorem no_cofactor_929 {b x y : ℕ} (bound : b≤15295394815) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*929^2) : False := by
  let classes : List (ℤ × ℤ) := [(8,23),(8,47),(17,8),(17,20),(41,8),(41,20),(44,23),(44,47)]
  refine exclude_fixed_cofactor 929 15295394815 31 5154 123696 (-129) 920 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-129) 920 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,9,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,8,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,8,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,8,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0xa0050a0410820df4500d18540010020c0038c002026040020085830010408800200a282106513698409414001008404611014481945111141ca40000000e9003622000a781e84a15243600a84489f0304cc0024401000201802d6b01431a0946e0a24201426510820420842022001360000c14400002380240180021058a45589414310320420844100100104a0210000241500420401020434000808045109048053138126407308470a00c91a838503048000540e000314a204000402000000002536102800024080440b0240048180048060183c982000d3470a0324a4c027450190094a324828615a1c459b468022500272810088d598c001840000034141244426026000200102c442aa0d1c212032e00090e08ee0827704c82008aef4c40e8a8240240080a280000208a8545406a25e010630992b107202430322409581b6004c2300420210a020020002c2008080d06714321905201a41001100916800008008c0c801009020140d05331e86000402800b200d02808b3868c080ac8000814004280aa0c71b02708c600340001123355b420105a08330935a4091080204600088004403503961be22b62183e7b92ba),
      (67,7,7,3,0x359c281ba27ebc653,0x6280820a040848262c000b13b0c2a1010822680607784100a52813040903006a08102a9d80125210403405010602129605404aa380804e880940950938c4008068c84ab0272464220001000402000962e1049041a471285110126101640445408b061121b21037480e20410d06118182004370840023108a4c0004c408020303c400021801958a060000291440249828632a278000844dd602401200002e0098c0ac0501410324aa1050060c040880ca0800a001011b12a12008886428a0240060800420f87004044882d000819003004680a80a05020802685192083c44201625051245616901400311a1000a984000511518300a0102822e08dec24641c0500440af181278820180344352820800025220648d2010216600f0a8950a20b01540a1480040814910e000890091001490460683014040420cbf010880a24480004205802f290240205244600805a088002691714201084bc190a2ca04846005cca01930301a0038d104b30d08300095906110244b09701065250210db10e0a20814d304208200600a9800b140f4828004720a105030415040094c01730a20270182c10882109685cb040191d4e980c238200401308006208540c4ce9468480c7188006000400272010a219820038c00304c1544000128000715244c62094101aea64a006048190480188b41002c4001280910821c80451208d000245240ea2c103a40809248c00245610164088802947009888000e31024604e08408600844250003938c064409540280000000000000000)]
    apply grid_sieve (-129) 920 5154 123696 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-937 range using W=24+19i. -/
theorem no_cofactor_937 {b x y : ℕ} (bound : b≤15208210224) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*937^2) : False := by
  let classes : List (ℤ × ℤ) := [(23,4),(23,16),(32,1),(32,25),(44,1),(44,25),(47,4),(47,16)]
  refine exclude_fixed_cofactor 937 15208210224 31 5140 123360 (-215) 912 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-215) 912 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,11,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,8,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x921500056f704c00211120254101826134080318f512a584146146641444892c5a09e4601108044080054a1852468883948a128020c004852e0010881da41140dc42888a008090828a030006c00a490400a3a075200c70034224403130000038440404984840122070b16201108f61250490b5608c701008cc8d832297314103820004c00003a814c7e20682083ac104c5c83c1c118a044d4aaa0385034616805191400542830011014092028100260c042e349c0c2801a2840d00a6c68cac442b0690811a63285e500d241a42114a7b81c421700048030228038a80010c300012009210a00004050040e559a9400010104068100c8501a80010426911502a47c044a3ac0d2080025780001650208209c0a0100810a10c60000c8088448424824304030a410101881247b780062400070140900462143000001e88620001d86884004004008c240cd09261b8759b040a22a06204a0189222040101018881d5832c6465101e430ea490010098020a0044d25231021a0f1264804500010892228824223bc1a07840d9110d4001000000e1012102620804c0100410e00a040282013b2acb261002202044e054022b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x101488001024e080002602400a440921100921042a0021263800002504104011010092005425011018000884c43000840242430462020000012902d0244310030000a021544194082010022605040c4021000b800814800d21018201809810060001422912c010160010800105503030105000410650104640100800001002a6129810190110042560000005aa8050060203800420060a1090101803300e001202002244e1000026000008063340198289060104221001002020706099020000106800a00086d20090210041045180122009708004182c40e002000401644003122116200000023442246001134010002003811a0c10008748022400c510410042048025b08002800b040000204c830702020040042210403048a0cc016630080000320000439122002024003806600c0404842830021000e020300500aad0000003521004404c040ca432a004000008040131040530410005040606055040008400340401a44a21400030040c80c020c0425800940800e8004201181050322004020814c115420280006004611205a04a400000202310612120108006119088000c0440521500248040440104105200000e3242002a1042480442481128012032000083920400089404000000000000000)]
    apply grid_sieve (-215) 912 5140 123360 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-953 range using W=28+13i. -/
theorem no_cofactor_953 {b x y : ℕ} (bound : b≤15037509014) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*953^2) : False := by
  let classes : List (ℤ × ℤ) := [(8,17),(8,41),(20,17),(20,41),(23,8),(23,44),(47,8),(47,44)]
  refine exclude_fixed_cofactor 953 15037509014 31 5110 122640 (-615) 728 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-615) 728 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,8,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,8,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x3a1c18000311001aa094082520902ad0960840124000a0013189004411009422528020a402320838840422388000080c992a908813c1a505004a020a3510202010488813e0248822a01c0501c00a1829c5a18910100c0140943720038020901c44543011803298e020a87150008001a5088020882408c500e0840062011c90b10a02268008418400628064904a02092090d0081020821a0500980800760020801391440101ce090c151b0403188b26080224005c0a011016041480008f2a200080060c0190c50802420c60040248c15004c40040227022060a3109348480a1c8391010b03120068e18019193e00020c1594011e00809715803484980032104078044a08001e102011a0202b58801b0089414582100f20a22b04008dd4900849acb0240001841b2c0830131404c00048424428c1dc009104d82154122051242c8a2345020348024888820a0802ed0100006003204ad480c024142518120a055000380411248c019040081a8c3140200513c252143020000645a10200110513ab00400530c2114403a5238500020d08c00318408664d16a0164a90221012000520352845402122413c1060301800000000000000)]
    apply grid_sieve (-615) 728 5110 122640 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-977 range using W=31+4i. -/
theorem no_cofactor_977 {b x y : ℕ} (bound : b≤14790225378) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*977^2) : False := by
  let classes : List (ℤ × ℤ) := [(8,15),(8,23),(8,39),(8,47),(9,8),(9,20),(12,23),(12,47),(17,8),(17,20),(17,24),(17,36),(24,23),(24,47),(33,8),(33,20),(41,8),(41,20),(41,24),(41,36),(44,15),(44,23),(44,39),(44,47)]
  refine exclude_fixed_cofactor 977 14790225378 32 5068 121632 (-945) 248 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-945) 248 [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] [(0,2),(2,0),(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,8,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,7,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,7,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x801300ea428223104321000c11482a28012610702b4049c20402004af8028a11e8300a10101c0045008912a0c46a1000c24d0420382046900007120c02e282c100258d18081020402a294116408002c8210702832d6488000241119021008256821400844a200589ae30060c80140a520322b31004003a100114a82910a0421e420821001e050a619034808000c521888909604500d04483380070c08849000a417a60105520481080502002d312c084038120208900cdc209a2042b024807044043400061386c306490007105035002214054c7840902418032860022a600001908c20658040023b100a80a230d0181003048530095201024220c414004c0835a220848cd12082c22040810d389001104208422d990040089088c0007011c10015a1202158202a64854402016880a2021080210705c703a0040054021a09a108002104868020122c6581290848e0b46084204011898202095801e0c04511c80480824552108c4046800248c830400b08800ba88c215041802c1009e00a03020526988002e4062e02044400810168801826160128113850004014068327c08094188020ca40402800d20449800000000000000),
      (73,35,7,3,0x1eb22c742790b8d135f,0x2c002b700040064a10011c00000b19674080209a36010082008c20a280e0de0a8800200012841000428580422081201251016528024022a1081c300000421c0321300015021455001008002a01b0842905886118a4004802020421018000a00302a8500c8a49822041064840025088c010260200410a81110040180254a94001008380070421082c014300c94888800044c00408c140412421820280300802219108a0713023252004e084080225004250130408020488831a021004b0000122805222200891002820029128005d10208c80910e18700901000608201780500548101860401210140800c023250020a06412104c08a8804248c822248800500204260404190820640048021081700228054218040004501e20c0406421400014184c381030801304012000910e0086081214a04600060200043104942402b490a081c02032000b818c0e800260201c0828496a012149046100020300031029424083080384480024010640086040e190c14000142130101823c051000100c21500a200740842009001302084c10103210200500089222098921008a8819042413028200526201800814042401030c0409500500f4020830004048070c3844809882045d000a44a0020a00448802222500a24000069004202c608890200810640521005220081083900252620647028844c220080600a020c2124101418810019100008889498061401a0842107000e08040014a95200c01004440a8410020320401888520010930410220c92898050aa060028000c0421020200900128c4308d04a1086c02a0008040055142054000642601c210000061c0842a201200a534045240240822100d0a1000410a400020008a83d8380a2821880208040362c820081734c6800001c400429300100076a001a0000000000000000000)]
    apply grid_sieve (-945) 248 5068 121632 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-1009 range using W=28+15i. -/
theorem no_cofactor_1009 {b x y : ℕ} (bound : b≤14475838312) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*1009^2) : False := by
  let classes : List (ℤ × ℤ) := [(4,17),(4,41),(7,8),(7,44),(31,8),(31,44),(40,17),(40,41)]
  refine exclude_fixed_cofactor 1009 14475838312 32 5014 120336 (-559) 840 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-559) 840 [(4,1),(4,9),(7,8),(7,12),(8,1),(8,9),(15,8),(15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,8,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0xfb0d381580440022000c4080211204b59219820b410085b55989100005800c621c81b1c60aa02840050200026a02062c39a202816009a002804000c2f199416050081201002606200200002d1201100104b00941309851cc1602020086800080080a10808401886400db035204898184809c11a93218c100f48ac054542a208000028a0200480482a2e0465eea20082641dc820ee20e12000e9809087160aa8446810008000c80c84449050580000043000633562201029c80148802c5b34470b50c282498a520130145c8064a4980a1c59600083278300c02400302400481a044020480002810d94800000000804000408a518000e054000241814382b12600a1c4219c04c903919402412114402020005840810040840150480001080a41001001044208409811850523544a3410800300480388000045060000d9000880842084082114c8500848a0ec520b18501ad68030080010044800664181f22442a00d84950a42f03ca00088d8012e00000004a705111145302450110c40420100050520432d914c10828a008002204100183420080040c808006380060801000543160145f60821040a1400a005d49de7c1846d44)]
    apply grid_sieve (-559) 840 5014 120336 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-1033 range using W=32+3i. -/
theorem no_cofactor_1033 {b x y : ℕ} (bound : b≤14250746677) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*1033^2) : False := by
  let classes : List (ℤ × ℤ) := [(7,20),(7,32),(16,17),(16,41),(28,17),(28,41),(31,20),(31,32)]
  refine exclude_fixed_cofactor 1033 14250746677 33 4976 119424 (-1015) 192 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-1015) 192 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,9,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,8,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,8,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,7,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,7,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply grid_sieve (-1015) 192 4976 119424 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-1049 range using W=32+5i. -/
theorem no_cofactor_1049 {b x y : ℕ} (bound : b≤14105468290) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*1049^2) : False := by
  let classes : List (ℤ × ℤ) := [(0,17),(0,41),(12,17),(12,41),(15,20),(15,32),(23,0),(23,20),(23,32),(23,36),(32,9),(32,17),(32,33),(32,41),(39,20),(39,32),(44,9),(44,17),(44,33),(44,41),(47,0),(47,20),(47,32),(47,36)]
  refine exclude_fixed_cofactor 1049 14105468290 33 4950 118800 (-999) 320 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-999) 320 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(0,2),(2,0),(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,9,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,8,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,8,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,8,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x2108d000ac0904020082b0c06095c0808081400314360209e0c054200104150a0042418301610c88053069002881801f05008008460128282ee00102600c30202412008540e412950052004115007106c6002128000221e69c184020d02424a02100042994d88a4040481063404220888c050408a140c54c08204004820115a081420a44a01024002502784826180842341010008200ba48012208232422340502000886024d9109022a961d204c100004480482141112140019c100080608b112201c84840600cd0300050400888908061002380a1005346200418545489080a28320e0836240900859444008c208120d003788460852e20050908a0ee10848000010200049a01308cb138b00302a004194411c0041624132540033308c2000a0040148c834b548340208504801100b84851809828004410a8ad8108c0100a206e480b6150000850026046b484014102004d00004249e01287300802a2a00630240002844a113081230c81300280c07403400550c026200d51600201b42041b2806202c000400018301187128e003e660840a0042806205420496024c020134840388c011213908f08900022b62183e7b92ba)]
    apply grid_sieve (-999) 320 4950 118800 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- The size cutoff covers twelve further admissible cofactors. -/
theorem cofactor_exclusions_761_to_1049 {b k x y : ℕ} (known : k ∈ [761,769,809,857,881,929,937,953,977,1009,1033,1049])
    (cop : x.Coprime y) (eqn : x^4+y^4=b^3*k^2)
    (small : b^3*k^2<3088257489493360278725196965477359217) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_cofactor_761 (census_cap small (le_refl 761) (by decide)) cop eqn
  · exact no_cofactor_769 (census_cap small (le_refl 769) (by decide)) cop eqn
  · exact no_cofactor_809 (census_cap small (le_refl 809) (by decide)) cop eqn
  · exact no_cofactor_857 (census_cap small (le_refl 857) (by decide)) cop eqn
  · exact no_cofactor_881 (census_cap small (le_refl 881) (by decide)) cop eqn
  · exact no_cofactor_929 (census_cap small (le_refl 929) (by decide)) cop eqn
  · exact no_cofactor_937 (census_cap small (le_refl 937) (by decide)) cop eqn
  · exact no_cofactor_953 (census_cap small (le_refl 953) (by decide)) cop eqn
  · exact no_cofactor_977 (census_cap small (le_refl 977) (by decide)) cop eqn
  · exact no_cofactor_1009 (census_cap small (le_refl 1009) (by decide)) cop eqn
  · exact no_cofactor_1033 (census_cap small (le_refl 1033) (by decide)) cop eqn
  · exact no_cofactor_1049 (census_cap small (le_refl 1049) (by decide)) cop eqn

set_option maxRecDepth 16000 in
/-- The remaining search starts at 1097. Its two largest norm ranges are
confined to the single cofactors 1097 and 1129 respectively. -/
theorem parameter_bounds_after_1049 {b z x y : ℕ} (bhi : b≤1456256357804)
    (hx : 0<x) (hy : 0<y) (cop : x.Coprime y) (hz : b∣z)
    (hsum : x^4+y^4=b*z^2) (cut : b*z^2<3088257489493360278725196965477359217) :
    ∃ k, z=b*k ∧ 1097≤k ∧ b≤13690944609 ∧
      (k≠1097 → 1129≤k ∧ b≤13431005841) ∧ (k≠1097 → k≠1129 → b≤13243973217) := by
  obtain ⟨k,hk,lo,_,_⟩ := parameter_bounds_after_697 bhi hx hy cop hz hsum cut
  obtain ⟨k',hk',_,kpr,_,filters,_,_⟩ :=
    OMA.R_mo_191889_R1_H3_R1.parameter_bounds_after_small_cofactors bhi hx hy cop hz hsum cut
  have bpos : 0<b := by
    by_contra! h
    obtain rfl : b=0 := by omega
    simp at hsum
    omega
  have ke : k'=k := Nat.mul_left_cancel bpos (hk'.symm.trans hk)
  subst k'
  have val : b*z^2=b^3*k^2 := by rw [hk];ring
  rw [val] at hsum cut
  have tiers : k=1097 ∨ k=1129 ∨ 1153≤k := by
    by_cases lt : k<1153
    · have tab : ∀ i : Fin 1153, 761≤(i:ℕ) → (∀ q ∈ (i:ℕ).primeFactors, q%8=1) →
          (i:ℕ) ∈ [761,769,809,857,881,929,937,953,977,1009,1033,1049] ∨ (i:ℕ)=1097 ∨ (i:ℕ)=1129 := by decide +kernel
      rcases tab ⟨k,lt⟩ lo kpr with h|h|h
      · exact (cofactor_exclusions_761_to_1049 h cop hsum cut).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · omega
  let P (b k : ℕ) : Prop := b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
    (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] ∧
    (b^3*k^2)%17 ∈ [0,1,2,3,4,5,8,9,12,13,14,15,16]
  have hit : P b k := ⟨filters.1,filters.2.1,filters.2.2.1,filters.2.2.2,sum_residues_mod_seventeen hsum⟩
  have cap1097 (lo : 1097≤k) : b≤13690944609 := filtered_cap (P:=P) (B:=13690944693)
    cut lo hit (by decide) (by decide) (by decide +kernel)
  have cap1129 (lo : 1129≤k) : b≤13431005841 := filtered_cap (P:=P) (B:=13431005898)
    cut lo hit (by decide) (by decide) (by decide +kernel)
  have cap1153 (lo : 1153≤k) : b≤13243973217 := filtered_cap (P:=P) (B:=13243973291)
    cut lo hit (by decide) (by decide) (by decide +kernel)
  exact ⟨k,hk,by omega,cap1097 (by omega),fun h => ⟨by omega,cap1129 (by omega)⟩,
    fun h j => cap1153 (by omega)⟩

end OMA.Cofactor313

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1.H1 := by
  intro b x y _ upper _ _ _ _ _ _ _ cop equation _
  exact OMA.Cofactor313.no_cofactor_313 (upper.trans (by decide)) cop equation
