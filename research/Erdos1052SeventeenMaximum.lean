import Erdos1052SeventeenClassification

/-! Exact extremizer of the bounded prime-17 separation. The verification utility also checks this continuation of the classification proof. -/

-- @seventeen-stage {"module":"MaximumLogic","imports":["NearMath","Prefixes","Primes"],"header":"import NearMath\nimport Prefixes\nimport Primes\n","sha256":"82fa3ce633a4c0448ae702dfcfd44ef19b56bf6422515fcc640d0603f65a6db0"}

/-! Finite prime certificates and a strict comparison for each continuation of the 27-prime prefix. -/
namespace PrimeSeventeenMaximum
open Finset SeventeenClass PrimePrefix

def cap : ℕ := 2^128
def horizon : ℕ := 2^256
def factor (p : ℕ) : ℚ := 1+1/(p:ℚ)
def gain (xs : List ℕ) : ℚ := (xs.map factor).prod
def total (R : Finset ℕ) : ℚ := ∏ p ∈ R, factor p
def bounded (R : Finset ℕ) : Prop := ∀ p ∈ R, p ≤ cap
def fermat (p a : ℕ) := decide (npowBinRec p (a : ZMod p) = a)
def plausible (p : ℕ) : Bool := !knownComposite p && fermat p 2 && fermat p 3 && fermat p 5

theorem prime_pass {p : ℕ} (hp : p.Prime) : plausible p = true := by
  let _ : Fact p.Prime := ⟨hp⟩
  have test (a : ℕ) : fermat p a = true := by
    simp only [fermat,decide_eq_true_eq,SeventeenCore.binPow_eq,ZMod.pow_card]
  simp only [plausible,knownComposite,noFactor hp,test,Bool.not_false,Bool.and_self]

def cell (N : ℕ) (qs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N) || decide (cap<p) || qs.contains p || !plausible p

def rows (N : ℕ) (O qs : List ℕ) : Bool :=
  (splits O).all fun z =>
    if cap+1 < 2*z.1 then true else
      (List.range 129).all fun i => cell N qs (2^i*z.1-1)

theorem shapes_covered {N p i d : ℕ} {O qs F : List ℕ} (ok : rows N O qs = true)
    (sp : (d,F) ∈ splits O) (eq : p+1=2^i*d) (ip : 1 ≤ i) (pr : p.Prime)
    (lo : N≤p) (hi : p≤cap) : p ∈ qs := by
  have dp : 0 < d := by
    by_contra! h
    have dz : d = 0 := by omega
    simp [dz] at eq
  have i2 : 2≤2^i := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) ip)
  have d2 : 2*d≤cap+1 := (Nat.mul_le_mul_right d i2).trans (by omega)
  have pw : 2^i≤cap+1 := (Nat.le_mul_of_pos_right (2^i) dp).trans (by omega)
  have ii : i<129 := by
    by_contra! h
    have hbig := Nat.pow_le_pow_right (by decide : 0<2) h
    unfold cap at pw
    omega
  have a := List.all_eq_true.mp ok (d,F) sp
  simp only [not_lt_of_ge d2,if_false] at a
  have b := List.all_eq_true.mp a i (List.mem_range.mpr ii)
  have ix : 2^i*d-1=p := by omega
  by_contra hn
  simp [ix,cell,not_lt_of_ge lo,not_lt_of_ge hi,hn,prime_pass pr] at b

def upper (O qs : List ℕ) : ℚ :=
  (qs.map chainWeight).prod * (weight horizon ^ O.length * (((horizon:ℚ)+1)/((horizon:ℚ)-3)))

theorem skip_bound {N A B p : ℕ} {O qs : List ℕ} {R : Finset ℕ}
    (s : Feasible R O N A B) (limit : bounded R)
    (ok : rows N O (p::qs) = true) (absent : p ∉ R) (pr : ∀ q ∈ qs, 2≤q) :
    total R ≤ upper O qs := by
  have high : 5≤horizon := by decide
  have bound := roots_bound s high qs.toFinset (fun q h => pr q (List.mem_toFinset.mp h)) (by
    intro q hq _ none
    obtain ⟨i,d,F,ip,sp,eq⟩ := shape_no_internal s hq none
    have hv := shapes_covered ok sp eq ip (s.primes q hq).1 (s.floor q hq) (limit q hq)
    rcases List.mem_cons.mp hv with rfl|hm
    · exact (absent hq).elim
    · exact List.mem_toFinset.mpr hm)
  have pos : 0 ≤ weight horizon ^ O.length * (((horizon:ℚ)+1)/((horizon:ℚ)-3)) := by
    have h : (5:ℚ) ≤ horizon := by exact_mod_cast high
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _)
      (div_nonneg (by linarith) (by linarith))
  exact bound.trans (mul_le_mul_of_nonneg_right (weight_list qs pr) pos)

theorem least_from_table {N A B p : ℕ} {O qs : List ℕ} {R : Finset ℕ}
    (s : Feasible R O N A B) (limit : bounded R) (ok : rows N O qs = true)
    (low : ∀ r ∈ qs,p≤r) : ∀ q ∈ R,p≤q := by
  intro q hq
  let hR : R.Nonempty := ⟨q,hq⟩
  let m := R.min' hR
  have hm : m ∈ R := R.min'_mem _
  obtain ⟨i,d,F,ip,sp,eq⟩ := least_shape s hm (fun z hz => R.min'_le z hz)
  exact (low m (shapes_covered ok sp eq ip (s.primes m hm).1 (s.floor m hm) (limit m hm))).trans (R.min'_le q hq)

theorem cancel_gain {p : ℕ} {R : Finset ℕ} {xs : List ℕ} (hp : p ∈ R)
    (h : gain (p::xs) ≤ total R) : gain xs ≤ total (R.erase p) := by
  have eq := Finset.mul_prod_erase R factor hp
  have pos : 0<factor p := by unfold factor; positivity
  apply le_of_mul_le_mul_left (a:=factor p) _ pos
  simpa only [gain,total,List.map_cons,List.prod_cons,←eq] using h

def Exact (N t : ℕ) (O xs : List ℕ) : Prop :=
  ∀ R, Feasible R O N (17*O.prod) (2^t) → bounded R → gain xs ≤ total R → R=xs.toFinset

theorem step {N t p w i : ℕ} {O F qs xs : List ℕ}
    (tab : rows N O (p::qs) = true) (low : ∀ q ∈ p::qs, p≤q) (q2 : ∀ q ∈ qs,2≤q)
    (cut : upper O qs < gain (p::xs)) (sp : (w,F) ∈ splits O) (eq : p+1=2^i*w)
    (next : Exact (p+1) (t+((p+1)/w).log2) (p::F.reverse) xs) :
    Exact N t O (p::xs) := by
  intro R st b g
  have hp : p ∈ R := by
    by_contra no
    exact (not_lt_of_ge g) ((skip_bound st b tab no q2).trans_lt cut)
  have least := least_from_table st b tab low
  have rem := next (R.erase p) (next_dyadic st hp least sp eq)
    (fun q hq => b q (Finset.mem_of_mem_erase hq)) (cancel_gain hp g)
  rw [List.toFinset_cons,←rem,Finset.insert_erase hp]

theorem terminal {N t : ℕ} {O : List ℕ} (ok : rows N O [] = true) : Exact N t O [] := by
  intro R st b _
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have absurd := least_from_table (p:=p+1) st b ok (by simp) p hp
  omega

def Given (N t : ℕ) (O xs ys : List ℕ) : Prop :=
  ∀ R, Starts xs R → Feasible R O N (17*O.prod) (2^t) → bounded R →
    gain (xs++ys) ≤ total R → R=(xs++ys).toFinset

theorem given_back {N t p w i : ℕ} {O F xs ys : List ℕ} (sp : (w,F) ∈ splits O) (eq : p+1=2^i*w)
    (next : Given (p+1) (t+((p+1)/w).log2) (p::F.reverse) xs ys) :
    Given N t O (p::xs) ys := by
  intro R hx st b g
  cases hx with
  | cons hp least rest =>
    have rem := next (R.erase p) rest (next_dyadic st hp least sp eq)
      (fun q hq => b q (Finset.mem_of_mem_erase hq)) (cancel_gain hp g)
    simpa only [List.cons_append,List.toFinset_cons,←rem,Finset.insert_erase hp]
end PrimeSeventeenMaximum

-- @seventeen-stage {"module":"MaximumPrimes","imports":["NearResults"],"header":"import NearResults\n","sha256":"231b12ae0f6c4fa97e623c00c2ae26fd8a7beaa1701de761c7799e4389ff7802"}
/-! Lucas certificates and exact rational value of the 39-prime support. -/
namespace PrimeSeventeenMaximum
open Finset SeventeenCore
theorem cert27017 : Nat.Prime 27017 := by norm_num1
theorem cert269 : Nat.Prime 269 := by norm_num1
theorem cert98993 : Nat.Prime 98993 := by
  refine prime_of_certificate 98993 3 [(2,4),(23,1),(269,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert23
  · exact cert269
theorem cert461 : Nat.Prime 461 := by norm_num1
theorem cert15583 : Nat.Prime 15583 := by norm_num1
theorem cert143675261 : Nat.Prime 143675261 := by
  refine prime_of_certificate 143675261 3 [(2,2),(5,1),(461,1),(15583,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert461
  · exact cert15583
theorem cert2305551638373467647 : Nat.Prime 2305551638373467647 := by
  refine prime_of_certificate 2305551638373467647 5 [(2,1),(3,1),(27017,1),(98993,1),(143675261,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert27017
  · exact cert98993
  · exact cert143675261
theorem cert151 : Nat.Prime 151 := by norm_num1
theorem cert331 : Nat.Prime 331 := by norm_num1
theorem cert1321 : Nat.Prime 1321 := by norm_num1
theorem cert2305843009213693951 : Nat.Prime 2305843009213693951 := by
  refine prime_of_certificate 2305843009213693951 37 [(2,1),(3,2),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert7
  · exact cert11
  · exact cert13
  · exact cert31
  · exact cert41
  · exact cert61
  · exact cert151
  · exact cert331
  · exact cert1321
theorem cert277 : Nat.Prime 277 := by norm_num1
theorem cert1559 : Nat.Prime 1559 := by norm_num1
theorem cert823153 : Nat.Prime 823153 := by
  refine prime_of_certificate 823153 5 [(2,4),(3,1),(11,1),(1559,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert11
  · exact cert1559
theorem cert149 : Nat.Prime 149 := by norm_num1
theorem cert223 : Nat.Prime 223 := by norm_num1
theorem cert2531558750417 : Nat.Prime 2531558750417 := by
  refine prime_of_certificate 2531558750417 3 [(2,4),(37,1),(41,1),(43,1),(73,1),(149,1),(223,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert37
  · exact cert41
  · exact cert43
  · exact cert73
  · exact cert149
  · exact cert223
theorem cert3463375619296291979263 : Nat.Prime 3463375619296291979263 := by
  refine prime_of_certificate 3463375619296291979263 6 [(2,1),(3,1),(277,1),(823153,1),(2531558750417,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert277
  · exact cert823153
  · exact cert2531558750417
theorem cert20071 : Nat.Prime 20071 := by norm_num1
theorem cert653 : Nat.Prime 653 := by norm_num1
theorem cert19213 : Nat.Prime 19213 := by norm_num1
theorem cert947 : Nat.Prime 947 := by norm_num1
theorem cert71712523 : Nat.Prime 71712523 := by
  refine prime_of_certificate 71712523 3 [(2,1),(3,2),(7,1),(601,1),(947,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert601
  · exact cert947
theorem cert7197693567780377 : Nat.Prime 7197693567780377 := by
  refine prime_of_certificate 7197693567780377 3 [(2,3),(653,1),(19213,1),(71712523,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert653
  · exact cert19213
  · exact cert71712523
theorem cert359884678389018851 : Nat.Prime 359884678389018851 := by
  refine prime_of_certificate 359884678389018851 2 [(2,1),(5,2),(7197693567780377,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert7197693567780377
theorem cert43339472279675984150527 : Nat.Prime 43339472279675984150527 := by
  refine prime_of_certificate 43339472279675984150527 3 [(2,1),(3,1),(20071,1),(359884678389018851,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert20071
  · exact cert359884678389018851
theorem cert86678944559351968301053 : Nat.Prime 86678944559351968301053 := by
  refine prime_of_certificate 86678944559351968301053 2 [(2,2),(3,1),(20071,1),(359884678389018851,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert20071
  · exact cert359884678389018851
theorem cert89 : Nat.Prime 89 := by norm_num1
theorem cert353 : Nat.Prime 353 := by norm_num1
theorem cert397 : Nat.Prime 397 := by norm_num1
theorem cert683 : Nat.Prime 683 := by norm_num1
theorem cert2113 : Nat.Prime 2113 := by norm_num1
theorem cert618970019642690137449562111 : Nat.Prime 618970019642690137449562111 := by
  refine prime_of_certificate 618970019642690137449562111 3 [(2,1),(3,1),(5,1),(17,1),(23,1),(89,1),(353,1),(397,1),(683,1),(2113,1),(2931542417,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert17
  · exact cert23
  · exact cert89
  · exact cert353
  · exact cert397
  · exact cert683
  · exact cert2113
  · exact cert2931542417
theorem cert6598817 : Nat.Prime 6598817 := by
  refine prime_of_certificate 6598817 3 [(2,5),(7,1),(89,1),(331,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert7
  · exact cert89
  · exact cert331
theorem cert27803 : Nat.Prime 27803 := by norm_num1
theorem cert1834999 : Nat.Prime 1834999 := by
  refine prime_of_certificate 1834999 12 [(2,1),(3,1),(11,1),(27803,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert11
  · exact cert27803
theorem cert337 : Nat.Prime 337 := by norm_num1
theorem cert199 : Nat.Prime 199 := by norm_num1
theorem cert91541 : Nat.Prime 91541 := by
  refine prime_of_certificate 91541 2 [(2,2),(5,1),(23,1),(199,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert23
  · exact cert199
theorem cert2097753557 : Nat.Prime 2097753557 := by
  refine prime_of_certificate 2097753557 2 [(2,2),(17,1),(337,1),(91541,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert17
  · exact cert337
  · exact cert91541
theorem cert23249985795741450336770981887 : Nat.Prime 23249985795741450336770981887 := by
  refine prime_of_certificate 23249985795741450336770981887 3 [(2,1),(3,1),(7,1),(19,1),(31,1),(37,1),(6598817,1),(1834999,1),(2097753557,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert19
  · exact cert31
  · exact cert37
  · exact cert6598817
  · exact cert1834999
  · exact cert2097753557
theorem cert107 : Nat.Prime 107 := by norm_num1
theorem cert6361 : Nat.Prime 6361 := by norm_num1
theorem cert69431 : Nat.Prime 69431 := by norm_num1
theorem cert20394401 : Nat.Prime 20394401 := by
  refine prime_of_certificate 20394401 3 [(2,5),(5,2),(13,1),(37,1),(53,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert13
  · exact cert37
  · exact cert53
theorem cert131 : Nat.Prime 131 := by norm_num1
theorem cert1097 : Nat.Prime 1097 := by norm_num1
theorem cert67254877 : Nat.Prime 67254877 := by
  refine prime_of_certificate 67254877 2 [(2,2),(3,2),(13,1),(131,1),(1097,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert13
  · exact cert131
  · exact cert1097
theorem cert28059810762433 : Nat.Prime 28059810762433 := by
  refine prime_of_certificate 28059810762433 5 [(2,6),(3,1),(41,1),(53,1),(67254877,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert41
  · exact cert53
  · exact cert67254877
theorem cert162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 := by
  refine prime_of_certificate 162259276829213363391578010288127 3 [(2,1),(3,1),(107,1),(6361,1),(69431,1),(20394401,1),(28059810762433,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert107
  · exact cert6361
  · exact cert69431
  · exact cert20394401
  · exact cert28059810762433
theorem cert2089 : Nat.Prime 2089 := by norm_num1
theorem cert163 : Nat.Prime 163 := by norm_num1
theorem cert401 : Nat.Prime 401 := by norm_num1
theorem cert1427 : Nat.Prime 1427 := by norm_num1
theorem cert1119276013 : Nat.Prime 1119276013 := by
  refine prime_of_certificate 1119276013 6 [(2,2),(3,1),(163,1),(401,1),(1427,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert163
  · exact cert401
  · exact cert1427
theorem cert47009592547 : Nat.Prime 47009592547 := by
  refine prime_of_certificate 47009592547 2 [(2,1),(3,1),(7,1),(1119276013,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert1119276013
theorem cert392812155322733 : Nat.Prime 392812155322733 := by
  refine prime_of_certificate 392812155322733 2 [(2,2),(2089,1),(47009592547,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert2089
  · exact cert47009592547
theorem cert14879 : Nat.Prime 14879 := by norm_num1
theorem cert29 : Nat.Prime 29 := by norm_num1
theorem cert4153 : Nat.Prime 4153 := by norm_num1
theorem cert7375729 : Nat.Prime 7375729 := by
  refine prime_of_certificate 7375729 34 [(2,4),(3,1),(37,1),(4153,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert37
  · exact cert4153
theorem cert72296895659 : Nat.Prime 72296895659 := by
  refine prime_of_certificate 72296895659 2 [(2,1),(13,2),(29,1),(7375729,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert13
  · exact cert29
  · exact cert7375729
theorem cert17211288168164177 : Nat.Prime 17211288168164177 := by
  refine prime_of_certificate 17211288168164177 3 [(2,4),(14879,1),(72296895659,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert14879
  · exact cert72296895659
theorem cert137690305345313417 : Nat.Prime 137690305345313417 := by
  refine prime_of_certificate 137690305345313417 3 [(2,3),(17211288168164177,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact cert2
  · exact cert17211288168164177
theorem cert324518553658426726783156020051967 : Nat.Prime 324518553658426726783156020051967 := by
  refine prime_of_certificate 324518553658426726783156020051967 3 [(2,1),(3,1),(392812155322733,1),(137690305345313417,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert392812155322733
  · exact cert137690305345313417
theorem cert491 : Nat.Prime 491 := by norm_num1
theorem cert1453 : Nat.Prime 1453 := by norm_num1
theorem cert125731 : Nat.Prime 125731 := by
  refine prime_of_certificate 125731 11 [(2,1),(3,2),(5,1),(11,1),(127,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert11
  · exact cert127
theorem cert32941523 : Nat.Prime 32941523 := by
  refine prime_of_certificate 32941523 2 [(2,1),(131,1),(125731,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert131
  · exact cert125731
theorem cert22573 : Nat.Prime 22573 := by norm_num1
theorem cert7043 : Nat.Prime 7043 := by norm_num1
theorem cert211291 : Nat.Prime 211291 := by
  refine prime_of_certificate 211291 2 [(2,1),(3,1),(5,1),(7043,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert7043
theorem cert19077886973 : Nat.Prime 19077886973 := by
  refine prime_of_certificate 19077886973 2 [(2,2),(22573,1),(211291,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert22573
  · exact cert211291
theorem cert80117481801009361333239007 : Nat.Prime 80117481801009361333239007 := by
  refine prime_of_certificate 80117481801009361333239007 5 [(2,1),(3,1),(7,1),(1453,1),(2089,1),(32941523,1),(19077886973,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert1453
  · exact cert2089
  · exact cert32941523
  · exact cert19077886973
theorem cert3685404162846430621328994323 : Nat.Prime 3685404162846430621328994323 := by
  refine prime_of_certificate 3685404162846430621328994323 2 [(2,1),(23,1),(80117481801009361333239007,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert23
  · exact cert80117481801009361333239007
theorem cert47652253713179370855200168622424063 : Nat.Prime 47652253713179370855200168622424063 := by
  refine prime_of_certificate 47652253713179370855200168622424063 5 [(2,1),(3,2),(7,1),(11,1),(19,1),(491,1),(3685404162846430621328994323,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert11
  · exact cert19
  · exact cert491
  · exact cert3685404162846430621328994323
theorem cert10867 : Nat.Prime 10867 := by norm_num1
theorem cert2309 : Nat.Prime 2309 := by norm_num1
theorem cert4502551 : Nat.Prime 4502551 := by
  refine prime_of_certificate 4502551 6 [(2,1),(3,1),(5,2),(13,1),(2309,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert13
  · exact cert2309
theorem cert1249 : Nat.Prime 1249 := by norm_num1
theorem cert10693939 : Nat.Prime 10693939 := by
  refine prime_of_certificate 10693939 2 [(2,1),(3,1),(1249,1),(1427,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert1249
  · exact cert1427
theorem cert115201 : Nat.Prime 115201 := by
  refine prime_of_certificate 115201 23 [(2,9),(3,2),(5,2)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
theorem cert50860089491 : Nat.Prime 50860089491 := by
  refine prime_of_certificate 50860089491 6 [(2,1),(5,1),(7,2),(17,1),(53,1),(115201,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert5
  · exact cert7
  · exact cert17
  · exact cert53
  · exact cert115201
theorem cert1087789389102590099 : Nat.Prime 1087789389102590099 := by
  refine prime_of_certificate 1087789389102590099 2 [(2,1),(10693939,1),(50860089491,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact cert2
  · exact cert10693939
  · exact cert50860089491
theorem cert32384433457595809682594933989 : Nat.Prime 32384433457595809682594933989 := by
  refine prime_of_certificate 32384433457595809682594933989 2 [(2,2),(3,1),(19,1),(29,1),(4502551,1),(1087789389102590099,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert19
  · exact cert29
  · exact cert4502551
  · exact cert1087789389102590099
theorem cert158364737272662148719341616446308351 : Nat.Prime 158364737272662148719341616446308351 := by
  refine prime_of_certificate 158364737272662148719341616446308351 6 [(2,1),(3,2),(5,2),(10867,1),(32384433457595809682594933989,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert5
  · exact cert10867
  · exact cert32384433457595809682594933989
theorem cert5419 : Nat.Prime 5419 := by norm_num1
theorem cert92737 : Nat.Prime 92737 := by
  refine prime_of_certificate 92737 5 [(2,6),(3,2),(7,1),(23,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert23
theorem cert1289 : Nat.Prime 1289 := by norm_num1
theorem cert649657 : Nat.Prime 649657 := by
  refine prime_of_certificate 649657 5 [(2,3),(3,2),(7,1),(1289,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert1289
theorem cert174763 : Nat.Prime 174763 := by
  refine prime_of_certificate 174763 17 [(2,1),(3,2),(7,1),(19,1),(73,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert19
  · exact cert73
theorem cert699053 : Nat.Prime 699053 := by
  refine prime_of_certificate 699053 2 [(2,2),(174763,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact cert2
  · exact cert174763
theorem cert77158673929 : Nat.Prime 77158673929 := by
  refine prime_of_certificate 77158673929 11 [(2,3),(3,3),(7,1),(73,1),(699053,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert73
  · exact cert699053
theorem cert170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 := by
  refine prime_of_certificate 170141183460469231731687303715884105727 43 [(2,1),(3,3),(7,2),(19,1),(43,1),(73,1),(127,1),(337,1),(5419,1),(92737,1),(649657,1),(77158673929,1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2
  · exact cert3
  · exact cert7
  · exact cert19
  · exact cert43
  · exact cert73
  · exact cert127
  · exact cert337
  · exact cert5419
  · exact cert92737
  · exact cert649657
  · exact cert77158673929
def extra : List ℕ := [2305551638373467647,2305843009213693951,3463375619296291979263,43339472279675984150527,86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727]
def maximal : Finset ℕ := (SeventeenClass.witness++extra).toFinset
theorem extra_primes : ∀ p ∈ extra, Nat.Prime p := by
  intro p hp
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert2305551638373467647
  · exact cert2305843009213693951
  · exact cert3463375619296291979263
  · exact cert43339472279675984150527
  · exact cert86678944559351968301053
  · exact cert618970019642690137449562111
  · exact cert23249985795741450336770981887
  · exact cert162259276829213363391578010288127
  · exact cert324518553658426726783156020051967
  · exact cert47652253713179370855200168622424063
  · exact cert158364737272662148719341616446308351
  · exact cert170141183460469231731687303715884105727
theorem candidate_primes : ∀ p ∈ maximal,
    p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ) := by
  intro p hp
  have good : ∀ q ∈ maximal, 3<q ∧ q ∉ ({17,23,137,547}:Finset ℕ) := by decide +kernel
  refine ⟨?_,good p hp⟩
  change p ∈ (SeventeenClass.witness++extra).toFinset at hp
  rcases List.mem_append.mp (List.mem_toFinset.mp hp) with h|h
  · exact SeventeenCore.tight_primes p (List.mem_toFinset.mpr h)
  · exact extra_primes p h

theorem candidate_ledger :
    (∏p∈maximal,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈maximal,p) := by
  apply (SeventeenCore.ledger_iff _ _).mpr
  exact ⟨858,by decide +kernel⟩

theorem candidate_bounds : maximal.card = 39 ∧ (∀p∈maximal,p≤2^128) ∧
    256*(∏p∈maximal,(p+1)) < 459*(∏p∈maximal,p) ∧
    2^56*459*(∏p∈maximal,p) ≤ (2^56+1)*256*(∏p∈maximal,(p+1)) := by
  decide +kernel
def ratio (U : Finset ℕ) : ℚ :=
    ((256*(∏p∈U,(p+1)):ℕ):ℚ) / ((459*(∏p∈U,p):ℕ):ℚ)
theorem exact_value : ratio maximal = (492012622892544834271389790732894657662927476722860263779722814473019822087813969212041474774160597375290836201288857198210756815506783814402799101977552824568363543598917391308333275538335033741802194070267666507650193099632451067528125735714134272643866558464:ℚ)/492012622892544840646158794583748541276425719372953614650835517447802464705594636806482084179787444143395119184500189308728684301432765273755709586377464027065097621248791328668492421778430280321758962826861176605279398787271550704185408081601781700645215692271 := by decide +kernel
end PrimeSeventeenMaximum

-- @seventeen-stage {"module":"MaximumRows","imports":["MaximumLogic","MaximumPrimes"],"header":"import MaximumLogic\nimport MaximumPrimes\n","sha256":"6188fb2d2b1e62e26eb15af92f88d4aa4c6be0dea56e0c2304997825273d442a"}
/-! The 13 finite root lists and strict tail inequalities for the unique bounded maximizer. -/
namespace PrimeSeventeenMaximum
open SeventeenClass
def cand0 : List ℕ := [2305551638373467647,2305843009213693951,9222206553493870591,43306349341146464263,3463375619296291979263,43339472279675984150527,28368469111222888973729791,90808780789004632889931751,226975784586201791153045503,618970019642690137449562111,4951148610681989480541323263,11361182621283381189156012031,23249985795741450336770981887,464845076679842482299298906111,545648012680451050024409759743,1454051776751145814933649752063,14875085018641320585005990150143,22691940726515142934733564936191,40559693357274161898594467053567,162238773429096647594377868214271,162259276829213363391578010288127,181513106025102682547921253890023,1298070500209126141184484797579263,2474136343659280272795261759880831,71510343640846815227427165896179711,158364737272662148719341616446308351,390020743678407974654742842511982591,2236401052255475951753736610725559801,2974269544043014223704207031217160063,40541372741801510072151453810254938111,62382744791963196303105521992570241023,118917209568634608974997712176015730687,146471273099370659898981244987731083263,170141183460469231731687303715884105727,324290926790902686537642968881785995263]
set_option maxRecDepth 32768 in
theorem table0 : rows 82663483199455232 [82663483199455231,6451039797247,2147477503,2096893,2520768511,4292484804902911] cand0 = true := by decide +kernel
def cand1 : List ℕ := [2305843009213693951,3463375619296291979263,43339472279675984150527,226975784586201791153045503,618970019642690137449562111,11361182621283381189156012031,23249985795741450336770981887,545648012680451050024409759743,2975622128894103809246650171903,14875085018641320585005990150143,22691940726515142934733564936191,162259276829213363391578010288127,158364737272662148719341616446308351,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,146471273099370659898981244987731083263,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table1 : rows 2305551638373467648 [2305551638373467647,4292484804902911,2520768511,6451039797247,82663483199455231] cand1 = true := by decide +kernel
def cand2 : List ℕ := [3463375619296291979263,43339472279675984150527,226975784586201791153045503,618970019642690137449562111,11361182621283381189156012031,23249985795741450336770981887,545648012680451050024409759743,2975622128894103809246650171903,14875085018641320585005990150143,22691940726515142934733564936191,162259276829213363391578010288127,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,146471273099370659898981244987731083263,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table2 : rows 2305843009213693952 [2305843009213693951,82663483199455231,6451039797247,2520768511,4292484804902911,2305551638373467647] cand2 = true := by decide +kernel
def cand3 : List ℕ := [43339472279675984150527,618970019642690137449562111,11361182621283381189156012031,23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table3 : rows 3463375619296291979264 [3463375619296291979263,2305551638373467647,4292484804902911,2520768511,82663483199455231,2305843009213693951] cand3 = true := by decide +kernel
def cand4 : List ℕ := [86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,3495960864190867396146673460969503,55935373827053878338346775375512063,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,14319455699725792854616774496131088383,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table4 : rows 43339472279675984150528 [43339472279675984150527,2305843009213693951,2520768511,4292484804902911,2305551638373467647,3463375619296291979263] cand4 = true := by decide +kernel
def cand5 : List ℕ := [618970019642690137449562111,23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,47652253713179370855200168622424063,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table5 : rows 86678944559351968301054 [86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2520768511,2305843009213693951] cand5 = true := by decide +kernel
def cand6 : List ℕ := [23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,195035016846043096142056797243441151,1329227995784915872903807058132860927,3120165949427263795884615450654408703,3120560269536689539626236040294973441,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table6 : rows 618970019642690137449562112 [618970019642690137449562111,2305843009213693951,2520768511,4292484804902911,2305551638373467647,3463375619296291979263,86678944559351968301053] cand6 = true := by decide +kernel
def cand7 : List ℕ := [162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,1329227995784915872903807058132860927,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table7 : rows 23249985795741450336770981888 [23249985795741450336770981887,86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2305843009213693951,618970019642690137449562111] cand7 = true := by decide +kernel
def cand8 : List ℕ := [324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,1329227995784915872903807058132860927,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table8 : rows 162259276829213363391578010288128 [162259276829213363391578010288127,618970019642690137449562111,2305843009213693951,4292484804902911,2305551638373467647,3463375619296291979263,86678944559351968301053,23249985795741450336770981887] cand8 = true := by decide +kernel
def cand9 : List ℕ := [47652253713179370855200168622424063,158364737272662148719341616446308351,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table9 : rows 324518553658426726783156020051968 [324518553658426726783156020051967,23249985795741450336770981887,86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2305843009213693951,162259276829213363391578010288127] cand9 = true := by decide +kernel
def cand10 : List ℕ := [158364737272662148719341616446308351,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table10 : rows 47652253713179370855200168622424064 [47652253713179370855200168622424063,162259276829213363391578010288127,2305843009213693951,4292484804902911,2305551638373467647,3463375619296291979263,23249985795741450336770981887,324518553658426726783156020051967] cand10 = true := by decide +kernel
def cand11 : List ℕ := [170141183460469231731687303715884105727]
set_option maxRecDepth 32768 in
theorem table11 : rows 158364737272662148719341616446308352 [158364737272662148719341616446308351,324518553658426726783156020051967,23249985795741450336770981887,3463375619296291979263,2305551638373467647,2305843009213693951,162259276829213363391578010288127,47652253713179370855200168622424063] cand11 = true := by decide +kernel
def cand12 : List ℕ := []
set_option maxRecDepth 32768 in
theorem table12 : rows 170141183460469231731687303715884105728 [170141183460469231731687303715884105727,47652253713179370855200168622424063,162259276829213363391578010288127,2305843009213693951,2305551638373467647,3463375619296291979263,23249985795741450336770981887,324518553658426726783156020051967,158364737272662148719341616446308351] cand12 = true := by decide +kernel
set_option maxRecDepth 32768 in
theorem tail12 : Exact 170141183460469231731687303715884105728 866 [170141183460469231731687303715884105727,47652253713179370855200168622424063,162259276829213363391578010288127,2305843009213693951,2305551638373467647,3463375619296291979263,23249985795741450336770981887,324518553658426726783156020051967,158364737272662148719341616446308351] [] := terminal table12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail11 : Exact 158364737272662148719341616446308352 739 [158364737272662148719341616446308351,324518553658426726783156020051967,23249985795741450336770981887,3463375619296291979263,2305551638373467647,2305843009213693951,162259276829213363391578010288127,47652253713179370855200168622424063] [170141183460469231731687303715884105727] :=
  step (p:=170141183460469231731687303715884105727) (qs:=[]) (w:=1) (i:=127) (F:=[158364737272662148719341616446308351,324518553658426726783156020051967,23249985795741450336770981887,3463375619296291979263,2305551638373467647,2305843009213693951,162259276829213363391578010288127,47652253713179370855200168622424063]) table11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail10 : Exact 47652253713179370855200168622424064 674 [47652253713179370855200168622424063,162259276829213363391578010288127,2305843009213693951,4292484804902911,2305551638373467647,3463375619296291979263,23249985795741450336770981887,324518553658426726783156020051967] [158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=158364737272662148719341616446308351) (qs:=[40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=4292484804902911) (i:=65) (F:=[47652253713179370855200168622424063,162259276829213363391578010288127,2305843009213693951,2305551638373467647,3463375619296291979263,23249985795741450336770981887,324518553658426726783156020051967]) table10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail9 : Exact 324518553658426726783156020051968 635 [324518553658426726783156020051967,23249985795741450336770981887,86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2305843009213693951,162259276829213363391578010288127] [47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=47652253713179370855200168622424063) (qs:=[158364737272662148719341616446308351,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=86678944559351968301053) (i:=39) (F:=[324518553658426726783156020051967,23249985795741450336770981887,3463375619296291979263,2305551638373467647,4292484804902911,2305843009213693951,162259276829213363391578010288127]) table9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail8 : Exact 162259276829213363391578010288128 616 [162259276829213363391578010288127,618970019642690137449562111,2305843009213693951,4292484804902911,2305551638373467647,3463375619296291979263,86678944559351968301053,23249985795741450336770981887] [324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=324518553658426726783156020051967) (qs:=[47652253713179370855200168622424063,158364737272662148719341616446308351,1329227995784915872903807058132860927,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=618970019642690137449562111) (i:=19) (F:=[162259276829213363391578010288127,2305843009213693951,4292484804902911,2305551638373467647,3463375619296291979263,86678944559351968301053,23249985795741450336770981887]) table8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail7 : Exact 23249985795741450336770981888 509 [23249985795741450336770981887,86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2305843009213693951,618970019642690137449562111] [162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=162259276829213363391578010288127) (qs:=[324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,1329227995784915872903807058132860927,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=1) (i:=107) (F:=[23249985795741450336770981887,86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2305843009213693951,618970019642690137449562111]) table7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail6 : Exact 618970019642690137449562112 446 [618970019642690137449562111,2305843009213693951,2520768511,4292484804902911,2305551638373467647,3463375619296291979263,86678944559351968301053] [23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=23249985795741450336770981887) (qs:=[2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,195035016846043096142056797243441151,1329227995784915872903807058132860927,3120165949427263795884615450654408703,3120560269536689539626236040294973441,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=2520768511) (i:=63) (F:=[618970019642690137449562111,2305843009213693951,4292484804902911,2305551638373467647,3463375619296291979263,86678944559351968301053]) table6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail5 : Exact 86678944559351968301054 357 [86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2520768511,2305843009213693951] [618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=618970019642690137449562111) (qs:=[23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,47652253713179370855200168622424063,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=1) (i:=89) (F:=[86678944559351968301053,3463375619296291979263,2305551638373467647,4292484804902911,2520768511,2305843009213693951]) table5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail4 : Exact 43339472279675984150528 356 [43339472279675984150527,2305843009213693951,2520768511,4292484804902911,2305551638373467647,3463375619296291979263] [86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=86678944559351968301053) (qs:=[618970019642690137449562111,23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,3495960864190867396146673460969503,55935373827053878338346775375512063,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,14319455699725792854616774496131088383,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=43339472279675984150527) (i:=1) (F:=[2305843009213693951,2520768511,4292484804902911,2305551638373467647,3463375619296291979263]) table4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail3 : Exact 3463375619296291979264 337 [3463375619296291979263,2305551638373467647,4292484804902911,2520768511,82663483199455231,2305843009213693951] [43339472279675984150527,86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=43339472279675984150527) (qs:=[618970019642690137449562111,11361182621283381189156012031,23249985795741450336770981887,2975622128894103809246650171903,22691940726515142934733564936191,162259276829213363391578010288127,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,170141183460469231731687303715884105727]) (w:=82663483199455231) (i:=19) (F:=[3463375619296291979263,2305551638373467647,4292484804902911,2520768511,2305843009213693951]) table3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail2 : Exact 2305843009213693952 308 [2305843009213693951,82663483199455231,6451039797247,2520768511,4292484804902911,2305551638373467647] [3463375619296291979263,43339472279675984150527,86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=3463375619296291979263) (qs:=[43339472279675984150527,226975784586201791153045503,618970019642690137449562111,11361182621283381189156012031,23249985795741450336770981887,545648012680451050024409759743,2975622128894103809246650171903,14875085018641320585005990150143,22691940726515142934733564936191,162259276829213363391578010288127,158364737272662148719341616446308351,195035016846043096142056797243441151,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,146471273099370659898981244987731083263,170141183460469231731687303715884105727]) (w:=6451039797247) (i:=29) (F:=[2305843009213693951,82663483199455231,2520768511,4292484804902911,2305551638373467647]) table2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail1 : Exact 2305551638373467648 247 [2305551638373467647,4292484804902911,2520768511,6451039797247,82663483199455231] [2305843009213693951,3463375619296291979263,43339472279675984150527,86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=2305843009213693951) (qs:=[3463375619296291979263,43339472279675984150527,226975784586201791153045503,618970019642690137449562111,11361182621283381189156012031,23249985795741450336770981887,545648012680451050024409759743,2975622128894103809246650171903,14875085018641320585005990150143,22691940726515142934733564936191,162259276829213363391578010288127,158364737272662148719341616446308351,3120165949427263795884615450654408703,40541372741801510072151453810254938111,81072499709027295943791101826010456063,146471273099370659898981244987731083263,170141183460469231731687303715884105727]) (w:=1) (i:=61) (F:=[2305551638373467647,4292484804902911,2520768511,6451039797247,82663483199455231]) table1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tail0 : Exact 82663483199455232 238 [82663483199455231,6451039797247,2147477503,2096893,2520768511,4292484804902911] [2305551638373467647,2305843009213693951,3463375619296291979263,43339472279675984150527,86678944559351968301053,618970019642690137449562111,23249985795741450336770981887,162259276829213363391578010288127,324518553658426726783156020051967,47652253713179370855200168622424063,158364737272662148719341616446308351,170141183460469231731687303715884105727] :=
  step (p:=2305551638373467647) (qs:=[2305843009213693951,9222206553493870591,43306349341146464263,3463375619296291979263,43339472279675984150527,28368469111222888973729791,90808780789004632889931751,226975784586201791153045503,618970019642690137449562111,4951148610681989480541323263,11361182621283381189156012031,23249985795741450336770981887,464845076679842482299298906111,545648012680451050024409759743,1454051776751145814933649752063,14875085018641320585005990150143,22691940726515142934733564936191,40559693357274161898594467053567,162238773429096647594377868214271,162259276829213363391578010288127,181513106025102682547921253890023,1298070500209126141184484797579263,2474136343659280272795261759880831,71510343640846815227427165896179711,158364737272662148719341616446308351,390020743678407974654742842511982591,2236401052255475951753736610725559801,2974269544043014223704207031217160063,40541372741801510072151453810254938111,62382744791963196303105521992570241023,118917209568634608974997712176015730687,146471273099370659898981244987731083263,170141183460469231731687303715884105727,324290926790902686537642968881785995263]) (w:=4503030543698179) (i:=9) (F:=[82663483199455231,6451039797247,2520768511,4292484804902911]) table0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) tail1
end PrimeSeventeenMaximum

-- @seventeen-stage {"module":"MaximumPrefix","imports":["MaximumRows"],"header":"import MaximumRows\n","sha256":"4569c213ff30bf0b6084c91cc0a8c1f73d28ada400d5c7d488e5f6949b3218f4"}
/-! Strip the already forced 27 smallest primes. -/
namespace PrimeSeventeenMaximum
theorem stop27 : Given 82663483199455232 238 [82663483199455231,6451039797247,2147477503,2096893,2520768511,4292484804902911] [] extra := fun R _ st lim h => tail0 R st lim h
theorem stop26 : Given 4292484804902912 197 [4292484804902911,2520768511,2096893,37591,2147477503,6451039797247] [82663483199455231] extra :=
  given_back (w:=37591) (i:=41) (F:=[4292484804902911,2520768511,2096893,2147477503,6451039797247]) (by decide +kernel) (by decide +kernel) stop27
theorem stop25 : Given 6451039797248 164 [6451039797247,2147477503,37591,499711,2096893,2520768511] [4292484804902911,82663483199455231] extra :=
  given_back (w:=499711) (i:=33) (F:=[6451039797247,2147477503,37591,2096893,2520768511]) (by decide +kernel) (by decide +kernel) stop26
theorem stop24 : Given 2520768512 149 [2520768511,196870111,2096893,499711,37591,2147477503] [6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=196870111) (i:=15) (F:=[2520768511,2096893,499711,37591,2147477503]) (by decide +kernel) (by decide +kernel) stop25
theorem stop23 : Given 2147477504 136 [2147477503,307711,37591,499711,2096893,196870111] [2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=307711) (i:=13) (F:=[2147477503,37591,499711,2096893,196870111]) (by decide +kernel) (by decide +kernel) stop24
theorem stop22 : Given 196870112 125 [196870111,2096893,499711,37591,307711,1048573] [2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1048573) (i:=11) (F:=[196870111,2096893,499711,37591,307711]) (by decide +kernel) (by decide +kernel) stop23
theorem stop21 : Given 6152192 120 [6152191,1048573,307711,37591,499711,2096893] [196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=6152191) (i:=5) (F:=[1048573,307711,37591,499711,2096893]) (by decide +kernel) (by decide +kernel) stop22
theorem stop20 : Given 2096894 107 [2096893,499711,37591,751,307711,1048573] [6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=751) (i:=13) (F:=[2096893,499711,37591,307711,1048573]) (by decide +kernel) (by decide +kernel) stop21
theorem stop19 : Given 1048574 106 [1048573,307711,751,37591,499711,1048447] [2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1048447) (i:=1) (F:=[1048573,307711,751,37591,499711]) (by decide +kernel) (by decide +kernel) stop20
theorem stop18 : Given 1048448 105 [1048447,499711,37591,751,307711,524287] [1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=524287) (i:=1) (F:=[1048447,499711,37591,751,307711]) (by decide +kernel) (by decide +kernel) stop19
theorem stop17 : Given 524288 98 [524287,307711,8191,751,37591,499711] [1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=8191) (i:=7) (F:=[524287,307711,751,37591,499711]) (by decide +kernel) (by decide +kernel) stop18
theorem stop16 : Given 499712 79 [499711,37591,751,8191,307711] [524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1) (i:=19) (F:=[499711,37591,751,8191,307711]) (by decide +kernel) (by decide +kernel) stop17
theorem stop15 : Given 307712 66 [307711,8191,61,751,37591] [499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=61) (i:=13) (F:=[307711,8191,751,37591]) (by decide +kernel) (by decide +kernel) stop16
theorem stop14 : Given 37592 57 [37591,751,61,601,8191] [307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=601) (i:=9) (F:=[37591,751,61,8191]) (by decide +kernel) (by decide +kernel) stop15
theorem stop13 : Given 8192 54 [8191,601,61,37,127,751] [37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=4699) (i:=3) (F:=[8191,601,61,751]) (by decide +kernel) (by decide +kernel) stop14
theorem stop12 : Given 752 41 [751,127,37,61,601] [8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1) (i:=13) (F:=[751,127,37,61,601]) (by decide +kernel) (by decide +kernel) stop13
theorem stop11 : Given 602 37 [601,61,37,47,127] [751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=47) (i:=4) (F:=[601,61,37,127]) (by decide +kernel) (by decide +kernel) stop12
theorem stop10 : Given 128 36 [127,47,37,7,43,61] [601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=301) (i:=1) (F:=[127,47,37,61]) (by decide +kernel) (by decide +kernel) stop11
theorem stop9 : Given 62 29 [61,43,7,37,47] [127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1) (i:=7) (F:=[61,43,7,37,47]) (by decide +kernel) (by decide +kernel) stop10
theorem stop8 : Given 48 28 [47,37,7,31,43] [61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=31) (i:=1) (F:=[47,37,7,43]) (by decide +kernel) (by decide +kernel) stop9
theorem stop7 : Given 44 24 [43,31,3,7,37] [47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=3) (i:=4) (F:=[43,31,7,37]) (by decide +kernel) (by decide +kernel) stop8
theorem stop6 : Given 38 22 [37,7,3,11,31] [43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=11) (i:=2) (F:=[37,7,3,31]) (by decide +kernel) (by decide +kernel) stop7
theorem stop5 : Given 32 21 [31,11,3,7,19] [37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=19) (i:=1) (F:=[31,11,3,7]) (by decide +kernel) (by decide +kernel) stop6
theorem stop4 : Given 20 16 [19,7,3,11] [31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1) (i:=5) (F:=[19,7,3,11]) (by decide +kernel) (by decide +kernel) stop5
theorem stop3 : Given 12 14 [11,5,3,7] [19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=5) (i:=2) (F:=[11,3,7]) (by decide +kernel) (by decide +kernel) stop4
theorem stop2 : Given 8 12 [7,3,3,5] [11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=3) (i:=2) (F:=[7,3,5]) (by decide +kernel) (by decide +kernel) stop3
theorem stop1 : Given 6 9 [5,3,3] [7,11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=1) (i:=3) (F:=[5,3,3]) (by decide +kernel) (by decide +kernel) stop2
theorem stop0 : Given 5 8 [3,3,3] [5,7,11,19,31,37,43,47,61,127,601,751,8191,37591,307711,499711,524287,1048447,1048573,2096893,6152191,196870111,2147477503,2520768511,6451039797247,4292484804902911,82663483199455231] extra :=
  given_back (w:=3) (i:=1) (F:=[3,3]) (by decide +kernel) (by decide +kernel) stop1
end PrimeSeventeenMaximum

-- @seventeen-stage {"module":"MaximumResult","imports":["MaximumPrefix","Classified"],"header":"import MaximumPrefix\nimport Classified\n","sha256":"acd2ea7a6bcf8d8603e9d6fb17fef6d205f42cd2d6a203ec57a2f3d31985f053"}
/-! A unique 39-prime maximizer of the ratio in the reviewed bounded seed-17 problem. -/
namespace PrimeSeventeenMaximum
open Finset SeventeenClass PrimePrefix

theorem ratio_as_product {U : Finset ℕ} (pos : ∀ p ∈ U, 0<p) :
    ratio U = ((256:ℚ)/459)*total U := by
  have expr (p : ℕ) (hp : p ∈ U) : factor p*(p:ℚ)=(p:ℚ)+1 := by
    have h : (0:ℚ)<p := by exact_mod_cast pos p hp
    unfold factor
    field_simp
  have gp : total U * (∏ p ∈ U,(p:ℚ)) = ∏ p ∈ U,((p:ℚ)+1) := by
    unfold total
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl expr
  have pp : (0:ℚ)<∏ p ∈ U,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast pos p hp)
  unfold ratio
  push_cast
  apply (div_eq_iff (mul_ne_zero (by norm_num) pp.ne')).2
  rw [←gp]
  ring

theorem maximum_rigid {U : Finset ℕ} (bound : bounded U)
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (ledger : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) (better : ratio maximal ≤ ratio U) :
    U=maximal := by
  have pos : 0 < 459*(∏p∈U,p) := Nat.mul_pos (by decide) (Finset.prod_pos (fun p h => (pr p h).1.pos))
  have low : (2:ℚ)^56/(2^56+1) ≤ ratio maximal := by decide +kernel
  have hh := (div_le_div_iff₀ (by positivity : 0<(2:ℚ)^56+1) (by exact_mod_cast pos)).mp (low.trans better)
  have hnat : 2^56*(459*(∏p∈U,p)) ≤ (256*(∏p∈U,(p+1)))*(2^56+1) := by exact_mod_cast hh
  have near : Band U := by simpa only [Band,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hnat
  have starts := (unique_prefix pr ledger short).1.mp near
  obtain ⟨e,he⟩ := (SeventeenCore.ledger_iff _ _).mp ledger
  have he' : (∏p∈U,(p+1)) ∣ 2^e*27*(∏p∈U,p) := by simpa only [Nat.mul_assoc] using he
  have st : Feasible U [3,3,3] 5 (17*[3,3,3].prod) (2^8) := by
    refine ⟨fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,?_,?_,?_,?_,⟨e,he'⟩,short,near⟩
    · intro q h
      have hq : q=3 := by simpa using h
      exact hq ▸ Nat.prime_three
    · intro q h hu
      have hq : q=3 := by simpa using h
      have := (pr q hu).2.1
      omega
    · intro q h hu
      change q ∈ insert 3 ({17,23,137,547}:Finset ℕ) at h
      rcases Finset.mem_insert.mp h with eq|hm
      · have := (pr q hu).2.1; omega
      · exact (pr q hu).2.2 hm
    · intro q h
      obtain ⟨hp,gt,_⟩ := pr q h
      have ne : q ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ hp)
      omega
  have gain_id : gain (witness++extra) = total maximal := by decide +kernel
  rw [ratio_as_product (fun p hp => (candidate_primes p hp).1.pos),
      ratio_as_product (fun p hp => (pr p hp).1.pos)] at better
  have ge : total maximal ≤ total U := le_of_mul_le_mul_left better (by norm_num)
  exact stop0 U starts st bound (gain_id.le.trans ge)

theorem unique_maximum {U : Finset ℕ} (bound : bounded U)
    (pr : ∀ p ∈ U, p.Prime ∧ 3<p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (ledger : (∏p∈U,((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏p∈U,p))
    (short : 256*(∏p∈U,(p+1)) < 459*(∏p∈U,p)) :
    ratio U ≤ ratio maximal ∧ (ratio U = ratio maximal ↔ U=maximal) := by
  have rigid := maximum_rigid bound pr ledger short
  constructor
  · by_contra! h
    exact (lt_irrefl _) ((rigid h.le) ▸ h)
  · exact ⟨fun eq => rigid eq.ge, fun eq => congrArg ratio eq⟩
end PrimeSeventeenMaximum
#print axioms PrimeSeventeenMaximum.unique_maximum
#print axioms PrimeSeventeenMaximum.maximum_rigid
#print axioms PrimeSeventeenMaximum.candidate_primes
#print axioms PrimeSeventeenMaximum.candidate_ledger
#print axioms PrimeSeventeenMaximum.exact_value
#print axioms PrimeSeventeenMaximum.candidate_bounds
