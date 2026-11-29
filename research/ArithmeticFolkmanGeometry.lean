import research.ArithmeticFolkmanMasks

/-!
# Arithmetic certificates for nine ordered points

A true midpoint relation is a homogeneous linear equation in the eight
positive gaps. A certificate gives either a linear combination with all
coefficients nonnegative and one positive, or eight equations fixing the
gaps up to a common positive multiplier. The finite data are checked against
these rules in the companion file. The search engines are outside the proof.
-/

namespace ArithmeticFolkman.Geometry

open Finset

abbrev Gaps := Fin 8 → ℤ
abbrev Terms := List (ℕ × ℤ)

def triples : Array (ℕ × ℕ × ℕ) := #[(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,1,8),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,2,7),(0,2,8),(0,3,4),(0,3,5),(0,3,6),(0,3,7),(0,3,8),(0,4,5),(0,4,6),(0,4,7),(0,4,8),(0,5,6),(0,5,7),(0,5,8),(0,6,7),(0,6,8),(0,7,8),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,7),(1,2,8),(1,3,4),(1,3,5),(1,3,6),(1,3,7),(1,3,8),(1,4,5),(1,4,6),(1,4,7),(1,4,8),(1,5,6),(1,5,7),(1,5,8),(1,6,7),(1,6,8),(1,7,8),(2,3,4),(2,3,5),(2,3,6),(2,3,7),(2,3,8),(2,4,5),(2,4,6),(2,4,7),(2,4,8),(2,5,6),(2,5,7),(2,5,8),(2,6,7),(2,6,8),(2,7,8),(3,4,5),(3,4,6),(3,4,7),(3,4,8),(3,5,6),(3,5,7),(3,5,8),(3,6,7),(3,6,8),(3,7,8),(4,5,6),(4,5,7),(4,5,8),(4,6,7),(4,6,8),(4,7,8),(5,6,7),(5,6,8),(5,7,8),(6,7,8)]
def triple (r : ℕ) : ℕ × ℕ × ℕ := triples[r]?.getD (0,0,0)

def shapes : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 2], [2, 1, 1, 1, 1, 2, 2, 2], [2, 2, 1, 1, 1, 1, 2, 2], [2, 2, 1, 1, 2, 2, 2, 4], [2, 2, 2, 1, 1, 1, 1, 2], [2, 2, 4, 1, 5, 2, 2, 10], [4, 1, 1, 1, 1, 2, 2, 4], [4, 1, 1, 2, 2, 1, 1, 4], [4, 1, 1, 2, 2, 2, 4, 8], [4, 2, 1, 1, 1, 1, 2, 4], [4, 2, 1, 1, 2, 2, 2, 6], [4, 2, 1, 1, 2, 2, 4, 4], [4, 2, 2, 1, 1, 1, 1, 4], [4, 2, 2, 1, 1, 2, 4, 8], [4, 2, 2, 2, 1, 1, 2, 2], [4, 2, 2, 2, 1, 1, 4, 4], [4, 3, 1, 1, 1, 1, 3, 4], [4, 4, 1, 1, 2, 2, 2, 4], [4, 4, 2, 2, 1, 1, 2, 4], [6, 2, 2, 2, 1, 1, 2, 4], [8, 4, 2, 1, 1, 2, 2, 4], [8, 4, 2, 2, 2, 1, 1, 4], [10, 2, 2, 5, 1, 4, 2, 2]]

def component (s : List ℕ) (i : Fin 8) : ℤ := (s[i.val]?.getD 0 : ℕ)

def classified (g : Gaps) : Prop :=
  ∃ s∈shapes, ∃ u : ℤ, 0<u ∧ ∀ i, g i = component s i * u

def pre (j : ℕ) (i : Fin 8) : ℤ := if i.val<j then 1 else 0

def dot (v g : Gaps) : ℤ := ∑ i, v i * g i

def coord (g : Gaps) (j : ℕ) : ℤ := dot (pre j) g

def row (r : ℕ) (i : Fin 8) : ℤ :=
  let t := triple r
  pre t.1 i + pre t.2.2 i - 2 * pre t.2.1 i

theorem eval_row (r : ℕ) (g : Gaps) :
    dot (row r) g = coord g (triple r).1 + coord g (triple r).2.2 - 2*coord g (triple r).2.1 := by
  simp [row,dot,coord,sub_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum]

def blend (T : Terms) (i : Fin 8) : ℤ := (T.map fun t => t.2 * row t.1 i).sum

theorem blend_zero (T : Terms) (g : Gaps) (h : ∀ t∈T, dot (row t.1) g=0) :
    dot (blend T) g=0 := by
  induction T with
  | nil => simp [dot,blend]
  | cons t T ih =>
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have first := h t (List.mem_cons_self ..)
    have eq : dot (blend (t::T)) g = t.2 * dot (row t.1) g + dot (blend T) g := by
      simp [dot,blend,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    simp [eq,tail,first]

def truth (g : Gaps) : BitVec 84 :=
  encode 84 ((Icc 1 84).filter fun j => dot (row (j-1)) g=0)

theorem truth_bit (g : Gaps) {r : ℕ} (h : r<84) :
    (truth g).getLsbD r = true ↔ dot (row r) g = 0 := by
  rw [truth,bit_encode _ h]
  simp [show r+1≤84 by omega]

def allowed (m : BitVec 84) (T : Terms) : Bool := T.all fun t => m.getLsbD t.1

theorem allowed_zero {m : BitVec 84} {T : Terms} {g : Gaps} (va : allowed m T=true)
    (sub : contained m (truth g)=true) : dot (blend T) g=0 := by
  apply blend_zero
  intro t ht
  have present := List.all_eq_true.mp va t ht
  have bit := decode_succ.mp (contained_iff.mp sub (decode_succ.mpr present))
  exact (truth_bit _ (BitVec.lt_of_getLsbD bit)).mp bit

def unit (j i : Fin 8) : ℤ := if j=i then 1 else 0

def relation (s : List ℕ) (pivot i j : Fin 8) : ℤ :=
  unit i j - component s i * unit pivot j

theorem eval_relation (s : List ℕ) (pivot i : Fin 8) (g : Gaps) :
    dot (relation s pivot i) g = g i - component s i * g pivot := by
  simp [dot,relation,sub_mul,Finset.sum_sub_distrib,unit]

inductive Evidence where
  | pos (terms : Terms)
  | rigid (shape : ℕ) (pivot : Fin 8) (relations : List (ℕ × Terms))
  deriving Inhabited

structure Certificate where
  mask : BitVec 84
  evidence : Evidence
  deriving Inhabited

def check (c : Certificate) : Bool :=
  match c.evidence with
  | .pos t => allowed c.mask t && decide (∀ i, 0≤blend t i) && decide (∃ i, 0<blend t i)
  | .rigid k pivot lines =>
    let s := shapes[k]?.getD []
    decide (k<shapes.length) && decide (∀ i : Fin 8,
      let l := lines[i.val]?.getD (0,[])
      0<l.1 ∧ allowed c.mask l.2=true ∧ ∀ j, blend l.2 j = (l.1:ℤ) * relation s pivot i j)

theorem check_sound (c : Certificate) (ok : check c = true) (g : Gaps)
    (pos : ∀ i, 0<g i) (present : contained c.mask (truth g)=true) : classified g := by
  rcases c with ⟨m,e⟩
  cases e with
  | pos t =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨va,nonneg⟩,j,hj⟩ := ok
    have zero := allowed_zero va present
    have gt : 0 < dot (blend t) g := Finset.sum_pos'
      (fun i _ => mul_nonneg (nonneg i) (pos i).le) ⟨j,mem_univ _,mul_pos hj (pos j)⟩
    omega
  | rigid k pivot lines =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    let s := shapes[k]?.getD []
    have smem : s ∈ shapes := by
      simp [s,List.getElem?_eq_getElem ok.1]
    refine ⟨s,smem,g pivot,pos pivot,?_⟩
    intro i
    let l := lines[i.val]?.getD (0,[])
    obtain ⟨hp,va,vr⟩ := ok.2 i
    have positive : 0 < (l.1:ℤ) := by exact_mod_cast hp
    have zero : dot (blend l.2) g=0 := allowed_zero va present
    have vec : blend l.2 = fun j => (l.1:ℤ)*relation s pivot i j := funext vr
    rw [vec] at zero
    have factor : (l.1:ℤ) * dot (relation s pivot i) g=0 := by
      simpa [dot,Finset.mul_sum,mul_assoc] using zero
    have eq := (mul_eq_zero.mp factor).resolve_left positive.ne'
    rw [eval_relation] at eq
    omega

def gapsOf (x : Fin 9 → ℕ) (i : Fin 8) : ℤ := (x i.succ : ℤ) - x i.castSucc

theorem gaps_pos (x : Fin 9 → ℕ) (h : StrictMono x) (i : Fin 8) : 0 < gapsOf x i := by
  have hh : x i.castSucc < x i.succ := h (by simp)
  dsimp [gapsOf]
  omega

theorem coord_gaps (x : Fin 9 → ℕ) (i : Fin 9) :
    coord (gapsOf x) i.val = (x i : ℤ)-x 0 := by
  fin_cases i <;> norm_num [coord,dot,pre,gapsOf,Fin.sum_univ_succ] <;> ring_nf <;> first | rfl | (change (x (8:Fin 9):ℤ) - x 0 = -(x 0 : ℤ) + (x (8:Fin 9):ℤ); ring)

def mono (color : ℕ) (r : ℕ) : Bool :=
  let t := triple r
  (color.testBit t.1 == color.testBit t.2.1) && (color.testBit t.1 == color.testBit t.2.2)

def monoMask (c : ℕ) : BitVec 84 := encode 84 ((Icc 1 84).filter fun j => mono c (j-1))

theorem mono_bit (c : ℕ) {r : ℕ} (h : r<84) :
    (monoMask c).getLsbD r = true ↔ mono c r = true := by
  rw [monoMask,bit_encode _ h]
  simp [show r+1≤84 by omega]

private theorem exhaust_triples : ∀ a b c : Fin 9, a<b → b<c →
    ∃ r : Fin 84, triple r.val=(a.val,b.val,c.val) := by decide +kernel

/-- An uncolorable ordered nine-point set hits a monochromatic midpoint
equation in every numerical coloring of its index set. -/
theorem color_hit {x : Fin 9 → ℕ} (inc : StrictMono x) (fail : ¬paint 2 (univ.image x))
    (color : ℕ) : truth (gapsOf x) &&& monoMask color ≠ 0 := by
  classical
  let B : Fin 2 → Finset ℕ := fun c => (univ.filter fun i : Fin 9 =>
    color.testBit i.val = decide (c=1)).image x
  have cover : univ.image x ⊆ univ.biUnion B := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    cases hb : color.testBit i.val with
    | false => exact mem_biUnion.mpr ⟨0,mem_univ _,mem_image.mpr ⟨i,by simp [hb],rfl⟩⟩
    | true => exact mem_biUnion.mpr ⟨1,mem_univ _,mem_image.mpr ⟨i,by simp [hb],rfl⟩⟩
  have nonfree : ¬∀ c, (B c : Set ℕ).IsAPOfLengthFree 3 := fun h => fail ⟨B,cover,h⟩
  push Not at nonfree
  obtain ⟨c,hc⟩ := nonfree
  have ex : ∃ a d : ℕ, 0<d ∧ ∀ i<3, a+i*d ∈ B c := by
    by_contra no
    exact hc (by simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1<3) no)
  obtain ⟨a,d,hd,all⟩ := ex
  obtain ⟨i,hi,hxi⟩ := mem_image.mp (all 0 (by decide))
  obtain ⟨j,hj,hxj⟩ := mem_image.mp (all 1 (by decide))
  obtain ⟨k,hk,hxk⟩ := mem_image.mp (all 2 (by decide))
  simp only [zero_mul,add_zero,one_mul] at hxi hxj
  have ij : i<j := inc.lt_iff_lt.mp (by omega)
  have jk : j<k := inc.lt_iff_lt.mp (by omega)
  obtain ⟨r,ht⟩ := exhaust_triples i j k ij jk
  have yes : (truth (gapsOf x)).getLsbD r.val=true := by
    apply (truth_bit _ r.isLt).mpr
    rw [eval_row,ht]
    simp only [coord_gaps]
    omega
  have yesColor : (monoMask color).getLsbD r.val=true := by
    apply (mono_bit _ r.isLt).mpr
    simp only [mono,ht,(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hk).2]
    simp
  intro eqn
  have h := congrArg (fun m : BitVec 84 => m.getLsbD r.val) eqn
  change (truth (gapsOf x) &&& monoMask color).getLsbD r.val = (0:BitVec 84).getLsbD r.val at h
  rw [BitVec.getLsbD_and,yes,yesColor] at h
  simpa [BitVec.getLsbD] using h

end ArithmeticFolkman.Geometry
