import research.ArithmeticFolkmanCertificates
import research.ArithmeticFolkmanShapes

/-!
# Arithmetic Ramsey classification over ordered rings

The midpoint and separation certificates use only addition, multiplication by
integer coefficients, and positivity. Consequently the classification applies
over the reals, rationals, integers, and any strictly ordered commutative ring
with a linear order. The Ramsey property is stated in terms of ordinary
two-colorings of the nine ordered points.
-/
namespace ArithmeticFolkman.Geometry.Ordered
open Finset ArithmeticFolkman.NineIncidence

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def ramsey {n : ℕ} (x : Fin n → K) : Prop := ∀ c : Fin n → Bool,
  ∃ i j k : Fin n, i<j ∧ j<k ∧ x i+x k=2*x j ∧ c i=c j ∧ c i=c k

private def dotK (v : Gaps) (g : Fin 8 → K) : K := ∑ i, (v i : K)*g i
private def coordK (g : Fin 8 → K) (j : ℕ) := dotK (pre j) g
private def gapsK (x : Fin 9 → K) (i : Fin 8) := x i.succ-x i.castSucc

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma coord_eq (x : Fin 9 → K) (i : Fin 9) :
    coordK (gapsK x) i.val=x i-x 0 := by
  fin_cases i <;> simp [coordK,dotK,pre,gapsK,Fin.sum_univ_succ] <;> ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma eq_row (r : ℕ) (g : Fin 8 → K) :
    dotK (row r) g = coordK g (triple r).1 + coordK g (triple r).2.2 - 2 * coordK g (triple r).2.1 := by
  simp [dotK,row,coordK,sub_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma blend_vanish (T : Terms) (g : Fin 8 → K) (h : ∀ t∈T, dotK (row t.1) g=0) :
    dotK (blend T) g=0 := by
  induction T with
  | nil => simp [dotK,blend]
  | cons t T ih =>
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have first := h t (List.mem_cons_self ..)
    have eq : dotK (blend (t::T)) g = (t.2 : K)*dotK (row t.1) g + dotK (blend T) g := by
      simp [dotK,blend,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    rw [eq,tail,first]; ring

private noncomputable def truths (g : Fin 8 → K) := encode 84 ((Icc 1 84).filter fun j => dotK (row (j-1)) g=0)

private lemma truth_iff (g : Fin 8 → K) {r : ℕ} (h : r<84) :
    (truths g).getLsbD r = true ↔ dotK (row r) g=0 := by
  rw [truths,bit_encode _ h]
  simp [show r+1≤84 by omega]

private lemma compatible {m : BitVec 84} {T : Terms} {g : Fin 8 → K} (va : allowed m T=true)
    (sub : contained m (truths g)=true) : dotK (blend T) g=0 := by
  apply blend_vanish
  intro t ht
  have bit := decode_succ.mp (contained_iff.mp sub (decode_succ.mpr (List.all_eq_true.mp va t ht)))
  exact (truth_iff _ (BitVec.lt_of_getLsbD bit)).mp bit

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma rel_eval (s : List ℕ) (pivot i : Fin 8) (g : Fin 8 → K) :
    dotK (relation s pivot i) g=g i-(component s i : K)*g pivot := by
  simp [dotK,relation,sub_mul,Finset.sum_sub_distrib,unit]

private lemma sound (c : Certificate) (ok : check c=true) (g : Fin 8 → K) (pos : ∀ i,0<g i)
    (present : contained c.mask (truths g)=true) :
    ∃ s∈shapes, ∃ u : K, 0<u ∧ ∀ i, g i=(component s i : K)*u := by
  rcases c with ⟨m,e⟩
  cases e with
  | pos t =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨va,nonneg⟩,j,hj⟩ := ok
    have zero := compatible va present
    have gt : 0<dotK (blend t) g := Finset.sum_pos'
      (fun i _ => mul_nonneg (by exact_mod_cast nonneg i) (pos i).le)
      ⟨j,mem_univ _,mul_pos (by exact_mod_cast hj) (pos j)⟩
    exact (lt_irrefl _ (zero ▸ gt)).elim
  | rigid k pivot lines =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    let s := shapes[k]?.getD []
    refine ⟨s,by simp [s,List.getElem?_eq_getElem ok.1],g pivot,pos pivot,?_⟩
    intro i
    let l := lines[i.val]?.getD (0,[])
    obtain ⟨hp,va,vr⟩ := ok.2 i
    have positive : 0<(l.1:K) := by exact_mod_cast hp
    have zero := compatible va present
    have vec : blend l.2 = fun j => (l.1:ℤ)*relation s pivot i j := funext vr
    rw [vec] at zero
    have factor : (l.1:K)*dotK (relation s pivot i) g=0 := by
      simpa [dotK,Finset.mul_sum,mul_assoc] using zero
    have eq := (mul_eq_zero.mp factor).resolve_left positive.ne'
    rwa [rel_eval,sub_eq_zero] at eq

private theorem listed : ∀ a b c : Fin 9, a<b → b<c →
    ∃ r : Fin 84, triple r.val=(a.val,b.val,c.val) := by decide +kernel

private lemma hits {x : Fin 9 → K} (h : ramsey x) (c : ℕ) :
    truths (gapsK x) &&& monoMask c ≠ 0 := by
  obtain ⟨i,j,k,ij,jk,mid,hij,hik⟩ := h (fun v => c.testBit v.val)
  obtain ⟨r,rt⟩ := listed i j k ij jk
  have t := (truth_iff (gapsK x) r.isLt).mpr (by
    rw [eq_row,rt]; simp only [coord_eq]; linear_combination mid)
  have m := (mono_bit c r.isLt).mpr (by simp only [mono,rt]; rw [←hij,←hik]; simp)
  intro eq
  have atBit := congrArg (fun a : BitVec 84 => a.getLsbD r.val) eq
  change (truths (gapsK x) &&& monoMask c).getLsbD r.val=(0 : BitVec 84).getLsbD r.val at atBit
  rw [BitVec.getLsbD_and,t,m] at atBit
  simp [BitVec.getLsbD] at atBit

private lemma normalize {x : Fin 9 → K} (inc : StrictMono x) (h : ramsey x) :
    ∃ s∈shapes, ∃ d : K, 0<d ∧ ∀ i, x i=x 0+d*(point s i : K) := by
  let m := truths (gapsK x)
  have cnf : testColors.all (fun p => (m &&& p.2) != 0)=true := by
    apply List.all_eq_true.mpr
    intro p hp
    have eq := beq_iff_eq.mp (List.all_eq_true.mp color_data p hp)
    simpa [m,eq] using hits h p.1
  have forced := NineIncidence.force m cnf
  rw [←link_masks] at forced
  obtain ⟨_,hb,hy⟩ := List.any_eq_true.mp forced
  obtain ⟨B,inB,rfl⟩ := List.mem_map.mp hb
  obtain ⟨_,hs,used⟩ := List.any_eq_true.mp hy
  obtain ⟨c,inC,rfl⟩ := List.mem_map.mp hs
  obtain ⟨s,hs,d,hd,eq⟩ := sound c (List.all_eq_true.mp (List.all_eq_true.mp all_verified B inB) c inC)
    (gapsK x) (fun i => sub_pos.mpr (inc (by simp))) used
  refine ⟨s,hs,d,hd,?_⟩
  intro i
  have scaled : coordK (gapsK x) i.val = ((coord (component s) i.val : ℤ) : K) * d := by
    simp only [coordK,dotK,coord,dot,eq,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]
  rw [coord_eq,coordinates hs] at scaled
  push_cast at scaled
  linear_combination scaled

private lemma natural_ramsey {y : Fin 9 → ℕ} (inc : StrictMono y) (h : ¬paint 2 (univ.image y))
    (c : Fin 9 → Bool) : ∃ i j k, i<j ∧ j<k ∧ y i+y k=2*y j ∧ c i=c j ∧ c i=c k := by
  classical
  let B : Fin 2 → Finset ℕ := fun b => (univ.filter fun i => c i = decide (b=1)).image y
  have cover : univ.image y ⊆ univ.biUnion B := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    cases bit : c i with
    | false => exact mem_biUnion.mpr ⟨0,mem_univ _,mem_image.mpr ⟨i,by simp [bit],rfl⟩⟩
    | true => exact mem_biUnion.mpr ⟨1,mem_univ _,mem_image.mpr ⟨i,by simp [bit],rfl⟩⟩
  have no : ¬∀ b, (B b : Set ℕ).IsAPOfLengthFree 3 := fun all => h ⟨B,cover,all⟩
  push Not at no
  obtain ⟨b,bad⟩ := no
  have existsAP : ∃ a d : ℕ, 0<d ∧ ∀ i<3, a+i*d ∈ B b := by
    by_contra absent
    exact bad (by simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1<3) absent)
  obtain ⟨a,d,hd,all⟩ := existsAP
  obtain ⟨i,ci,eqi⟩ := mem_image.mp (all 0 (by decide))
  obtain ⟨j,cj,eqj⟩ := mem_image.mp (all 1 (by decide))
  obtain ⟨k,ck,eqk⟩ := mem_image.mp (all 2 (by decide))
  exact ⟨i,j,k,inc.lt_iff_lt.mp (by omega),inc.lt_iff_lt.mp (by omega),by omega,
    (mem_filter.mp ci).2.trans (mem_filter.mp cj).2.symm,(mem_filter.mp ci).2.trans (mem_filter.mp ck).2.symm⟩

private lemma increasing_shapes : shapes.all (fun s => decide (∀ i : Fin 8, point s i.castSucc <point s i.succ))=true := by decide +kernel

private lemma affine_mid (a d : K) (hd : 0<d) (b c e : ℕ) :
    (a+d*b)+(a+d*e)=2*(a+d*c) ↔ b+e=2*c := by
  constructor
  · intro h
    have eq : d*((b:K)+e-2*c)=0 := by linear_combination h
    have zero := (mul_eq_zero.mp eq).resolve_left hd.ne'
    have natural : (b:K)+e=2*c := sub_eq_zero.mp zero
    exact_mod_cast natural
  · intro h
    have lifted : (b:K)+e=2*c := by exact_mod_cast h
    linear_combination d*lifted

/-- Classification over any linearly ordered, strictly ordered commutative ring,
including the real line. The 24 ordered lists include reflected orientations. -/
theorem nine_ramsey {x : Fin 9 → K} (inc : StrictMono x) :
    ramsey x ↔ ∃ s∈shapes, ∃ a d : K, 0<d ∧ ∀ i, x i=a+d*(point s i : K) := by
  constructor
  · intro h
    obtain ⟨s,hs,d,hd,eq⟩ := normalize inc h
    exact ⟨s,hs,x 0,d,hd,eq⟩
  · rintro ⟨s,hs,a,d,hd,eq⟩ c
    have sorted := Fin.strictMono_iff_lt_succ.mpr (of_decide_eq_true (List.all_eq_true.mp increasing_shapes s hs))
    obtain ⟨i,j,k,ij,jk,mid,hij,hik⟩ := natural_ramsey sorted (members hs).1 c
    refine ⟨i,j,k,ij,jk,?_,hij,hik⟩
    rw [eq i,eq j,eq k]
    exact (affine_mid a d hd _ _ _).mpr mid

def fourFree {F : Type*} [Semiring F] (y : Fin 9 → F) : Prop :=
  ∀ i j k l : Fin 9, i<j → j<k → k<l → y i+y k=2*y j → y j+y l≠2*y k

private instance {y : Fin 9 → ℕ} : Decidable (fourFree y) := by unfold fourFree; infer_instance

private lemma four_data : shapes.all (fun s => decide (fourFree (point s) ↔ s=left ∨ s=right))=true := by decide +kernel

private lemma affine_four {x : Fin 9 → K} {s : List ℕ} {a d : K} (hd : 0<d)
    (eq : ∀ i, x i=a+d*(point s i : K)) : fourFree x ↔ fourFree (point s) := by
  have mid (i j k : Fin 9) : x i+x k=2*x j ↔ point s i+point s k=2*point s j := by
    rw [eq i,eq j,eq k]; exact affine_mid a d hd _ _ _
  constructor
  · intro h i j k l ij jk kl first last
    exact h i j k l ij jk kl ((mid ..).mpr first) ((mid ..).mpr last)
  · intro h i j k l ij jk kl first last
    exact h i j k l ij jk kl ((mid ..).mp first) ((mid ..).mp last)

/-- Only the normalized pattern 0,2,4,8,9,14,16,18,28 and its reflection
are both Ramsey and four-progression-free, also for arbitrary real coordinates. -/
theorem nine_four_free {x : Fin 9 → K} (inc : StrictMono x) :
    ramsey x ∧ fourFree x ↔ ∃ s, (s=left ∨ s=right) ∧
      ∃ a d : K, 0<d ∧ ∀ i, x i=a+d*(point s i : K) := by
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨s,hs,a,d,hd,eq⟩ := (nine_ramsey inc).mp h
    have chart := of_decide_eq_true (List.all_eq_true.mp four_data s hs)
    exact ⟨s,chart.mp ((affine_four hd eq).mp f),a,d,hd,eq⟩
  · rintro ⟨s,sh,a,d,hd,eq⟩
    have hs : s∈shapes := by rcases sh with rfl|rfl; exact both_shapes.1; exact both_shapes.2
    have chart := of_decide_eq_true (List.all_eq_true.mp four_data s hs)
    exact ⟨(nine_ramsey inc).mpr ⟨s,hs,a,d,hd,eq⟩,(affine_four hd eq).mpr (chart.mpr sh)⟩

private def step (s : List ℕ) (i : Fin 8) := point s i.succ - point s i.castSucc

private theorem size_table : shapes.all (fun s => decide (
    (∀ i, 1 ≤ step s i) ∧ (∃ i, step s i=1) ∧ step s 7≤28*step s 0))=true := by decide +kernel

private theorem unique_table : shapes.all (fun s => shapes.all (fun t =>
    decide ((∀ i : Fin 9, point s i=point t i) → s=t)))=true := by decide +kernel

private lemma sizes {s} (hs : s∈shapes) :
    (∀ i, 1 ≤ step s i) ∧ (∃ i,step s i=1) ∧ step s 7≤28*step s 0 :=
  of_decide_eq_true (List.all_eq_true.mp size_table s hs)

private lemma scale_gap {x : Fin 9 → K} {s : List ℕ} {a d : K} (hs : s∈shapes)
    (eq : ∀ i, x i=a+d*(point s i : K)) (i : Fin 8) :
    x i.succ-x i.castSucc = d*(step s i : K) := by
  have h := of_decide_eq_true (List.all_eq_true.mp increasing_shapes s hs) i
  rw [eq i.succ,eq i.castSucc,step,Nat.cast_sub h.le]; ring

/-- All 24 normalized types are distinct up to positive dilation and
translation, also over non-Archimedean ordered rings. -/
theorem unique_type {s t : List ℕ} (hs : s∈shapes) (ht : t∈shapes) {a b d e : K}
    (hd : 0<d) (he : 0<e) (eq : ∀ i, a+d*(point s i : K)=b+e*(point t i : K)) :
    a=b ∧ d=e ∧ s=t := by
  have aa : a=b := by simpa [point] using eq 0
  let x := fun i : Fin 9 => a+d*(point s i : K)
  have seq (i : Fin 8) : d*(step s i : K)=e*(step t i : K) :=
    (scale_gap (x:=x) hs (fun _ => rfl) i).symm.trans (scale_gap ht eq i)
  obtain ⟨j,hj⟩ := (sizes hs).2.1
  obtain ⟨k,hk⟩ := (sizes ht).2.1
  have ed : e≤d := by
    have hh := seq j
    rw [hj,Nat.cast_one,mul_one] at hh
    calc e = e*1 := (mul_one _).symm
         _ ≤ e*(step t j : K) := mul_le_mul_of_nonneg_left (by exact_mod_cast (sizes ht).1 j) he.le
         _ = d := hh.symm
  have de : d≤e := by
    have hh := seq k
    rw [hk,Nat.cast_one,mul_one] at hh
    calc d = d*1 := (mul_one _).symm
         _ ≤ d*(step s k : K) := mul_le_mul_of_nonneg_left (by exact_mod_cast (sizes hs).1 k) hd.le
         _ = e := hh
  obtain rfl := aa
  obtain rfl := le_antisymm de ed
  refine ⟨rfl,rfl,?_⟩
  apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp unique_table s hs) t ht)
  intro i
  have h := mul_left_cancel₀ hd.ne' (add_left_cancel (eq i))
  exact_mod_cast h

/-- Eight arbitrarily spaced points in an ordered ring admit a two-coloring
that avoids monochromatic three-term progressions. -/
theorem eight_colorable {x : Fin 8 → K} (inc : StrictMono x) : ¬ramsey x := by
  intro fail
  let v := x 1-x 0
  have positive : 0<v := sub_pos.mpr (inc (by decide : (0:Fin 8)<1))
  let y : Fin 9 → K := Fin.lastCases (x 7+29*v) x
  have cast_eq (i : Fin 8) : y i.castSucc=x i := by simp [y]
  have last : y 8=x 7+29*v :=
    Fin.lastCases_last (n:=8) (motive:=fun _ => K) (last:=x 7+29*v) (cast:=x)
  have sorted : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change y (7:Fin 8).castSucc<y 8
      rw [cast_eq,last]; linarith
    · change y j.castSucc.castSucc<y j.succ.castSucc
      rw [cast_eq,cast_eq]; exact inc (by simp)
  have bad : ramsey y := by
    intro c
    obtain ⟨i,j,k,ij,jk,mid,hij,hik⟩ := fail (fun v => c v.castSucc)
    exact ⟨i.castSucc,j.castSucc,k.castSucc,by simpa,by simpa,by simpa only [cast_eq],hij,hik⟩
  obtain ⟨s,hs,a,d,hd,eq⟩ := (nine_ramsey sorted).mp bad
  have first := scale_gap hs eq (0:Fin 8)
  have finalGap := scale_gap hs eq (7:Fin 8)
  change y (1:Fin 8).castSucc-y (0:Fin 8).castSucc=_ at first
  change y 8-y (7:Fin 8).castSucc=_ at finalGap
  rw [cast_eq,cast_eq] at first
  rw [last,cast_eq] at finalGap
  have lim : (step s 7 : K)≤28*(step s 0 : K) := by exact_mod_cast (sizes hs).2.2
  have res := mul_le_mul_of_nonneg_left lim hd.le
  rw [show d*(28*(step s 0 : K))=28*(d*(step s 0 : K)) by ring,←first,←finalGap] at res
  dsimp [v] at positive res
  linarith

end ArithmeticFolkman.Geometry.Ordered
