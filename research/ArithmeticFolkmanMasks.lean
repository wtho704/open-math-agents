import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

/-!
# Finite certificates for arithmetic Folkman numbers

Bits of index i represent the integer i+1. A shift-intersection tests an entire
arithmetic progression at once. The lemmas below identify the finite test with
the project's progression-free and arbitrary-palette definitions.
-/

namespace ArithmeticFolkman

open Finset

def paint (q : ℕ) (X : Finset ℕ) : Prop :=
  ∃ B : Fin q → Finset ℕ, X ⊆ univ.biUnion B ∧
    ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3

def bad (q N : ℕ) : Prop :=
  ∃ X : Finset ℕ, X ⊆ Icc 1 N ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬ paint q X

def decode {w : ℕ} (m : BitVec w) : Finset ℕ :=
  (Icc 1 w).filter (fun v => m.getLsbD (v-1))

def encode (w : ℕ) (X : Finset ℕ) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin w => decide (j.val+1 ∈ X))).cast (by simp)

theorem decode_succ {w : ℕ} {m : BitVec w} {i : ℕ} :
    i+1 ∈ decode m ↔ m.getLsbD i = true := by
  simp only [decode, mem_filter, mem_Icc, Nat.add_sub_cancel]
  constructor
  · exact And.right
  · intro h
    have := BitVec.lt_of_getLsbD h
    exact ⟨⟨by omega,by omega⟩,h⟩

theorem bit_encode {w i : ℕ} (X : Finset ℕ) (hi : i<w) :
    (encode w X).getLsbD i = decide (i+1∈X) := by
  simp only [encode,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

theorem decode_subset {w : ℕ} (m : BitVec w) : decode m ⊆ Icc 1 w := filter_subset _ _

theorem decode_encode_subset (w : ℕ) (X : Finset ℕ) : decode (encode w X) ⊆ X := by
  intro v hv
  have bounds := mem_Icc.mp (decode_subset _ hv)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  exact of_decide_eq_true ((bit_encode X (by omega : i<w)).symm.trans (decode_succ.mp hv))

theorem decode_encode {w : ℕ} {X : Finset ℕ} (inside : X ⊆ Icc 1 w) :
    decode (encode w X) = X := by
  apply Subset.antisymm (decode_encode_subset ..)
  intro v hv
  have bounds := mem_Icc.mp (inside hv)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  exact decode_succ.mpr ((bit_encode X (by omega : i<w)).trans (decide_eq_true hv))

theorem decode_or {w : ℕ} (x y : BitVec w) : decode (x ||| y) = decode x ∪ decode y := by
  ext v
  cases v with
  | zero => simp [decode]
  | succ i => simp [decode_succ,BitVec.getLsbD_or]

def contained {w : ℕ} (x y : BitVec w) : Bool := (x &&& y) == x

theorem contained_iff {w : ℕ} {x y : BitVec w} :
    contained x y = true ↔ decode x ⊆ decode y := by
  simp only [contained,beq_iff_eq,BitVec.eq_of_getLsbD_eq_iff,BitVec.getLsbD_and]
  constructor
  · intro h v hv
    have bounds := mem_Icc.mp (decode_subset _ hv)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
    have bit := decode_succ.mp hv
    have he := h i (BitVec.lt_of_getLsbD bit)
    exact decode_succ.mpr (by simpa [bit] using he)
  · intro h i hi
    cases hh : x.getLsbD i with
    | false => simp
    | true => simpa using decode_succ.mp (h (decode_succ.mpr hh))

def run {w : ℕ} (m : BitVec w) (d : ℕ) : ℕ → BitVec w
  | 0 => m
  | k+1 => run m d k &&& (m >>> ((k+1)*d))

theorem run_bit {w : ℕ} (m : BitVec w) (d k i : ℕ) :
    (run m d k).getLsbD i = true ↔ ∀ j ≤ k, m.getLsbD (i+j*d) = true := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [run,BitVec.getLsbD_and,Bool.and_eq_true,BitVec.getLsbD_ushiftRight,ih]
    constructor
    · rintro ⟨prev,last⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | before
      · simpa [Nat.add_comm] using last
      · exact prev j (by omega)
    · intro all
      exact ⟨fun j hj => all j (by omega),by simpa [Nat.add_comm] using all (k+1) le_rfl⟩

def clean {w : ℕ} (k : ℕ) (m : BitVec w) : Bool :=
  (List.range (w/(k-1))).all fun j => run m (j+1) (k-1) == 0

theorem clean_iff {w k : ℕ} (m : BitVec w) (hk : 1 < k) :
    clean k m = true ↔ (decode m : Set ℕ).IsAPOfLengthFree k := by
  constructor
  · intro hc
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP hk
    rintro ⟨a,d,hd,all⟩
    have ha : a ∈ decode m := by simpa using all 0 (by omega)
    have first := mem_Icc.mp (decode_subset m ha)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have endpt := mem_Icc.mp (decode_subset m (all (k-1) (by omega)))
    have hend : i+1+(k-1)*(j+1) ≤ w := endpt.2
    have length : j+1 ≤ w/(k-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]; omega)
    have zeros := beq_iff_eq.mp ((List.all_eq_true.mp hc) j (List.mem_range.mpr (by omega)))
    have bit := (run_bit m (j+1) (k-1) i).mpr (fun h hh => decode_succ.mp
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all h (by omega)))
    simp [zeros] at bit
  · intro free
    apply List.all_eq_true.mpr
    intro j _
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    rw [show BitVec.getLsbD (0 : BitVec w) i = false by simp [BitVec.getLsbD]]
    cases hh : (run m (j+1) (k-1)).getLsbD i with
    | false => rfl
    | true =>
      exfalso
      apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step hk free
      refine ⟨i+1,j+1,by omega,?_⟩
      intro h hh'
      have bit := (run_bit m (j+1) (k-1) i).mp hh h (by omega)
      change i+1+h*(j+1)∈decode m
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using decode_succ.mpr bit

theorem free_subset {k : ℕ} {X Y : Finset ℕ} (sub : X ⊆ Y)
    (hy : (Y : Set ℕ).IsAPOfLengthFree k) : (X : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hAP
  exact hy T (hT.trans (show (X : Set ℕ) ⊆ Y from sub)) hAP

theorem paint_subset {q : ℕ} {X Y : Finset ℕ} (sub : X ⊆ Y) : paint q Y → paint q X := by
  rintro ⟨B,h,hB⟩
  exact ⟨B,sub.trans h,hB⟩

theorem paint_two_iff {w : ℕ} (m : BitVec w) : paint 2 (decode m) ↔
    ∃ x y : BitVec w, clean 3 x = true ∧ clean 3 y = true ∧ contained m (x ||| y) = true := by
  classical
  constructor
  · rintro ⟨B,cover,colors⟩
    refine ⟨encode w (B 0),encode w (B 1),
      (clean_iff _ (by decide)).mpr (free_subset (decode_encode_subset ..) (colors 0)),
      (clean_iff _ (by decide)).mpr (free_subset (decode_encode_subset ..) (colors 1)),?_⟩
    apply contained_iff.mpr
    rw [decode_or]
    intro v hv
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp (cover hv)
    have bounds := mem_Icc.mp (decode_subset m hv)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
    have bit : i+1 ∈ decode (encode w (B b)) :=
      decode_succ.mpr ((bit_encode _ (by omega : i<w)).trans (decide_eq_true hb))
    fin_cases b
    · exact mem_union_left _ bit
    · exact mem_union_right _ bit
  · rintro ⟨x,y,fx,fy,cv⟩
    let B : Fin 2 → Finset ℕ := fun i => if i=0 then decode x else decode y
    refine ⟨B,?_,?_⟩
    · intro v hv
      have h := contained_iff.mp cv hv
      rw [decode_or,mem_union] at h
      rcases h with hx|hy
      · exact mem_biUnion.mpr ⟨0,mem_univ _,by simpa [B] using hx⟩
      · exact mem_biUnion.mpr ⟨1,mem_univ _,by simpa [B] using hy⟩
    · intro i
      fin_cases i
      · simpa [B] using (clean_iff _ (by decide)).mp fx
      · simpa [B] using (clean_iff _ (by decide)).mp fy

end ArithmeticFolkman
