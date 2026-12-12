import OMAReductions.R_mo_514729_R5

/-!
A mask is a subset of the first m=n+1 indices. Each two-mask fibre
has a unique pair of nonempty disjoint differences A,B, oriented
by an injective code. For any such pair every subset of the remaining
indices gives one fibre. This accounts for the multiplicity in both
the entropy loss and the two bounds.
-/

namespace PairCount
open Finset OMA.S_mo_514729
noncomputable section

def W (n k : ℕ) (p : ℝ) := p^k * (1-p)^(n-k)

def E (n : ℕ) (g : Finset ℕ → ℝ) (p : ℝ) :=
  ∑ s ∈ (range n).powerset, W n s.card p * g s

def val (w : ℕ → ℕ) (s : Finset ℕ) := ∑ i ∈ s, w i
def supp (w : ℕ → ℕ) (n : ℕ) := (range n).powerset.image (val w)

def law (w : ℕ → ℕ) (n x : ℕ) (p : ℝ) :=
  E n (fun s => if val w s = x then 1 else 0) p

def ent (w : ℕ → ℕ) (n : ℕ) (p : ℝ) :=
  -(∑ x ∈ supp w n, law w n x p * Real.log (law w n x p))

lemma sub_card {s : Finset ℕ} {n : ℕ} (hs : s ∈ (range n).powerset) : s.card ≤ n :=
  (Finset.card_le_card (mem_powerset.mp hs)).trans_eq (card_range _)

lemma fresh {s : Finset ℕ} {n : ℕ} (hs : s ∈ (range n).powerset) : n ∉ s :=
  fun hn => Nat.lt_irrefl _ (mem_range.mp (mem_powerset.mp hs hn))

lemma E_succ (n : ℕ) (g : Finset ℕ → ℝ) (p : ℝ) :
    E (n+1) g p = (1-p)*E n g p + p*E n (fun s => g (insert n s)) p := by
  unfold E
  rw [range_add_one,sum_powerset_insert (notMem_range_self),mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s hs
    have hk := sub_card hs
    unfold W
    rw [show n+1-s.card = n-s.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro s hs
    rw [card_insert_of_notMem (fresh hs)]
    unfold W
    rw [Nat.add_sub_add_right,pow_succ]
    ring

@[simp] lemma E_const (n : ℕ) (r p : ℝ) :
    E n (fun _ => r) p = r := by
  induction n with
  | zero => simp [E,W]
  | succ n ih =>
    rw [E_succ,ih]
    ring

lemma E_add (n : ℕ) (g h : Finset ℕ → ℝ) (p : ℝ) :
    E n (fun s => g s+h s) p = E n g p + E n h p := by
  simp [E,mul_add,sum_add_distrib]

lemma E_smul (n : ℕ) (g : Finset ℕ → ℝ) (r p : ℝ) :
    E n (fun s => r*g s) p = r*E n g p := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma E_congr {n : ℕ} {f g : Finset ℕ → ℝ} {p : ℝ}
    (h : ∀ s ∈ (range n).powerset, f s = g s) : E n f p = E n g p := by
  exact sum_congr rfl fun s hs => by rw [h s hs]

lemma E_linear (n : ℕ) (a : ℕ → ℝ) (p : ℝ) :
    E n (fun s => ∑ i ∈ s, a i) p = p*∑ i ∈ range n, a i := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ]
    have he : E n (fun s => ∑ i ∈ insert n s, a i) p =
        E n (fun s => a n + ∑ i ∈ s, a i) p :=
      E_congr fun s hs => sum_insert (fresh hs)
    rw [he,E_add,E_const,ih,sum_range_succ]
    ring

lemma E_card (n : ℕ) (p : ℝ) :
    E n (fun s => (s.card:ℝ)) p = p*n := by
  simpa using E_linear n (fun _ => 1) p

def pair (k : ℕ) := (k:ℝ)*((k:ℝ)-1)/2

lemma E_pair (n : ℕ) (p : ℝ) : E n (fun s => pair s.card) p = p^2*pair n := by
  induction n with
  | zero => simp [E,pair]
  | succ n ih =>
    rw [E_succ]
    have he : E n (fun s => pair (insert n s).card) p =
        E n (fun s => pair s.card + (s.card:ℝ)) p := by
      apply E_congr
      intro s hs
      rw [card_insert_of_notMem (fresh hs)]
      unfold pair
      push_cast
      ring
    rw [he, E_add, ih, E_card]
    unfold pair
    push_cast
    ring

lemma val_mem (w : ℕ → ℕ) (n : ℕ) {s : Finset ℕ} (hs : s ∈ (range n).powerset) : val w s ∈ supp w n :=
  mem_image_of_mem (val w) hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-514729.R2.lean#L10-L49 (via LTS Wiki)
theorem mass_reflection {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) (p : ℝ) (i : ℕ) (hi : i < a n) :
    mass a p n i = mass a (1-p) n (a n - 1 - i) := by
  induction n generalizing i with
  | zero =>
    rw [h0] at hi ⊢
    interval_cases i <;> norm_num [mass]
  | succ n ih =>
    let w := a n
    let N := a (n+1)
    let d := N-w
    let j := N-1-i
    change i<N at hi
    have hw : w ≤ N := ha (Nat.le_succ n)
    have hj : j<N := by dsimp [j]; omega
    have e₁ : (if i<w then mass a p n i else 0) =
        (if d ≤ j ∧ j<N then mass a (1-p) n (j-d) else 0) := by
      by_cases h : i<w
      · have hjd : d ≤ j := by dsimp [d,j]; omega
        have hid : j-d=w-1-i := by dsimp [d,j]; omega
        simp only [h, hjd, hj, and_self, if_true, hid]
        exact ih _ h
      · have hjd : ¬ d ≤ j := by dsimp [d,j]; omega
        simp [h,hjd]
    have e₂ : (if d ≤ i ∧ i<N then mass a p n (i-d) else 0) =
        (if j<w then mass a (1-p) n j else 0) := by
      by_cases h : d ≤ i
      · have hwj : j<w := by dsimp [d,j] at *; omega
        have hwi : i-d<w := by dsimp [d] at *; omega
        have heq : w-1-(i-d)=j := by dsimp [d,j] at *; omega
        simp only [h,hi,hwj,and_self,if_true]
        simpa only [← heq] using ih (i-d) hwi
      · have hwj : ¬ j<w := by dsimp [d,j] at *; omega
        simp [h,hwj]
    change p*(if i<w then mass a p n i else 0) +
        (1-p)*(if d ≤ i ∧ i<N then mass a p n (i-d) else 0) =
      (1-p)*(if j<w then mass a (1-p) n j else 0) +
        (1-(1-p))*(if d ≤ j ∧ j<N then mass a (1-p) n (j-d) else 0)
    rw [e₁,e₂]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-514729.R2.lean#L51-L61 (via LTS Wiki)
theorem entropy_reflection {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) (p : ℝ) : entropy a n p = entropy a n (1-p) := by
  unfold entropy
  congr 1
  let f (i : ℕ) := mass a (1-p) n i * Real.log (mass a (1-p) n i)
  calc
    _ = ∑ i ∈ Finset.range (a n), f (a n-1-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mass_reflection ha h0 n p i (Finset.mem_range.mp hi)]
    _ = _ := Finset.sum_range_reflect f (a n)

variable {a : ℕ → ℕ}
def weights (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => a (n+1)-a n

lemma weights_pos (ha : StrictMono a) (j : ℕ) : 0 < weights a j := by
  cases j with
  | zero => simp [weights]
  | succ j => rw [weights]; exact Nat.sub_pos_of_lt (ha (Nat.lt_succ_self j))

lemma weights_sum (ha : StrictMono a) (h0 : a 0=2) (n : ℕ) :
    val (weights a) (range (n+1)) + 1 = a n := by
  unfold val
  induction n with
  | zero => simp [weights,h0]
  | succ n ih =>
    rw [sum_range_succ,weights.eq_2]
    have h : a n < a (n+1) := ha (Nat.lt_succ_self n)
    omega

lemma subset_range (ha : StrictMono a) (h0 : a 0=2) (n : ℕ) :
    supp (weights a) (n+1) ⊆ range (a n) := by
  intro i hi
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  have hh : val (weights a) s ≤ val (weights a) (range (n+1)) :=
    sum_le_sum_of_subset (mem_powerset.mp hs)
  rw [mem_range]
  have := weights_sum ha h0 n
  omega

lemma missing (w : ℕ → ℕ) (n i : ℕ) (p : ℝ) (hi : i ∉ supp w n) : law w n i p = 0 := by
  unfold law E
  apply sum_eq_zero
  intro s hs
  have hne : val w s ≠ i := fun he => hi (he ▸ val_mem w n hs)
  simp [hne]

lemma law_step (w : ℕ → ℕ) (p : ℝ) (n i : ℕ) :
    law w (n+1) i p = (1-p)*law w n i p +
      p*(if w n ≤ i then law w n (i-w n) p else 0) := by
  unfold law
  rw [E_succ]
  congr 2
  by_cases h : w n ≤ i
  · rw [if_pos h]
    apply E_congr
    intro s hs
    have he : val w (insert n s) = w n + val w s := sum_insert (fresh hs)
    simp only [he, show w n + val w s = i ↔ val w s = i-w n by omega]
  · rw [if_neg h]
    refine Eq.trans (E_congr ?_) (E_const n 0 p)
    intro s hs
    have he : val w (insert n s) = w n + val w s := sum_insert (fresh hs)
    rw [he,if_neg (by omega)]

lemma mass_law (ha : StrictMono a) (h0 : a 0=2) (p : ℝ) (n i : ℕ) (hi : i < a n) :
    mass a (1-p) n i = law (weights a) (n+1) i p := by
  induction n generalizing i with
  | zero =>
    rw [h0] at hi
    rw [law_step]
    interval_cases i <;> norm_num [mass,law,E,W,val,weights]
  | succ n ih =>
    rw [mass,law_step,weights.eq_2]
    have hh : (if i < a n then mass a (1-p) n i else 0) = law (weights a) (n+1) i p := by
      split
      · exact ih _ (by assumption)
      · symm
        apply missing
        exact fun h => by have := mem_range.mp (subset_range ha h0 n h);omega
    have hc : a n < a (n+1) := ha (Nat.lt_succ_self n)
    simp only [hh,hi,and_true,sub_sub_cancel]
    by_cases h : a (n+1)-a n ≤ i
    · rw [if_pos h,if_pos h,ih _ (by omega)]
    · simp [h]

theorem entropy_eq (ha : StrictMono a) (h0 : a 0=2) (n : ℕ) :
    entropy a n = ent (weights a) (n+1) := by
  funext p
  rw [entropy_reflection ha.monotone h0]
  unfold entropy ent
  congr 1
  rw [sum_subset (subset_range ha h0 n) (by
     intro i _ hi
     rw [missing _ _ _ _ hi,zero_mul])]
  apply sum_congr rfl
  intro i hi
  rw [mass_law ha h0 p n i (mem_range.mp hi)]

abbrev Mask := Finset ℕ

def fibre (w : ℕ → ℕ) (n i : ℕ) :=
  (range n).powerset.filter (fun s => val w s=i)

def two (w : ℕ → ℕ) (n : ℕ) := ∀ i ∈ supp w n, (fibre w n i).card ≤ 2

section
variable {n i : ℕ} {w : ℕ → ℕ} {s : Mask}

lemma mem_fibre : s ∈ fibre w n i ↔ s ⊆ range n ∧ val w s=i := by
  simp [fibre]

lemma fibre_nonempty (hi : i ∈ supp w n) : (fibre w n i).Nonempty := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  exact ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩

lemma fibre_sum (w : ℕ → ℕ) (n : ℕ) (g : Mask → ℝ) :
    ∑ i ∈ supp w n, ∑ s ∈ fibre w n i, g s = ∑ s ∈ (range n).powerset, g s := by
  exact sum_fiberwise_of_maps_to (fun _ hs => val_mem w n hs) g

lemma fibre_law (w : ℕ → ℕ) (n i : ℕ) (p : ℝ) :
    law w n i p = ∑ s ∈ fibre w n i, W n s.card p := by
  simp [law,E,fibre,sum_filter,mul_ite]

lemma half_W {j : ℕ} (hj : j ≤ n) : W n j (1/2) = 1/(2:ℝ)^n := by
  rw [W,show 1-(1:ℝ)/2=1/2 by norm_num,← pow_add,Nat.add_sub_of_le hj,one_div,inv_pow,one_div]

lemma half_count (w : ℕ → ℕ) (n i : ℕ) :
    (2:ℝ)^n * law w n i (1/2) = ((fibre w n i).card:ℝ) := by
  rw [fibre_law,mul_sum]
  have h (s : Mask) (hs : s ∈ fibre w n i) : (2:ℝ)^n*W n s.card (1/2)=1 := by
    rw [half_W (sub_card (mem_filter.mp hs).1)]
    field_simp
  rw [sum_congr rfl h]
  simp

theorem two_of_half {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0=2)
    (h : ∀ i < a n, (2:ℝ)^(n+1)*OMA.S_mo_514729.mass a (1/2) n i ≤ 2) :
    two (weights a) (n+1) := by
  intro i hi
  have hi' := mem_range.mp (subset_range ha h0 n hi)
  have he := mass_law ha h0 (1/2) n i hi'
  rw [show 1-(1:ℝ)/2=1/2 by norm_num] at he
  have hb := h i hi'
  rw [he,half_count] at hb
  exact_mod_cast hb

lemma val_pos (hw : ∀ j, 0 < w j) (hs : s.Nonempty) : 0 < val w s :=
  sum_pos (fun j _ => hw j) hs

end

/-! ## Canonical differences and free coordinates -/

abbrev Dir := Mask × Mask
def code (s : Mask) := Encodable.encode s

def directions (w : ℕ → ℕ) (n : ℕ) : Finset Dir :=
  ((range n).powerset ×ˢ (range n).powerset).filter fun d =>
    Disjoint d.1 d.2 ∧ val w d.1=val w d.2 ∧ code d.1 < code d.2

def free (n : ℕ) (d : Dir) := range n \ (d.1 ∪ d.2)
def out (w : ℕ → ℕ) (d : Dir) (t : Mask) := val w (d.1 ∪ t)

section
variable {n : ℕ} {w : ℕ → ℕ} {d : Dir} {t : Mask}

lemma mem_dir : d ∈ directions w n ↔
    d.1 ⊆ range n ∧ d.2 ⊆ range n ∧ Disjoint d.1 d.2 ∧
    val w d.1=val w d.2 ∧ code d.1 < code d.2 := by
  simp [directions,and_assoc]

lemma free_info (ht : t ∈ (free n d).powerset) :
    t ⊆ range n ∧ Disjoint d.1 t ∧ Disjoint d.2 t := by
  have h := mem_powerset.mp ht
  refine ⟨fun i hi => (mem_sdiff.mp (h hi)).1,?_,?_⟩
  · exact disjoint_left.mpr fun _ hi ht' => (mem_sdiff.mp (h ht')).2 (mem_union_left _ hi)
  · exact disjoint_left.mpr fun _ hi ht' => (mem_sdiff.mp (h ht')).2 (mem_union_right _ hi)

lemma dir_bound (hd : d ∈ directions w n) :
    d.1.card + d.2.card + (free n d).card = n := by
  obtain ⟨h1,h2,h3,_⟩ := mem_dir.mp hd
  have he := union_subset h1 h2
  have hh := card_le_card he
  rw [← card_union_of_disjoint h3,free,card_sdiff_of_subset he,Nat.add_sub_of_le hh,card_range]

lemma dir_pos (hw : ∀ j, 0 < w j) (hd : d ∈ directions w n) :
    d.1.Nonempty ∧ d.2.Nonempty := by
  obtain ⟨_,_,_,he,hc⟩ := mem_dir.mp hd
  rcases d.1.eq_empty_or_nonempty with h1|h1 <;> rcases d.2.eq_empty_or_nonempty with h2|h2
  · simp [h1,h2] at hc
  · have hp := val_pos hw h2
    simp [h1,val] at he
    exact (hp.ne he).elim
  · have hp := val_pos hw h1
    rw [h2,show val w ∅=0 by simp [val]] at he
    exact (hp.ne' he).elim
  · exact ⟨h1,h2⟩

lemma recover (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset) :
    (d.1 ∪ t) \ (d.2 ∪ t) = d.1 ∧ (d.2 ∪ t) \ (d.1 ∪ t) = d.2 ∧
    (d.1 ∪ t) ∩ (d.2 ∪ t) = t := by
  have hab := disjoint_left.mp (mem_dir.mp hd).2.2.1
  obtain ⟨_,ha,hb⟩ := free_info ht
  have hat := disjoint_left.mp ha
  have hbt := disjoint_left.mp hb
  refine ⟨?_,?_,?_⟩ <;> ext i <;> simp only [mem_sdiff,mem_union,mem_inter] <;>
    have hab' : i ∈ d.1 → i ∉ d.2 := (fun hi => hab hi) <;>
    have hat' : i ∈ d.1 → i ∉ t := (fun hi => hat hi) <;>
    have hbt' : i ∈ d.2 → i ∉ t := (fun hi => hbt hi) <;> tauto

end

section
variable {n i : ℕ} {w : ℕ → ℕ} {d : Dir} {t : Mask}

lemma different (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset) :
    d.1 ∪ t ≠ d.2 ∪ t := by
  intro he
  obtain ⟨h1,h2,_⟩ := recover hd ht
  have h := (mem_dir.mp hd).2.2.2.2
  rw [he] at h1 h2
  exact h.ne (congrArg code (h1.symm.trans h2))

lemma val_union {s : Mask} (h : Disjoint s t) : val w (s ∪ t) = val w s + val w t :=
  sum_union h

lemma out_mem (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset) :
    out w d t ∈ supp w n :=
  val_mem _ _ (mem_powerset.mpr (union_subset (mem_dir.mp hd).1 (free_info ht).1))

theorem fibre_out (h : two w n) (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset) :
    fibre w n (out w d t) = {d.1 ∪ t,d.2 ∪ t} := by
  obtain ⟨h1,h2,_,hv,_⟩ := mem_dir.mp hd
  obtain ⟨h3,ha,hb⟩ := free_info ht
  symm
  apply eq_of_subset_of_card_le
  · intro s hs
    rw [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact mem_fibre.mpr ⟨union_subset h1 h3,rfl⟩
    · exact mem_fibre.mpr ⟨union_subset h2 h3,by rw [out,val_union ha,val_union hb,hv]⟩
  · rw [card_pair (different hd ht)]
    exact h _ (out_mem hd ht)

lemma orient {s r : Mask} (hne : s≠r) :
    code (s \ r) < code (r \ s) ∨ code (r \ s) < code (s \ r) := by
  apply lt_or_gt_of_ne
  intro he
  have he' : s \ r = r \ s := Encodable.encode_injective he
  apply hne
  calc
    s = (s \ r) ∪ (s ∩ r) := (sdiff_union_inter _ _).symm
    _ = r := by rw [he',inter_comm,sdiff_union_inter]

lemma from_masks {s r : Mask} (hs : s ∈ fibre w n i) (hr : r ∈ fibre w n i)
    (h : code (s \ r) < code (r \ s)) :
    ∃ d ∈ directions w n, ∃ t ∈ (free n d).powerset, out w d t=i := by
  obtain ⟨hs,hs'⟩ := mem_fibre.mp hs
  obtain ⟨hr,hr'⟩ := mem_fibre.mp hr
  let d : Dir := (s \ r,r \ s)
  have ha : Disjoint (s \ r) (s ∩ r) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  have hb : Disjoint (r \ s) (s ∩ r) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).1
  have he : val w (s \ r) = val w (r \ s) := by
    suffices val w (s \ r) + val w (s ∩ r)=val w (r \ s) + val w (s ∩ r) from add_right_cancel this
    rw [← val_union ha,← val_union hb,sdiff_union_inter,inter_comm,sdiff_union_inter,hs',hr']
  refine ⟨d,mem_dir.mpr ⟨fun _ h' => hs (mem_sdiff.mp h').1,fun _ h' => hr (mem_sdiff.mp h').1,
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1),he,h⟩,
    s ∩ r,mem_powerset.mpr ?_,?_⟩
  · intro j hj
    refine mem_sdiff.mpr ⟨hs (mem_inter.mp hj).1,?_⟩
    intro h'
    rcases mem_union.mp h' with h1|h2
    · exact disjoint_left.mp ha h1 hj
    · exact disjoint_left.mp hb h2 hj
  · change val w ((s \ r) ∪ (s ∩ r))=i
    rw [sdiff_union_inter,hs']

theorem onto_two (hi : (fibre w n i).card=2) :
    ∃ d ∈ directions w n, ∃ t ∈ (free n d).powerset, out w d t=i := by
  obtain ⟨s,r,hne,he⟩ := card_eq_two.mp hi
  have hs : s ∈ fibre w n i := by simp [he]
  have hr : r ∈ fibre w n i := by simp [he]
  rcases orient hne with h|h
  · exact from_masks hs hr h
  · exact from_masks hr hs h

end

section
variable {n : ℕ} {w : ℕ → ℕ} {d e : Dir} {t u : Mask}

lemma order_pair {a b c d : Mask} (hne : a≠b) (h : ({a,b} : Finset Mask)={c,d})
    (h1 : code (a \ b) < code (b \ a)) (h2 : code (c \ d) < code (d \ c)) :
    a=c ∧ b=d := by
  have ha : a=c ∨ a=d := by simpa using (h ▸ (show a ∈ ({a,b} : Finset Mask) by simp) :
    a ∈ ({c,d} : Finset Mask))
  have hb : b=c ∨ b=d := by simpa using (h ▸ (show b ∈ ({a,b} : Finset Mask) by simp) :
    b ∈ ({c,d} : Finset Mask))
  rcases ha with h|h <;> rcases hb with g|g
  · exact (hne (h.trans g.symm)).elim
  · exact ⟨h,g⟩
  · rw [h,g] at h1
    exact (lt_asymm h1 h2).elim
  · exact (hne (h.trans g.symm)).elim

lemma dir_order (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset) :
    code ((d.1 ∪ t) \ (d.2 ∪ t)) < code ((d.2 ∪ t) \ (d.1 ∪ t)) := by
  obtain ⟨h1,h2,_⟩ := recover hd ht
  rw [h1,h2]
  exact (mem_dir.mp hd).2.2.2.2

lemma out_inj (h : two w n)
    (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset)
    (he : e ∈ directions w n) (hu : u ∈ (free n e).powerset)
    (hx : out w d t=out w e u) : d=e ∧ t=u := by
  have hh := fibre_out h hd ht
  rw [hx,fibre_out h he hu] at hh
  obtain ⟨ha,hb⟩ := order_pair (different hd ht) hh.symm (dir_order hd ht) (dir_order he hu)
  obtain ⟨h1,h2,h3⟩ := recover hd ht
  obtain ⟨e1,e2,e3⟩ := recover he hu
  rw [ha,hb] at h1 h2 h3
  exact ⟨Prod.ext (h1.symm.trans e1) (h2.symm.trans e2), h3.symm.trans e3⟩

def doubles (w : ℕ → ℕ) (n : ℕ) :=
  (supp w n).filter fun i => (fibre w n i).card=2

theorem regroup (h : two w n) (F : ℕ → ℝ) :
    ∑ i ∈ doubles w n, F i =
      ∑ d ∈ directions w n, ∑ t ∈ (free n d).powerset, F (out w d t) := by
  let C : Finset (Σ _d : Dir, Mask) :=
    (directions w n).sigma fun d => (free n d).powerset
  symm
  trans ∑ c ∈ C, F (out w c.1 c.2)
  · unfold C;rw [sum_sigma]
  apply sum_bij (fun c _ => out w c.1 c.2)
  · intro c hc
    obtain ⟨hd,ht⟩ := mem_sigma.mp hc
    exact mem_filter.mpr ⟨out_mem hd ht,by rw [fibre_out h hd ht,card_pair (different hd ht)]⟩
  · rintro ⟨d,t⟩ hc ⟨e,u⟩ hc' hx
    obtain ⟨hd,ht⟩ := mem_sigma.mp hc
    obtain ⟨he,hu⟩ := mem_sigma.mp hc'
    obtain ⟨h1,h2⟩ : d=e ∧ t=u := out_inj h hd ht he hu hx
    subst e u
    rfl
  · intro i hi
    obtain ⟨d,hd,t,ht,hx⟩ := onto_two (mem_filter.mp hi).2
    exact ⟨⟨d,t⟩,mem_sigma.mpr ⟨hd,ht⟩,hx⟩
  · intro c hc
    rfl

end

def pieceW (a b : ℕ) (p : ℝ) := p^a*(1-p)^b
def pw (a b : ℕ) := 2/(2:ℝ)^(a+b)

lemma piece_half (a b : ℕ) : pieceW a b (1/2)=pw a b/2 := by
  rw [pieceW,pw,show 1-(1:ℝ)/2=1/2 by norm_num,← pow_add,one_div,inv_pow]
  ring

lemma piece_swap (a b : ℕ) : pw b a=pw a b := by rw [pw,pw,add_comm]

section
variable {n : ℕ} {w : ℕ → ℕ} {d : Dir} {t : Mask}

lemma weight_factor (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset) (p : ℝ) :
    W n (d.1 ∪ t).card p = W (free n d).card t.card p * pieceW d.1.card d.2.card p ∧
    W n (d.2 ∪ t).card p = W (free n d).card t.card p * pieceW d.2.card d.1.card p := by
  have h := dir_bound hd
  have h0 := card_le_card (mem_powerset.mp ht)
  obtain ⟨_,h1,h2⟩ := free_info ht
  rw [card_union_of_disjoint h1,card_union_of_disjoint h2]
  unfold W pieceW
  rw [show n-(d.1.card+t.card)=(free n d).card-t.card+d.2.card by omega,
      show n-(d.2.card+t.card)=(free n d).card-t.card+d.1.card by omega]
  simp only [pow_add]
  constructor <;> ring

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos920.erdos_920.variants.lower_bound_k_ge_5.lean#L50-L82 (via LTS Wiki)
lemma sum_bernoulliMass_eq_one (X : Mask) {p : ℝ}
    (h : p + (1 - p) = 1) :
    (∑ S ∈ X.powerset, W X.card S.card p) = 1 := by
  classical
  -- Group by cardinality and use the binomial theorem.
  have hsum :
      (∑ S ∈ X.powerset, p ^ S.card * (1 - p) ^ (X.card - S.card)) =
        ∑ k ∈ Finset.range (X.card + 1),
          (X.card.choose k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) := by
    classical
    rw [Finset.sum_powerset_apply_card
      (f := fun k => p ^ k * (1 - p) ^ (X.card - k))]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [nsmul_eq_mul]
  unfold W
  rw [hsum]
  have hbinom : (p + (1 - p)) ^ X.card =
      ∑ k ∈ Finset.range (X.card + 1),
        p ^ k * (1 - p) ^ (X.card - k) * (X.card.choose k : ℝ) :=
    add_pow p (1 - p) X.card
  have : (p + (1 - p)) ^ X.card = 1 := by rw [h]; exact one_pow _
  rw [this] at hbinom
  -- Reshape RHS to match.
  have hreshape :
      (∑ k ∈ Finset.range (X.card + 1),
          (X.card.choose k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k))) =
        (∑ k ∈ Finset.range (X.card + 1),
          p ^ k * (1 - p) ^ (X.card - k) * (X.card.choose k : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hreshape, ← hbinom]

def logPart (x : ℝ) := x*Real.log x
def gap (x y : ℝ) := logPart (x+y)-logPart x-logPart y
def loss (a b : ℕ) (p : ℝ) := gap (pieceW a b p) (pieceW b a p)

def excess (w : ℕ → ℕ) (n : ℕ) (p : ℝ) (i : ℕ) :=
  logPart (law w n i p) - ∑ s ∈ fibre w n i, logPart (W n s.card p)

section
variable {n i : ℕ} {w : ℕ → ℕ} {p : ℝ}

lemma word_entropy (n : ℕ) (hp : 0 < p) (hq : p < 1) :
    ∑ s ∈ (range n).powerset, logPart (W n s.card p) = -(n:ℝ)*Real.binEntropy p := by
  have h : ∑ s ∈ (range n).powerset, logPart (W n s.card p) =
      E n (fun s => (Real.log p - Real.log (1-p))*(s.card:ℝ)+(n:ℝ)*Real.log (1-p)) p := by
    unfold E logPart
    refine sum_congr rfl fun s hs => ?_
    congr 1
    rw [W,Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ (sub_pos.mpr hq).ne'),
        Real.log_pow,Real.log_pow,Nat.cast_sub (sub_card hs)]
    ring
  rw [h,E_add,E_smul,E_card,E_const,Real.binEntropy,Real.log_inv,Real.log_inv]
  ring

lemma excess_single (h : two w n) (hi : i ∈ supp w n) (hi' : i ∉ doubles w n) (p : ℝ) :
    excess w n p i=0 := by
  have h2 := h i hi
  have h0 := card_pos.mpr (fibre_nonempty hi)
  have h1 : (fibre w n i).card ≠ 2 := fun e => hi' (mem_filter.mpr ⟨hi,e⟩)
  obtain ⟨s,hs⟩ := card_eq_one.mp (show (fibre w n i).card = 1 by omega)
  simp [excess,fibre_law,hs]

lemma loss_total (h : two w n) (hp : 0 < p) (hq : p < 1) :
    ent w n p = (n:ℝ)*Real.binEntropy p - ∑ i ∈ doubles w n, excess w n p i := by
  have he : ∑ i ∈ doubles w n, excess w n p i = ∑ i ∈ supp w n, excess w n p i :=
    sum_subset (filter_subset _ _) (fun _ hi h' => excess_single h hi h' _)
  rw [he]
  unfold excess
  rw [sum_sub_distrib,fibre_sum,word_entropy _ hp hq]
  change -(∑ i ∈ supp w n, logPart (law w n i p)) = _
  ring

end

section
variable {n : ℕ} {w : ℕ → ℕ} {d : Dir} {t : Mask} {p : ℝ}

lemma excess_eq (h : two w n) (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset)
    (hp : 0 < p) (hq : p < 1) :
    excess w n p (out w d t) =
      W (free n d).card t.card p * loss d.1.card d.2.card p := by
  have hq' := sub_pos.mpr hq
  have hw : 0 < W (free n d).card t.card p := by unfold W;positivity
  have hu (a b : ℕ) : 0 < pieceW a b p := by unfold pieceW;positivity
  obtain ⟨hx,hy⟩ := weight_factor hd ht p
  have hne := different hd ht
  rw [excess,fibre_law,fibre_out h hd ht,sum_pair hne,sum_pair hne,hx,hy,← sub_sub]
  exact SolverBPair.M_scale hw (hu d.1.card d.2.card) (hu d.2.card d.1.card)

lemma sum_cylinders (h : two w n) (hd : d ∈ directions w n)
    (hp : 0 < p) (hq : p < 1) :
    ∑ t ∈ (free n d).powerset, excess w n p (out w d t)=loss d.1.card d.2.card p := by
  rw [sum_congr rfl (fun t ht => excess_eq h hd ht hp hq),← sum_mul,
    sum_bernoulliMass_eq_one _ (by ring),one_mul]

theorem entropy_decomposition (h : two w n) (hp : 0 < p) (hq : p < 1) :
    ent w n p = (n:ℝ)*Real.binEntropy p -
      ∑ d ∈ directions w n, loss d.1.card d.2.card p := by
  rw [loss_total h hp hq,regroup h]
  congr 1
  exact sum_congr rfl fun _ hd => sum_cylinders h hd hp hq

end

/-! ## The two budgets are consequences of one averaging inequality -/

def share (w : ℕ → ℕ) (n : ℕ) (g : Mask → ℝ) (i : ℕ) :=
  ∑ s ∈ fibre w n i, W n s.card (1/2)*g s

section
variable {n : ℕ} {w : ℕ → ℕ} {d : Dir} {t : Mask}

lemma zero_fibre (hw : ∀ j, 0 < w j) (n : ℕ) : fibre w n 0 = {∅} := by
  ext s
  rw [mem_fibre,mem_singleton]
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with he|he
    · exact he
    · exact ((val_pos hw he).ne' h.2).elim
  · intro he
    simp [he,val]

lemma share_strict (hw : ∀ j, 0 < w j) (n : ℕ) (g : Mask → ℝ)
    (hg : ∀ s, 0 ≤ g s) (hg0 : 0 < g ∅) :
    ∑ i ∈ doubles w n, share w n g i < E n g (1/2) := by
  have h0 : 0 ∈ supp w n := by simpa [val] using val_mem w n (s:=∅) (by simp)
  have h1 : 0 ∉ doubles w n := by simp [doubles,zero_fibre hw]
  have h2 : 0 < ∑ i ∈ supp w n \ doubles w n, share w n g i := by
    refine sum_pos' (fun i _ => ?_) ⟨0,mem_sdiff.mpr ⟨h0,h1⟩,?_⟩
    · apply sum_nonneg
      intro s hs
      rw [half_W (sub_card (mem_filter.mp hs).1)]
      exact mul_nonneg (by positivity) (hg _)
    · rw [share,zero_fibre hw,sum_singleton,half_W (by simp)]
      positivity
  have he : ∑ i ∈ supp w n, share w n g i = E n g (1/2) := fibre_sum _ _ _
  rw [← he,← sum_sdiff (show doubles w n ⊆ supp w n from filter_subset _ _)]
  exact lt_add_of_pos_left _ h2

lemma share_avg (h : two w n) (hd : d ∈ directions w n) (ht : t ∈ (free n d).powerset)
    (g : Mask → ℝ) :
    share w n g (out w d t) = W (free n d).card t.card (1/2) *
      pw d.1.card d.2.card * ((g (d.1 ∪ t)+g (d.2 ∪ t))/2) := by
  obtain ⟨ha,hb⟩ := weight_factor hd ht (1/2)
  rw [share,fibre_out h hd ht,sum_pair (different hd ht),ha,hb,piece_half,piece_half,
      piece_swap d.1.card d.2.card]
  ring

theorem average_bound (hw : ∀ j, 0 < w j) (h : two w n)
    (g : Mask → ℝ) (hg : ∀ s, 0 ≤ g s) (hg0 : 0 < g ∅) (C : Dir → ℝ)
    (hc : ∀ d ∈ directions w n, ∀ t ∈ (free n d).powerset,
      C d ≤ (g (d.1 ∪ t)+g (d.2 ∪ t))/2) :
    ∑ d ∈ directions w n, pw d.1.card d.2.card*C d < E n g (1/2) := by
  apply lt_of_le_of_lt _ (share_strict hw n g hg hg0)
  rw [regroup h]
  apply sum_le_sum
  intro d hd
  let r := free n d
  have he : pw d.1.card d.2.card*C d =
      ∑ t ∈ r.powerset, W r.card t.card (1/2)*(pw d.1.card d.2.card*C d) := by
    rw [← sum_mul,sum_bernoulliMass_eq_one _ (by ring),one_mul]
  rw [he]
  apply sum_le_sum
  intro t ht
  rw [share_avg h hd ht,← mul_assoc]
  have h1 : 0 ≤ W r.card t.card (1/2) := by rw [half_W (card_le_card (mem_powerset.mp ht))];positivity
  exact mul_le_mul_of_nonneg_left (hc d hd t ht) (mul_nonneg h1 (by unfold pw;positivity))

end

def squareCount (n : ℕ) (s : Mask) := (2*(s.card:ℝ)-n)^2

lemma count_variance (n : ℕ) : E n (squareCount n) (1/2) = n := by
  have he : squareCount n =
      fun s : Mask => 8*pair s.card+(4-4*(n:ℝ))*(s.card:ℝ)+(n:ℝ)^2 := by
    funext s
    unfold squareCount pair
    ring
  rw [he,E_add,E_add,E_smul,E_smul,E_const,E_pair,E_card]
  unfold pair
  ring

section
variable {n : ℕ} {w : ℕ → ℕ}

theorem sizes (hn : 0 < n) (hw : ∀ j, 0 < w j) (h : two w n) :
    ∑ d ∈ directions w n, pw d.1.card d.2.card * ((d.1.card+d.2.card:ℕ):ℝ) < n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := average_bound hw h (fun _ => (n:ℝ)) (fun _ => hn'.le) hn'
    (fun d => ((d.1.card+d.2.card:ℕ):ℝ)) (by
      intro d hd t _
      have h1 : d.1.card+d.2.card ≤ n := by have := dir_bound hd;omega
      rw [show ((n:ℝ)+n)/2=n by ring]
      exact_mod_cast h1)
  rwa [E_const] at hs

theorem imbalances (hn : 0 < n) (hw : ∀ j, 0 < w j) (h : two w n) :
    ∑ d ∈ directions w n, pw d.1.card d.2.card * ((d.1.card:ℝ)-d.2.card)^2 < n := by
  have hg : 0 < squareCount n ∅ := by simp [squareCount];positivity
  have hs := average_bound hw h (squareCount n) (fun _ => sq_nonneg _) hg
    (fun d => ((d.1.card:ℝ)-d.2.card)^2) (by
      intro d _ t ht
      obtain ⟨_,ha,hb⟩ := free_info ht
      rw [squareCount,squareCount,card_union_of_disjoint ha,card_union_of_disjoint hb]
      push_cast
      linarith only [sq_nonneg ((d.1.card:ℝ)+d.2.card+2*t.card-n)])
  rwa [count_variance] at hs

lemma min_length (hw : ∀ j, 0 < w j) (d : Dir) (hd : d ∈ directions w n) :
    2 ≤ d.1.card+d.2.card := by
  obtain ⟨h1,h2⟩ := dir_pos hw hd
  exact Nat.add_le_add (card_pos.mpr h1) (card_pos.mpr h2)

end

lemma enumerate (s : Finset Dir) (F : Dir → ℝ) :
    ∑ i : Fin s.card, F (s.equivFin.symm i).val = ∑ d ∈ s, F d := by
  have he := Equiv.sum_comp s.equivFin.symm (fun d : s => F d.val)
  exact he.trans (sum_attach s F)

end
end PairCount

open PairCount Finset

theorem OMA.solution : OMA.R_mo_514729_R5.H1 := by
  unfold OMA.R_mo_514729_R5.H1
  dsimp only
  intro a ha h0 n h
  let w := weights a
  let D := directions w (n+1)
  let e := D.equivFin.symm
  have hw : ∀ j, 0 < w j := weights_pos ha
  have ht : two w (n+1) := two_of_half ha h0 h
  refine ⟨D.card,fun i => (e i).val.1.card,fun i => (e i).val.2.card,?_,?_,?_,?_⟩
  · exact fun i => min_length hw _ (e i).property
  · let F := fun d : Dir => pw d.1.card d.2.card * ((d.1.card+d.2.card:ℕ):ℝ)
    exact (enumerate D F).trans_lt (sizes (Nat.succ_pos _) hw ht)
  · let F := fun d : Dir => pw d.1.card d.2.card * ((d.1.card:ℝ)-d.2.card)^2
    exact ((enumerate D F).trans_lt (imbalances (Nat.succ_pos _) hw ht)).le
  · intro p hp
    have he := entropy_decomposition ht hp.1 hp.2
    rw [entropy_eq ha h0]
    exact he.trans (congrArg (fun y : ℝ => ((n+1:ℕ):ℝ)*Real.binEntropy p-y)
      (enumerate D (fun d => loss d.1.card d.2.card p)).symm)
