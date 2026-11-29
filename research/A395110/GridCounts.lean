import GridPyramid
import GridThree

/-! Exact infinite families of strip counts and exact capped counts on large rectangles. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem listed_upper (P : Field → Prop) (l : List Field) (cover : ∀ f, P f → f∈l) :
    Nat.card {f : Field // P f} ≤ l.length := by
  classical
  let code (f : {f : Field // P f}) : l.toFinset := ⟨f.val,List.mem_toFinset.mpr (cover f.val f.property)⟩
  have inj : Function.Injective code := fun _ _ e => Subtype.ext (congrArg (fun z : ↑l.toFinset => z.val) e)
  have a := Nat.card_le_card_of_injective code inj
  have b : Nat.card (↑l.toFinset) ≤ l.length := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]; exact l.toFinset_card_le
  exact a.trans b

theorem small_ceiling {h w : ℕ} {f : Field} (v : rectvalid h w f) (K : ℤ)
    (bound : ((h/2:ℕ):ℤ)*(((h/2:ℕ):ℤ)+1) ≤ 2*K) (non : 0 ≤ K) : Ceiling K f := by
  intro i j; by_cases ok : inside h w i j
  · have z := global_height v i j (by have := ok.2.1; omega) (by have := ok.2.2.2; omega)
    omega
  · rw [v.1 i j ok]; exact non

theorem pyramid_four (w : ℕ) : pyramid 3 4 w=pyramid 2 4 w := by
  funext ⟨i,j⟩; simp only [pyramid_formula]; dsimp [distance]; omega

theorem pyramid_five_impossible (w : ℕ) (ww : 5 ≤ w) : ¬rectvalid 5 w (pyramid 3 5 w) := by
  intro v
  have lapb := (v.2 3 3 (by dsimp [inside]; omega)).2
  simp only [lap,pyramid_formula,distance] at lapb
  omega

theorem short_ordered (h w : ℕ) (hw : h ≤ w) (hs : h ≤ 5) :
    Nat.card {f : Field // rectvalid h w f} = 2^(h/2) := by
  classical
  apply le_antisymm _ (by simpa [min_eq_left hw] using rect_count_lower h w)
  by_cases thin : h ≤ 1
  · have e : h/2=0 := by omega
    rw [e,pow_zero]
    apply listed_upper _ [(fun _ => 0)] _
    intro f v
    have cap := small_ceiling v 0 (by rw [e]; norm_num) le_rfl
    have eq : f=(fun _ => 0) := by
      funext ⟨i,j⟩; have a := cap i j; have b := everywhere_nonnegative v i j; omega
    simp [eq]
  by_cases narrow : h ≤ 3
  · have e : h/2=1 := by omega
    rw [e,pow_one]
    apply listed_upper _ [(fun _ => 0),pyramid 1 h w] _
    intro f v
    have cap := small_ceiling v 1 (by rw [e]; norm_num) (by omega)
    rcases zero_or_positive v with zero|pos
    · simp [zero]
    · have z := const_one v (fun i j ok => le_antisymm (cap i j) (pos i j ok))
      simp [z]
  have e : h/2=2 := by omega
  rw [e]; change Nat.card _ ≤ 4
  apply listed_upper _ [(fun _ => 0),pyramid 1 h w,pyramid 2 h w,frame h w] _
  intro f v
  have cap := small_ceiling v 3 (by rw [e]; norm_num) (by omega)
  rcases bounded_three v (by omega) (by omega) cap with z|a|b|c|d
  · simp [z]
  · simp [a]
  · simp [b]
  · by_cases four : h=4
    · subst h; rw [pyramid_four] at c; simp [c]
    · have five : h=5 := by omega
      subst h; rw [c] at v
      exact (pyramid_five_impossible w hw v).elim
  · simp [d]

theorem turn_count (h w : ℕ) : Nat.card {f : Field // rectvalid h w f} =
    Nat.card {f : Field // rectvalid w h f} := by
  apply Nat.card_congr
  exact ⟨fun f => ⟨turn f.val,turn_valid f.property⟩,
         fun f => ⟨turn f.val,turn_valid f.property⟩,fun _ => rfl,fun _ => rfl⟩

theorem exact_strips (h w : ℕ) (short : min h w ≤ 5) :
    Nat.card {f : Field // rectvalid h w f}=2^(min h w/2) := by
  by_cases hw : h ≤ w
  · rw [min_eq_left hw] at short ⊢; exact short_ordered h w hw short
  · have wh : w ≤ h := by omega
    rw [min_eq_right wh] at short ⊢; rw [turn_count]; exact short_ordered w h wh short

theorem square_count_through_five (n : ℕ) (small : n ≤ 5) : count {0,1,2} n=2^(n/2) := by
  change Nat.card {f : Field // valid n f}=_
  have eq : (fun f : Field => valid n f) = rectvalid n n := by
    funext f; apply propext; constructor
    · exact rect_of_valid
    · intro v; refine ⟨v.1,?_⟩
      intro i j il ih jl jh
      obtain ⟨l,u⟩ := v.2 i j ⟨il,ih,jl,jh⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; omega
  change Nat.card (Subtype (fun f : Field => valid n f))=_
  rw [eq]; simpa using exact_strips n n (by simpa using small)

theorem five_small_shapes (h w : ℕ) (hh : 6 ≤ h) (ww : 6 ≤ w) :
    Nat.card {f : Field // rectvalid h w f ∧ Ceiling 3 f}=5 := by
  classical
  let P (f : Field) := rectvalid h w f ∧ Ceiling 3 f
  let pics (k : Fin 5) : Field := if k.val=4 then frame h w else pyramid k.val h w
  have ok (k : Fin 5) : P (pics k) := by
    dsimp only [P,pics]; split
    · exact ⟨frame_valid h w (by omega) (by omega),frame_cap h w⟩
    · rename_i nz; have ku := k.isLt
      refine ⟨pyramid_valid _ _ _ (by omega) (by omega),?_⟩
      intro i j; rw [pyramid_formula]; omega
  let make (k : Fin 5) : {f : Field // P f} := ⟨pics k,ok k⟩
  let stat (g : Field) := g (1,1)+g (1,2)+g (2,2)+g (3,3)
  let label (k : Fin 5) : ℤ := if k.val=4 then 9 else
    ((min k.val 1:ℕ):ℤ) + (min k.val 1:ℕ) + (min k.val 2:ℕ) + (min k.val 3:ℕ)
  have sep : Function.Injective label := by
    intro i j e; apply Fin.ext; dsimp only [label] at e
    have a := i.isLt; have b := j.isLt; split at e <;> split at e <;> omega
  have d (s i : ℕ) (ss : 6 ≤ s) (ii : i ≤ 3) : distance s i=i := by dsimp [distance]; omega
  have stat_eq (k : Fin 5) : stat (pics k)=label k := by
    dsimp only [stat,pics,label]
    split
    · simp [frame,inside,core,show 1 ≤ h by omega,show 2 ≤ h by omega,show 3 ≤ h by omega,
        show 1 ≤ w by omega,show 2 ≤ w by omega,show 3 ≤ w by omega,
        show 2 < h by omega,show 2 < w by omega,show 3 < h by omega,show 3 < w by omega]
    · simp only [pyramid_formula,d h 1 hh (by omega),d h 2 hh (by omega),d h 3 hh (by omega),
        d w 1 ww (by omega),d w 2 ww (by omega),d w 3 ww (by omega)]
      omega
  have inj : Function.Injective make := by
    intro k l eq
    apply sep
    have e := congrArg (fun g : {f : Field // P f} => stat g.val) eq
    exact (stat_eq k).symm.trans (e.trans (stat_eq l))
  have surj : Function.Surjective make := by
    intro f
    rcases bounded_three f.property.1 (by omega) (by omega) f.property.2 with a|a|a|a|a
    · exact ⟨0,Subtype.ext a.symm⟩
    · exact ⟨1,Subtype.ext a.symm⟩
    · exact ⟨2,Subtype.ext a.symm⟩
    · exact ⟨3,Subtype.ext a.symm⟩
    · exact ⟨4,Subtype.ext a.symm⟩
  change Nat.card {f : Field // P f}=5
  simpa using (Nat.card_congr (Equiv.ofBijective make ⟨inj,surj⟩)).symm

end GridProfile
#print axioms GridProfile.exact_strips
#print axioms GridProfile.square_count_through_five
#print axioms GridProfile.five_small_shapes
