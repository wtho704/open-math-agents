import OMAStatements.S_mo_472573

open OMA.S_mo_472573

namespace FormalJet

variable {K : Type*} [Field K] {k r s : ℕ} {T : Fin k → Term K}

-- Sort by total degree first, then by Y-degree.
private def wt (p : Index) := (p.1 + p.2)^2 + p.2

omit [Field K] in
private theorem lower (ht : Regular r s T) (i : Fin k) (x y : ℕ)
    (hv : (T i).u ≤ x ∧ (T i).v ≤ y) :
    let p : Index := (x - (T i).u + (T i).a, y - (T i).v + (T i).b)
    p.1 + p.2 ≤ x+r + (y+s) ∧ wt p < wt (x+r,y+s) := by
  obtain ⟨hle, he⟩ := ht.2 i
  let p : Index := (x - (T i).u + (T i).a, y - (T i).v + (T i).b)
  have h : p.1 + p.2 < x+r + (y+s) ∨
      (p.1 + p.2 = x+r + (y+s) ∧ p.2 < y+s) := by
    dsimp [p]
    omega
  change p.1 + p.2 ≤ x+r + (y+s) ∧ (p.1+p.2)^2 + p.2 < (x+r+(y+s))^2 + (y+s)
  rcases h with h | ⟨heq, hlt⟩
  · refine ⟨h.le, ?_⟩
    have hh : (p.1 + p.2 + 1)^2 ≤ (x+r + (y+s))^2 :=
      Nat.pow_le_pow_left h 2
    nlinarith
  · exact ⟨heq.le, by rw [heq]; omega⟩

private theorem rhs_eq (ht : Regular r s T) (x y : ℕ) (f h : Series K)
    (ih : ∀ p : Index, wt p < wt (x+r,y+s) → p.1+p.2 ≤ x+r+(y+s) → f p = h p) :
    (∑ i, act (T i) f x y) = ∑ i, act (T i) h x y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold act
  split
  · rename_i hv
    have hl := lower ht i x y hv
    rw [ih _ hl.2 hl.1]
  · rfl

private theorem jets (ht : Regular r s T) (f h : Series K)
    (hf : Solves r s T f) (hh : Solves r s T h) (d : ℕ) :
    (∀ p : Index, p.1 + p.2 ≤ d → f p = h p) ↔
      (∀ p : Free r s, p.val.1 + p.val.2 ≤ d → f p.val = h p.val) := by
  refine ⟨fun he p => he p.val, ?_⟩
  intro he p
  induction p using (measure wt).wf.induction with
  | h p ih =>
    obtain ⟨a,b⟩ := p
    intro hd
    by_cases hab : a < r ∨ b < s
    · exact he ⟨(a,b),hab⟩ hd
    obtain ⟨x,rfl⟩ : ∃ x, a = x+r := ⟨a-r, by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y, b = y+s := ⟨b-s, by omega⟩
    rw [hf, hh]
    exact rhs_eq ht x y f h fun q hq hqd => ih q hq (hqd.trans hd)

private theorem extend (ht : Regular r s T) (g : Free r s → K) :
    ∃! f : Series K, Solves r s T f ∧ ∀ p : Free r s, f p.val = g p := by
  let step (p : Index) (v : ∀ q, wt q < wt p → K) : K :=
    if h : p.1 < r ∨ p.2 < s then g ⟨p,h⟩
    else ∑ i, act (T i) (fun q => if hq : wt q < wt p then v q hq else 0)
      (p.1-r) (p.2-s)
  let f : Series K := (measure wt).wf.fix (C := fun _ => K) step
  have eq (p : Index) : f p = step p (fun q _ => f q) := WellFounded.fix_eq _ _ _
  have hf : Solves r s T f := by
    intro x y
    calc
      f (x+r,y+s) = step (x+r,y+s) (fun q _ => f q) := eq _
      _ = _ := by
        have hn : ¬ (x+r < r ∨ y+s < s) := by omega
        simp only [step, dif_neg hn, Nat.add_sub_cancel]
        apply rhs_eq ht
        intro q hq _
        simp [hq]
  have hd (p : Free r s) : f p.val = g p := by
    rw [eq]
    simp only [step, dif_pos p.property]
  refine ⟨f, ⟨hf,hd⟩, ?_⟩
  rintro h ⟨hh,hg⟩
  funext p
  exact (jets ht h f hh hf (p.1+p.2)).mpr
    (fun q _ => (hg q).trans (hd q).symm) p le_rfl

-- Number the columns from the left, and then the remaining rows from below.
private theorem count (r s n : ℕ) :
    Nonempty ({p : Free r s // p.val.1 + p.val.2 = n} ≃ Fin (min (n+1) (r+s))) := by
  let A := {p : Free r s // p.val.1 + p.val.2 = n}
  let encode (p : A) : Fin (min (n+1) (r+s)) :=
    ⟨if p.val.val.1 < r then p.val.val.1 else r+p.val.val.2, by
      have h := p.val.property
      have hn := p.property
      split <;> omega⟩
  let decode (i : Fin (min (n+1) (r+s))) : A :=
    if hi : i.val < r then ⟨⟨(i.val,n-i.val), Or.inl hi⟩, by dsimp; omega⟩
    else ⟨⟨(n-(i.val-r),i.val-r), Or.inr (by dsimp; omega)⟩, by dsimp; omega⟩
  refine ⟨⟨encode, decode, ?_, ?_⟩⟩
  · rintro ⟨⟨⟨x,y⟩,hp⟩,hn⟩
    apply Subtype.ext
    apply Subtype.ext
    dsimp at hp hn
    by_cases hx : x < r
    · simp [encode, decode, hx, show n-x=y by omega]
    · simp [encode, decode, hx, show ¬ r+y<r by omega, show n-y=x by omega]
  · intro i
    apply Fin.ext
    by_cases hi : i.val < r
    · simp [encode, decode, hi]
    · have h : ¬ n-(i.val-r) < r := by omega
      simp [encode, decode, hi, h]
      omega

end FormalJet

theorem OMA.solution : type_of% @OMA.S_mo_472573.main := by
  intro K _ _ k r s T ht
  exact ⟨FormalJet.extend ht, FormalJet.jets ht, FormalJet.count r s⟩
