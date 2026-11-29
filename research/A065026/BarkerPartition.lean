import BarkerQuick

namespace Barker065026
open List

def Safe (p : ℕ) (cs : List ℕ) := ∀ js : List ℕ,js.length=cs.length →
  ∀ n ≥ 17,(b n:ℤ) ≠ (p:ℤ)*factorVals cs js

def subdivide (width : ℕ) (check : ℕ → List ℕ → Bool) (p : ℕ) (kept : List ℕ) :
    List ℕ → Bool
  | [] => check p kept
  | c::cs =>
    ((List.range width).all fun j => subdivide width check (p*quickB (c+2*j)) kept cs) &&
    subdivide width check p ((c+2*width)::kept) cs

theorem subdivide_sound (width : ℕ) (check : ℕ → List ℕ → Bool)
    (sound : ∀ p cs,(∀ c∈cs,17 ≤ c) → check p cs=true → Safe p cs) (cs : List ℕ) (p : ℕ)
    (kept : List ℕ) (hc : ∀ c∈cs,17 ≤ c) (hk : ∀ c∈kept,17 ≤ c)
    (test : subdivide width check p kept cs=true)
    (js ts : List ℕ) (jl : js.length=cs.length) (tl : ts.length=kept.length) (n : ℕ) (hn : 17 ≤ n) :
    (b n:ℤ)≠(p:ℤ)*factorVals kept ts*factorVals cs js := by
  induction cs generalizing p kept ts js with
  | nil => simpa [factorVals] using sound p kept hk test ts tl n hn
  | cons c cs ih =>
    cases js with
    | nil => simp at jl
    | cons j js =>
      have rest : ∀ z∈cs,17 ≤ z := fun z h => hc z (.tail _ h)
      have jlen : js.length=cs.length := by simpa using jl
      simp only [subdivide,Bool.and_eq_true] at test
      by_cases small : j<width
      · have h := List.all_eq_true.mp test.1 j (List.mem_range.mpr small)
        have out := ih (p*quickB (c+2*j)) kept rest hk h js ts jlen tl
        rw [qsame] at out
        simpa only [factorVals,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using out
      · have hkeep (z) (hz : z∈(c+2*width)::kept) : 17 ≤ z := by
          rcases List.mem_cons.mp hz with rfl|h
          · have h := hc c (.head ..); omega
          · exact hk _ h
        have out := ih p ((c+2*width)::kept) rest hkeep test.2 js ((j-width)::ts) jlen (by simp [tl])
        simp only [factorVals,show c+2*width+2*(j-width)=c+2*j by omega] at out ⊢
        simpa only [mul_assoc,mul_comm,mul_left_comm] using out

def bracket : ℕ → ℕ → List ℕ → Bool
  | 0,p,cs => testGroup (p,cs)
  | t+1,p,cs => testGroup (p,cs) || subdivide 4 (bracket t) p [] cs

theorem bracket_sound (depth p : ℕ) (cs : List ℕ) (hc : ∀ c∈cs,17 ≤ c)
    (ok : bracket depth p cs=true) : Safe p cs := by
  induction depth generalizing p cs with
  | zero => exact fun js jl n hn => testGroup_sound hc ok js jl hn
  | succ t ih =>
    simp only [bracket,Bool.or_eq_true] at ok
    rcases ok with h|h
    · exact fun js jl n hn => testGroup_sound hc h js jl hn
    · intro js jl n hn
      simpa [factorVals] using subdivide_sound 4 (bracket t) ih cs p [] hc (by simp) h js [] jl rfl n hn

def tag (i : ℕ) := if i ≤ 16 then i else 17+(i-17)%2

def nextCode (c : ℕ) (g : ℕ × List ℕ) : ℕ × List ℕ :=
  if c ≤ 16 then (quickB c*g.1,g.2) else (g.1,c::g.2)

def sortedCheck (depth : ℕ) : ℕ → ℕ → (ℕ × List ℕ) → Bool
  | 0,_,g => bracket depth g.1 g.2
  | r+1,low,g => ((List.range (19-low)).map (low+·)).all fun c => sortedCheck depth r c (nextCode c g)

theorem sorted_sound (depth low : ℕ) (g : ℕ × List ℕ) (is : List ℕ)
    (sorted : is.Pairwise (fun i j => tag i ≤ tag j)) (lower : ∀ i∈is,low ≤ tag i)
    (valid : ∀ c∈g.2,17 ≤ c) (h : sortedCheck depth is.length low g=true)
    (js : List ℕ) (jl : js.length=g.2.length) (n : ℕ) (hn : 17 ≤ n) :
    (b n:ℤ) ≠ (g.1:ℤ)*factorVals g.2 js*((is.map b).prod:ℤ) := by
  induction is generalizing g low js with
  | nil => simpa using bracket_sound depth g.1 g.2 valid h js jl n hn
  | cons i is ih =>
    obtain ⟨le,ordered⟩ := List.pairwise_cons.mp sorted
    have lowtag := lower i (.head ..)
    have cap : tag i<19 := by unfold tag; split <;> omega
    have mem : tag i∈(List.range (19-low)).map (low+·) :=
      List.mem_map.mpr ⟨tag i-low,List.mem_range.mpr (by omega),by omega⟩
    have subtest := List.all_eq_true.mp h (tag i) mem
    by_cases small : i ≤ 16
    · have code : tag i=i := if_pos small
      have next : nextCode (tag i) g=(quickB i*g.1,g.2) := by simp [nextCode,code,small]
      rw [next] at subtest
      have out := ih (tag i) (quickB i*g.1,g.2) ordered le valid subtest js jl
      simp only [List.map_cons,List.prod_cons,Nat.cast_mul,qsame] at out ⊢
      simpa only [mul_comm,mul_left_comm,mul_assoc] using out
    · have code : tag i=17+(i-17)%2 := if_neg small
      have large : 17 ≤ tag i := by rw [code]; omega
      have next : nextCode (tag i) g=(g.1,(tag i)::g.2) := by simp [nextCode,show ¬tag i ≤ 16 by omega]
      rw [next] at subtest
      have vc : ∀ c∈(tag i)::g.2,17 ≤ c := by simpa using And.intro large valid
      let shift := (i-17)/2
      have out := ih (tag i) (g.1,(tag i)::g.2) ordered le vc subtest (shift::js) (by simp [jl])
      have eq : tag i+2*shift=i := by dsimp [shift]; rw [code]; omega
      simp only [List.map_cons,List.prod_cons,Nat.cast_mul,factorVals,eq] at out ⊢
      simpa only [mul_comm,mul_left_comm,mul_assoc] using out

theorem sorted_exclusion {depth r : ℕ} (ok : sortedCheck depth r 2 (1,[])=true)
    (is : List ℕ) (len : is.length=r) (good : ∀ i∈is,2 ≤ i) (n : ℕ) (hn : 17 ≤ n) :
    (is.map b).prod≠b n := by
  let t := is.mergeSort (fun i j => decide (tag i ≤ tag j))
  have perm : t.Perm is := List.mergeSort_perm _ _
  have sorted : t.Pairwise (fun i j => tag i ≤ tag j) := by
    have hs := List.pairwise_mergeSort (le:=fun i j => decide (tag i ≤ tag j))
      (fun a b c => by simp; omega) (fun a b => by simp; omega) is
    simpa only [t,decide_eq_true_eq] using hs
  have lower (i) (hi : i∈t) : 2 ≤ tag i := by
    have lo := good i (perm.mem_iff.mp hi)
    unfold tag; split <;> omega
  have count : t.length=r := perm.length_eq.trans len
  have out := sorted_sound depth 2 (1,[]) t sorted lower (by simp) (count ▸ ok) [] rfl n hn
  have pr : (t.map b).prod=(is.map b).prod := (perm.map b).prod_eq
  simp only [factorVals,Nat.cast_one,one_mul,pr] at out
  intro eq; exact out ((congrArg ((↑) : ℕ → ℤ) eq).symm)

end Barker065026
