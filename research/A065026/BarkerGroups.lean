import BarkerGap

namespace Barker065026
open Finset

def descriptors (cut : ℕ) : ℕ → List (ℕ × List ℕ)
  | 0 => [(1,[])]
  | r+1 => (descriptors cut r).flatMap fun g =>
    ((List.range (cut-1)).map fun j => (b (j+2)*g.1,g.2)) ++
      [(g.1,(cut+1)::g.2),(g.1,(cut+2)::g.2)]

theorem encode (cut : ℕ) (hc : 16 ≤ cut) (is : List ℕ) (hi : ∀ i ∈ is, 2 ≤ i) :
    ∃ g ∈ descriptors cut is.length, ∃ js : List ℕ, js.length=g.2.length ∧
      ((is.map b).prod:ℤ)=(g.1:ℤ)*factorVals g.2 js := by
  induction is with
  | nil => exact ⟨(1,[]),by simp [descriptors],[],rfl,by simp [factorVals]⟩
  | cons i is ih =>
    obtain ⟨g,hg,js,hjs,hp⟩ := ih (fun j hj => hi j (.tail _ hj))
    have il := hi i (.head ..)
    by_cases small : i ≤ cut
    · refine ⟨(b i*g.1,g.2),?_,js,hjs,?_⟩
      · apply List.mem_flatMap.mpr
        refine ⟨g,hg,List.mem_append_left _ (List.mem_map.mpr ⟨i-2,List.mem_range.mpr (by omega),?_⟩)⟩
        have eq : i-2+2=i := by omega
        simp [eq]
      · simp only [List.map_cons,List.prod_cons,Nat.cast_mul,hp]; ring
    · let j := (i-(cut+1))/2
      rcases (show i=cut+1+2*j ∨ i=cut+2+2*j by dsimp [j]; omega) with e|e
      · refine ⟨(g.1,(cut+1)::g.2),List.mem_flatMap.mpr ⟨g,hg,List.mem_append_right _ (by simp)⟩,
          j::js,by simp [hjs],?_⟩
        simp only [List.map_cons,List.prod_cons,Nat.cast_mul,hp,factorVals,e]; ring
      · refine ⟨(g.1,(cut+2)::g.2),List.mem_flatMap.mpr ⟨g,hg,List.mem_append_right _ (by simp)⟩,
          j::js,by simp [hjs],?_⟩
        simp only [List.map_cons,List.prod_cons,Nat.cast_mul,hp,factorVals,e]; ring

theorem desc_cols {cut r : ℕ} {g : ℕ × List ℕ} (h : g ∈ descriptors cut r) :
    ∀ c ∈ g.2, cut+1 ≤ c := by
  induction r generalizing g with
  | zero => have e : g=(1,[]) := by simpa [descriptors] using h
            simp [e]
  | succ r ih =>
    obtain ⟨q,hq,hg⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hg with hs|ht
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
      exact ih (g:=q) hq
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl <;> simp only [List.mem_cons] <;> intro c h
      all_goals rcases h with rfl|h
      all_goals first | omega | exact ih (g:=q) hq c h

end Barker065026
