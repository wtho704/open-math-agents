import BarkerQuick

namespace Barker065026

def children (g : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  ((List.range 15).map fun j => (b (j+2)*g.1,g.2)) ++
    [(g.1,17::g.2),(g.1,18::g.2)]

def deep : ℕ → (ℕ × List ℕ) → Bool
  | 0,g => testGroup g
  | r+1,g => (children g).all (deep r)

theorem deep_children {r : ℕ} {g h : ℕ × List ℕ} (c : deep (r+1) g=true) (hh : h∈children g) :
    deep r h=true := List.all_eq_true.mp c h hh

theorem deep_sound (r : ℕ) (h : deep r (1,[])=true) : ∀ g∈descriptors 16 r,testGroup g=true := by
  have translate (k l : ℕ) (ok : ∀ g∈descriptors 16 k,deep l g=true) :
      ∀ g∈descriptors 16 (k+l),testGroup g=true := by
    induction l generalizing k with
    | zero => exact ok
    | succ l ih =>
      rw [show k+(l+1)=(k+1)+l by omega]
      apply ih
      intro g hg
      obtain ⟨q,hq,hh⟩ := List.mem_flatMap.mp hg
      exact deep_children (ok q hq) hh
  simpa only [Nat.zero_add] using translate 0 r (by simpa [descriptors] using h)

end Barker065026
