import BarkerReduction

namespace BarkerPairs
open OMA.S_oeis_a065026 OMA.R_oeis_a065026_R1 Finset

def seed : List ℕ := [1,2,4,9,17,25,59,67,176,226]

def state : ℕ → ℕ × ℕ × ℕ
  | 0 => (586,134,50)
  | k+1 =>
    let z := state k
    let x := z.1-z.2.2
    (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1)

def s (k : ℕ) := (state k).1
def u (k : ℕ) := (state k).2.1
def v (k : ℕ) := (state k).2.2
def x (k : ℕ) := s k-v k
def y (k : ℕ) := x k+u k

def prefixSet : ℕ → Finset ℕ
  | 0 => seed.toFinset
  | k+1 => insert (y k) (insert (x k) (prefixSet k))

def b (n : ℕ) : ℕ :=
  if n<11 then (0::seed).getD n 0 else
    if (n-11)%2=0 then x ((n-11)/2) else y ((n-11)/2)

theorem bx (k : ℕ) : b (11+2*k)=x k := by simp [b,show ¬11+2*k<11 by omega]
theorem byval (k : ℕ) : b (12+2*k)=y k := by
  have nd : ¬12+2*k<11 := by omega
  have idx : (12+2*k-11)/2=k := by omega
  have mod : ¬(12+2*k-11)%2=0 := by omega
  simp [b,nd,idx,mod]

theorem bound (k) : 0<v k ∧ 2*v k<u k ∧ 3*u k<s k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0<u k ∧ 2*u k < s k-u k ∧ 3*(s k-u k) < s k+(s k-v k)+(s k-v k+u k)
    omega

theorem b_step (n : ℕ) (hn : 11 ≤ n) :
    (b (n+6):ℤ)+2*(b n:ℤ)=2*(b (n+4):ℤ)+4*(b (n+2):ℤ) := by
  let k := (n-11)/2
  have r := two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at r
  rcases (show n=11+2*k ∨ n=12+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 11+2*k+6=11+2*(k+3) by omega,show 11+2*k+4=11+2*(k+2) by omega,
      show 11+2*k+2=11+2*(k+1) by omega,bx,bx,bx,bx]; exact_mod_cast r.1
  · rw [h,show 12+2*k+6=12+2*(k+3) by omega,show 12+2*k+4=12+2*(k+2) by omega,
      show 12+2*k+2=12+2*(k+1) by omega,byval,byval,byval,byval]; exact_mod_cast r.2

theorem strict_b : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n<11
  · exact (by decide : ∀ i : Fin 11, b i.val < b (i.val+1)) ⟨n,hn⟩
  let k := (n-11)/2
  have q := bound k
  rcases (show n=11+2*k ∨ n=12+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 11+2*k+1=12+2*k by omega,bx,byval]; dsimp only [y]; omega
  · rw [h,show 12+2*k+1=11+2*(k+1) by omega,byval,bx]
    change s k-v k+u k < s k+(s k-v k)+(s k-v k+u k)-u k
    omega

theorem no_middle {z : ℕ} {i : ℕ} (lo : b i<z) (hi : z<b (i+1)) (n : ℕ) : b n≠z := by
  rcases Nat.lt_or_ge i n with h|h
  · have d := strict_b.monotone (show i+1 ≤ n by omega); omega
  · have d := strict_b.monotone h; omega

end BarkerPairs
