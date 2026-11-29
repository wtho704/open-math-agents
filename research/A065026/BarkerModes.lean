import BarkerDiscrete
import BarkerBinet

namespace Barker065026
open Filter Topology

noncomputable def ampl (g : Roots) := numer g.L/47

theorem root_signs (g : Roots) : 1<g.L ∧ 0<g.N ∧ g.N<1 ∧ 0<ampl g ∧ 0<unitAt g.L ∧ unitAt g.N<0 := by
  have l := g.large; have n := g.small
  refine ⟨by linarith,by linarith,by linarith,?_,?_,?_⟩
  · unfold ampl numer; nlinarith [sq_nonneg g.L]
  · unfold unitAt; nlinarith [mul_pos (by linarith : 0<g.L) (by linarith : 0<g.L-3)]
  · unfold unitAt; nlinarith [mul_neg_of_pos_of_neg (by linarith : 0<g.N) (by linarith : g.N-9/20<0)]

theorem tail_mode (F : Ultrafilter ℕ) (g : Roots) (f : ℕ → ℕ) (inf : Tendsto f F atTop) :
    ∃ (e : Bool) (K : ℕ → ℕ),
      Tendsto (fun t => (b (f t):ℝ)/g.L^(K t)) F (𝓝 (ampl g*(unitAt g.L)^e.toNat)) := by
  let K (t : ℕ) := (f t-17)/2
  have grow : Tendsto K F atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [tendsto_atTop.mp inf (2*n+17)] with t ht
    dsimp [K]; omega
  have alternative : ∀ᶠ t in F,f t=17+2*K t ∨ f t=18+2*K t := by
    filter_upwards [tendsto_atTop.mp inf 17] with t ht
    dsimp [K]; omega
  rcases Ultrafilter.eventually_or.mp alternative with odd|even
  · refine ⟨false,K,?_⟩
    change Tendsto _ _ (𝓝 ((numer g.L/47)*(unitAt g.L)^Bool.false.toNat))
    rw [← amp_factor g false]
    apply ((asymptotic_parity g false).comp grow).congr'
    filter_upwards [odd] with t ht
    change (x (K t):ℝ)/_=(b (f t):ℝ)/_
    rw [ht,bx]
  · refine ⟨true,K,?_⟩
    change Tendsto _ _ (𝓝 ((numer g.L/47)*(unitAt g.L)^Bool.true.toNat))
    rw [← amp_factor g true]
    apply ((asymptotic_parity g true).comp grow).congr'
    filter_upwards [even] with t ht
    change (y (K t):ℝ)/_=(b (f t):ℝ)/_
    rw [ht,byval]

structure Mode (F : Ultrafilter ℕ) (g : Roots) (d : ℕ) (v : ℕ → ℕ) where
  B : ℕ
  r : ℕ
  j : ℕ
  K : ℕ → ℕ
  bpos : 0<B
  degree : r≤d
  parity : j≤r
  fixedFactor : d=r ∨ 2≤B
  constant : r=0 → ∀ᶠ t in F,v t=B
  limit : Tendsto (fun t => (v t:ℝ)/g.L^(K t)) F (𝓝 ((B:ℝ)*(ampl g)^r*(unitAt g.L)^j))

theorem input_mode (F : Ultrafilter ℕ) (g : Roots) (f : ℕ → ℕ) (big : ∀ t,2≤f t) :
    Nonempty (Mode F g 1 (fun t => b (f t))) := by
  rcases ultra_nat_cases F f with inf|⟨c,hc⟩
  · obtain ⟨e,K,h⟩ := tail_mode F g f inf
    refine ⟨⟨1,1,e.toNat,K,by decide,by decide,by cases e <;> decide,Or.inl rfl,
      by omega,?_⟩⟩
    simpa using h
  · have c2 : 2≤c := by obtain ⟨t,ht⟩ := hc.exists; simpa [ht] using big t
    have b2 : 2≤b c := strict_b.monotone c2
    refine ⟨⟨b c,0,0,fun _ => 0,by omega,by decide,by decide,Or.inr b2,
      fun _ => hc.mono (fun _ eq => congrArg b eq),?_⟩⟩
    simp only [pow_zero,div_one,mul_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [hc] with t ht
    rw [ht]

def merge_mode {F : Ultrafilter ℕ} {g : Roots} {d q : ℕ} {v w : ℕ → ℕ}
    (a : Mode F g d v) (c : Mode F g q w) :
    Mode F g (d+q) (fun t => v t*w t) where
  B := a.B*c.B
  r := a.r+c.r
  j := a.j+c.j
  K := fun t => a.K t+c.K t
  bpos := Nat.mul_pos a.bpos c.bpos
  degree := Nat.add_le_add a.degree c.degree
  parity := Nat.add_le_add a.parity c.parity
  fixedFactor := by
    rcases a.fixedFactor with h|h <;> rcases c.fixedFactor with j|j
    · exact Or.inl (by omega)
    · exact Or.inr (j.trans (Nat.le_mul_of_pos_left _ a.bpos))
    · exact Or.inr (h.trans (Nat.le_mul_of_pos_right _ c.bpos))
    · exact Or.inr (h.trans (Nat.le_mul_of_pos_right _ c.bpos))
  constant := by
    intro h; filter_upwards [a.constant (by omega),c.constant (by omega)] with t ht hw
    rw [ht,hw]
  limit := by
    have lim := a.limit.mul c.limit
    have eq : ((a.B:ℝ)*ampl g^a.r*unitAt g.L^a.j)*((c.B:ℝ)*ampl g^c.r*unitAt g.L^c.j)=
        ((a.B*c.B:ℕ):ℝ)*ampl g^(a.r+c.r)*unitAt g.L^(a.j+c.j) := by push_cast; rw [pow_add,pow_add]; ring
    rw [← eq]
    apply lim.congr'
    apply Eventually.of_forall
    intro t; dsimp only; push_cast; rw [pow_add]; ring

theorem product_mode (F : Ultrafilter ℕ) (g : Roots) (d : ℕ) (i : Fin d → ℕ → ℕ)
    (h : ∀ j t,2 ≤ i j t) : Nonempty (Mode F g d (fun t => ∏ j,b (i j t))) := by
  induction d with
  | zero =>
    refine ⟨⟨1,0,0,fun _ => 0,by decide,by decide,by decide,Or.inl rfl,?_,?_⟩⟩
    · simp
    · simp
  | succ d ih =>
    obtain ⟨v⟩ := ih (fun j => i j.succ) (fun j => h j.succ)
    obtain ⟨w⟩ := input_mode F g (i 0) (h 0)
    have mode := merge_mode v w
    convert (show Nonempty _ from ⟨mode⟩) using 2
    funext t; rw [Fin.prod_univ_succ]; exact mul_comm _ _

end Barker065026
