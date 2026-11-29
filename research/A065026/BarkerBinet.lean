import BarkerRoots

namespace Barker065026
open Filter Topology

structure Roots where
  L : ℝ
  M : ℝ
  N : ℝ
  large : 3<L ∧ L<31/10
  negative : -8/5<M ∧ M< -3/2
  small : 2/5<N ∧ N<9/20
  rootL : poly L=0
  rootM : poly M=0
  rootN : poly N=0

noncomputable def roots : Roots :=
  let L := Classical.choose three_roots
  let M := Classical.choose (Classical.choose_spec three_roots)
  let h := Classical.choose_spec (Classical.choose_spec three_roots)
  let hh := Classical.choose_spec h
  ⟨L,M,Classical.choose h,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

def traceP (L M N : ℝ) (k : ℕ) := L^k+M^k+N^k

theorem trace_initial (g : Roots) : traceP g.L g.M g.N 1=2 ∧ traceP g.L g.M g.N 2=12 := by
  obtain ⟨L,M,N,la,ne,sm,hl,hm,hn⟩ := g
  dsimp only [poly] at hl hm hn
  have divided (a b : ℝ) (h : a≠b) (ha : a^3-2*a^2-4*a+2=0) (hb : b^3-2*b^2-4*b+2=0) :
      a^2+a*b+b^2-2*a-2*b-4=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2-2*a-2*b-4)=0 by linear_combination ha-hb)).resolve_left
    exact sub_ne_zero.mpr h
  have d1 := divided L M (by linarith) hl hm
  have d2 := divided L N (by linarith) hl hn
  have sum : L+M+N-2=0 :=
    (mul_eq_zero.mp (show (M-N)*(L+M+N-2)=0 by linear_combination d1-d2)).resolve_left (by linarith)
  constructor
  · simpa [traceP] using (show L+M+N=2 by linarith)
  · change L^2+M^2+N^2=12
    linear_combination 2*d1+(N-L-M+2)*sum

theorem power_law (a : ℝ) (h : poly a=0) (k : ℕ) : a^(k+3)+2*a^k=2*a^(k+2)+4*a^(k+1) := by
  simp only [pow_add]
  unfold poly at h
  linear_combination a^k*h

noncomputable def amp (e : Bool) (t : ℝ) : ℝ :=
  if e then (68036*t^2+73624*t-43864)/47 else numer t/47

theorem amp_factor (g : Roots) (e : Bool) :
    amp e g.L=(numer g.L/47)*(unitAt g.L)^e.toNat := by
  cases e <;> simp [amp,numer,unitAt]
  have h := g.rootL; unfold poly at h
  linear_combination -(53932*g.L+4036)/47*h

def value (e : Bool) (k : ℕ) : ℕ := if e then y k else x k

theorem value_law (e : Bool) (k : ℕ) :
    (value e (k+3):ℝ)+2*(value e k:ℝ)=2*(value e (k+2):ℝ)+4*(value e (k+1):ℝ) := by
  have h := OMA.R_oeis_a065026_R1.two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at h
  cases e
  · exact_mod_cast h.1
  · exact_mod_cast h.2

noncomputable def formula (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  amp e g.L*g.L^k+amp e g.M*g.M^k+amp e g.N*g.N^k

theorem formula_law (g : Roots) (e : Bool) (k : ℕ) :
    formula g e (k+3)+2*formula g e k=2*formula g e (k+2)+4*formula g e (k+1) := by
  unfold formula
  linear_combination amp e g.L*power_law _ g.rootL k+amp e g.M*power_law _ g.rootM k
    +amp e g.N*power_law _ g.rootN k

theorem formula_start (g : Roots) (e : Bool) (k : Fin 3) : formula g e k=(value e k:ℝ) := by
  let T := traceP g.L g.M g.N
  have h0 : T 0=3 := by simp [T,traceP]; norm_num
  obtain ⟨h1,h2⟩ := trace_initial g
  change T 1=2 at h1
  change T 2=12 at h2
  have law (j : ℕ) : T (j+3)+2*T j=2*T (j+2)+4*T (j+1) := by
    dsimp [T,traceP]
    linarith [power_law _ g.rootL j,power_law _ g.rootM j,power_law _ g.rootN j]
  have h3 : T 3=26 := by linarith [law 0]
  have h4 : T 4=96 := by linarith [law 1]
  dsimp only [T,traceP] at h0 h1 h2 h3 h4
  cases e <;> fin_cases k <;> norm_num [formula,amp,numer,value,x,y,u,v,s,state] <;>
    first | linear_combination (53932*h2+57968*h1-35792*h0)/47
          | linear_combination (53932*h3+57968*h2-35792*h1)/47
          | linear_combination (53932*h4+57968*h3-35792*h2)/47
          | linear_combination (68036*h2+73624*h1-43864*h0)/47
          | linear_combination (68036*h3+73624*h2-43864*h1)/47
          | linear_combination (68036*h4+73624*h3-43864*h2)/47

theorem binet (g : Roots) (e : Bool) (k : ℕ) : (value e k:ℝ)=formula g e k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<3
    · exact (formula_start g e ⟨k,small⟩).symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [Nat.add_comm 3 d]
    have a := value_law e d
    rw [ih d (by omega),ih (d+1) (by omega),ih (d+2) (by omega)] at a
    linarith [formula_law g e d]

theorem asymptotic_parity (g : Roots) (e : Bool) :
    Tendsto (fun k => (value e k:ℝ)/g.L^k) atTop (𝓝 (amp e g.L)) := by
  have lp := g.large
  have mp := g.negative
  have np := g.small
  have pos : 0<g.L := by linarith
  have away (t : ℝ) (ht : -g.L<t ∧ t<g.L) :
      Tendsto (fun k : ℕ => (t/g.L)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> first | exact (lt_div_iff₀ pos).mpr (by linarith) | exact (div_lt_iff₀ pos).mpr (by linarith))
  have hm := (away g.M (by constructor <;> linarith)).const_mul (amp e g.M)
  have hn := (away g.N (by constructor <;> linarith)).const_mul (amp e g.N)
  have all := (tendsto_const_nhds (x:=amp e g.L)).add hm |>.add hn
  simp only [mul_zero,add_zero] at all
  apply all.congr'
  apply Filter.Eventually.of_forall
  intro k; dsimp only; rw [binet g e k]
  dsimp [formula]; rw [div_pow,div_pow]
  field_simp [ne_of_gt pos]

end Barker065026
