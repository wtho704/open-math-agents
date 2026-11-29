import FolkExponent

/-! A quantitative obstruction to palette-dependent first-obstruction estimates.
We use @yhay81's seed, @Mapika's padding and the interval comparison of
@kaleidoKurt. The power in the conclusion comes from the exact dyadic expansion. -/
namespace FolkExponent
open ArithmeticFolkman FolkPrice Finset Filter Real Erdos142 Erdos142CoverBootstrap

noncomputable def optimal (q : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ K, charge q K from ⟨_,fixed_price q⟩)
theorem optimal_ok (q : ℕ) : charge q (optimal q) := by
  classical
  exact Nat.find_spec _
theorem optimal_le {q K : ℕ} (h : charge q K) : optimal q ≤ K := by
  classical
  exact Nat.find_min' _ h

private theorem singletons {X : Finset ℕ} {L q : ℕ} (lt : L≤q) (inL : X⊆Icc 1 L) : paint q X := by
  classical
  refine ⟨fun i => {i.val+1}, ?_, ?_⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp (inL hx)
    exact mem_biUnion.mpr ⟨⟨x-1,by omega⟩,mem_univ _,by simp [show x-1+1=x by omega]⟩
  · intro i
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k:=3) (by decide)
    rintro ⟨a,d,hd,h⟩
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    simp only [zero_mul,add_zero,one_mul,mem_singleton] at h₀ h₁
    omega

private theorem windows (t L : ℕ) : r 4 (t*L) ≤ t*r 4 L := by
  cases t with
  | zero =>
    simp only [Nat.zero_mul]
    obtain ⟨S,inside,_,size⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k:=4) (by decide) 0
    rw [←size]
    simpa using Finset.card_le_card inside
  | succ t =>
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul,Nat.succ_mul _ (r 4 L)]
      exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le 4 _ _).trans
        (Nat.add_le_add_right ih _)

private theorem transfer {q L N : ℕ} (pos : 0<L) (ln : L≤N) (first : bad q L)
    (minimal : ∀ j<L, ¬bad q j)
    (pad : ∀ X : Finset ℕ, X⊆Icc 1 L → (X:Set ℕ).IsAPOfLengthFree 4 →
      ∃ Z : Finset ℕ, X⊆Z ∧ Z⊆Icc 1 (4*L) ∧ (Z:Set ℕ).IsAPOfLengthFree 4 ∧
        r 4 L+X.card≤Z.card ∧ 4*L<Z.card^2) :
    q^2*r 4 N ≤ 2*N*optimal q := by
  obtain ⟨X,inside,free,no⟩ := first
  obtain ⟨Z,xz,zi,zf,zb,zd⟩ := pad X inside free
  have big : r 4 (4*L) ≤ 4*Z.card := (windows 4 L).trans (Nat.mul_le_mul_left _ (by omega))
  have k := optimal_ok q L ⟨X,inside,free,no⟩ minimal Z zi zf big zd (fun p => no (paint_subset xz p))
  have cost : q^2*r 4 L ≤ optimal q*L := (Nat.mul_le_mul_left (q^2) (by omega)).trans k
  let n := N / L + 1
  have cover : N≤n*L := by simpa [n,Nat.mul_comm L] using (Nat.lt_mul_div_succ N pos).le
  have length : n*L≤2*N := by dsimp [n]; rw [Nat.add_one_mul]; have := Nat.div_mul_le_self N L; omega
  have upper := (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 cover).trans (windows n L)
  calc
    q^2*r 4 N ≤ q^2*(n*r 4 L) := Nat.mul_le_mul_left _ upper
    _ = n*(q^2*r 4 L) := by ring
    _ ≤ n*(optimal q*L) := Nat.mul_le_mul_left _ cost
    _ = (n*L)*optimal q := by ring
    _ ≤ 2*N*optimal q := Nat.mul_le_mul_right _ length

private theorem rho_small {ε : ℝ} (h : 0<ε) : ∀ᶠ j : ℕ in atTop, rho j < ε := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (rothNumberNat_isLittleO_id.def (half_pos h))
  refine eventually_atTop.mpr ⟨n,fun j hj => ?_⟩
  have eq : (((2:ℕ)^j:ℕ):ℝ) = (2:ℝ)^j := by norm_num
  have le : (rothNumberNat (2^j):ℝ) ≤ (ε/2)*(2:ℝ)^j := by
    simpa [Real.norm_eq_abs] using hn (2^j) (hj.trans Nat.lt_two_pow_self.le)
  exact ((div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mpr le).trans_lt (half_lt_self h)

theorem optimal_superpower {v : ℝ} (v1 : 1<v) (gap : 7/2<v^2)
    {A : ℝ} (a0 : 0<A) (Q : ℕ) : ∃ q : ℕ, Q<q ∧ A*(q:ℝ)^(2-v) < optimal q := by
  classical
  by_contra! bound
  obtain ⟨C,c0,seeds⟩ := Erdos142SparseParams.seed_of_family Erdos142SparseSeed.interval_containers
  obtain ⟨j₀,get⟩ := eventually_atTop.mp seeds
  obtain ⟨l₀,pack⟩ := eventually_atTop.mp Erdos142CoverPadding.pad
  let T := max Q l₀ + 2
  have tpos : 0<(T:ℝ) := by exact_mod_cast (by dsimp [T]; omega : 0<T)
  obtain ⟨j₁,small⟩ := eventually_atTop.mp (rho_small (ε := 1/((T:ℝ)*C)) (by positivity))
  let cost := 2*A*(2*C)^v
  obtain ⟨j,hj,gain⟩ := power_gain v1 gap cost (by dsimp [cost]; positivity) (max j₀ j₁)
  let M : ℕ := 2^j
  let N : ℕ := 2^(next j)
  obtain ⟨X,xi,xf,xpos,xsmall⟩ := get j ((le_max_left ..).trans hj)
  have has : ∃ p, paint p X := ⟨N,singletons le_rfl xi⟩
  let p := Nat.find has
  obtain ⟨B,cov,free⟩ := Nat.find_spec has
  have mp : 0<(M:ℝ) := by dsimp [M]; positivity
  have np : 0<(N:ℝ) := by dsimp [N]; positivity
  have rp : 0≤rho j := by dsimp [rho]; positivity
  have rpn : 0≤rho (next j) := by dsimp [rho]; positivity
  have rup : (r 3 M:ℝ)/M ≤ rho j := by
    have e : (M:ℝ)=(2:ℝ)^j := by simp [M]
    change _ ≤ (rothNumberNat M:ℝ)/(2:ℝ)^j
    rw [←e]; exact div_le_div_of_nonneg_right (by exact_mod_cast Erdos142CoverConsequence.three_le_roth M) mp.le
  have pal : 1≤(p:ℝ)*(C*rho j) := by
    apply Erdos142CoverConsequence.palette_lower xpos (P:=B) (cover:=cov) (free:=free)
    intro Y sub f
    exact (xsmall Y sub f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rup c0.le) (by positivity))
  have far : T<p := by
    by_contra! lo
    have hh := (lt_div_iff₀ (mul_pos tpos c0)).mp (small j ((le_max_right ..).trans hj))
    have cc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo : (p:ℝ)≤T) (mul_nonneg c0.le rp)
    nlinarith
  let q := p-1
  have qQ : Q<q := by dsimp [q,T] at *; omega
  have ql : l₀<q := by dsimp [q,T] at *; omega
  have qp : q<p := by dsimp [q,T] at *; omega
  have pq : p≤2*q := by dsimp [q,T] at *; omega
  have qpos : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have badN : bad q N := ⟨X,xi,xf,Nat.find_min has qp⟩
  have existsL : ∃ L,bad q L := ⟨N,badN⟩
  let L := Nat.find existsL
  have first : bad q L := Nat.find_spec existsL
  have qL : q<L := by
    obtain ⟨Y,yi,_,no⟩ := first
    by_contra! le
    exact no (singletons le yi)
  have spend := transfer (by omega : 0<L) (Nat.find_min' existsL badN) first
    (fun j hj => Nat.find_min existsL hj) (pack L (by omega))
  have count := (Nat.mul_le_mul_left (q^2) (Erdos142CoverPadding.roth_le_r N)).trans spend
  have money : (q:ℝ)^2*rho (next j) ≤ 2*(optimal q:ℝ) := by
    have rr : rho (next j)=(rothNumberNat N:ℝ)/N := by simp [rho,N]
    rw [rr,←mul_div_assoc,div_le_iff₀ np]
    have cast : (q:ℝ)^2*(rothNumberNat N:ℝ) ≤ 2*(N:ℝ)*(optimal q:ℝ) := by exact_mod_cast count
    linarith
  have charges := bound q qQ
  have qid : (q:ℝ)^(2-v)*(q:ℝ)^v=(q:ℝ)^2 := by
    rw [←Real.rpow_add qpos]; norm_num
  have budget : (q:ℝ)^v*rho (next j) ≤ 2*A := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos qpos (2-v))).mp
    rw [←mul_assoc,qid]
    calc (q:ℝ)^2*rho (next j) ≤ 2*(optimal q:ℝ) := money
         _ ≤ (q:ℝ)^(2-v)*(2*A) := by linarith
  have h1 : 1≤(q:ℝ)*((2*C)*rho j) := by
    have cc := mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 2*(q:ℝ) by exact_mod_cast pq) (mul_nonneg c0.le rp)
    nlinarith
  have big := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) h1 (by linarith : 0≤v)
  rw [Real.one_rpow] at big
  have smallgain : rho (next j) ≤ cost*(rho j)^v := calc
    _ ≤ ((q:ℝ)*((2*C)*rho j))^v*rho (next j) := by simpa using mul_le_mul_of_nonneg_right big rpn
    _ = ((q:ℝ)^v*rho (next j))*((2*C)^v*(rho j)^v) := by
      rw [Real.mul_rpow qpos.le (by positivity),Real.mul_rpow (by positivity) rp]; ring
    _ ≤ (2*A)*((2*C)^v*(rho j)^v) := mul_le_mul_of_nonneg_right budget (by positivity)
    _ = _ := by dsimp [cost]; ring
  exact gain.not_ge smallgain

theorem optimal_one_eighth {A : ℝ} (a0 : 0<A) (Q : ℕ) :
    ∃ q : ℕ, Q<q ∧ A*(q:ℝ)^(1/8:ℝ) < optimal q := by
  rw [show (1/8:ℝ)=2-15/8 by norm_num]
  exact (optimal_superpower (v:=15/8) (by norm_num) (by norm_num) a0 Q)

theorem unbounded_normalized {γ A : ℝ} (exp : γ < 2-√(7/2:ℝ)) (a0 : 0<A) (Q : ℕ) :
    ∃ q : ℕ, Q<q ∧ A*(q:ℝ)^γ < optimal q := by
  have nonneg := Real.sqrt_nonneg (7/2:ℝ)
  have square := Real.sq_sqrt (by norm_num : 0≤(7/2:ℝ))
  have v1 : 1<2-γ := by nlinarith
  have cmp := mul_self_lt_mul_self nonneg (show √(7/2:ℝ)<2-γ by linarith)
  have gap : (7/2:ℝ)<(2-γ)^2 := by nlinarith
  simpa only [sub_sub_cancel] using (optimal_superpower v1 gap a0 Q)

end FolkExponent
#print axioms FolkExponent.unbounded_normalized
#print axioms FolkExponent.optimal_superpower
#print axioms FolkExponent.optimal_one_eighth
