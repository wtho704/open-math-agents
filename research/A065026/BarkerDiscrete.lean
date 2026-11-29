import BarkerRoots

namespace Barker065026
open Filter Topology

/-- A positive limit of ratios of powers of one real base is itself such a ratio. -/
theorem discrete_ratio {l : Filter ℕ} [l.NeBot] {L Z : ℝ} (large : 1<L) (pos : 0<Z)
    (out input : ℕ → ℕ) (h : Tendsto (fun t => L^(out t)/L^(input t)) l (𝓝 Z)) :
    ∃ m n : ℕ, Z*L^m=L^n := by
  have lp : 0<L := by linarith
  have lg := Real.log_pos large
  have limit := (Real.continuousAt_log pos.ne').tendsto.comp h
  have castlimit : Tendsto (fun t => (((out t:ℤ)-(input t:ℤ):ℤ):ℝ)) l (𝓝 (Real.log Z/Real.log L)) := by
    apply (limit.div_const (Real.log L)).congr'
    apply Eventually.of_forall
    intro t
    change Real.log (L^(out t)/L^(input t))/Real.log L=_
    rw [Real.log_div (pow_ne_zero _ lp.ne') (pow_ne_zero _ lp.ne'),Real.log_pow,Real.log_pow]
    push_cast
    field_simp [lg.ne']
  have mem : Real.log Z/Real.log L ∈ Set.range ((↑) : ℤ → ℝ) :=
    Real.isClosed_range_intCast.mem_of_tendsto castlimit (Eventually.of_forall fun t => ⟨_,rfl⟩)
  obtain ⟨z,hz⟩ := mem
  have hz' : (z:ℝ)*Real.log L=Real.log Z := (eq_div_iff lg.ne').mp hz
  have eq : L^z=Z := Real.log_injOn_pos (zpow_pos lp _) pos (by rwa [Real.log_zpow])
  cases z with
  | ofNat n => exact ⟨0,n,by simpa using eq.symm⟩
  | negSucc n =>
    refine ⟨n+1,0,?_⟩
    rw [← eq,zpow_negSucc,pow_zero,inv_mul_cancel₀ (pow_ne_zero _ lp.ne')]

theorem ultra_nat_cases (F : Ultrafilter ℕ) (i : ℕ → ℕ) :
    Tendsto i F atTop ∨ ∃ c : ℕ, ∀ᶠ t in F,i t=c := by
  rcases (F.map i).le_cofinite_or_eq_pure with h|⟨c,h⟩
  · exact Or.inl (h.trans_eq Nat.cofinite_eq_atTop)
  · right; refine ⟨c,?_⟩
    have eq : Filter.map i (F:Filter ℕ)=pure c := by rw [← Ultrafilter.coe_map,h,Ultrafilter.coe_pure]
    change {v : ℕ | v=c} ∈ Filter.map i (F:Filter ℕ)
    rw [eq]; simp

end Barker065026
