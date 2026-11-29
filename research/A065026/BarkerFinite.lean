import BarkerResonance
import BarkerModes

namespace Barker065026
open Filter Topology

theorem no_amplitude_identity (g : Roots) {B r j e m n : ℕ} (hr : 0<r) (hj : j ≤ r)
    (he : e ≤ 1) (hb : r=1 → 2 ≤ B) :
    (B:ℝ)*ampl g^r*unitAt g.L^j*g.L^m ≠ ampl g*unitAt g.L^e*g.L^n := by
  intro h
  obtain ⟨large,np,ns,apos,up,un⟩ := root_signs g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  have rel : (B:ℝ)*ampl g^k*unitAt g.L^j*g.L^m=unitAt g.L^e*g.L^n := by
    apply mul_left_cancel₀ apos.ne'
    rw [pow_succ] at h
    linear_combination h
  by_cases hz : k=0
  · subst k
    simp only [pow_zero,mul_one] at rel
    exact single_nonresonance g.rootL g.rootN large ⟨np,ns⟩ up un B j e m n (hb rfl) hj he rel
  · apply many_nonresonance g.rootL B k j e m n (by omega)
    unfold ampl at rel
    rw [div_pow] at rel
    field_simp at rel
    linear_combination rel

/-- For each fixed arity only finitely many target terms have a product
representation, allowing repeated factors and all positive indices beyond 1. -/
theorem fixed_arity_finite (d : ℕ) (two : 2 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin d → ℕ, (∀ j, 2 ≤ i j) → (∏ j,b (i j)) ≠ b n := by
  classical
  by_contra! bad
  choose out hout f hi hit using bad
  let F := hyperfilter ℕ
  let g := roots
  have inf : Tendsto out F atTop := by
    apply tendsto_atTop.mpr; intro a
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop a)] with t ht
    exact ht.trans (hout t)
  obtain ⟨v⟩ := product_mode F g d (fun j t => f t j) (fun j t => hi t j)
  obtain ⟨e,O,houtLim⟩ := tail_mode F g out inf
  obtain ⟨large,_,_,apos,up,_⟩ := root_signs g
  have rpos : 0<v.r := by
    by_contra! hz
    have ev := v.constant (by omega)
    obtain ⟨t,ht,he⟩ := (ev.and (tendsto_atTop.mp inf (v.B+1))).exists
    change (∏ j,b (f t j))=v.B at ht
    rw [hit t] at ht
    have lb := @StrictMono.le_apply ℕ _ _ _ strict_b (out t)
    omega
  have en : e.toNat ≤ 1 := by cases e <;> decide
  have bpos : (0:ℝ)<v.B := by exact_mod_cast v.bpos
  let A := (v.B:ℝ)*ampl g^v.r*unitAt g.L^v.j
  let C := ampl g*unitAt g.L^e.toNat
  have cpos : 0<C := mul_pos apos (pow_pos up _)
  have eqp (t : ℕ) : (∏ j,b (f t j))=b (out t) := hit t
  have lp : 0<g.L := by linarith
  have logr : Tendsto (fun t => g.L^(O t)/g.L^(v.K t)) F (𝓝 (A/C)) := by
    apply (v.limit.div houtLim cpos.ne').congr'
    filter_upwards [tendsto_atTop.mp inf 1] with t ht
    change ((((∏ j,b (f t j)):ℕ):ℝ)/g.L^(v.K t))/((b (out t):ℝ)/g.L^(O t))=_
    rw [eqp]
    have bn : (0:ℝ)<b (out t) := by exact_mod_cast (show 0<b (out t) from ht.trans strict_b.le_apply)
    field_simp [bn.ne',lp.ne']
  have positive : 0<A/C := div_pos (mul_pos (mul_pos bpos (pow_pos apos _)) (pow_pos up _)) cpos
  obtain ⟨m,n,h⟩ := discrete_ratio large positive O v.K logr
  apply no_amplitude_identity g (B:=v.B) rpos v.parity en (fun h => by rcases v.fixedFactor with hq|hB; omega; exact hB)
    (m:=m) (n:=n)
  change A*g.L^m=C*g.L^n
  field_simp [cpos.ne'] at h
  linear_combination h

theorem bounded_arities_finite (bound : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 2 ≤ d → d ≤ bound → ∀ i : Fin d → ℕ,
      (∀ j, 2 ≤ i j) → (∏ j,b (i j)) ≠ b n := by
  induction bound with
  | zero => exact ⟨0,fun _ _ _ lo hi => (by omega : False).elim⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases small : 2 ≤ k+1
    · obtain ⟨v,hv⟩ := fixed_arity_finite _ small
      refine ⟨max u v,?_⟩
      intro n hn d lo hi ids good
      rcases lt_or_eq_of_le hi with h|rfl
      · exact hu n ((le_max_left _ _).trans hn) d lo (by omega) ids good
      · exact hv n ((le_max_right _ _).trans hn) ids good
    · exact ⟨0,fun _ _ _ lo hi => (by omega : False).elim⟩

end Barker065026
