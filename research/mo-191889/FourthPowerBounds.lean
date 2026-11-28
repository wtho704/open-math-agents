import CofactorsThrough1049
import Cofactors1097Through1489

/-!
# Combined bounds for the bounded fourth-power census

The previous certificate is the file `proofs/mo-191889.R1.H3.R1.H1.lean` at
commit `2dda6aa583dd331dd23b02f6f6ef12b44ddad1db`. Its certified lower bound
is 1097. The new band removes every remaining eligible cofactor through 1489.

To reproduce the result, prepare the project toolchain and its merged reduction
`OMAReductions.R_mo_191889_R1_H3_R1`. Copy the previous certificate into a build
directory as `CofactorsThrough1049.lean` and place the two files from this
directory beside it. In the pinned formal-conjectures checkout, set
`proof_dir` to the absolute path of that build directory and run

```sh
(
  set -e
  for module in CofactorsThrough1049 Cofactors1097Through1489 FourthPowerBounds
  do
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$proof_dir" "$module"
  done
)
```
The last file prints the axioms of the combined bound.
-/

namespace OMA.Cofactors1097Through1489

theorem parameter_bounds_after_1489 {b z x y : ℕ} (bhi : b≤1456256357804)
    (hx : 0<x) (hy : 0<y) (cop : x.Coprime y) (hz : b∣z)
    (hsum : x^4+y^4=b*z^2) (cut : b*z^2<3088257489493360278725196965477359217) :
    ∃ k, z=b*k ∧ 1513≤k ∧ b≤11049565809 ∧
      (k≠1513 → 1553≤k ∧ b≤10859009089) ∧ (k≠1513 → k≠1553 → b≤10640865201) := by
  obtain ⟨k,hk,lo,_,_⟩ := OMA.Cofactor313.parameter_bounds_after_1049 bhi hx hy cop hz hsum cut
  obtain ⟨k',hk',_,kpr,_,filters,_,_⟩ :=
    OMA.R_mo_191889_R1_H3_R1.parameter_bounds_after_small_cofactors bhi hx hy cop hz hsum cut
  have bpos : 0<b := by
    by_contra! h
    obtain rfl : b=0 := by omega
    simp at hsum
    omega
  have ke : k'=k := Nat.mul_left_cancel bpos (hk'.symm.trans hk)
  subst k'
  have val : b*z^2=b^3*k^2 := by rw [hk];ring
  rw [val] at hsum cut
  obtain ⟨lower,second,third⟩ := advance_band lo kpr cop hsum cut
  let P (b k : ℕ) : Prop := b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
    (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] ∧
    (b^3*k^2)%17 ∈ [0,1,2,3,4,5,8,9,12,13,14,15,16]
  have hit : P b k := ⟨filters.1,filters.2.1,filters.2.2.1,filters.2.2.2,OMA.Cofactor313.sum_residues_mod_seventeen hsum⟩
  have cap1513 (hk : 1513≤k) : b≤11049565809 := filtered_cap (P:=P) (B:=11049565883)
    cut hk hit (by decide) (by decide) (by decide +kernel)
  have cap1553 (hk : 1553≤k) : b≤10859009089 := filtered_cap (P:=P) (B:=10859009105)
    cut hk hit (by decide) (by decide) (by decide +kernel)
  have cap1601 (hk : 1601≤k) : b≤10640865201 := filtered_cap (P:=P) (B:=10640865321)
    cut hk hit (by decide) (by decide) (by decide +kernel)
  exact ⟨k,hk,lower,cap1513 lower,fun h => ⟨second h,cap1553 (second h)⟩,fun h j => cap1601 (third h j)⟩

end OMA.Cofactors1097Through1489

#print axioms OMA.Cofactors1097Through1489.parameter_bounds_after_1489
