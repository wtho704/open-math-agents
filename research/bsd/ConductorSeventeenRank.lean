import research.bsd.TwoIsogenyMaps
import research.bsd.PointVariableChange
import research.bsd.ConductorSeventeen
import research.bsd.RationalDescent

/-! Mordell–Weil ranks and the two sides of weak BSD for Cremona 17a1–4.
The coordinate changes use Michael Stoll's point-group equivalences. The
coefficient identities and analytic equality are those of ConductorSeventeen.
All four labels refer to the exact published integral equations. -/

open WeierstrassCurve BSDTwoIsogeny BSDTwoIsogeny.Maps

namespace BSDTwoIsogeny.Maps.Arrow
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {A B : Params F}

def pointDual (f : Arrow A B) : BSDDescentTransport.DualMaps (Pt A) (Pt B) 2 :=
  ⟨f.hom, f.dual.hom, f.dual_hom, fun Q => by simpa only [dual_dual] using f.dual.dual_hom Q⟩

/-- Equality at the cardinal-valued rank, also for fields where the point groups
are not known to be finitely generated. -/
theorem rank_eq (f : Arrow A B) : Module.rank ℤ (Pt A) = Module.rank ℤ (Pt B) :=
  BSDRationalDescent.rank_eq_of_dual f.pointDual (by decide)

end BSDTwoIsogeny.Maps.Arrow

namespace BSDSeventeen.Class
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

omit [CharZero F] in
private theorem rank_change (c : VariableChange F) {W V : WeierstrassCurve F} [W.IsElliptic]
    (h : c • W = V) : Module.rank ℤ W.toAffine.Point = Module.rank ℤ V.toAffine.Point := by
  subst V
  exact (Affine.Point.equivVariableChange W c).symm.toIntLinearEquiv.rank_eq

/-- The conductor-17 diagram has one hub. Each other label is reached by
one degree-two quotient and coordinate changes. A property admitting these
transports can therefore be checked on the hub. -/
theorem from_hub (F : Type*) [Field F] [CharZero F]
    (C R : WeierstrassCurve F → WeierstrassCurve F → Prop)
    (chg : ∀ (A : Params F) (c : VariableChange F) {V}, c • A.curve = V → C A.curve V)
    (arr : ∀ {A B : Params F}, Arrow A B → R A.curve B.curve)
    (pad : ∀ {U V}, C U V → R U V)
    (before : ∀ {U V W}, C U V → R V W → R U W)
    (after : ∀ {U V W}, R U V → C V W → R U W) :
    ∃ A : Params F, ∀ i : Label, R A.curve (curve F i) := by
  let A : Params F := ⟨-15,-16,by norm_num,by norm_num⟩
  let B : Params F := ⟨30,289,by norm_num,by norm_num⟩
  let C : Params F := ⟨33,272,by norm_num,by norm_num⟩
  let D : Params F := ⟨-66,1,by norm_num,by norm_num⟩
  let G : Params F := ⟨-18,17,by norm_num,by norm_num⟩
  let H : Params F := ⟨36,256,by norm_num,by norm_num⟩
  let f : Arrow A B := ⟨1,one_ne_zero,by norm_num [A,B],by norm_num [A,B]⟩
  let g : Arrow C D := ⟨1,one_ne_zero,by norm_num [C,D],by norm_num [C,D]⟩
  let h : Arrow G H := ⟨1,one_ne_zero,by norm_num [G,H],by norm_num [G,H]⟩
  obtain ⟨c2,c1,c3,c4,s3,s4⟩ :=
    charts (Units.mk0 (2:F) (by norm_num)) (Units.mk0 (4:F) (by norm_num)) rfl rfl
  refine ⟨A,?_⟩
  intro i
  cases i with
  | a1 => exact after (arr f) (chg B _ c1)
  | a2 => exact pad (chg A _ c2)
  | a3 => exact before (chg A _ s3) (after (arr g) (chg D _ c3))
  | a4 => exact before (chg A _ s4) (after (arr h) (chg H _ c4))

/-- Pairwise equality of Mordell–Weil ranks over every characteristic-zero field. -/
theorem point_rank_eq (F : Type*) [Field F] [CharZero F] [DecidableEq F] (i j : Label) :
    Module.rank ℤ (curve F i).toAffine.Point = Module.rank ℤ (curve F j).toAffine.Point := by
  let R (W V : WeierstrassCurve F) := Module.rank ℤ W.toAffine.Point = Module.rank ℤ V.toAffine.Point
  obtain ⟨_,common⟩ := from_hub F R R (fun A c V h => by
    let : A.curve.IsElliptic := model_elliptic (by simp) A.hb A.hd
    exact rank_change c h) (fun f => f.rank_eq) (fun h => h) (fun h k => h.trans k) (fun h k => h.trans k)
  exact (common i).symm.trans (common j)

theorem point_finrank_eq (F : Type*) [Field F] [CharZero F] [DecidableEq F] (i j : Label) :
    Module.finrank ℤ (curve F i).toAffine.Point = Module.finrank ℤ (curve F j).toAffine.Point :=
  congrArg Cardinal.toNat (point_rank_eq F i j)

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- The pointwise target of NumberField.weakBSD.R3.H3, on the same proposed continuation. -/
def upperFor (E : WeierstrassCurve.Affine K) (L : ℂ → ℂ) : Prop :=
  (Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s) →
  meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

theorem upper_iff (i j : Label) (L : ℂ → ℂ) :
    upperFor (curve K i) L ↔ upperFor (curve K j) L := by
  unfold upperFor
  rw [complete_LSeries K i j,point_finrank_eq K i j]

/-- Full weak BSD over any number field transfers in both directions, with exactly
the same meromorphic function and central order. -/
theorem weak_iff (i j : Label) :
    BSDRationalDescent.weakFor (curve K i) ↔ BSDRationalDescent.weakFor (curve K j) := by
  unfold BSDRationalDescent.weakFor
  rw [complete_LSeries K i j,point_finrank_eq K i j]

end BSDSeventeen.Class


