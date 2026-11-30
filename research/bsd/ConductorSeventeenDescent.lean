import research.bsd.GeometricTwoIsogeny

/-! Coordinate changes, explicit geometric dual maps of uniform scalar four on
the conductor-17 class, and their action on actual global and locally trivial
cohomology. All coefficients and the geometric Galois actions are those of
the registered Weierstrass curves. -/

open CategoryTheory TopRep WeierstrassCurve WeierstrassCurve.Affine
open BSDDescentTransport BSDTwoIsogeny BSDTwoIsogeny.Maps BSDGeometricIsogeny

namespace BSDSeventeen.Descent
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] {E D W : WeierstrassCurve.Affine K}

/-- Paired morphisms of the geometric Galois modules whose composites are multiplication by m. -/
structure Pair (E D : WeierstrassCurve.Affine K) (m : ℕ) where
  f : E.galoisRepresentation ⟶ D.galoisRepresentation
  g : D.galoisRepresentation ⟶ E.galoisRepresentation
  gf : ∀ P, g.hom (f.hom P) = m • P
  fg : ∀ Q, f.hom (g.hom Q) = m • Q

namespace Pair
variable {m n : ℕ}

def symm (X : Pair E D m) : Pair D E m := ⟨X.g,X.f,X.fg,X.gf⟩

def trans (X : Pair E D m) (Y : Pair D W n) : Pair E W (m*n) where
  f := X.f ≫ Y.f
  g := Y.g ≫ X.g
  gf P := by
    change X.g.hom (Y.g.hom (Y.f.hom (X.f.hom P))) = _
    rw [Y.gf,map_nsmul,X.gf,smul_smul,Nat.mul_comm]
  fg Q := by
    change Y.f.hom (X.f.hom (X.g.hom (Y.g.hom Q))) = _
    rw [X.fg,map_nsmul,Y.fg,smul_smul]

private theorem scalar_id (m : ℕ) (P : E.galoisRepresentation) :
    (m • (𝟙 E.galoisRepresentation)).hom P=m • P := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [succ_nsmul,TopRep.hom_add,ContIntertwiningMap.add_apply,ih,succ_nsmul]; rfl

theorem comp (X : Pair E D m) : X.f ≫ X.g = m • 𝟙 _ := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro P
  exact (X.gf P).trans (scalar_id m P).symm

def twice (E : WeierstrassCurve.Affine K) : Pair E E 2 :=
  ⟨𝟙 _,2 • (𝟙 _),fun P => scalar_id 2 P,fun P => scalar_id 2 P⟩

end Pair

private abbrev C (K : Type*) [Field K] := AlgebraicClosure K

def chartEquiv (W : WeierstrassCurve K) [W.IsElliptic] (c : VariableChange K) :
    (c • W).toAffine.galoisRepresentation ≃+ W.toAffine.galoisRepresentation :=
  (Point.equivOfEq (W.map_variableChange c (algebraMap K (C K))).symm).trans
    (Point.equivVariableChange (W.map (algebraMap K (C K))) (c.map (algebraMap K (C K))))

private theorem chart_some (W : WeierstrassCurve K) [W.IsElliptic] (c : VariableChange K)
    {x y : C K} (h : ((c • W).baseChange (C K)).toAffine.Nonsingular x y) :
    ∃ h', chartEquiv W c (.some x y h) = .some
      (algebraMap K (C K) (c.u:K)^2*x+algebraMap K (C K) c.r)
      (algebraMap K (C K) (c.u:K)^3*y+algebraMap K (C K) (c.u:K)^2*algebraMap K (C K) c.s*x+algebraMap K (C K) c.t) h' := by
  let φ := algebraMap K (C K)
  have eq := (W.map_variableChange c φ).symm
  have k : (c.map φ • W.map φ).toAffine.Nonsingular x y := eq ▸ h
  have move : Point.equivOfEq eq (.some x y h) = .some x y k := Point.equivOfEq_some eq _
  change ∃ _, Point.equivVariableChange (W.map φ) (c.map φ) (Point.equivOfEq eq (.some x y h)) = _
  rw [move]
  exact ⟨_,Point.equivVariableChange_some (W.map φ) (c.map φ) k⟩

theorem chart_equivariant (W : WeierstrassCurve K) [W.IsElliptic] (c : VariableChange K)
    (σ : Field.absoluteGaloisGroup K) (P : (c • W).toAffine.galoisRepresentation) :
    chartEquiv W c ((c • W).toAffine.galoisRepresentation.ρ σ P) =
      W.toAffine.galoisRepresentation.ρ σ (chartEquiv W c P) := by
  let τ : (C K) ≃ₐ[K] (C K) := σ
  change ((c • W).baseChange (C K)).toAffine.Point at P
  change chartEquiv W c (Point.map (W':=c • W) τ.toAlgHom P) = Point.map (W':=W) τ.toAlgHom (chartEquiv W c P)
  cases P with
  | zero => change chartEquiv W c 0 = Point.map (W':=W) τ.toAlgHom (chartEquiv W c 0); rw [(chartEquiv W c).map_zero]; rfl
  | some x y h =>
    obtain ⟨_,e1⟩ := chart_some W c h
    obtain ⟨_,e2⟩ := chart_some W c (((c • W).toAffine.baseChange_nonsingular τ.toAlgHom.injective ..).mpr h)
    rw [Point.map_some,e2,e1,Point.map_some]
    change @Eq (W.baseChange (C K)).toAffine.Point _ _
    rw [Point.some.injEq]
    constructor <;> simp

def chartPair (W : WeierstrassCurve K) [W.IsElliptic] (c : VariableChange K) :
    Pair (c • W).toAffine W.toAffine 1 := by
  let e := chartEquiv W c
  let f := repHom e.toAddMonoidHom (chart_equivariant W c)
  let g := repHom e.symm.toAddMonoidHom (fun σ Q => by
    apply e.injective
    exact (e.apply_symm_apply _).trans ((chart_equivariant W c σ (e.symm Q)).trans
      (congrArg (fun P => W.toAffine.galoisRepresentation.ρ σ P) (e.apply_symm_apply Q))).symm)
  exact ⟨f,g,fun P => (e.symm_apply_apply P).trans (one_nsmul P).symm,
             fun Q => (e.apply_symm_apply Q).trans (one_nsmul Q).symm⟩

variable [CharZero K]

def degreeTwo {A B : Params K} (f : Arrow A B) : Pair A.curve B.curve 2 :=
  ⟨geometricMap f,geometricMap f.dual,geom_dual f,fun Q => by
    change geom f (geom f.dual Q)=2 • Q
    simpa only [Arrow.dual_dual] using geom_dual f.dual Q⟩

/-- From 17a2's normalized model to each labeled curve one can choose paired
maps with scalar two (padding the coordinate isomorphism by doubling). Thus
any two labels admit actual geometric maps in both directions with scalar four. -/
theorem class_pair (i j : Class.Label) : Nonempty (Pair (Class.curve K i) (Class.curve K j) 4) := by
  let R (m : ℕ) (U V : WeierstrassCurve K) := Nonempty (Pair U V m)
  obtain ⟨_,common⟩ := Class.from_hub K (R 1) (R 2)
    (fun A c V h => by
      subst V
      let : A.curve.IsElliptic := model_elliptic (by simp) A.hb A.hd
      exact ⟨(chartPair A.curve c).symm⟩)
    (fun f => ⟨degreeTwo f⟩)
    (fun ⟨p⟩ => ⟨(Pair.twice _).trans p⟩)
    (fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩) (fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩)
  obtain ⟨p⟩ := common i
  obtain ⟨q⟩ := common j
  exact ⟨p.symm.trans q⟩

variable [NumberField K] [DecidableEq K]

/-- On actual locally trivial classes the paired maps still compose to four. -/
def class_sha (i j : Class.Label) :
    DualMaps (Class.curve K i).toAffine.tateShafarevich (Class.curve K j).toAffine.tateShafarevich 4 :=
  let p := (class_pair (K:=K) i j).some
  BSDEllipticTransport.shaDual 4 p.f p.g p.comp p.symm.comp

/-- Odd-order parts of Sha agree as groups, with no finiteness assumption. -/
def sha_odd_equiv (i j : Class.Label) (t : ℕ) (odd : t.Coprime 2) :
    Tors (Class.curve K i).toAffine.tateShafarevich t ≃+
      Tors (Class.curve K j).toAffine.tateShafarevich t :=
  torsionEquiv (class_sha i j) (odd.symm.pow_left 2)

/-- At every odd prime-power level the global descent counts are exactly equal. -/
theorem odd_counts (i j : Class.Label) (p n : ℕ) (odd : p.Coprime 2) :
    count (Class.curve K i).toAffine.Point (Class.curve K i).toAffine.tateShafarevich p n =
    count (Class.curve K j).toAffine.Point (Class.curve K j).toAffine.tateShafarevich p n := by
  let X := (class_pair (K:=K) i j).some
  exact count_eq_of_coprime (BSDRationalDescent.pointDual 4 X.f X.g X.comp X.symm.comp)
    (class_sha i j) (odd.symm.pow_left 2) n

/-- The exact rational-event H3 witness transfers through the entire four-curve class,
including the exceptional prime 2, under just finiteness at the first descent. -/
theorem rational_descent_iff (i j : Class.Label)
    [Finite (Quot (Class.curve ℚ i).toAffine.Point 2)] [Finite (Quot (Class.curve ℚ j).toAffine.Point 2)]
    [Finite (Tors (Class.curve ℚ i).toAffine.tateShafarevich 2)] [Finite (Tors (Class.curve ℚ j).toAffine.tateShafarevich 2)]
    (L : ℂ → ℂ) (a : ℕ) :
    BSDEllipticTransport.curveWitness (Class.curve ℚ i) L a ↔ BSDEllipticTransport.curveWitness (Class.curve ℚ j) L a := by
  let X := (class_pair (K:=ℚ) i j).some
  exact BSDRationalDescent.curveWitness_iff_of_geometric_duals (by decide : 4 ≠ 0) X.f X.g X.comp X.symm.comp
    (fun s _ => congrFun (Class.complete_LSeries ℚ i j) s) L a

end
end BSDSeventeen.Descent

