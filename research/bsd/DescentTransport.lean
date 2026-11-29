import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Finite-level descent counts and homomorphisms with scalar duals.
The groups used below need not be finitely generated or globally finite.
-/
namespace BSDDescentTransport

abbrev Quot (A : Type*) [AddCommGroup A] (t : ℕ) :=
  A ⧸ (nsmulAddMonoidHom t : A →+ A).range

abbrev Tors (A : Type*) [AddCommGroup A] (t : ℕ) :=
  (nsmulAddMonoidHom t : A →+ A).ker

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

structure DualMaps (A B : Type*) [AddCommGroup A] [AddCommGroup B] (m : ℕ) where
  f : A →+ B
  g : B →+ A
  gf : ∀ x, g (f x) = m • x
  fg : ∀ y, f (g y) = m • y

def DualMaps.symm {m : ℕ} (P : DualMaps A B m) : DualMaps B A m :=
  ⟨P.g, P.f, P.fg, P.gf⟩

private def torMap (f : A →+ B) (t : ℕ) : Tors A t →+ Tors B t :=
  (f.comp (Tors A t).subtype).codRestrict _ fun x => by
    change t • f (x:A) = 0
    rw [← f.map_nsmul, show t • (x:A) = 0 from x.property, map_zero]

private def quotMap (f : A →+ B) (t : ℕ) : Quot A t →+ Quot B t :=
  QuotientAddGroup.map _ _ f (by
    rintro x ⟨y, rfl⟩
    exact ⟨f y, (f.map_nsmul t y).symm⟩)

private def DualMaps.torsion {m : ℕ} (P : DualMaps A B m) (t : ℕ) :
    DualMaps (Tors A t) (Tors B t) m :=
  ⟨torMap P.f t, torMap P.g t, fun x => Subtype.ext (P.gf x), fun y => Subtype.ext (P.fg y)⟩

private def DualMaps.quotient {m : ℕ} (P : DualMaps A B m) (t : ℕ) :
    DualMaps (Quot A t) (Quot B t) m := by
  refine ⟨quotMap P.f t, quotMap P.g t, ?_, ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change QuotientAddGroup.mk' _ (P.g (P.f y)) = m • QuotientAddGroup.mk' _ y
    rw [P.gf, map_nsmul]
  · intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change QuotientAddGroup.mk' _ (P.f (P.g y)) = m • QuotientAddGroup.mk' _ y
    rw [P.fg, map_nsmul]

private theorem quotient_killed (A : Type*) [AddCommGroup A] (t : ℕ) (x : Quot A t) : t • x = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩

private theorem torsion_killed (A : Type*) [AddCommGroup A] (t : ℕ) (x : Tors A t) : t • x = 0 :=
  Subtype.ext x.property

/-- A factor of the scalar coprime to the level contributes no kernel. -/
private theorem ker_le_tors {t d u : ℕ} (P : DualMaps A B (u*d)) (cop : u.Coprime t)
    (ann : ∀ x : A, t • x = 0) : P.f.ker ≤ Tors A d := by
  intro x hx
  have killed : u • (d • x) = 0 := by
    rw [← mul_smul, ← P.gf, show P.f x = 0 from hx, map_zero]
  have other : t • (d • x) = 0 := ann _
  have divides := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr other)
  rw [cop.gcd_eq_one] at divides
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp divides)

/-- On any finite group, the kernel and cokernel of multiplication by d have equal sizes. -/
theorem card_tors_eq_quot (A : Type*) [AddCommGroup A] [Finite A] (d : ℕ) :
    Nat.card (Tors A d) = Nat.card (Quot A d) := by
  let f := nsmulAddMonoidHom d (α:=A)
  have h1 := f.ker.index_mul_card
  rw [AddSubgroup.index_ker] at h1
  have h2 := f.range.index_mul_card
  rw [AddSubgroup.index_eq_card] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=f.range)) ((Nat.mul_comm _ _).trans (h1.trans h2.symm))


private theorem card_dvd_of_surj {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hs : Function.Surjective f) : Nat.card Y ∣ Nat.card X := by
  have eq : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hs
  rw [← f.ker.index_mul_card, AddSubgroup.index_ker, eq, AddSubgroup.card_top]
  exact dvd_mul_right _ _

private theorem card_dvd_degree_error {t d u : ℕ} (P : DualMaps A B (u*d))
    (cop : u.Coprime t) (ann : ∀ x : A, t • x = 0) :
    Nat.card A ∣ Nat.card B * Nat.card (Tors A d) := by
  rw [← P.f.ker.index_mul_card, AddSubgroup.index_ker]
  exact Nat.mul_dvd_mul (AddSubgroup.card_dvd_of_injective P.f.range.subtype Subtype.val_injective)
    (AddSubgroup.card_dvd_of_le (ker_le_tors P cop ann))

private def flatten (A : Type*) [AddCommGroup A] (t d : ℕ) :
    Tors (Tors A t) d →+ Tors A d :=
  ((Tors A t).subtype.comp (Tors (Tors A t) d).subtype).codRestrict _ fun x =>
    congrArg (fun z : Tors A t => (z : A)) x.property

private lemma quotMap_surj (f : A →+ B) (surj : Function.Surjective f) (t : ℕ) :
    Function.Surjective (quotMap f t) := by
  intro z
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨QuotientAddGroup.mk' _ x,rfl⟩

/-- The numerator of the torsion-count ratio divides a fixed finite-level error. -/
theorem torsion_dvd {t d u : ℕ} (P : DualMaps A B (u*d)) (cop : u.Coprime t) :
    Nat.card (Tors A t) ∣ Nat.card (Tors B t) * Nat.card (Tors A d) := by
  apply (card_dvd_degree_error (P.torsion t) cop (torsion_killed A t)).trans
  apply Nat.mul_dvd_mul_left
  apply AddSubgroup.card_dvd_of_injective (flatten A t d)
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : Tors A d => (z : A)) h

/-- For quotients the error is measured in the original group at level d. -/
theorem quotient_dvd {t d u : ℕ} (P : DualMaps A B (u*d)) (cop : u.Coprime t)
    [Finite (Quot A t)] :
    Nat.card (Quot A t) ∣ Nat.card (Quot B t) * Nat.card (Quot A d) := by
  have div := card_dvd_degree_error (P.quotient t) cop (quotient_killed A t)
  rw [card_tors_eq_quot] at div
  apply div.trans
  apply Nat.mul_dvd_mul_left
  let f := QuotientAddGroup.mk' (nsmulAddMonoidHom t (α:=A)).range
  exact card_dvd_of_surj (quotMap f d) (quotMap_surj f (QuotientAddGroup.mk'_surjective _) d)

noncomputable def count (A S : Type*) [AddCommGroup A] [AddCommGroup S] (p n : ℕ) : ℕ :=
  Nat.card (Quot A (p^n)) * Nat.card (Tors S (p^n))

/-- Uniform divisibility at every level. If the dual composition is u*p^k
with u prime to p, the only error is the source's fixed level-k descent count. -/
theorem count_dvd {S T : Type*} [AddCommGroup S] [AddCommGroup T] {u p k : ℕ}
    (P : DualMaps A B (u*p^k)) (Q : DualMaps S T (u*p^k)) (cop : u.Coprime p)
    (n : ℕ) [Finite (Quot A (p^n))] :
    count A S p n ∣ count B T p n * count A S p k := by
  have d := Nat.mul_dvd_mul (quotient_dvd P (cop.pow_right n)) (torsion_dvd Q (cop.pow_right n))
  simpa only [count, Nat.mul_mul_mul_comm] using d


private theorem undo_scalar {m t : ℕ} (cop : m.Coprime t) (ann : ∀ x : A, t • x = 0) (x : A) :
    m • (m.gcdA t • x) = x := by
  have bez := congrArg (fun z : ℤ => z • x) (Nat.gcd_eq_gcd_ab m t)
  rw [cop.gcd_eq_one] at bez
  simp only [Nat.cast_one,one_smul,add_smul,mul_smul,natCast_zsmul] at bez
  rw [ann (m.gcdB t • x),add_zero] at bez
  exact bez.symm

/-- At a level coprime to the degree, the forward homomorphism is an actual
isomorphism. No finiteness hypothesis is necessary. -/
private def coprimeEquiv {m t : ℕ} (P : DualMaps A B m) (cop : m.Coprime t)
    (annA : ∀ x : A, t • x = 0) (annB : ∀ y : B, t • y = 0) : A ≃+ B where
  toFun := P.f
  invFun y := P.g (m.gcdA t • y)
  left_inv x := by
    change P.g (m.gcdA t • P.f x) = x
    rw [P.g.map_zsmul, P.gf, ← smul_comm m (m.gcdA t)]
    exact undo_scalar cop annA x
  right_inv y := (P.fg _).trans (undo_scalar cop annB y)
  map_add' := P.f.map_add

def torsionEquiv {m t : ℕ} (P : DualMaps A B m) (cop : m.Coprime t) :
    Tors A t ≃+ Tors B t :=
  coprimeEquiv (P.torsion t) cop (torsion_killed A t) (torsion_killed B t)

def quotientEquiv {m t : ℕ} (P : DualMaps A B m) (cop : m.Coprime t) :
    Quot A t ≃+ Quot B t :=
  coprimeEquiv (P.quotient t) cop (quotient_killed A t) (quotient_killed B t)

/-- Exact equality at every level for the prime-to-degree part. -/
theorem count_eq_of_coprime {S T : Type*} [AddCommGroup S] [AddCommGroup T] {m p : ℕ}
    (P : DualMaps A B m) (Q : DualMaps S T m) (cop : m.Coprime p) (n : ℕ) :
    count A S p n = count B T p n :=
  congrArg₂ (·*·) (Nat.card_congr (quotientEquiv P (cop.pow_right n)).toEquiv)
    (Nat.card_congr (torsionEquiv Q (cop.pow_right n)).toEquiv)

/-- The eventual positive recurrence used in the project's BSD target. -/
def Grows (p a : ℕ) (X : ℕ → ℕ) : Prop :=
  ∃ N, ∀ n, N ≤ n → X n ≠ 0 ∧ X (n+1) = p^a * X n

private theorem iterate {p a N : ℕ} {X : ℕ → ℕ}
    (rec : ∀ n, N ≤ n → X (n+1) = p^a * X n) {M : ℕ} (hM : N ≤ M) (k : ℕ) :
    X (M+k) = p^(a*k) * X M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, rec (M+k) (by omega),ih,Nat.mul_succ,pow_add]
    ac_rfl

/-- One-sided comparison of two eventually geometric sequences bounds their
integer growth exponents. -/
theorem growth_le {p a b C : ℕ} (hp : 2 ≤ p) {X Y : ℕ → ℕ}
    (gX : Grows p a X) (gY : Grows p b Y) (bound : ∀ n, X n ≤ C * Y n) : a ≤ b := by
  obtain ⟨NX, hx⟩ := gX
  obtain ⟨NY, hy⟩ := gY
  let M := max NX NY
  have xM : NX ≤ M := le_max_left _ _
  have yM : NY ≤ M := le_max_right _ _
  by_contra! larger
  let k := C * Y M + 1
  have h := bound (M+k)
  rw [iterate (fun n hn => (hx n hn).2) xM k, iterate (fun n hn => (hy n hn).2) yM k] at h
  have e : b*k+k ≤ a*k := by
    simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right k (show b+1≤a by omega)
  have z := Nat.pow_le_pow_right (by omega : 0<p) e
  rw [pow_add] at z
  have le : p^k * p^(b*k) ≤ (C * Y M) * p^(b*k) := by
    calc _ = p^(b*k) * p^k := Nat.mul_comm _ _
         _ ≤ p^(a*k) := z
         _ ≤ p^(a*k) * X M := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hx M xM).1)
         _ ≤ C * (p^(b*k) * Y M) := h
         _ = _ := by ac_rfl
  have l := Nat.le_of_mul_le_mul_right le (pow_pos (by omega : 0<p) _)
  have pow' : 2^k ≤ p^k := Nat.pow_le_pow_left hp k
  have too := Nat.lt_two_pow_self (n:=k)
  omega

/-- A scalar dual on both arithmetic groups preserves the exponent, including
when p divides the degree. Finiteness is required only at the p-power levels. -/
theorem growth_exponent_eq {S T : Type*} [AddCommGroup S] [AddCommGroup T] {u p k a b : ℕ}
    (P : DualMaps A B (u*p^k)) (Q : DualMaps S T (u*p^k)) (cop : u.Coprime p)
    (hp : 2 ≤ p)
    [∀ n : ℕ, Finite (Quot A (p^n))] [∀ n : ℕ, Finite (Quot B (p^n))]
    [∀ n : ℕ, Finite (Tors S (p^n))] [∀ n : ℕ, Finite (Tors T (p^n))]
    (gA : Grows p a (count A S p)) (gB : Grows p b (count B T p)) : a = b := by
  have posA (n : ℕ) : 0 < count A S p n := Nat.mul_pos Nat.card_pos Nat.card_pos
  have posB (n : ℕ) : 0 < count B T p n := Nat.mul_pos Nat.card_pos Nat.card_pos
  apply le_antisymm
  · apply growth_le (C:=count A S p k) hp gA gB
    intro n
    rw [Nat.mul_comm]
    exact Nat.le_of_dvd (Nat.mul_pos (posB n) (posA k)) (count_dvd P Q cop n)
  · apply growth_le (C:=count B T p k) hp gB gA
    intro n
    rw [Nat.mul_comm]
    exact Nat.le_of_dvd (Nat.mul_pos (posA n) (posB k)) (count_dvd P.symm Q.symm cop n)

end BSDDescentTransport

