import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1

/-!
# The prime-13 successor in the exponent-seven case of Erdős 1052

The six possible first successors agree with the independent reduction in
PR 70426. Both calculations close 29, 31, 43 and 47. This certificate also
closes twelve complete continuations under 17 and 19. Lean checks the exact rational prices and
every successor of all 123 states.
The seven frontier states at fuel 46 are grouped by their first three primes.

The criterion is due to drdedge. The finite unions follow the earlier splits
by NHLOCAL and KevinBigham. Credit to eilamc14 for the independent first level.

-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R2

/-- A numerical price bound disposes of a candidate without a primality test. -/
private theorem price_first {n m z H : ℕ} {X : Finset ℕ} {v : ℕ → ℕ → Finset ℕ → ℕ}
    {Q : Fin n → Fin m → Finset ℕ → Prop}
    (h : ∀ k : Fin n, ∀ j : Fin m, ∀ U ∈ X.powerset, 1 ≤ k.val → z ≤ v k j U →
      v k j U ≤ H → j.val ≠ 0 ∨ U.Nonempty → Q k j U ∨ ¬(v k j U).Prime) :
    ∀ k : Fin n, ∀ j : Fin m, ∀ U ∈ X.powerset, 1 ≤ k.val → z ≤ v k j U →
      v k j U ≤ H → (v k j U).Prime → j.val ≠ 0 ∨ U.Nonempty → Q k j U := by
  intro k j U hU hk hz hh hp hnon
  exact (h k j U hU hk hz hh hnon).resolve_right (fun hnp => hnp hp)

/-- A finite list of exponent and endpoint choices suffices for the successor test. -/
private theorem witness_children {n m b z : ℕ} {X : Finset ℕ} {v : ℕ → ℕ → Finset ℕ → ℕ}
    {W : Fin n → Fin m → Finset ℕ → Prop} (choices : Fin n → Fin m → Finset ℕ → Prop)
    (sound : ∀ k j U, choices k j U → W k j U)
    (checked : ∀ (k : Fin n) (j : Fin m) (U : Finset ℕ), U ∈ X.powerset → 1 ≤ k.val → b < v k j U → v k j U < z →
      (v k j U).Prime → v k j U ∉ ({23,137,547}:Finset ℕ) → choices k j U) :
    ∀ (k : Fin n) (j : Fin m) (U : Finset ℕ), U ∈ X.powerset → 1 ≤ k.val → b < v k j U → v k j U < z →
      (v k j U).Prime → v k j U ∉ ({23,137,547}:Finset ℕ) → W k j U := by
  intro k j U hU hk hb hz hp hspecial
  exact sound k j U (checked k j U hU hk hb hz hp hspecial)

/-- The remaining continuations after 13, 17, 19. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, (W 46 31 0 8388608 {11,13,17,19,31} ∧ W 46 37 0 524288 {11,13,17,37} ∧ W 46 43 0 1048576 {13,17,19,43}) ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The remaining continuations after 13, 17, 31. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, (W 46 43 0 8388608 {5,13,17,31,43} ∧ W 46 61 0 4194304 {5,11,13,17,61}) ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The remaining continuations after 13, 19, 31. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, (W 46 37 2 8388608 {11,13,31,37} ∧ W 46 43 2 16777216 {13,19,31,43}) ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

section CheckedPrefix

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
/-- Every successor in the finite prefix either stays in it or reaches a listed frontier state. -/
theorem checked_prefix :
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let frontier : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop := fun l b c D X =>
    (l=46 ∧ b=31 ∧ c=0 ∧ D=8388608 ∧ X={11,13,17,19,31}) ∨
    (l=46 ∧ b=37 ∧ c=0 ∧ D=524288 ∧ X={11,13,17,37}) ∨
    (l=46 ∧ b=43 ∧ c=0 ∧ D=1048576 ∧ X={13,17,19,43}) ∨
    (l=46 ∧ b=43 ∧ c=0 ∧ D=8388608 ∧ X={5,13,17,31,43}) ∨
    (l=46 ∧ b=61 ∧ c=0 ∧ D=4194304 ∧ X={5,11,13,17,61}) ∨
    (l=46 ∧ b=37 ∧ c=2 ∧ D=8388608 ∧ X={11,13,31,37}) ∨
    (l=46 ∧ b=43 ∧ c=2 ∧ D=16777216 ∧ X={13,19,31,43})
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 49 13 2 32768 {5,11,13} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   (W l y (c-j.val) (D*2^k.val) (insert y (X \ U)) ∨ frontier l y (c-j.val) (D*2^k.val) (insert y (X \ U))) := by
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let frontier : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop := fun l b c D X =>
    (l=46 ∧ b=31 ∧ c=0 ∧ D=8388608 ∧ X={11,13,17,19,31}) ∨
    (l=46 ∧ b=37 ∧ c=0 ∧ D=524288 ∧ X={11,13,17,37}) ∨
    (l=46 ∧ b=43 ∧ c=0 ∧ D=1048576 ∧ X={13,17,19,43}) ∨
    (l=46 ∧ b=43 ∧ c=0 ∧ D=8388608 ∧ X={5,13,17,31,43}) ∨
    (l=46 ∧ b=61 ∧ c=0 ∧ D=4194304 ∧ X={5,11,13,17,61}) ∨
    (l=46 ∧ b=37 ∧ c=2 ∧ D=8388608 ∧ X={11,13,31,37}) ∨
    (l=46 ∧ b=43 ∧ c=2 ∧ D=16777216 ∧ X={13,19,31,43})
  let P : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop := fun l b c D X => 0 < l ∧
    (((((((l=49 ∧ b=13 ∧ c=2 ∧ D=32768 ∧ X={5,11,13}) ∨ ((l=48 ∧ b=17 ∧ c=0 ∧ D=65536 ∧ X={5,11,13,17}) ∨ (l=48 ∧ b=19 ∧ c=2 ∧ D=131072 ∧ X={11,13,19}))) ∨
        (((l=48 ∧ b=29 ∧ c=1 ∧ D=65536 ∧ X={11,13,29}) ∨ (l=48 ∧ b=31 ∧ c=2 ∧ D=1048576 ∧ X={5,11,13,31})) ∨
         ((l=48 ∧ b=43 ∧ c=2 ∧ D=131072 ∧ X={5,13,43}) ∨ (l=48 ∧ b=47 ∧ c=1 ∧ D=524288 ∧ X={5,11,13,47})))) ∨
       ((((l=47 ∧ b=19 ∧ c=0 ∧ D=262144 ∧ X={11,13,17,19}) ∨ (l=47 ∧ b=31 ∧ c=0 ∧ D=2097152 ∧ X={5,11,13,17,31})) ∨
         ((l=47 ∧ b=31 ∧ c=1 ∧ D=2097152 ∧ X={11,13,29,31}) ∨ (l=47 ∧ b=31 ∧ c=2 ∧ D=4194304 ∧ X={11,13,19,31}))) ∨
        (((l=47 ∧ b=37 ∧ c=2 ∧ D=262144 ∧ X={11,13,37}) ∨ (l=47 ∧ b=43 ∧ c=0 ∧ D=262144 ∧ X={5,13,17,43})) ∨
         ((l=47 ∧ b=43 ∧ c=1 ∧ D=262144 ∧ X={13,29,43}) ∨ (l=47 ∧ b=43 ∧ c=2 ∧ D=524288 ∧ X={13,19,43}))))) ∨
      ((((l=47 ∧ b=43 ∧ c=2 ∧ D=4194304 ∧ X={5,13,31,43}) ∨ ((l=47 ∧ b=47 ∧ c=1 ∧ D=2097152 ∧ X={5,13,43,47}) ∨ (l=47 ∧ b=47 ∧ c=1 ∧ D=2097152 ∧ X={11,13,19,47}))) ∨
        (((l=47 ∧ b=47 ∧ c=1 ∧ D=16777216 ∧ X={5,11,13,31,47}) ∨ (l=47 ∧ b=59 ∧ c=1 ∧ D=4194304 ∧ X={11,13,31,59})) ∨
         ((l=47 ∧ b=61 ∧ c=2 ∧ D=2097152 ∧ X={5,11,13,61}) ∨ (l=46 ∧ b=43 ∧ c=2 ∧ D=1048576 ∧ X={13,37,43})))) ∨
       ((((l=46 ∧ b=43 ∧ c=1 ∧ D=8388608 ∧ X={13,29,31,43}) ∨ (l=46 ∧ b=47 ∧ c=1 ∧ D=4194304 ∧ X={11,13,37,47})) ∨
         ((l=46 ∧ b=47 ∧ c=1 ∧ D=8388608 ∧ X={13,19,43,47}) ∨ (l=46 ∧ b=47 ∧ c=0 ∧ D=33554432 ∧ X={11,13,29,31,47}))) ∨
        (((l=46 ∧ b=47 ∧ c=1 ∧ D=67108864 ∧ X={5,13,31,43,47}) ∨ (l=46 ∧ b=47 ∧ c=1 ∧ D=67108864 ∧ X={11,13,19,31,47})) ∨
         ((l=46 ∧ b=59 ∧ c=1 ∧ D=16777216 ∧ X={13,31,43,59}) ∨ (l=46 ∧ b=59 ∧ c=0 ∧ D=67108864 ∧ X={11,13,31,47,59})))))) ∨
     (((((l=46 ∧ b=61 ∧ c=1 ∧ D=4194304 ∧ X={11,13,29,61}) ∨ ((l=46 ∧ b=61 ∧ c=2 ∧ D=8388608 ∧ X={5,13,43,61}) ∨ (l=46 ∧ b=61 ∧ c=2 ∧ D=8388608 ∧ X={11,13,19,61}))) ∨
        (((l=46 ∧ b=61 ∧ c=1 ∧ D=33554432 ∧ X={5,11,13,47,61}) ∨ (l=46 ∧ b=67 ∧ c=0 ∧ D=1048576 ∧ X={5,13,43,67})) ∨
         ((l=46 ∧ b=67 ∧ c=0 ∧ D=1048576 ∧ X={11,13,19,67}) ∨ (l=46 ∧ b=67 ∧ c=0 ∧ D=8388608 ∧ X={5,11,13,31,67})))) ∨
       ((((l=46 ∧ b=71 ∧ c=0 ∧ D=2097152 ∧ X={11,13,37,71}) ∨ (l=46 ∧ b=71 ∧ c=0 ∧ D=33554432 ∧ X={11,13,19,31,71})) ∨
         ((l=46 ∧ b=73 ∧ c=2 ∧ D=524288 ∧ X={11,13,73}) ∨ (l=46 ∧ b=79 ∧ c=0 ∧ D=33554432 ∧ X={11,13,17,31,79}))) ∨
        (((l=46 ∧ b=103 ∧ c=0 ∧ D=2097152 ∧ X={11,17,19,103}) ∨ (l=46 ∧ b=103 ∧ c=2 ∧ D=33554432 ∧ X={11,19,31,103})) ∨
         ((l=45 ∧ b=47 ∧ c=1 ∧ D=16777216 ∧ X={13,37,43,47}) ∨ (l=45 ∧ b=47 ∧ c=0 ∧ D=134217728 ∧ X={13,29,31,43,47}))))) ∨
      (((((l=45 ∧ b=59 ∧ c=0 ∧ D=268435456 ∧ X={13,31,43,47,59}) ∨ (l=45 ∧ b=61 ∧ c=1 ∧ D=16777216 ∧ X={13,29,43,61})) ∨
         ((l=45 ∧ b=61 ∧ c=0 ∧ D=67108864 ∧ X={11,13,29,47,61}) ∨ (l=45 ∧ b=61 ∧ c=1 ∧ D=134217728 ∧ X={5,13,43,47,61}))) ∨
        (((l=45 ∧ b=61 ∧ c=1 ∧ D=134217728 ∧ X={11,13,19,47,61}) ∨ (l=45 ∧ b=71 ∧ c=0 ∧ D=8388608 ∧ X={13,37,43,71})) ∨
         ((l=45 ∧ b=71 ∧ c=0 ∧ D=67108864 ∧ X={5,13,43,61,71}) ∨ (l=45 ∧ b=71 ∧ c=0 ∧ D=67108864 ∧ X={11,13,19,61,71})))) ∨
       ((((l=45 ∧ b=73 ∧ c=2 ∧ D=2097152 ∧ X={13,43,73}) ∨ (l=45 ∧ b=73 ∧ c=0 ∧ D=4194304 ∧ X={11,13,71,73})) ∨
         ((l=45 ∧ b=73 ∧ c=1 ∧ D=8388608 ∧ X={11,13,47,73}) ∨ (l=45 ∧ b=79 ∧ c=0 ∧ D=16777216 ∧ X={13,43,67,79}))) ∨
        (((l=45 ∧ b=79 ∧ c=0 ∧ D=134217728 ∧ X={11,13,31,67,79}) ∨ (l=45 ∧ b=79 ∧ c=2 ∧ D=134217728 ∧ X={13,43,61,79})) ∨
         ((l=45 ∧ b=103 ∧ c=0 ∧ D=8388608 ∧ X={11,19,67,103}) ∨ (l=45 ∧ b=103 ∧ c=2 ∧ D=8388608 ∧ X={37,43,103}))))))) ∨
    ((((((l=45 ∧ b=103 ∧ c=0 ∧ D=67108864 ∧ X={5,11,31,67,103}) ∨ ((l=45 ∧ b=103 ∧ c=2 ∧ D=67108864 ∧ X={11,19,61,103}) ∨ (l=45 ∧ b=103 ∧ c=1 ∧ D=67108864 ∧ X={19,43,47,103}))) ∨
        (((l=45 ∧ b=103 ∧ c=0 ∧ D=268435456 ∧ X={11,17,31,79,103}) ∨ (l=45 ∧ b=103 ∧ c=1 ∧ D=536870912 ∧ X={11,19,31,47,103})) ∨
         ((l=45 ∧ b=113 ∧ c=1 ∧ D=16777216 ∧ X={11,13,61,113}) ∨ (l=45 ∧ b=127 ∧ c=2 ∧ D=1073741824 ∧ X={11,13,19,61,127})))) ∨
       ((((l=44 ∧ b=61 ∧ c=0 ∧ D=268435456 ∧ X={13,29,43,47,61}) ∨ (l=44 ∧ b=61 ∧ c=0 ∧ D=536870912 ∧ X={13,43,47,59,61})) ∨
         ((l=44 ∧ b=73 ∧ c=0 ∧ D=16777216 ∧ X={13,43,71,73}) ∨ (l=44 ∧ b=73 ∧ c=1 ∧ D=33554432 ∧ X={13,43,47,73}))) ∨
        (((l=44 ∧ b=79 ∧ c=0 ∧ D=1073741824 ∧ X={13,43,61,71,79}) ∨ (l=44 ∧ b=79 ∧ c=1 ∧ D=2147483648 ∧ X={13,43,47,61,79})) ∨
         ((l=44 ∧ b=103 ∧ c=2 ∧ D=16777216 ∧ X={43,73,103}) ∨ (l=44 ∧ b=103 ∧ c=1 ∧ D=67108864 ∧ X={11,47,73,103}))))) ∨
      (((((l=44 ∧ b=103 ∧ c=0 ∧ D=67108864 ∧ X={37,43,71,103}) ∨ (l=44 ∧ b=103 ∧ c=1 ∧ D=134217728 ∧ X={29,43,61,103})) ∨
         ((l=44 ∧ b=103 ∧ c=1 ∧ D=134217728 ∧ X={37,43,47,103}) ∨ (l=44 ∧ b=103 ∧ c=0 ∧ D=536870912 ∧ X={11,19,61,71,103}))) ∨
        (((l=44 ∧ b=103 ∧ c=1 ∧ D=1073741824 ∧ X={11,19,47,61,103}) ∨ (l=44 ∧ b=103 ∧ c=0 ∧ D=1073741824 ∧ X={11,31,67,79,103})) ∨
         ((l=44 ∧ b=103 ∧ c=2 ∧ D=1073741824 ∧ X={43,61,79,103}) ∨ (l=44 ∧ b=113 ∧ c=1 ∧ D=134217728 ∧ X={11,61,103,113})))) ∨
       ((((l=44 ∧ b=113 ∧ c=0 ∧ D=268435456 ∧ X={11,13,47,61,113}) ∨ (l=44 ∧ b=113 ∧ c=0 ∧ D=1073741824 ∧ X={11,31,47,103,113})) ∨
         ((l=44 ∧ b=127 ∧ c=0 ∧ D=1073741824 ∧ X={11,19,67,103,127}) ∨ (l=44 ∧ b=127 ∧ c=2 ∧ D=8589934592 ∧ X={11,19,61,103,127}))) ∨
        (((l=44 ∧ b=127 ∧ c=1 ∧ D=17179869184 ∧ X={11,13,19,47,61,127}) ∨ (l=44 ∧ b=127 ∧ c=1 ∧ D=68719476736 ∧ X={11,19,31,47,103,127})) ∨
         ((l=43 ∧ b=103 ∧ c=0 ∧ D=134217728 ∧ X={43,71,73,103}) ∨ (l=43 ∧ b=103 ∧ c=1 ∧ D=268435456 ∧ X={43,47,73,103})))))) ∨
     (((((l=43 ∧ b=103 ∧ c=0 ∧ D=2147483648 ∧ X={29,43,47,61,103}) ∨ ((l=43 ∧ b=103 ∧ c=0 ∧ D=8589934592 ∧ X={43,61,71,79,103}) ∨ (l=43 ∧ b=103 ∧ c=1 ∧ D=17179869184 ∧ X={43,47,61,79,103}))) ∨
        (((l=43 ∧ b=113 ∧ c=0 ∧ D=2147483648 ∧ X={11,47,61,103,113}) ∨ (l=43 ∧ b=127 ∧ c=2 ∧ D=2147483648 ∧ X={43,73,103,127})) ∨
         ((l=43 ∧ b=127 ∧ c=1 ∧ D=4294967296 ∧ X={13,43,47,73,127}) ∨ (l=43 ∧ b=127 ∧ c=1 ∧ D=8589934592 ∧ X={11,47,73,103,127})))) ∨
       ((((l=43 ∧ b=127 ∧ c=1 ∧ D=17179869184 ∧ X={37,43,47,103,127}) ∨ (l=43 ∧ b=127 ∧ c=0 ∧ D=68719476736 ∧ X={11,19,61,71,103,127})) ∨
         ((l=43 ∧ b=127 ∧ c=1 ∧ D=137438953472 ∧ X={11,19,47,61,103,127}) ∨ (l=43 ∧ b=127 ∧ c=0 ∧ D=137438953472 ∧ X={11,31,67,79,103,127}))) ∨
        (((l=43 ∧ b=131 ∧ c=0 ∧ D=4294967296 ∧ X={19,47,61,103,131}) ∨ (l=43 ∧ b=131 ∧ c=1 ∧ D=34359738368 ∧ X={19,61,103,127,131})) ∨
         ((l=43 ∧ b=131 ∧ c=0 ∧ D=68719476736 ∧ X={13,19,47,61,127,131}) ∨ (l=43 ∧ b=151 ∧ c=1 ∧ D=8589934592 ∧ X={11,47,61,103,151}))))) ∨
      (((((l=42 ∧ b=127 ∧ c=0 ∧ D=17179869184 ∧ X={43,71,73,103,127}) ∨ (l=42 ∧ b=127 ∧ c=1 ∧ D=34359738368 ∧ X={43,47,73,103,127})) ∨
         ((l=42 ∧ b=127 ∧ c=0 ∧ D=274877906944 ∧ X={11,47,61,103,113,127}) ∨ (l=42 ∧ b=127 ∧ c=0 ∧ D=274877906944 ∧ X={29,43,47,61,103,127}))) ∨
        (((l=42 ∧ b=127 ∧ c=1 ∧ D=2199023255552 ∧ X={43,47,61,79,103,127}) ∨ (l=42 ∧ b=131 ∧ c=0 ∧ D=549755813888 ∧ X={19,47,61,103,127,131})) ∨
         ((l=42 ∧ b=151 ∧ c=0 ∧ D=34359738368 ∧ X={47,61,103,131,151}) ∨ (l=42 ∧ b=151 ∧ c=1 ∧ D=1099511627776 ∧ X={11,47,61,103,127,151})))) ∨
       ((((l=41 ∧ b=151 ∧ c=0 ∧ D=4398046511104 ∧ X={47,61,103,127,131,151}) ∨ (l=41 ∧ b=191 ∧ c=0 ∧ D=2199023255552 ∧ X={43,47,73,103,127,191})) ∨
         ((l=41 ∧ b=191 ∧ c=0 ∧ D=70368744177664 ∧ X={11,47,61,103,127,151,191}) ∨ (l=41 ∧ b=257 ∧ c=0 ∧ D=68719476736 ∧ X={47,73,103,127,257}))) ∨
        (((l=41 ∧ b=281 ∧ c=0 ∧ D=68719476736 ∧ X={43,73,103,127,281}) ∨ (l=41 ∧ b=383 ∧ c=0 ∧ D=4398046511104 ∧ X={43,47,73,103,127,383})) ∨
         ((l=40 ∧ b=487 ∧ c=0 ∧ D=35184372088832 ∧ X={47,103,127,131,151,487}) ∨ (l=40 ∧ b=751 ∧ c=0 ∧ D=35184372088832 ∧ X={43,73,103,127,191,751}))))))))
  refine ⟨P, ?_, ?_, ?_⟩
  · exact ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel)))))))⟩
  · intro b c D X h
    exact (Nat.lt_irrefl 0) h.1
  · intro l b c D X h
    rcases h.2 with (((((h | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h)))) | (((h | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h))))) | ((((h | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h)))) | ((((h | h) | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h)))))) | (((((h | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h)))) | ((((h | h) | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h))))) | ((((h | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h)))) | ((((h | h) | (h | h)) | ((h | h) | (h | h))) | (((h | h) | (h | h)) | ((h | h) | (h | h))))))
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨59,78,7,(fun f => if f=5 then (2/77:ℚ) else if f=11 then (2/77:ℚ) else (2/77:ℚ)),(2/77:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 13) (z := 59) (X := {5,11,13}) (n := ((59+1).log2+1)) (m := 2+1) (W := fun k j U => P 48 (v k.val j.val U) (2-j.val) (32768*2^k.val) (insert (v k.val j.val U) ({5,11,13} \ U)) ∨ frontier 48 (v k.val j.val U) (2-j.val) (32768*2^k.val) (insert (v k.val j.val U) ({5,11,13} \ U))) (choices := fun k j U => (k.val=5 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=1 ∧ j.val=2 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={5}) ∨ (k.val=1 ∧ j.val=1 ∧ U={5}) ∨ (k.val=2 ∧ j.val=0 ∧ U={11})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨67,430,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (2/429:ℚ) else if f=13 then (1/51:ℚ) else (1/33:ℚ)),(2/429:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 17) (z := 67) (X := {5,11,13,17}) (n := ((67+1).log2+1)) (m := 0+1) (W := fun k j U => P 47 (v k.val j.val U) (0-j.val) (65536*2^k.val) (insert (v k.val j.val U) ({5,11,13,17} \ U)) ∨ frontier 47 (v k.val j.val U) (0-j.val) (65536*2^k.val) (insert (v k.val j.val U) ({5,11,13,17} \ U))) (choices := fun k j U => (k.val=5 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={5}) ∨ (k.val=2 ∧ j.val=0 ∧ U={11})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨71,123,7,(fun f => if f=11 then (1/61:ℚ) else if f=13 then (1/51:ℚ) else (1/61:ℚ)),(1/61:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 19) (z := 71) (X := {11,13,19}) (n := ((71+1).log2+1)) (m := 2+1) (W := fun k j U => P 47 (v k.val j.val U) (2-j.val) (131072*2^k.val) (insert (v k.val j.val U) ({11,13,19} \ U)) ∨ frontier 47 (v k.val j.val U) (2-j.val) (131072*2^k.val) (insert (v k.val j.val U) ({11,13,19} \ U))) (choices := fun k j U => (k.val=5 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=1 ∧ j.val=0 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨47,107,7,(fun f => if f=11 then (1/53:ℚ) else if f=13 then (1/51:ℚ) else (1/53:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 29) (z := 47) (X := {11,13,29}) (n := ((47+1).log2+1)) (m := 1+1) (W := fun k j U => P 47 (v k.val j.val U) (1-j.val) (65536*2^k.val) (insert (v k.val j.val U) ({11,13,29} \ U)) ∨ frontier 47 (v k.val j.val U) (1-j.val) (65536*2^k.val) (insert (v k.val j.val U) ({11,13,29} \ U))) (choices := fun k j U => (k.val=5 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={11})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨71,141,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (1/70:ℚ) else if f=13 then (1/51:ℚ) else (1/70:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 31) (z := 71) (X := {5,11,13,31}) (n := ((71+1).log2+1)) (m := 2+1) (W := fun k j U => P 47 (v k.val j.val U) (2-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({5,11,13,31} \ U)) ∨ frontier 47 (v k.val j.val U) (2-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({5,11,13,31} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=1 ∧ U={5}) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel)))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨59,96,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (2/95:ℚ) else (2/95:ℚ)),(2/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 59) (X := {5,13,43}) (n := ((59+1).log2+1)) (m := 2+1) (W := fun k j U => P 47 (v k.val j.val U) (2-j.val) (131072*2^k.val) (insert (v k.val j.val U) ({5,13,43} \ U)) ∨ frontier 47 (v k.val j.val U) (2-j.val) (131072*2^k.val) (insert (v k.val j.val U) ({5,13,43} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨48,94,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (2/93:ℚ) else if f=13 then (2/93:ℚ) else (2/93:ℚ)),(2/93:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 48) (X := {5,11,13,47}) (n := ((48+1).log2+1)) (m := 1+1) (W := fun k j U => P 47 (v k.val j.val U) (1-j.val) (524288*2^k.val) (insert (v k.val j.val U) ({5,11,13,47} \ U)) ∨ frontier 47 (v k.val j.val U) (1-j.val) (524288*2^k.val) (insert (v k.val j.val U) ({5,11,13,47} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨127,330,7,(fun f => if f=11 then (2/329:ℚ) else if f=13 then (2/329:ℚ) else if f=17 then (1/135:ℚ) else (1/75:ℚ)),(2/329:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 19) (z := 127) (X := {11,13,17,19}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 46 (v k.val j.val U) (0-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({11,13,17,19} \ U)) ∨ frontier 46 (v k.val j.val U) (0-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({11,13,17,19} \ U))) (choices := fun k j U => (k.val=5 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=2 ∧ j.val=0 ∧ U={17}) ∨ (k.val=1 ∧ j.val=0 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inl (by decide +kernel))
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inr (Or.inl (by decide +kernel)))
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨103,654,7,(fun f => if f=5 then (379/20952:ℚ) else if f=11 then (2/653:ℚ) else if f=13 then (1/51:ℚ) else if f=17 then (1/135:ℚ) else (2/653:ℚ)),(2/653:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 31) (z := 103) (X := {5,11,13,17,31}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 46 (v k.val j.val U) (0-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({5,11,13,17,31} \ U)) ∨ frontier 46 (v k.val j.val U) (0-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({5,11,13,17,31} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=0 ∧ U={5}) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=2 ∧ j.val=0 ∧ U={17}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel)))))
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨103,153,7,(fun f => if f=11 then (1/76:ℚ) else if f=13 then (1/51:ℚ) else if f=29 then (1/76:ℚ) else (1/76:ℚ)),(1/76:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 31) (z := 103) (X := {11,13,29,31}) (n := ((103+1).log2+1)) (m := 1+1) (W := fun k j U => P 46 (v k.val j.val U) (1-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,13,29,31} \ U)) ∨ frontier 46 (v k.val j.val U) (1-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,13,29,31} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel)))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨113,271,7,(fun f => if f=11 then (1/135:ℚ) else if f=13 then (1/135:ℚ) else if f=19 then (1/75:ℚ) else (1/135:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 31) (z := 113) (X := {11,13,19,31}) (n := ((113+1).log2+1)) (m := 2+1) (W := fun k j U => P 46 (v k.val j.val U) (2-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,19,31} \ U)) ∨ frontier 46 (v k.val j.val U) (2-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,19,31} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=2 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=0 ∧ U={19}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel)))))))
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel)))))))
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨103,195,7,(fun f => if f=11 then (1/97:ℚ) else if f=13 then (1/51:ℚ) else (1/97:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 37) (z := 103) (X := {11,13,37}) (n := ((103+1).log2+1)) (m := 2+1) (W := fun k j U => P 46 (v k.val j.val U) (2-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({11,13,37} \ U)) ∨ frontier 46 (v k.val j.val U) (2-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({11,13,37} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=2 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=0 ∧ U={11}) ∨ (k.val=1 ∧ j.val=0 ∧ U={37})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨79,302,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else if f=17 then (1/135:ℚ) else (2/301:ℚ)),(2/301:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 79) (X := {5,13,17,43}) (n := ((79+1).log2+1)) (m := 0+1) (W := fun k j U => P 46 (v k.val j.val U) (0-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({5,13,17,43} \ U)) ∨ frontier 46 (v k.val j.val U) (0-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({5,13,17,43} \ U))) (choices := fun k j U => (k.val=2 ∧ j.val=0 ∧ U={17})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨44,232,7,(fun f => if f=13 then (1/51:ℚ) else if f=29 then (2/231:ℚ) else (2/231:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 44) (X := {13,29,43}) (n := ((44+1).log2+1)) (m := 1+1) (W := fun k j U => P 46 (v k.val j.val U) (1-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({13,29,43} \ U)) ∨ frontier 46 (v k.val j.val U) (1-j.val) (262144*2^k.val) (insert (v k.val j.val U) ({13,29,43} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨71,629,7,(fun f => if f=13 then (1/51:ℚ) else if f=19 then (1/75:ℚ) else (1/314:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 71) (X := {13,19,43}) (n := ((71+1).log2+1)) (m := 2+1) (W := fun k j U => P 46 (v k.val j.val U) (2-j.val) (524288*2^k.val) (insert (v k.val j.val U) ({13,19,43} \ U)) ∨ frontier 46 (v k.val j.val U) (2-j.val) (524288*2^k.val) (insert (v k.val j.val U) ({13,19,43} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨71,468,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else if f=31 then (2/467:ℚ) else (2/467:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 71) (X := {5,13,31,43}) (n := ((71+1).log2+1)) (m := 2+1) (W := fun k j U => P 46 (v k.val j.val U) (2-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({5,13,31,43} \ U)) ∨ frontier 46 (v k.val j.val U) (2-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({5,13,31,43} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=1 ∧ U={5}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨48,130,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else if f=43 then (2/129:ℚ) else (2/129:ℚ)),(2/129:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 48) (X := {5,13,43,47}) (n := ((48+1).log2+1)) (m := 1+1) (W := fun k j U => P 46 (v k.val j.val U) (1-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({5,13,43,47} \ U)) ∨ frontier 46 (v k.val j.val U) (1-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({5,13,43,47} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨48,180,7,(fun f => if f=11 then (2/179:ℚ) else if f=13 then (1/51:ℚ) else if f=19 then (1/75:ℚ) else (2/179:ℚ)),(2/179:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 48) (X := {11,13,19,47}) (n := ((48+1).log2+1)) (m := 1+1) (W := fun k j U => P 46 (v k.val j.val U) (1-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,13,19,47} \ U)) ∨ frontier 46 (v k.val j.val U) (1-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,13,19,47} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨79,213,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (1/106:ℚ) else if f=13 then (1/51:ℚ) else if f=31 then (1/106:ℚ) else (1/106:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 79) (X := {5,11,13,31,47}) (n := ((79+1).log2+1)) (m := 1+1) (W := fun k j U => P 46 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({5,11,13,31,47} \ U)) ∨ frontier 46 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({5,11,13,31,47} \ U))) (choices := fun k j U => (k.val=2 ∧ j.val=1 ∧ U={5}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨60,173,7,(fun f => if f=11 then (1/86:ℚ) else if f=13 then (1/51:ℚ) else if f=31 then (1/30:ℚ) else (1/86:ℚ)),(1/86:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 59) (z := 60) (X := {11,13,31,59}) (n := ((60+1).log2+1)) (m := 1+1) (W := fun k j U => P 46 (v k.val j.val U) (1-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,31,59} \ U)) ∨ frontier 46 (v k.val j.val U) (1-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,31,59} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨62,276,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (2/275:ℚ) else if f=13 then (1/51:ℚ) else (2/275:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 62) (X := {5,11,13,61}) (n := ((62+1).log2+1)) (m := 2+1) (W := fun k j U => P 46 (v k.val j.val U) (2-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({5,11,13,61} \ U)) ∨ frontier 46 (v k.val j.val U) (2-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({5,11,13,61} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨127,318,7,(fun f => if f=13 then (2/317:ℚ) else if f=37 then (2/317:ℚ) else (2/317:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 127) (X := {13,37,43}) (n := ((127+1).log2+1)) (m := 2+1) (W := fun k j U => P 45 (v k.val j.val U) (2-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({13,37,43} \ U)) ∨ frontier 45 (v k.val j.val U) (2-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({13,37,43} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=2 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=0 ∧ U={37})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨103,283,7,(fun f => if f=13 then (1/51:ℚ) else if f=29 then (1/141:ℚ) else if f=31 then (1/141:ℚ) else (1/141:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 43) (z := 103) (X := {13,29,31,43}) (n := ((103+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({13,29,31,43} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({13,29,31,43} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨103,588,7,(fun f => if f=11 then (6/1235:ℚ) else if f=13 then (1/51:ℚ) else if f=37 then (2/587:ℚ) else (2/587:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 103) (X := {11,13,37,47}) (n := ((103+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,37,47} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,37,47} \ U))) (choices := fun k j U => (k.val=1 ∧ j.val=0 ∧ U={37})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨113,282,7,(fun f => if f=13 then (2/281:ℚ) else if f=19 then (1/75:ℚ) else if f=43 then (2/281:ℚ) else (2/281:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 113) (X := {13,19,43,47}) (n := ((113+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({13,19,43,47} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({13,19,43,47} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨103,239,7,(fun f => if f=11 then (1/119:ℚ) else if f=13 then (1/51:ℚ) else if f=29 then (1/119:ℚ) else if f=31 then (1/119:ℚ) else (1/119:ℚ)),(1/119:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 103) (X := {11,13,29,31,47}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,13,29,31,47} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,13,29,31,47} \ U))) (choices := fun k j U => (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨79,822,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else if f=31 then (2/821:ℚ) else if f=43 then (2/821:ℚ) else (1/375:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 79) (X := {5,13,31,43,47}) (n := ((79+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({5,13,31,43,47} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({5,13,31,43,47} \ U))) (choices := fun k j U => (k.val=2 ∧ j.val=1 ∧ U={5}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨113,723,7,(fun f => if f=11 then (6/1235:ℚ) else if f=13 then (1/361:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/361:ℚ) else (1/361:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 113) (X := {11,13,19,31,47}) (n := ((113+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,19,31,47} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,19,31,47} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨60,1074,7,(fun f => if f=13 then (1/51:ℚ) else if f=31 then (1/30:ℚ) else if f=43 then (2/1073:ℚ) else (2/1073:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 59) (z := 60) (X := {13,31,43,59}) (n := ((60+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,31,43,59} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,31,43,59} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨60,376,7,(fun f => if f=11 then (2/375:ℚ) else if f=13 then (1/51:ℚ) else if f=31 then (1/30:ℚ) else if f=47 then (2/375:ℚ) else (2/375:ℚ)),(2/375:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 59) (z := 60) (X := {11,13,31,47,59}) (n := ((60+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,31,47,59} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,31,47,59} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨62,219,7,(fun f => if f=11 then (1/109:ℚ) else if f=13 then (1/51:ℚ) else if f=29 then (1/109:ℚ) else (1/109:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 62) (X := {11,13,29,61}) (n := ((62+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,29,61} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,29,61} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨89,223,7,(fun f => if f=5 then (1/111:ℚ) else if f=13 then (1/51:ℚ) else if f=43 then (1/111:ℚ) else (1/111:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 89) (X := {5,13,43,61}) (n := ((89+1).log2+1)) (m := 2+1) (W := fun k j U => P 45 (v k.val j.val U) (2-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({5,13,43,61} \ U)) ∨ frontier 45 (v k.val j.val U) (2-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({5,13,43,61} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=2 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=4 ∧ j.val=0 ∧ U={5})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨131,216,13,(fun f => if f=11 then (2/215:ℚ) else if f=13 then (2/215:ℚ) else if f=19 then (1/75:ℚ) else (2/215:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 131) (X := {11,13,19,61}) (n := ((131+1).log2+1)) (m := 2+1) (W := fun k j U => P 45 (v k.val j.val U) (2-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({11,13,19,61} \ U)) ∨ frontier 45 (v k.val j.val U) (2-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({11,13,19,61} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=2 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=1 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨62,455,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (6/1235:ℚ) else if f=13 then (1/51:ℚ) else if f=47 then (1/227:ℚ) else (1/227:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 62) (X := {5,11,13,47,61}) (n := ((62+1).log2+1)) (m := 1+1) (W := fun k j U => P 45 (v k.val j.val U) (1-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({5,11,13,47,61} \ U)) ∨ frontier 45 (v k.val j.val U) (1-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({5,11,13,47,61} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨103,232,7,(fun f => if f=5 then (2/231:ℚ) else if f=13 then (1/51:ℚ) else if f=43 then (2/231:ℚ) else (2/231:ℚ)),(2/231:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 67) (z := 103) (X := {5,13,43,67}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({5,13,43,67} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({5,13,43,67} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=0 ∧ U={5})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨127,1264,7,(fun f => if f=11 then (182/78945:ℚ) else if f=13 then (2/1263:ℚ) else if f=19 then (1/75:ℚ) else (2/1263:ℚ)),(2/1263:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 67) (z := 127) (X := {11,13,19,67}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({11,13,19,67} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (1048576*2^k.val) (insert (v k.val j.val U) ({11,13,19,67} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨109,379,7,(fun f => if f=5 then (23039/1421010:ℚ) else if f=11 then (1/189:ℚ) else if f=13 then (1/189:ℚ) else if f=31 then (1/189:ℚ) else (1/189:ℚ)),(1/189:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 67) (z := 109) (X := {5,11,13,31,67}) (n := ((109+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({5,11,13,31,67} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({5,11,13,31,67} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=0 ∧ U={5}) ∨ (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel)))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨103,210,7,(fun f => if f=11 then (2/209:ℚ) else if f=13 then (1/51:ℚ) else if f=37 then (2/209:ℚ) else (2/209:ℚ)),(2/209:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 71) (z := 103) (X := {11,13,37,71}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,13,37,71} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,13,37,71} \ U))) (choices := fun k j U => (k.val=1 ∧ j.val=0 ∧ U={37})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨72,1240,7,(fun f => if f=11 then (2/1239:ℚ) else if f=13 then (1/51:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/495:ℚ) else (1/141:ℚ)),(2/1239:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 71) (z := 72) (X := {11,13,19,31,71}) (n := ((72+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,13,19,31,71} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,13,19,31,71} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨74,618,7,(fun f => if f=11 then (6/1235:ℚ) else if f=13 then (1/51:ℚ) else (2/617:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 73) (z := 74) (X := {11,13,73}) (n := ((74+1).log2+1)) (m := 2+1) (W := fun k j U => P 45 (v k.val j.val U) (2-j.val) (524288*2^k.val) (insert (v k.val j.val U) ({11,13,73} \ U)) ∨ frontier 45 (v k.val j.val U) (2-j.val) (524288*2^k.val) (insert (v k.val j.val U) ({11,13,73} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨127,313,7,(fun f => if f=11 then (1/156:ℚ) else if f=13 then (1/156:ℚ) else if f=17 then (1/135:ℚ) else if f=31 then (1/156:ℚ) else (1/78:ℚ)),(1/156:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 79) (z := 127) (X := {11,13,17,31,79}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,13,17,31,79} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,13,17,31,79} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨104,3526,7,(fun f => if f=11 then (2/3525:ℚ) else if f=17 then (1/135:ℚ) else if f=19 then (1/75:ℚ) else (1/411:ℚ)),(2/3525:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {11,17,19,103}) (n := ((104+1).log2+1)) (m := 0+1) (W := fun k j U => P 45 (v k.val j.val U) (0-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,17,19,103} \ U)) ∨ frontier 45 (v k.val j.val U) (0-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({11,17,19,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨104,474,7,(fun f => if f=11 then (6/1235:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (2/473:ℚ) else (2/473:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {11,19,31,103}) (n := ((104+1).log2+1)) (m := 2+1) (W := fun k j U => P 45 (v k.val j.val U) (2-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,19,31,103} \ U)) ∨ frontier 45 (v k.val j.val U) (2-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({11,19,31,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,881,7,(fun f => if f=13 then (1/440:ℚ) else if f=37 then (1/440:ℚ) else if f=43 then (1/440:ℚ) else (1/375:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 127) (X := {13,37,43,47}) (n := ((127+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,37,43,47} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,37,43,47} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=0 ∧ U={37})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨103,779,7,(fun f => if f=13 then (1/51:ℚ) else if f=29 then (1/231:ℚ) else if f=31 then (1/389:ℚ) else if f=43 then (1/389:ℚ) else (1/375:ℚ)),(1/389:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 47) (z := 103) (X := {13,29,31,43,47}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({13,29,31,43,47} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({13,29,31,43,47} \ U))) (choices := fun k j U => (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨103,285,7,(fun f => if f=13 then (1/51:ℚ) else if f=31 then (1/142:ℚ) else if f=43 then (1/142:ℚ) else if f=47 then (1/142:ℚ) else (1/142:ℚ)),(1/142:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 59) (z := 103) (X := {13,31,43,47,59}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({13,31,43,47,59} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({13,31,43,47,59} \ U))) (choices := fun k j U => (k.val=1 ∧ j.val=0 ∧ U={31})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,312,7,(fun f => if f=13 then (2/311:ℚ) else if f=29 then (2/311:ℚ) else if f=43 then (2/311:ℚ) else (2/311:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 127) (X := {13,29,43,61}) (n := ((127+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,29,43,61} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,29,43,61} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨62,434,7,(fun f => if f=11 then (2/433:ℚ) else if f=13 then (1/51:ℚ) else if f=29 then (2/433:ℚ) else if f=47 then (2/433:ℚ) else (2/433:ℚ)),(2/433:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 62) (X := {11,13,29,47,61}) (n := ((62+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,29,47,61} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,29,47,61} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨103,442,7,(fun f => if f=5 then (2/441:ℚ) else if f=13 then (1/51:ℚ) else if f=43 then (2/441:ℚ) else if f=47 then (2/441:ℚ) else (2/441:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 103) (X := {5,13,43,47,61}) (n := ((103+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({5,13,43,47,61} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({5,13,43,47,61} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=0 ∧ U={5})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨131,439,13,(fun f => if f=11 then (6/1235:ℚ) else if f=13 then (1/219:ℚ) else if f=19 then (1/75:ℚ) else if f=47 then (1/219:ℚ) else (1/219:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 131) (X := {11,13,19,47,61}) (n := ((131+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({11,13,19,47,61} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({11,13,19,47,61} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=1 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,306,7,(fun f => if f=13 then (2/305:ℚ) else if f=37 then (2/305:ℚ) else if f=43 then (2/305:ℚ) else (1/141:ℚ)),(2/305:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 71) (z := 127) (X := {13,37,43,71}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({13,37,43,71} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({13,37,43,71} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13}) ∨ (k.val=1 ∧ j.val=0 ∧ U={37})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨103,228,7,(fun f => if f=5 then (2/227:ℚ) else if f=13 then (1/51:ℚ) else if f=43 then (2/227:ℚ) else if f=61 then (2/227:ℚ) else (2/227:ℚ)),(2/227:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 71) (z := 103) (X := {5,13,43,61,71}) (n := ((103+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({5,13,43,61,71} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({5,13,43,61,71} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=0 ∧ U={5})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,1342,7,(fun f => if f=11 then (182/78945:ℚ) else if f=13 then (2/1341:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else (1/141:ℚ)),(2/1341:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 71) (z := 127) (X := {11,13,19,61,71}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,19,61,71} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,13,19,61,71} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,988,7,(fun f => if f=13 then (2/987:ℚ) else if f=43 then (2/987:ℚ) else (2/987:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 73) (z := 127) (X := {13,43,73}) (n := ((127+1).log2+1)) (m := 2+1) (W := fun k j U => P 44 (v k.val j.val U) (2-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({13,43,73} \ U)) ∨ frontier 44 (v k.val j.val U) (2-j.val) (2097152*2^k.val) (insert (v k.val j.val U) ({13,43,73} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨74,448,7,(fun f => if f=11 then (2/447:ℚ) else if f=13 then (1/51:ℚ) else if f=71 then (1/141:ℚ) else (2/447:ℚ)),(2/447:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 73) (z := 74) (X := {11,13,71,73}) (n := ((74+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,71,73} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (4194304*2^k.val) (insert (v k.val j.val U) ({11,13,71,73} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,443,7,(fun f => if f=11 then (6/1235:ℚ) else if f=13 then (1/221:ℚ) else if f=47 then (1/221:ℚ) else (1/221:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 73) (z := 127) (X := {11,13,47,73}) (n := ((127+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({11,13,47,73} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({11,13,47,73} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨80,4729,7,(fun f => if f=13 then (1/51:ℚ) else if f=43 then (1/2364:ℚ) else if f=67 then (1/1071:ℚ) else (1/78:ℚ)),(1/2364:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 79) (z := 80) (X := {13,43,67,79}) (n := ((80+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,43,67,79} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,43,67,79} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,634,7,(fun f => if f=11 then (2/633:ℚ) else if f=13 then (2/633:ℚ) else if f=31 then (2/633:ℚ) else if f=67 then (2/633:ℚ) else (1/78:ℚ)),(2/633:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 79) (z := 127) (X := {11,13,31,67,79}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({11,13,31,67,79} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({11,13,31,67,79} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨127,271,7,(fun f => if f=13 then (1/135:ℚ) else if f=43 then (1/135:ℚ) else if f=61 then (1/135:ℚ) else (1/78:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 79) (z := 127) (X := {13,43,61,79}) (n := ((127+1).log2+1)) (m := 2+1) (W := fun k j U => P 44 (v k.val j.val U) (2-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({13,43,61,79} \ U)) ∨ frontier 44 (v k.val j.val U) (2-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({13,43,61,79} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨151,355,13,(fun f => if f=11 then (1/177:ℚ) else if f=19 then (1/75:ℚ) else if f=67 then (1/177:ℚ) else (1/177:ℚ)),(1/177:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 151) (X := {11,19,67,103}) (n := ((151+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({11,19,67,103} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({11,19,67,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨104,612,7,(fun f => if f=37 then (2/611:ℚ) else if f=43 then (2/611:ℚ) else (2/611:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {37,43,103}) (n := ((104+1).log2+1)) (m := 2+1) (W := fun k j U => P 44 (v k.val j.val U) (2-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({37,43,103} \ U)) ∨ frontier 44 (v k.val j.val U) (2-j.val) (8388608*2^k.val) (insert (v k.val j.val U) ({37,43,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨104,800,7,(fun f => if f=5 then (559/30672:ℚ) else if f=11 then (2/799:ℚ) else if f=31 then (2/799:ℚ) else if f=67 then (2/799:ℚ) else (2/799:ℚ)),(2/799:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {5,11,31,67,103}) (n := ((104+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({5,11,31,67,103} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({5,11,31,67,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨131,319,13,(fun f => if f=11 then (1/159:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/159:ℚ) else (1/159:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 131) (X := {11,19,61,103}) (n := ((131+1).log2+1)) (m := 2+1) (W := fun k j U => P 44 (v k.val j.val U) (2-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,19,61,103} \ U)) ∨ frontier 44 (v k.val j.val U) (2-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,19,61,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=1 ∧ j.val=1 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨104,488,7,(fun f => if f=19 then (1/75:ℚ) else if f=43 then (2/487:ℚ) else if f=47 then (2/487:ℚ) else (2/487:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {19,43,47,103}) (n := ((104+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({19,43,47,103} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({19,43,47,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨104,593,7,(fun f => if f=11 then (1/296:ℚ) else if f=17 then (1/135:ℚ) else if f=31 then (1/296:ℚ) else if f=79 then (1/78:ℚ) else (1/296:ℚ)),(1/296:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {11,17,31,79,103}) (n := ((104+1).log2+1)) (m := 0+1) (W := fun k j U => P 44 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({11,17,31,79,103} \ U)) ∨ frontier 44 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({11,17,31,79,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨131,323,13,(fun f => if f=11 then (1/161:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/161:ℚ) else if f=47 then (1/161:ℚ) else (1/161:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 131) (X := {11,19,31,47,103}) (n := ((131+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (536870912*2^k.val) (insert (v k.val j.val U) ({11,19,31,47,103} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (536870912*2^k.val) (insert (v k.val j.val U) ({11,19,31,47,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=1 ∧ j.val=1 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨114,354,7,(fun f => if f=11 then (2/353:ℚ) else if f=13 then (2/353:ℚ) else if f=61 then (2/353:ℚ) else (2/353:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 113) (z := 114) (X := {11,13,61,113}) (n := ((114+1).log2+1)) (m := 1+1) (W := fun k j U => P 44 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({11,13,61,113} \ U)) ∨ frontier 44 (v k.val j.val U) (1-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({11,13,61,113} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128,390,13,(fun f => if f=11 then (2/389:ℚ) else if f=13 then (2/389:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (2/389:ℚ) else (2/389:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,13,19,61,127}) (n := ((128+1).log2+1)) (m := 2+1) (W := fun k j U => P 44 (v k.val j.val U) (2-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,13,19,61,127} \ U)) ∨ frontier 44 (v k.val j.val U) (2-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,13,19,61,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨127,784,7,(fun f => if f=13 then (2/783:ℚ) else if f=29 then (1/231:ℚ) else if f=43 then (2/783:ℚ) else if f=47 then (1/375:ℚ) else (1/243:ℚ)),(2/783:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 127) (X := {13,29,43,47,61}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({13,29,43,47,61} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({13,29,43,47,61} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel)))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨62,682,7,(fun f => if f=13 then (1/51:ℚ) else if f=43 then (2/681:ℚ) else if f=47 then (2/681:ℚ) else if f=59 then (2/681:ℚ) else (1/243:ℚ)),(2/681:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 61) (z := 62) (X := {13,43,47,59,61}) (n := ((62+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (536870912*2^k.val) (insert (v k.val j.val U) ({13,43,47,59,61} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (536870912*2^k.val) (insert (v k.val j.val U) ({13,43,47,59,61} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨127,906,7,(fun f => if f=13 then (2/905:ℚ) else if f=43 then (2/905:ℚ) else if f=71 then (1/141:ℚ) else (2/905:ℚ)),(2/905:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 73) (z := 127) (X := {13,43,71,73}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,43,71,73} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({13,43,71,73} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨191,467,13,(fun f => if f=13 then (1/233:ℚ) else if f=43 then (1/233:ℚ) else if f=47 then (1/233:ℚ) else (1/233:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 73) (z := 191) (X := {13,43,47,73}) (n := ((191+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({13,43,47,73} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (33554432*2^k.val) (insert (v k.val j.val U) ({13,43,47,73} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨127,265,7,(fun f => if f=13 then (1/132:ℚ) else if f=43 then (1/132:ℚ) else if f=61 then (1/132:ℚ) else if f=71 then (1/132:ℚ) else (1/78:ℚ)),(1/132:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 79) (z := 127) (X := {13,43,61,71,79}) (n := ((127+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({13,43,61,71,79} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({13,43,61,71,79} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨127,663,7,(fun f => if f=13 then (1/331:ℚ) else if f=43 then (1/331:ℚ) else if f=47 then (1/331:ℚ) else if f=61 then (1/243:ℚ) else (1/78:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 79) (z := 127) (X := {13,43,47,61,79}) (n := ((127+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({13,43,47,61,79} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({13,43,47,61,79} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={13})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨191,341,13,(fun f => if f=43 then (1/170:ℚ) else if f=73 then (1/170:ℚ) else (1/170:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 191) (X := {43,73,103}) (n := ((191+1).log2+1)) (m := 2+1) (W := fun k j U => P 43 (v k.val j.val U) (2-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({43,73,103} \ U)) ∨ frontier 43 (v k.val j.val U) (2-j.val) (16777216*2^k.val) (insert (v k.val j.val U) ({43,73,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨131,268,13,(fun f => if f=11 then (2/267:ℚ) else if f=47 then (2/267:ℚ) else if f=73 then (2/267:ℚ) else (2/267:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 131) (X := {11,47,73,103}) (n := ((131+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,47,73,103} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({11,47,73,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨104,577,7,(fun f => if f=37 then (1/288:ℚ) else if f=43 then (1/288:ℚ) else if f=71 then (1/141:ℚ) else (1/288:ℚ)),(1/288:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {37,43,71,103}) (n := ((104+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({37,43,71,103} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (67108864*2^k.val) (insert (v k.val j.val U) ({37,43,71,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨104,492,7,(fun f => if f=29 then (1/231:ℚ) else if f=43 then (2/491:ℚ) else if f=61 then (1/243:ℚ) else (2/491:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {29,43,61,103}) (n := ((104+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({29,43,61,103} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({29,43,61,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨191,382,13,(fun f => if f=37 then (2/381:ℚ) else if f=43 then (2/381:ℚ) else if f=47 then (2/381:ℚ) else (2/381:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 191) (X := {37,43,47,103}) (n := ((191+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({37,43,47,103} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({37,43,47,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨151,309,13,(fun f => if f=11 then (1/154:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/154:ℚ) else if f=71 then (1/141:ℚ) else (1/154:ℚ)),(1/154:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 151) (X := {11,19,61,71,103}) (n := ((151+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (536870912*2^k.val) (insert (v k.val j.val U) ({11,19,61,71,103} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (536870912*2^k.val) (insert (v k.val j.val U) ({11,19,61,71,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨191,444,13,(fun f => if f=11 then (2/443:ℚ) else if f=19 then (2/443:ℚ) else if f=47 then (2/443:ℚ) else if f=61 then (2/443:ℚ) else (2/443:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 191) (X := {11,19,47,61,103}) (n := ((191+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,19,47,61,103} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,19,47,61,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=2 ∧ j.val=1 ∧ U={11}) ∨ (k.val=3 ∧ j.val=0 ∧ U={19}) ∨ (k.val=1 ∧ j.val=1 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨157,332,13,(fun f => if f=11 then (2/331:ℚ) else if f=31 then (2/331:ℚ) else if f=67 then (2/331:ℚ) else if f=79 then (1/78:ℚ) else (2/331:ℚ)),(2/331:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 157) (X := {11,31,67,79,103}) (n := ((157+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,31,67,79,103} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,31,67,79,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨104,452,7,(fun f => if f=43 then (2/451:ℚ) else if f=61 then (2/451:ℚ) else if f=79 then (1/78:ℚ) else (2/451:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {43,61,79,103}) (n := ((104+1).log2+1)) (m := 2+1) (W := fun k j U => P 43 (v k.val j.val U) (2-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({43,61,79,103} \ U)) ∨ frontier 43 (v k.val j.val U) (2-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({43,61,79,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨114,940,7,(fun f => if f=11 then (6/1235:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else (2/939:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 113) (z := 114) (X := {11,61,103,113}) (n := ((114+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({11,61,103,113} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({11,61,103,113} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨114,992,7,(fun f => if f=11 then (182/78945:ℚ) else if f=13 then (2/991:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (2/991:ℚ)),(2/991:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 113) (z := 114) (X := {11,13,47,61,113}) (n := ((114+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({11,13,47,61,113} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({11,13,47,61,113} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨114,515,7,(fun f => if f=11 then (1/257:ℚ) else if f=31 then (1/257:ℚ) else if f=47 then (1/257:ℚ) else if f=103 then (1/257:ℚ) else (1/257:ℚ)),(1/257:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 113) (z := 114) (X := {11,31,47,103,113}) (n := ((114+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,31,47,103,113} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,31,47,103,113} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128,868,13,(fun f => if f=11 then (2/867:ℚ) else if f=19 then (1/75:ℚ) else if f=67 then (2/867:ℚ) else if f=103 then (1/411:ℚ) else (2/867:ℚ)),(2/867:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,19,67,103,127}) (n := ((128+1).log2+1)) (m := 0+1) (W := fun k j U => P 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,19,67,103,127} \ U)) ∨ frontier 43 (v k.val j.val U) (0-j.val) (1073741824*2^k.val) (insert (v k.val j.val U) ({11,19,67,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨151,821,13,(fun f => if f=11 then (1/410:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/410:ℚ) else (1/410:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 151) (X := {11,19,61,103,127}) (n := ((151+1).log2+1)) (m := 2+1) (W := fun k j U => P 43 (v k.val j.val U) (2-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({11,19,61,103,127} \ U)) ∨ frontier 43 (v k.val j.val U) (2-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({11,19,61,103,127} \ U))) (choices := fun k j U => (k.val=2 ∧ j.val=1 ∧ U={11})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨151,2675,13,(fun f => if f=11 then (182/78945:ℚ) else if f=13 then (1/831:ℚ) else if f=19 then (1/75:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (1/1337:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 151) (X := {11,13,19,47,61,127}) (n := ((151+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({11,13,19,47,61,127} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({11,13,19,47,61,127} \ U))) (choices := fun k j U => (k.val=2 ∧ j.val=1 ∧ U={11})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128,640,13,(fun f => if f=11 then (6/1235:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (2/639:ℚ) else if f=47 then (2/639:ℚ) else if f=103 then (2/639:ℚ) else (2/639:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,19,31,47,103,127}) (n := ((128+1).log2+1)) (m := 1+1) (W := fun k j U => P 43 (v k.val j.val U) (1-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({11,19,31,47,103,127} \ U)) ∨ frontier 43 (v k.val j.val U) (1-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({11,19,31,47,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨283,333,13,(fun f => if f=43 then (1/166:ℚ) else if f=71 then (1/141:ℚ) else if f=73 then (1/166:ℚ) else (1/166:ℚ)),(1/166:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 283) (X := {43,71,73,103}) (n := ((283+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({43,71,73,103} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (134217728*2^k.val) (insert (v k.val j.val U) ({43,71,73,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨191,1506,13,(fun f => if f=43 then (2/1505:ℚ) else if f=47 then (1/375:ℚ) else if f=73 then (2/1505:ℚ) else (1/411:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 191) (X := {43,47,73,103}) (n := ((191+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({43,47,73,103} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (268435456*2^k.val) (insert (v k.val j.val U) ({43,47,73,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨463,362,13,(fun f => if f=29 then (2/361:ℚ) else if f=43 then (2/361:ℚ) else if f=47 then (2/361:ℚ) else if f=61 then (2/361:ℚ) else (2/361:ℚ)),(2/361:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 463) (X := {29,43,47,61,103}) (n := ((463+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({29,43,47,61,103} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({29,43,47,61,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨104,425,7,(fun f => if f=43 then (1/212:ℚ) else if f=61 then (1/212:ℚ) else if f=71 then (1/141:ℚ) else if f=79 then (1/78:ℚ) else (1/212:ℚ)),(1/212:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 104) (X := {43,61,71,79,103}) (n := ((104+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({43,61,71,79,103} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({43,61,71,79,103} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨157,323,13,(fun f => if f=43 then (1/161:ℚ) else if f=47 then (1/161:ℚ) else if f=61 then (1/161:ℚ) else if f=79 then (1/78:ℚ) else (1/161:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 103) (z := 157) (X := {43,47,61,79,103}) (n := ((157+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({43,47,61,79,103} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({43,47,61,79,103} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨487,408,13,(fun f => if f=11 then (2/407:ℚ) else if f=47 then (2/407:ℚ) else if f=61 then (2/407:ℚ) else if f=103 then (2/407:ℚ) else (2/407:ℚ)),(2/407:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 113) (z := 487) (X := {11,47,61,103,113}) (n := ((487+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,113} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,113} \ U))) (choices := fun k j U => (k.val=7 ∧ j.val=0 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128,793,13,(fun f => if f=43 then (1/396:ℚ) else if f=73 then (1/396:ℚ) else if f=103 then (1/396:ℚ) else (1/396:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {43,73,103,127}) (n := ((128+1).log2+1)) (m := 2+1) (W := fun k j U => P 42 (v k.val j.val U) (2-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({43,73,103,127} \ U)) ∨ frontier 42 (v k.val j.val U) (2-j.val) (2147483648*2^k.val) (insert (v k.val j.val U) ({43,73,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128,1165,13,(fun f => if f=13 then (1/582:ℚ) else if f=43 then (1/582:ℚ) else if f=47 then (1/375:ℚ) else if f=73 then (1/582:ℚ) else (1/582:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {13,43,47,73,127}) (n := ((128+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (4294967296*2^k.val) (insert (v k.val j.val U) ({13,43,47,73,127} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (4294967296*2^k.val) (insert (v k.val j.val U) ({13,43,47,73,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128,455,13,(fun f => if f=11 then (6/1235:ℚ) else if f=47 then (1/227:ℚ) else if f=73 then (1/227:ℚ) else if f=103 then (1/227:ℚ) else (1/227:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,47,73,103,127}) (n := ((128+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({11,47,73,103,127} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({11,47,73,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128,748,13,(fun f => if f=37 then (2/747:ℚ) else if f=43 then (2/747:ℚ) else if f=47 then (2/747:ℚ) else if f=103 then (2/747:ℚ) else (2/747:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {37,43,47,103,127}) (n := ((128+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({37,43,47,103,127} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({37,43,47,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128,766,13,(fun f => if f=11 then (2/765:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=71 then (1/141:ℚ) else if f=103 then (2/765:ℚ) else (2/765:ℚ)),(2/765:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,19,61,71,103,127}) (n := ((128+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({11,19,61,71,103,127} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({11,19,61,71,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨191,1608,13,(fun f => if f=11 then (2/1607:ℚ) else if f=19 then (1/303:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else (2/1607:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 191) (X := {11,19,47,61,103,127}) (n := ((191+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (137438953472*2^k.val) (insert (v k.val j.val U) ({11,19,47,61,103,127} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (137438953472*2^k.val) (insert (v k.val j.val U) ({11,19,47,61,103,127} \ U))) (choices := fun k j U => (k.val=2 ∧ j.val=1 ∧ U={11}) ∨ (k.val=3 ∧ j.val=0 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128,602,13,(fun f => if f=11 then (2/601:ℚ) else if f=31 then (2/601:ℚ) else if f=67 then (2/601:ℚ) else if f=79 then (1/78:ℚ) else if f=103 then (2/601:ℚ) else (2/601:ℚ)),(2/601:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,31,67,79,103,127}) (n := ((128+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (137438953472*2^k.val) (insert (v k.val j.val U) ({11,31,67,79,103,127} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (137438953472*2^k.val) (insert (v k.val j.val U) ({11,31,67,79,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨487,390,13,(fun f => if f=19 then (2/389:ℚ) else if f=47 then (2/389:ℚ) else if f=61 then (2/389:ℚ) else if f=103 then (2/389:ℚ) else (2/389:ℚ)),(2/389:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 131) (z := 487) (X := {19,47,61,103,131}) (n := ((487+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (4294967296*2^k.val) (insert (v k.val j.val U) ({19,47,61,103,131} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (4294967296*2^k.val) (insert (v k.val j.val U) ({19,47,61,103,131} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨132,595,13,(fun f => if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/297:ℚ) else if f=127 then (1/297:ℚ) else (1/261:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 131) (z := 132) (X := {19,61,103,127,131}) (n := ((132+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (34359738368*2^k.val) (insert (v k.val j.val U) ({19,61,103,127,131} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (34359738368*2^k.val) (insert (v k.val j.val U) ({19,61,103,127,131} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨132,1117,13,(fun f => if f=13 then (1/558:ℚ) else if f=19 then (1/75:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=127 then (1/558:ℚ) else (1/261:ℚ)),(1/558:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 131) (z := 132) (X := {13,19,47,61,127,131}) (n := ((132+1).log2+1)) (m := 0+1) (W := fun k j U => P 42 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({13,19,47,61,127,131} \ U)) ∨ frontier 42 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({13,19,47,61,127,131} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152,663,13,(fun f => if f=11 then (1/331:ℚ) else if f=47 then (1/331:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/331:ℚ) else (1/331:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 151) (z := 152) (X := {11,47,61,103,151}) (n := ((152+1).log2+1)) (m := 1+1) (W := fun k j U => P 42 (v k.val j.val U) (1-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,151} \ U)) ∨ frontier 42 (v k.val j.val U) (1-j.val) (8589934592*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,151} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨128,768,13,(fun f => if f=43 then (2/767:ℚ) else if f=71 then (1/141:ℚ) else if f=73 then (2/767:ℚ) else if f=103 then (2/767:ℚ) else (2/767:ℚ)),(2/767:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {43,71,73,103,127}) (n := ((128+1).log2+1)) (m := 0+1) (W := fun k j U => P 41 (v k.val j.val U) (0-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({43,71,73,103,127} \ U)) ∨ frontier 41 (v k.val j.val U) (0-j.val) (17179869184*2^k.val) (insert (v k.val j.val U) ({43,71,73,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨563,2082,13,(fun f => if f=43 then (2/2081:ℚ) else if f=47 then (1/375:ℚ) else if f=73 then (2/2081:ℚ) else if f=103 then (1/411:ℚ) else (2/2081:ℚ)),(2159/838470:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 563) (X := {43,47,73,103,127}) (n := ((563+1).log2+1)) (m := 1+1) (W := fun k j U => P 41 (v k.val j.val U) (1-j.val) (34359738368*2^k.val) (insert (v k.val j.val U) ({43,47,73,103,127} \ U)) ∨ frontier 41 (v k.val j.val U) (1-j.val) (34359738368*2^k.val) (insert (v k.val j.val U) ({43,47,73,103,127} \ U))) (choices := fun k j U => (k.val=6 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=7 ∧ j.val=1 ∧ U=(∅ : Finset ℕ)) ∨ (k.val=1 ∧ j.val=1 ∧ U={43}) ∨ (k.val=1 ∧ j.val=1 ∧ U={47})) ?_ ?_
        · intro k j U h
          rcases h with h | h | h | h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by decide +kernel))))))))⟩
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨128,791,13,(fun f => if f=11 then (1/395:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/395:ℚ) else if f=113 then (1/395:ℚ) else (1/395:ℚ)),(1/395:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {11,47,61,103,113,127}) (n := ((128+1).log2+1)) (m := 0+1) (W := fun k j U => P 41 (v k.val j.val U) (0-j.val) (274877906944*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,113,127} \ U)) ∨ frontier 41 (v k.val j.val U) (0-j.val) (274877906944*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,113,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨128,690,13,(fun f => if f=29 then (1/231:ℚ) else if f=43 then (2/689:ℚ) else if f=47 then (2/689:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (2/689:ℚ) else (2/689:ℚ)),(2/689:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {29,43,47,61,103,127}) (n := ((128+1).log2+1)) (m := 0+1) (W := fun k j U => P 41 (v k.val j.val U) (0-j.val) (274877906944*2^k.val) (insert (v k.val j.val U) ({29,43,47,61,103,127} \ U)) ∨ frontier 41 (v k.val j.val U) (0-j.val) (274877906944*2^k.val) (insert (v k.val j.val U) ({29,43,47,61,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨128,604,13,(fun f => if f=43 then (2/603:ℚ) else if f=47 then (2/603:ℚ) else if f=61 then (1/243:ℚ) else if f=79 then (1/78:ℚ) else if f=103 then (2/603:ℚ) else (2/603:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 127) (z := 128) (X := {43,47,61,79,103,127}) (n := ((128+1).log2+1)) (m := 1+1) (W := fun k j U => P 41 (v k.val j.val U) (1-j.val) (2199023255552*2^k.val) (insert (v k.val j.val U) ({43,47,61,79,103,127} \ U)) ∨ frontier 41 (v k.val j.val U) (1-j.val) (2199023255552*2^k.val) (insert (v k.val j.val U) ({43,47,61,79,103,127} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨487,1145,13,(fun f => if f=19 then (1/303:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (1/572:ℚ) else (1/261:ℚ)),(1/572:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 131) (z := 487) (X := {19,47,61,103,127,131}) (n := ((487+1).log2+1)) (m := 0+1) (W := fun k j U => P 41 (v k.val j.val U) (0-j.val) (549755813888*2^k.val) (insert (v k.val j.val U) ({19,47,61,103,127,131} \ U)) ∨ frontier 41 (v k.val j.val U) (0-j.val) (549755813888*2^k.val) (insert (v k.val j.val U) ({19,47,61,103,127,131} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={19})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨152,529,13,(fun f => if f=47 then (1/264:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/264:ℚ) else if f=131 then (1/261:ℚ) else (1/264:ℚ)),(1/264:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 151) (z := 152) (X := {47,61,103,131,151}) (n := ((152+1).log2+1)) (m := 0+1) (W := fun k j U => P 41 (v k.val j.val U) (0-j.val) (34359738368*2^k.val) (insert (v k.val j.val U) ({47,61,103,131,151} \ U)) ∨ frontier 41 (v k.val j.val U) (0-j.val) (34359738368*2^k.val) (insert (v k.val j.val U) ({47,61,103,131,151} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 41 := by omega
      refine Or.inr ⟨263,1794,13,(fun f => if f=11 then (60/25021:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (2/1793:ℚ) else (2/1793:ℚ)),(1/191:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 151) (z := 263) (X := {11,47,61,103,127,151}) (n := ((263+1).log2+1)) (m := 1+1) (W := fun k j U => P 41 (v k.val j.val U) (1-j.val) (1099511627776*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,127,151} \ U)) ∨ frontier 41 (v k.val j.val U) (1-j.val) (1099511627776*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,127,151} \ U))) (choices := fun k j U => (k.val=6 ∧ j.val=1 ∧ U=(∅ : Finset ℕ))) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 40 := by omega
      refine Or.inr ⟨523,2443,13,(fun f => if f=47 then (1/375:ℚ) else if f=61 then (1/975:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (1/1221:ℚ) else if f=131 then (1/261:ℚ) else (1/1221:ℚ)),(1/1221:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 151) (z := 523) (X := {47,61,103,127,131,151}) (n := ((523+1).log2+1)) (m := 0+1) (W := fun k j U => P 40 (v k.val j.val U) (0-j.val) (4398046511104*2^k.val) (insert (v k.val j.val U) ({47,61,103,127,131,151} \ U)) ∨ frontier 40 (v k.val j.val U) (0-j.val) (4398046511104*2^k.val) (insert (v k.val j.val U) ({47,61,103,127,131,151} \ U))) (choices := fun k j U => (k.val=3 ∧ j.val=0 ∧ U={61})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 40 := by omega
      refine Or.inr ⟨823,3396,13,(fun f => if f=43 then (2/3395:ℚ) else if f=47 then (2/3395:ℚ) else if f=73 then (2/3395:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (2/3395:ℚ) else (2/3395:ℚ)),(2/3395:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 191) (z := 823) (X := {43,47,73,103,127,191}) (n := ((823+1).log2+1)) (m := 0+1) (W := fun k j U => P 40 (v k.val j.val U) (0-j.val) (2199023255552*2^k.val) (insert (v k.val j.val U) ({43,47,73,103,127,191} \ U)) ∨ frontier 40 (v k.val j.val U) (0-j.val) (2199023255552*2^k.val) (insert (v k.val j.val U) ({43,47,73,103,127,191} \ U))) (choices := fun k j U => (k.val=4 ∧ j.val=0 ∧ U={47})) ?_ ?_
        · intro k j U h
          rcases h with h
          · obtain ⟨hk,hj,rfl⟩ := h
            dsimp only [v]
            rw [hk,hj]
            exact Or.inl ⟨by decide, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide +kernel))))))))⟩
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 40 := by omega
      refine Or.inr ⟨192,1692,13,(fun f => if f=11 then (2/1691:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (2/1691:ℚ) else if f=151 then (2/1691:ℚ) else (2/1691:ℚ)),(2/1691:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 191) (z := 192) (X := {11,47,61,103,127,151,191}) (n := ((192+1).log2+1)) (m := 0+1) (W := fun k j U => P 40 (v k.val j.val U) (0-j.val) (70368744177664*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,127,151,191} \ U)) ∨ frontier 40 (v k.val j.val U) (0-j.val) (70368744177664*2^k.val) (insert (v k.val j.val U) ({11,47,61,103,127,151,191} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 40 := by omega
      refine Or.inr ⟨258,3729,13,(fun f => if f=47 then (1/375:ℚ) else if f=73 then (1/1864:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (1/1864:ℚ) else (1/1864:ℚ)),(1/1864:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 257) (z := 258) (X := {47,73,103,127,257}) (n := ((258+1).log2+1)) (m := 0+1) (W := fun k j U => P 40 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({47,73,103,127,257} \ U)) ∨ frontier 40 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({47,73,103,127,257} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 40 := by omega
      refine Or.inr ⟨282,2127,13,(fun f => if f=43 then (1/1063:ℚ) else if f=73 then (1/1063:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (1/1063:ℚ) else (1/561:ℚ)),(1/1063:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 281) (z := 282) (X := {43,73,103,127,281}) (n := ((282+1).log2+1)) (m := 0+1) (W := fun k j U => P 40 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({43,73,103,127,281} \ U)) ∨ frontier 40 (v k.val j.val U) (0-j.val) (68719476736*2^k.val) (insert (v k.val j.val U) ({43,73,103,127,281} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 40 := by omega
      refine Or.inr ⟨384,3827,13,(fun f => if f=43 then (1/1913:ℚ) else if f=47 then (1/375:ℚ) else if f=73 then (1/1913:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (1/1913:ℚ) else (1/765:ℚ)),(1/1913:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 383) (z := 384) (X := {43,47,73,103,127,383}) (n := ((384+1).log2+1)) (m := 0+1) (W := fun k j U => P 40 (v k.val j.val U) (0-j.val) (4398046511104*2^k.val) (insert (v k.val j.val U) ({43,47,73,103,127,383} \ U)) ∨ frontier 40 (v k.val j.val U) (0-j.val) (4398046511104*2^k.val) (insert (v k.val j.val U) ({43,47,73,103,127,383} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 39 := by omega
      refine Or.inr ⟨488,21654,13,(fun f => if f=47 then (1/375:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (2/21653:ℚ) else if f=131 then (1/261:ℚ) else if f=151 then (1/2415:ℚ) else (1/7791:ℚ)),(2/21653:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 487) (z := 488) (X := {47,103,127,131,151,487}) (n := ((488+1).log2+1)) (m := 0+1) (W := fun k j U => P 39 (v k.val j.val U) (0-j.val) (35184372088832*2^k.val) (insert (v k.val j.val U) ({47,103,127,131,151,487} \ U)) ∨ frontier 39 (v k.val j.val U) (0-j.val) (35184372088832*2^k.val) (insert (v k.val j.val U) ({47,103,127,131,151,487} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 39 := by omega
      refine Or.inr ⟨752,6483,13,(fun f => if f=43 then (1/2751:ℚ) else if f=73 then (1/3241:ℚ) else if f=103 then (1/411:ℚ) else if f=127 then (1/3241:ℚ) else if f=191 then (1/3241:ℚ) else (1/3003:ℚ)),(1/3241:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 9
      · refine witness_children (v := v) (b := 751) (z := 752) (X := {43,73,103,127,191,751}) (n := ((752+1).log2+1)) (m := 0+1) (W := fun k j U => P 39 (v k.val j.val U) (0-j.val) (35184372088832*2^k.val) (insert (v k.val j.val U) ({43,73,103,127,191,751} \ U)) ∨ frontier 39 (v k.val j.val U) (0-j.val) (35184372088832*2^k.val) (insert (v k.val j.val U) ({43,73,103,127,191,751} \ U))) (choices := fun k j U => False) ?_ ?_
        · intro k j U h
          exact h.elim
        · dsimp only [v]
          decide +kernel
      all_goals
        first | refine price_first (v := v) ?_ | skip
        try dsimp only [v]
        decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1.H1 := by
  let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
    let K := 3^(c+1)*(∏f∈X,f)
    2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
    2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
    (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
     2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
     ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
    ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
     1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
     W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
  let valid (W : Family) : Prop :=
    (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
  let frontier : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop := fun l b c D X =>
    (l=46 ∧ b=31 ∧ c=0 ∧ D=8388608 ∧ X={11,13,17,19,31}) ∨
    (l=46 ∧ b=37 ∧ c=0 ∧ D=524288 ∧ X={11,13,17,37}) ∨
    (l=46 ∧ b=43 ∧ c=0 ∧ D=1048576 ∧ X={13,17,19,43}) ∨
    (l=46 ∧ b=43 ∧ c=0 ∧ D=8388608 ∧ X={5,13,17,31,43}) ∨
    (l=46 ∧ b=61 ∧ c=0 ∧ D=4194304 ∧ X={5,11,13,17,61}) ∨
    (l=46 ∧ b=37 ∧ c=2 ∧ D=8388608 ∧ X={11,13,31,37}) ∨
    (l=46 ∧ b=43 ∧ c=2 ∧ D=16777216 ∧ X={13,19,31,43})
  change (∃ W : Family, (W 46 31 0 8388608 {11,13,17,19,31} ∧ W 46 37 0 524288 {11,13,17,37} ∧ W 46 43 0 1048576 {13,17,19,43}) ∧ valid W) →
    (∃ W : Family, (W 46 43 0 8388608 {5,13,17,31,43} ∧ W 46 61 0 4194304 {5,11,13,17,61}) ∧ valid W) →
    (∃ W : Family, (W 46 37 2 8388608 {11,13,31,37} ∧ W 46 43 2 16777216 {13,19,31,43}) ∧ valid W) →
    (∃ W : Family, W 49 13 2 32768 {5,11,13} ∧ valid W)
  rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩ ⟨C,hc,zc,sc⟩
  obtain ⟨P,root,zp,sp⟩ : ∃ P : Family, P 49 13 2 32768 {5,11,13} ∧ (∀ b c D X, ¬P 0 b c D X) ∧
    ∀ l b c D X, P (l+1) b c D X → step (fun l b c D X => P l b c D X ∨ frontier l b c D X) l b c D X := checked_prefix
  let V : Family := fun l b c D X => P l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X
  have liftStep (W : Family) (inc : ∀ l b c D X, W l b c D X → V l b c D X)
      (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
    rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hy hn
      exact inc _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
  have includePrefix (l b c D : ℕ) (X : Finset ℕ) (h : P l b c D X ∨ frontier l b c D X) : V l b c D X := by
    rcases h with hp | h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl hp
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h0
      exact Or.inr (Or.inl ha.1)
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h1
      exact Or.inr (Or.inl ha.2.1)
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h2
      exact Or.inr (Or.inl ha.2.2)
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h3
      exact Or.inr (Or.inr (Or.inl hb.1))
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h4
      exact Or.inr (Or.inr (Or.inl hb.2))
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h5
      exact Or.inr (Or.inr (Or.inr hc.1))
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h6
      exact Or.inr (Or.inr (Or.inr hc.2))
  refine ⟨V, Or.inl root, ?_, ?_⟩
  · intro b c D X h
    rcases h with h|h|h|h
    · exact zp _ _ _ _ h
    · exact za _ _ _ _ h
    · exact zb _ _ _ _ h
    · exact zc _ _ _ _ h
  · intro l b c D X h
    rcases h with h|h|h|h
    · exact liftStep _ includePrefix _ _ _ _ _ (sp _ _ _ _ _ h)
    · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl h)) _ _ _ _ _ (sa _ _ _ _ _ h)
    · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inl h))) _ _ _ _ _ (sb _ _ _ _ _ h)
    · exact liftStep C (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr h))) _ _ _ _ _ (sc _ _ _ _ _ h)

end CheckedPrefix

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R2
