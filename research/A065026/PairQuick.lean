import PairGroups

namespace BarkerPairs
open Finset
open Barker065026 (cert)

def table : Array ℕ := #[0,1,2,4,9,17,25,59,67,176,226,536,670,1658,2110,5108,6448,15776,19996,48668,61564,150224,190216,463568,586696,1430696,1811128,4415216,5588608,13626080,17248336,42051632,53228848,129777152,164273824,400508672,506966368,1236022688,1564570336,3814525760,4828458496,11772124928,14901265600,36330307520,45987224512,112120063232,141922594432,346017106688,437991555712,1067853851264,1351699040128,3295536002816,4171519114240,10170453197312,12873851277568,31387342703360,39730380931840,96865426190336,122613128745472,298939316799488,378400078663168,922565652953600,1167791910444544,2847157720724480,3603957878050816]

def quickB (n : ℕ) : ℕ := if n < table.size then table[n]! else b n

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem qsame (n : ℕ) : quickB n=b n := by
  unfold quickB
  split
  next h => exact (by decide +kernel : ∀ i : Fin table.size, table[i.val]! = b i.val) ⟨n,h⟩
  next => rfl

def qfactor : List ℕ → List ℕ → ℤ
  | [],_ => 1
  | d::ds,j::js => (quickB (d+2*j):ℤ)*qfactor ds js
  | d::ds,[] => (quickB d:ℤ)*qfactor ds []

theorem qfactor_eq (ds js : List ℕ) : qfactor ds js=factorVals ds js := by
  induction ds generalizing js with
  | nil => rfl
  | cons d ds ih => cases js <;> simp [qfactor,factorVals,qsame,ih]

def qend (d : ℕ) (js : List ℕ) : ℤ := quickB (d+2*js.sum)
theorem qend_eq (d : ℕ) : qend d=endpoint d := by funext js; simp [qend,endpoint,qsame]

def qgap (p : ℕ) (cs : List ℕ) (d : ℕ) : Bool :=
  cert cs.length (fun l => (p:ℤ)*qfactor cs l-qend d l) &&
  cert cs.length (fun l => qend (d+1) l-(p:ℤ)*qfactor cs l)

theorem qgap_eq (p : ℕ) (cs : List ℕ) (d : ℕ) : qgap p cs d=gapTest p cs d := by
  simp only [qgap,gapTest,qfactor_eq,qend_eq]

/-- A proposed lower endpoint for a strict interval. The proof checks both
bounds independently of the way this search chooses its interval. -/
def locate (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | k+1,l,h =>
    let mid := (l+h+1)/2
    if quickB mid ≤ v then locate v k mid h else locate v k l (mid-1)

def testGroup (g : ℕ × List ℕ) : Bool :=
  if g.2.isEmpty && decide (g.1<quickB 11) then true else
    let d := locate (g.1*(g.2.map quickB).prod) 7 0 64
    decide (11 ≤ d) && qgap g.1 g.2 d

theorem testGroup_sound {g : ℕ × List ℕ} (hc : ∀ c ∈ g.2, 11 ≤ c)
    (h : testGroup g=true) (js : List ℕ) (len : js.length=g.2.length) {n : ℕ} (hn : 11 ≤ n) :
    (b n:ℤ) ≠ (g.1:ℤ)*factorVals g.2 js := by
  by_cases cheap : (g.2.isEmpty && decide (g.1<quickB 11))=true
  · simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,qsame] at cheap
    have emp : g.2=[] := cheap.1
    have z : js=[] := by apply List.length_eq_zero_iff.mp; simpa [emp] using len
    simp only [emp,z,factorVals,mul_one]
    have le := strict_b.monotone hn
    have low := cheap.2; omega
  · rw [testGroup,if_neg cheap] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,qgap_eq] at h
    exact gap_sound h.1 hc h.2 js len n

theorem bounded_exclusion {cut r : ℕ} (hc : 10 ≤ cut)
    (checked : ∀ g ∈ descriptors cut r, testGroup g=true)
    {is : List ℕ} (len : is.length=r) (hi : ∀ i ∈ is, 2 ≤ i) {n : ℕ} (hn : 11 ≤ n) :
    (is.map b).prod ≠ b n := by
  obtain ⟨g,hg,js,hjs,e⟩ := encode cut hc is hi
  rw [len] at hg
  have test := testGroup_sound (fun c hh => (show 11 ≤ cut+1 by omega).trans (desc_cols hg c hh))
    (checked g hg) js hjs hn
  intro eq; apply test; exact (congrArg ((↑) : ℕ → ℤ) eq).symm.trans e

end BarkerPairs
