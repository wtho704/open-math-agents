import Mathlib

/-!
# Computing the third-frequency-zero slice of a product of Fourier series

Source: groupoid, MathOverflow 468945 (CC BY-SA)
https://mathoverflow.net/questions/468945
Credit: @wtho704

We take the explicit O(n³) question in the last paragraph, in the usual
exact complex arithmetic model for the FFT. Count scalar arithmetic gates,
with arbitrary constants depending only on n, freely reusable wires and
no input-dependent preprocessing. Use division-free straight-line programs
for this bilinear map. All requested coefficients have to be produced by
one program. These coefficients specify the requested subseries.

Inputs are indexed by signed frequencies. Entries outside the given boxes
are read as zero. An intermediate wire is addressed by its position in the
list of already computed results (newest first), with missing wires zero.
The output map and all the instructions are fixed before seeing the data.
-/

namespace OMA.S_mo_468945

abbrev A := ℤ → ℤ → ℤ → ℂ
abbrev B := ℤ → ℤ → ℂ

noncomputable def band (n : ℕ) := Finset.Icc (-(n : ℤ)) n

noncomputable def inputA (n : ℕ) (a : A) (j k l : ℤ) : ℂ :=
  if j ∈ band n ∧ k ∈ band n ∧ l ∈ band n then a j k l else 0

noncomputable def inputB (n : ℕ) (b : B) (j l : ℤ) : ℂ :=
  if j ∈ band n ∧ l ∈ band n then b j l else 0

noncomputable def coefficient (n : ℕ) (a : A) (b : B) (j k : ℤ) : ℂ :=
  ∑ r ∈ band n, ∑ l ∈ band n, inputA n a r k l * inputB n b (j - r) (-l)

inductive Wire where
  | first (j k l : ℤ)
  | second (j l : ℤ)
  | scalar (c : ℂ)
  | stored (i : ℕ)

inductive Op where
  | add
  | sub
  | mul

structure Gate where
  op : Op
  left : Wire
  right : Wire

noncomputable def readWire (n : ℕ) (a : A) (b : B) (mem : List ℂ) : Wire → ℂ
  | .first j k l => inputA n a j k l
  | .second j l => inputB n b j l
  | .scalar c => c
  | .stored i => mem[i]?.getD 0

noncomputable def step (n : ℕ) (a : A) (b : B) (mem : List ℂ) (g : Gate) : List ℂ :=
  let x := readWire n a b mem g.left
  let y := readWire n a b mem g.right
  let z := match g.op with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
  z :: mem

theorem main : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ (program : List Gate) (output : ℤ → ℤ → Wire), program.length ≤ C * n ^ 3 ∧
    ∀ (a : A) (b : B), ∀ j ∈ band (2 * n), ∀ k ∈ band n,
      readWire n a b (program.foldl (step n a b) []) (output j k) =
        coefficient n a b j k := by
  sorry

end OMA.S_mo_468945
