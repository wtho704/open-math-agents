import research.ArithmeticFolkmanResolution

/-! # Compact data format for the resolution witnesses

Four printable characters encode a small natural number in base 64, low
digit first. The first number is a clause index and the rest are resolution
steps. All decoded values are subsequently checked by the resolution rules.
-/
namespace ArithmeticFolkman.Resolution

private def digit (c : Char) := c.toNat-63

private def numbers : List Char → List ℕ
  | a::b::c::d::xs => (digit a+64*(digit b+64*(digit c+64*digit d)))::numbers xs
  | _ => []

def unpack (s : String) : Line :=
  match numbers s.toList with
  | [] => (0,[])
  | h::t => (h,t)

/-- Decode the witness before elaboration. The resulting term consists solely
of ordinary natural-number literals. All logical checks are performed by
the kernel on those literals and the independently specified clauses. -/
syntax (name := packedLine) "chain% " str : term

open Lean Elab Term in
@[term_elab packedLine] def elabPackedLine : TermElab := fun stx _ => do
  let some text := stx[1].isStrLit? | throwError "expected a literal resolution chain"
  return toExpr (unpack text)

end ArithmeticFolkman.Resolution
