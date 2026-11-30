"""Recheck the research files and their exact project targets with pinned Lean.

Run python3 research/bsd/verify.py /path/to/formal-conjectures after building
the imports in that checkout. An additional directory containing compiled
pinned dependencies may be supplied with --dependency-path. Pass --replay-merged
to recompile both accepted upstream proofs in the same kernel run. Project files
missing from the research branch are read at a pinned upstream revision. For
offline replay, pass --registry /path/to/an/upstream/checkout.
"""
import argparse
import os
from hashlib import sha1
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen


MODULES = {
    "DescentTransport": ("BSDDescentTransport", (
        "card_tors_eq_quot", "torsion_dvd", "quotient_dvd", "count_dvd", "torsionEquiv",
        "quotientEquiv", "count_eq_of_coprime", "growth_le", "growth_exponent_eq")),
    "DescentSlope": ("BSDDescentSlope", (
        "quotient_step", "quotient_finite", "kernel_stabilizes", "stableIndex_prime_power", "quotient_growth")),
    "DescentMultipliers": ("BSDDescentSlope", (
        "torsion_step", "torsion_finite", "torsionImage_stabilizes", "count_step", "multiplier_dvd",
        "multiplier_stabilizes", "count_growth", "limit_dvd_multiplier", "exponent_eq_of_duals",
        "transport_witness")),
    "CoefficientTransport": ("BSDCohomologyTransport", (
        "coeff_comp", "coeff_restrict", "coeff_restrict_apply", "coeff_add", "coeff_nsmul", "coeff_dual")),
    "EllipticTransport": ("BSDEllipticTransport", ("preserves_sha", "shaMap", "shaDual", "curveWitness_iff")),
    "RationalDescent": ("BSDRationalDescent", (
        "inclusion_injective", "inclusion_fixed", "range_eq_fixed", "pointsEquivFixed", "pointMap",
        "pointDual", "curveWitness_iff_of_geometric_duals", "rank_eq_of_dual", "weak_iff_of_geometric_duals")),
    "EulerFactors": ("BSDEulerFactors", (
        "UnitFactor.one", "UnitFactor.mul", "UnitFactor.inv", "UnitFactor.prod", "localEulerUnit",
        "weak_iff_of_factor", "h3_iff_of_factor")),
    "TwoIsogenyTrace": ("BSDTwoIsogeny", (
        "character_trace", "affine_equation_count", "affine_equation_count_eq", "point_count_eq")),
    "GoodModels": ("BSDGoodModels", (
        "chosen_good", "lift_change_of_scale", "lift_change_all", "chosen_reduction_all",
        "localPolynomial_of_unit_all")),
    "TwoIsogenyEuler": ("BSDTwoIsogeny", ("localPolynomial_eq", "localEulerFactor_eq")),
    "TwoIsogenyGlobal": ("BSDTwoIsogeny", (
        "placeFactor_eq", "placePolynomial_mul", "incomplete_eq", "two_isogeny_incomplete_eq")),
    "SplitModels": ("BSDGoodModels", ("chosen_model_of_unit_c4", "split_localPolynomial")),
    "SeventeenLFunction": ("BSDSeventeen", (
        "char_two_models", "good_point_count", "every_localPolynomial", "complete_LFunction", "complete_LSeries")),
    "ConductorSeventeen": ("BSDSeventeen.Class", (
        "certificates", "point_counts", "local_eq", "complete_LFunction", "complete_LSeries",
        "match_coefficients_iff", "continuation_agreement_iff")),
}
MODULES.update({
    "PointVariableChange": ("WeierstrassCurve.Affine.Point", ("mapVariableChange", "equivVariableChange")),
    "TwoIsogenyMaps": ("BSDTwoIsogeny.Maps.Arrow", (
        "on_curve", "translate", "dual_dual", "compose", "value_double", "value_add", "hom", "dual_hom",
        "kernel_points", "double_mem_range")),
    "ConductorSeventeenRank": ("BSDSeventeen.Class", (
        "point_rank_eq", "point_finrank_eq", "upper_iff", "weak_iff")),
})
MODULES.update({
    "TwoIsogenyDescentImage": ("BSDTwoIsogeny.Maps.Arrow", ("same_fiber", "nonzero_image", "kernel_point_image", "surjective")),
    "GeometricTwoIsogeny": ("BSDGeometricIsogeny", (
        "over_curve", "over_dual", "geom_equivariant", "geometricMap", "geom_dual", "geometric_dual")),
    "ConductorSeventeenDescent": ("BSDSeventeen.Descent", (
        "Pair.comp", "chart_equivariant", "chartPair", "degreeTwo", "class_pair", "class_sha",
        "sha_odd_equiv", "odd_counts", "rational_descent_iff")),
    "ConductorSeventeenFiniteness": ("BSDSeventeen.Descent", ("elliptic", "rational_from_project", "dyadic_divisibility", "dyadic_growth")),
})
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


REGISTRY_COMMIT = "52b8dcc0946da4e569e2d0ac91fd871b857b89b1"
RAT = "WeierstrassCurve.Affine.Rat.weakBSD."
UPPER = "WeierstrassCurve.Affine.NumberField.weakBSD.R3"
PROJECT_FILES = {
    ("reductions", RAT + "R1"): "541c38008b3e3687f1f6ce2673073e7bf48e4b83",
    ("reductions", RAT + "R1.H2.R1"): "bffd359b1fc0a5e23fa65bdc70a6583f86e878c2",
    ("reductions", UPPER): "5109b14f86cf2a4d75368196276efe5c7ade9588",
    ("proofs", RAT + "R1.H1"): "86006b98cb8ae9d4ade51748b3dcf14fca6f9132",
    ("proofs", RAT + "R1.H2.R1.H1"): "80064ae923d034a9ffc823160cf29aefca249361",
}
MERGED_IMPORTS = """import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Polynomial.Order
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.Algebra.Basic
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.RingTheory.Valuation.LocalSubring"""


def registry_source(root, folder, name):
    relative = f"{folder}/{name}.lean"
    path = root / relative
    if path.is_file():
        data = path.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{REGISTRY_COMMIT}/{relative}"
        with urlopen(url, timeout=40) as response:
            data = response.read()
    header = f"blob {len(data)}\0".encode()
    if sha1(header + data).hexdigest() != PROJECT_FILES[folder, name]:
        raise ValueError(f"Unexpected registered Git blob for {relative}")
    return data.decode()


def declaration(source, name):
    """Copy the entire declaration up to the next blank line in these sources."""
    start = source.index("\ndef " + name + " ") + 1
    return source[start:source.index("\n\n", start)]


def joined_proof(registry):
    """Recompile the two accepted upstream proofs with their original theorem bodies.

    Both files carry versions of Stoll's library. The Mordell–Weil file supplies
    their shared Selmer declarations. PointVariableChange already supplies its
    M4 coordinate changes. Lean checks every retained declaration and use.
    """
    mw = registry_source(registry, "proofs", RAT + "R1.H1")
    sha = registry_source(registry, "proofs", RAT + "R1.H2.R1.H1")
    mw = mw[mw.index("\n") + 1:mw.index("\nsection M4\n")] + "\n" + mw[mw.index("\nend M4\n") + len("\nend M4\n"):]
    sha = sha[sha.index("/- ===== glue (written for this file) ===== -/"):]
    mw = mw.replace("theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H1",
                    "theorem BSDReplay.acceptedMW : BSDSeventeen.Descent.MordellWeilInput")
    sha = sha.replace("theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H1",
                      "theorem BSDReplay.acceptedSha : BSDSeventeen.Descent.ShaInput")
    return MERGED_IMPORTS + "\nimport research.bsd.ConductorSeventeenFiniteness\n" + mw + "\n" + sha + """
namespace BSDSeventeen.Descent
theorem rational_unconditional (i j : Class.Label) (L : ℂ → ℂ) (a : ℕ) :
    BSDEllipticTransport.curveWitness (Class.curve ℚ i) L a ↔
      BSDEllipticTransport.curveWitness (Class.curve ℚ j) L a :=
  rational_from_project BSDReplay.acceptedMW BSDReplay.acceptedSha i j L a

theorem dyadic_bound_unconditional (i j : Class.Label) (n : ℕ) :
    dyadic i n ∣ dyadic j n * dyadic i 2 :=
  dyadic_divisibility BSDReplay.acceptedMW BSDReplay.acceptedSha i j n

theorem dyadic_growth_unconditional :
    ∃ a N : ℕ, ∀ (i : Class.Label) (n : ℕ), N ≤ n →
      dyadic i n ≠ 0 ∧ dyadic i (n+1) = 2^a*dyadic i n :=
  dyadic_growth BSDReplay.acceptedMW BSDReplay.acceptedSha
end BSDSeventeen.Descent
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--dependency-path", type=Path, action="append", default=[])
    parser.add_argument("--replay-merged", action="store_true")
    parser.add_argument("--registry", type=Path, help="Local checkout containing the pinned upstream sources")
    args = parser.parse_args()
    project = args.formal_conjectures.resolve()
    repo = Path(__file__).resolve().parents[2]
    registry = (args.registry or repo).resolve()
    existing = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    meromorphic = declaration((project / "FormalConjectures/Wikipedia/HasseWeil.lean").read_text(), "HasMeromorphicContinuation")
    weak = declaration((project / "FormalConjectures/Millennium/BSD.lean").read_text(), "WeakBSD")
    descent = declaration(registry_source(registry, "reductions", RAT + "R1"), "H3")
    upper = declaration(registry_source(registry, "reductions", UPPER), "H3")
    mw_input = declaration(registry_source(registry, "reductions", RAT + "R1"), "H1")
    sha_input = declaration(registry_source(registry, "reductions", RAT + "R1.H2.R1"), "H1")
    with tempfile.TemporaryDirectory() as tempdir:
        output = Path(tempdir)
        library = output / "research/bsd"
        library.mkdir(parents=True)
        search = [str(output), *(str(p.resolve()) for p in args.dependency_path), existing]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(search)}
        audits = []
        for module, (namespace, names) in MODULES.items():
            src = repo / "research/bsd" / (module + ".lean")
            subprocess.run(["lean", "-j1", "-R", str(repo), "-o", str(library / (module + ".olean")), str(src)],
                           cwd=project, env=env, check=True)
            audits.extend(namespace + "." + name for name in names)
        target = f"""import research.bsd.EulerFactors
import research.bsd.ConductorSeventeenFiniteness
import research.bsd.TwoIsogenyDescentImage
namespace HasseWeil
variable {{K : Type*}} [Field K] [NumberField K]
{meromorphic}
end HasseWeil
namespace ProjectReplay
{descent}
theorem descent_guard : H3 ↔ ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L a, BSDEllipticTransport.curveWitness E L a := Iff.rfl
end ProjectReplay
namespace ProjectUpper
{upper}
theorem upper_guard : H3 ↔ ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), BSDSeventeen.Class.upperFor E L := Iff.rfl
end ProjectUpper
namespace ProjectMW
{mw_input}
theorem guard_target : H1 ↔ BSDSeventeen.Descent.MordellWeilInput := Iff.rfl
end ProjectMW
namespace ProjectSha
{sha_input}
theorem guard_target : H1 ↔ BSDSeventeen.Descent.ShaInput := Iff.rfl
end ProjectSha
namespace WeierstrassCurve.Affine.NumberField
open HasseWeil
variable {{K : Type*}} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)
{weak}
theorem weak_guard : WeakBSD E ↔ BSDRationalDescent.weakFor E := Iff.rfl
end WeierstrassCurve.Affine.NumberField
"""
        audits.extend(["BSDSeventeen.Class.charts", "BSDTwoIsogeny.Maps.Arrow.pointDual", "BSDTwoIsogeny.Maps.Arrow.rank_eq",
                       "ProjectUpper.upper_guard", "ProjectReplay.descent_guard", "WeierstrassCurve.Affine.NumberField.weak_guard"])
        audits.extend(["BSDSeventeen.Class.from_hub", "ProjectMW.guard_target", "ProjectSha.guard_target"])
        if args.replay_merged:
            (output / "Joined.lean").write_text(joined_proof(registry))
            subprocess.run(["lean", "-j1", "-R", str(output), "-o", str(output / "Joined.olean"),
                            str(output / "Joined.lean")], cwd=project, env=env, check=True)
            target = "import Joined\n" + target
            audits.extend(["BSDReplay.acceptedMW", "BSDReplay.acceptedSha", "BSDSeventeen.Descent.rational_unconditional",
                           "BSDSeventeen.Descent.dyadic_bound_unconditional", "BSDSeventeen.Descent.dyadic_growth_unconditional"])
        guard = output / "Guard.lean"
        guard.write_text(target + "\n".join("#print axioms " + name for name in audits) + "\n")
        checked = subprocess.run(["lean", "-j1", "-R", str(output), str(guard)], cwd=project,
                                 env=env, stdout=subprocess.PIPE, text=True)
        print(checked.stdout, end="")
        checked.check_returncode()
        for name in audits:
            match = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$",
                              checked.stdout, re.MULTILINE)
            if match and set(filter(None, match[1].split(", "))) <= ALLOWED:
                continue
            if f"'{name}' does not depend on any axioms" in checked.stdout:
                continue
            raise SystemExit(f"Missing or unapproved axiom report for {name}")
        print(f"{len(MODULES)} files, {len(audits)} clean audits, all five target definitions matched.")


if __name__ == "__main__":
    main()
