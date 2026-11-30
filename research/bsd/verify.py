"""Recheck the research files and two exact project targets with pinned Lean.

Run python3 research/bsd/verify.py /path/to/formal-conjectures after building
the imports in that checkout. An additional directory containing compiled
pinned dependencies may be supplied with --dependency-path.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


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
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declaration(path, name):
    """Copy the entire declaration up to the next blank line in these sources."""
    source = path.read_text()
    start = source.index("\ndef " + name + " ") + 1
    return source[start:source.index("\n\n", start)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--dependency-path", type=Path, action="append", default=[])
    args = parser.parse_args()
    project = args.formal_conjectures.resolve()
    repo = Path(__file__).resolve().parents[2]
    existing = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    meromorphic = declaration(project / "FormalConjectures/Wikipedia/HasseWeil.lean", "HasMeromorphicContinuation")
    weak = declaration(project / "FormalConjectures/Millennium/BSD.lean", "WeakBSD")
    descent = declaration(repo / "reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.lean", "H3")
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
import research.bsd.ConductorSeventeen
namespace HasseWeil
variable {{K : Type*}} [Field K] [NumberField K]
{meromorphic}
end HasseWeil
namespace ProjectReplay
{descent}
theorem descent_guard : H3 ↔ ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L a, BSDEllipticTransport.curveWitness E L a := Iff.rfl
end ProjectReplay
namespace WeierstrassCurve.Affine.NumberField
open HasseWeil
variable {{K : Type*}} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)
{weak}
theorem weak_guard : WeakBSD E ↔ BSDRationalDescent.weakFor E := Iff.rfl
end WeierstrassCurve.Affine.NumberField
"""
        audits.extend(["ProjectReplay.descent_guard", "WeierstrassCurve.Affine.NumberField.weak_guard"])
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
        print(f"{len(MODULES)} files, {len(audits)} clean audits, both target definitions matched.")


if __name__ == "__main__":
    main()
