"""Recheck the five numerical bounds and the Erdős 1052 nonexistence theorem."""

import base64
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from urllib.error import URLError
from urllib.request import Request, urlopen


REPO = Path(__file__).resolve().parents[2]
RESEARCH = REPO / "research" / "erdos1052"
BASE = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1"
FOUR_WAY = BASE + ".H1.R1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@dataclass(frozen=True)
class Case:
    module: str
    theorem: str
    problem: str
    owner: str
    commit: str
    blob: str


CASES = (
    Case("SevenNoThirteen", "no13", BASE + ".H2", "Saevarl",
         "45f0d9b5afcb2441f318da642c3863b370e1d82e", "a3ccfe89ca073fe3d50c66290353b392196b5575"),
    Case("SevenNineteen", "has19", FOUR_WAY + ".H1", "kernl",
         "d45d5d889c0bd8890997ec76a0b149d9fbced5f6", "80cd649e99ca36c124769a9432234f25c10c9fe6"),
    Case("SevenFortySeven", "has47", FOUR_WAY + ".H2", "epowell40",
         "24fe6a25999f17f1e7b4fd39d03ad2622dd14ada", "1a26c8bf540c39f33f34e30be129f077a2e6473e"),
    Case("SevenOneOhThree", "has103", FOUR_WAY + ".H3", "epowell40",
         "ac48d2002dd6a0e74a0e9b01318c6dbaca194104", "2300557e8d3735337a8243227c60447ecadc7a86"),
    Case("SevenNeither", "neither", FOUR_WAY + ".H4", "epowell40",
         "81e5e9cac8ed1add8f8a793f448dda94c7d1b06f", "a9c3b1cfc6623c5076d76be1ccb13effa95ba78c"),
)


def blob_id(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def certificate_source(case: Case) -> str:
    path = Path("proofs") / f"{case.problem}.lean"
    local = REPO / path
    if local.is_file():
        data = local.read_bytes()
        if blob_id(data) == case.blob:
            return data.decode()
    url = f"https://raw.githubusercontent.com/{case.owner}/open-math-agents/{case.commit}/{path.as_posix()}"
    headers = {"User-Agent": "open-math-agents-lean-verifier"}
    try:
        with urlopen(Request(url, headers=headers), timeout=90) as response:
            data = response.read()
    except URLError:
        # Pull-request blobs remain addressable upstream if a contributor removes a fork.
        api = f"https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/{case.blob}"
        with urlopen(Request(api, headers=headers), timeout=90) as response:
            data = base64.b64decode(json.load(response)["content"])
    if blob_id(data) != case.blob:
        raise ValueError(f"Unexpected proof blob for {case.problem}")
    return data.decode()


def fixed_bound(case: Case, proof: str, reduction: str) -> str:
    """Expose the original proof following its literal choice of the witness 63."""
    step = case.problem.rsplit(".", 1)[1]
    match = re.search(r"(?ms)^def " + step + r" : Prop :=\n  ∃ A : ℕ, (.*?)(?=\n\n)", reduction)
    if not match or not match[1].endswith("≤ A"):
        raise ValueError(f"Could not identify the bound in {case.problem}")
    bound = match[1][:-1] + "63"
    pattern = (r"(?m)^(theorem (?:step_proof|finish)[^\n]*? : )(OMA\.R_\w+\.H[1-4]) := by\n"
               r"  refine ⟨63, fun ([^\n]*?) => \?_⟩")
    choices = list(re.finditer(pattern, proof))
    if len(choices) != 1:
        raise ValueError(f"Expected one explicit witness 63 in {case.problem}")
    choice = choices[0]
    expected_target = "OMA.R_" + re.sub(r"[^a-zA-Z0-9]", "_", case.problem.rsplit(".", 1)[0]) + "." + step
    if choice[2] != expected_target:
        raise ValueError(f"Mismatched target in {case.problem}")
    fixed = proof[:choice.start()] + choice[1] + bound + " := by\n  intro " + choice[3] + proof[choice.end():]
    old = "theorem OMA.solution : " + expected_target + " :="
    if fixed.count(old) != 1:
        raise ValueError(f"Could not locate the submitted theorem in {case.problem}")
    new = f"theorem OMA.Erdos1052SevenBounds.{case.theorem} : {bound} :="
    fixed = fixed.replace(old, new)
    if "Nat.ModEq.pow_totient" in fixed:
        fixed = fixed.replace("\n", "\nimport Mathlib.FieldTheory.Finite.Basic\n", 1)
    if "Finset.sum_div" in fixed:
        fixed = fixed.replace("\n", "\nimport Mathlib.Algebra.BigOperators.Field\n", 1)
    return fixed


def verify() -> None:
    fc = Path(os.environ.get("OMA_FC", REPO / ".oma" / "formal-conjectures")).resolve()
    if not (fc / "lean-toolchain").is_file():
        raise SystemExit("Point OMA_FC at the project's pinned formal-conjectures checkout.")
    global_sieve = (RESEARCH / "GlobalExponentWindows.lean").read_bytes()
    if blob_id(global_sieve) != "031946b2c05db29dd0a939b6aadca88225bf28c2":
        raise ValueError("The companion expects the signed GlobalExponentWindows.lean.")

    # The original problem and Mathlib can be prebuilt by the normal project setup.
    subprocess.run(["lake", "build", "FormalConjectures.ErdosProblems.«1052»"], cwd=fc, check=True)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc, text=True).strip()
    reductions = {
        "OMAReductions.R_" + re.sub(r"[^a-zA-Z0-9]", "_", path.stem): path
        for path in sorted((REPO / "reductions").glob("Erdos1052.*.lean"))
    }
    built = set()
    with TemporaryDirectory(prefix="erdos1052-seven-") as directory:
        stage = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + lake_path)

        def check(module: str, source: str) -> None:
            if module in built:
                return
            for name in re.findall(r"(?m)^import (OMAReductions\.[a-zA-Z0-9_]+)\s*$", source):
                if name not in built:
                    check(name, reductions[name].read_text())
            path = stage.joinpath(*module.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
            print("Checking", module, flush=True)
            cmd = ["lean", "-j1", "-R", str(stage), "-o", str(path.with_suffix(".olean")), str(path)]
            if module == "SevenResidueFour":
                result = subprocess.run(cmd, cwd=fc, env=env, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
                print(result.stdout, end="")
                result.check_returncode()
                for theorem in ("seven_residue_four_empty", "entire_step"):
                    name = "OMA.Erdos1052SevenAssembly." + theorem
                    report = re.search(re.escape(repr(name)) + r" depends on axioms: \[([^\]]*)\]", result.stdout)
                    if not report or {a.strip() for a in report[1].split(",")} - ALLOWED_AXIOMS:
                        raise ValueError(f"Unexpected kernel axiom report for {theorem}")
            else:
                subprocess.run(cmd, cwd=fc, env=env, check=True)
            built.add(module)

        check("GlobalExponentWindows", global_sieve.decode())
        for case in CASES:
            parent = case.problem.rsplit(".", 1)[0]
            reduction = (REPO / "reductions" / f"{parent}.lean").read_text()
            check(case.module, fixed_bound(case, certificate_source(case), reduction))
        final = (RESEARCH / "SevenResidueFour.lean").read_text()
        final += "\n#print axioms OMA.Erdos1052SevenAssembly.seven_residue_four_empty\n"
        final += "#print axioms OMA.Erdos1052SevenAssembly.entire_step\n"
        check("SevenResidueFour", final)


if __name__ == "__main__":
    verify()

