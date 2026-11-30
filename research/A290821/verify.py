"""Replay both A290821 proofs under the project's pinned Lean installation."""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
STATEMENT = "statements/oeis-a290821.lean"
BASE = "proofs/oeis-a290821.lean"
EXPECTED = {
    STATEMENT: "e0b4b70cf3e9230ed28f0930e10786dda11ebc52",
    BASE: "d0b0e2b2b9cbe9d9766e634e274269b112291cb9",
}
NAMES = [
    "OMA.solution", "PadovanDissections.padovan_family",
    "PadovanDissections.strong_family", "PadovanDissections.exceeds_next_padovan",
    "PadovanDissections.nested_dissections", "PadovanDissections.base_comparison",
    "PadovanDissections.every_budget", "PadovanDissections.dominates_all_multiples",
    "PadovanDissections.primitive_size_profile",
]
RELEASE = "9097e2f90e66"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def capture(*args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()

def run(fc, scratch):
    assert capture("git","rev-parse","HEAD",cwd=fc).startswith(RELEASE)
    for name, sha in EXPECTED.items():
        assert capture("git","hash-object",name,cwd=REPO) == sha, name
    lean = capture("lake","env","which","lean",cwd=fc)
    paths = capture("lake","env","printenv","LEAN_PATH",cwd=fc).split(os.pathsep)
    paths = [str((fc / path).resolve()) for path in paths if path]
    env = {**os.environ, "LEAN_PATH":os.pathsep.join([str(scratch),*paths]), "LEAN_NUM_THREADS":"1"}
    (scratch/"OMAStatements").mkdir()
    shutil.copyfile(REPO/STATEMENT,scratch/"OMAStatements/S_oeis_a290821.lean")
    shutil.copyfile(REPO/BASE,scratch/"A290821Base.lean")
    shutil.copyfile(HERE/"Exponential.lean",scratch/"Exponential.lean")
    for mod in ["OMAStatements/S_oeis_a290821","A290821Base","Exponential"]:
        subprocess.run([lean,"-R",str(scratch),"-o",mod+".olean",mod+".lean"],cwd=scratch,env=env,check=True)
    # The axiom check also verifies each endpoint's declaration in the replayed imports.
    (scratch/"Audit.lean").write_text("import Exponential\n"+"\n".join("#print axioms "+n for n in NAMES)+"\n")
    log = capture(lean,"-R",str(scratch),"Audit.lean",cwd=scratch,env=env)
    print(log)
    for name in NAMES:
        row = next(line for line in log.splitlines() if "'"+name+"'" in line)
        if "does not depend on any axioms" not in row:
            assert "depends on axioms: [" in row, row
            assert set(row.split("[",1)[1].split("]",1)[0].split(", ")) <= ALLOWED, row

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures",type=Path)
    args=parser.parse_args()
    subprocess.run([sys.executable,str(HERE/"check_arithmetic.py")],check=True)
    with tempfile.TemporaryDirectory(prefix="a290821-") as temp:
        run(args.formal_conjectures.resolve(),Path(temp))
