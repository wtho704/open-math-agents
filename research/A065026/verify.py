"""Check every source file and audit the named theorems with the project's pinned Lean."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys
sys.dont_write_bytecode = True
from certificates import write_certificates
from prefix_certificates import write_prefix

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(project, out):
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True)
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=project, text=True).strip()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(out), *(str((project / p).resolve())
                                       for p in search.strip().split(os.pathsep) if p)])
    env.setdefault("LEAN_NUM_THREADS", "1")
    names = (HERE / "modules.txt").read_text().split()
    generated = set()
    for arity in (4,5):
        if f"BarkerArity{arity}" in names:
            generated.update(write_certificates(out, arity))
    if "BarkerUnrestricted" in names:
        generated.update(write_prefix(out, 1024))
    for name in names:
        source = (HERE.parent.parent / "reductions" / "oeis-a065026.R1.lean"
                  if name == "BarkerReduction" else HERE / (name + ".lean"))
        if name not in generated:
            shutil.copyfile(source, out / (name + ".lean"))
        run = subprocess.run([lean, "-R", str(out), "-o", name + ".olean", name + ".lean"],
                             env=env, cwd=out, capture_output=True, text=True)
        log = run.stdout + run.stderr
        if run.returncode or "sorryAx" in log or "uses 'sorry'" in log:
            raise RuntimeError(name + "\n" + log)
        print(name, flush=True)
        for line in log.splitlines():
            if "depends on axioms:" in line:
                axioms = {v.strip() for v in line.split("[")[-1].rstrip("]").split(",")}
                if not axioms <= ALLOWED:
                    raise RuntimeError(line)
                print(line, flush=True)
            elif "does not depend on any axioms" in line:
                print(line, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="prepared formal-conjectures checkout with OMAStatements")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="barker-065026-") as folder:
        check(args.project.resolve(), Path(folder))
