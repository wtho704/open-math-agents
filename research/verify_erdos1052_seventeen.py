"""Reassemble the signed Lean stages and check them with the pinned project toolchain."""
import argparse
import hashlib
import json
import os
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import subprocess

ARCHIVE = Path(__file__).with_name("Erdos1052SeventeenClassification.lean")
MARKER = "-- @seventeen-stage "


def extract(source, destination):
    parts = source.split("\n" + MARKER)[1:]
    if not parts:
        raise ValueError("No stages in the source archive")
    stages = {}
    for part in parts:
        line, body = part.split("\n", 1)
        metadata = json.loads(line)
        name, imports = metadata["module"], metadata["imports"]
        if not name.isidentifier() or name in stages:
            raise ValueError(f"Invalid module name {name}")
        code = metadata["header"] + body
        if hashlib.sha256(code.encode()).hexdigest() != metadata["sha256"]:
            raise ValueError(f"Source hash mismatch in {name}")
        (destination / f"{name}.lean").write_text(code)
        stages[name] = imports
    return stages


def verify(stages, destination, checkout, jobs):
    env = os.environ.copy()
    library = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=checkout, text=True).strip()
    env.update(LEAN_PATH=str(destination) + os.pathsep + library, LEAN_NUM_THREADS="1", LEAN_IMPORT_WORKERS="2")
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=checkout, text=True).strip()

    def check(name):
        source = destination / f"{name}.lean"
        log = destination / f"{name}.log"
        with log.open("w") as output:
            subprocess.run([lean, "-j1", "-R", str(destination), "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=checkout, env=env, stdout=output, stderr=subprocess.STDOUT, check=True)
        return name

    pending = {n: set(imps) & stages.keys() for n, imps in stages.items()}
    done, active = set(), {}
    with ThreadPoolExecutor(jobs) as workers:
        while pending or active:
            for name in list(pending):
                if pending[name] <= done:
                    active[workers.submit(check, name)] = name
                    del pending[name]
            if not active:
                raise ValueError("Cyclic imports")
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in completed:
                done.add(task.result())
                del active[task]
    for name in ("Classified", "ReviewedClass", "MaximumResult", "UnboundedApprox"):
        if name not in stages:
            continue
        print((destination / f"{name}.log").read_text(), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="directory for source, object and audit files")
    parser.add_argument("--checkout", type=Path, help="pinned formal-conjectures checkout with both imported reductions built")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    destination = args.output.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    stages = extract(ARCHIVE.read_text(), destination)
    extension = ARCHIVE.with_name("Erdos1052SeventeenMaximum.lean")
    if extension.exists():
        more = extract(extension.read_text(), destination)
        if stages.keys() & more.keys():
            raise ValueError("Duplicate modules across source archives")
        stages.update(more)
    if args.checkout:
        if args.jobs < 1:
            parser.error("--jobs must be positive")
        verify(stages, destination, args.checkout.resolve(), args.jobs)
    else:
        print(f"Verified and extracted {len(stages)} Lean source modules.")
