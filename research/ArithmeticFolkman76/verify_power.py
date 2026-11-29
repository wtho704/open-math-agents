"""Replay the polynomial lower bounds on the optimal Folkman coefficient."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import urllib.request

checkout = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(out), str(checkout), env.get("LEAN_PATH", "")])
ref = "a4bf254dab9dff0df7c12c679c141c0f80b424d4"
path = "research/erdos142/dyadic-candidates/cover-disproof/CoverDisproof.lean"
url = f"https://raw.githubusercontent.com/yhay81/open-math-agents/{ref}/{path}"
if len(sys.argv) > 3:
    data = Path(sys.argv[3]).read_bytes()
else:
    with urllib.request.urlopen(url, timeout=90) as response:
        data = response.read()
header = f"blob {len(data)}\0".encode()
if hashlib.sha1(header + data).hexdigest() != "1fafa9761caa8787e6993c07cb94d1a2fcb0f27f":
    raise ValueError("The sparse-seed source does not match its cited Git blob")
(out / "CoverDisproof.lean").write_bytes(data)

def check(name, source, target, root):
    target.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {name}", flush=True)
    result = subprocess.run(["lean", "-R", str(root), "-o", str(target), str(source)],
                            env=env, cwd=out, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    if result.returncode or "sorryAx" in result.stdout:
        raise RuntimeError(name)

seen = set()
def previous(name):
    if name in seen:
        return
    relative = Path(*name.split("."))
    source = checkout / relative.with_suffix(".lean")
    for dependency in re.findall(r"^import (research\.[\w.]+)\s*$", source.read_text(), re.M):
        previous(dependency)
    check(name, source, out / relative.with_suffix(".olean"), checkout)
    seen.add(name)

previous("research.ArithmeticFolkmanBudget")
for name in ["CoverDisproof", "FolkChargeGrowth", "FolkExponent", "FolkPowerCharge", "FolkDensePowers"]:
    source = out if name == "CoverDisproof" else here
    check(name, source / (name + ".lean"), out / (name + ".olean"), source)
