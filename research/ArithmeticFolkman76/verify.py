"""Rebuild the progressions and the sharp two-color coefficient with the pinned Lean kernel.

Run under `lake env python /path/to/verify.py previous_checkout output_folder` in
formal-conjectures. The previous checkout must have the signed Folkman modules
from commit 13e3ead1536be6b85ac778de1701b9c493221fd9 or this branch.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tarfile


def main() -> None:
    sources = Path(__file__).resolve().parent
    previous = Path(sys.argv[1]).resolve()
    output = Path(sys.argv[2]).resolve()
    output.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((sources / 'modules.json').read_text())
    with tarfile.open(sources / 'finite-certificates.tar.xz') as tar:
        for name, digest in manifest['stages']:
            if not name.isidentifier():
                raise ValueError(f'Invalid module name {name!r}')
            filename = name + '.lean'
            if (sources / filename).is_file():
                data = (sources / filename).read_bytes()
            else:
                member = tar.getmember(filename)
                if not member.isfile():
                    raise ValueError(filename)
                with tar.extractfile(member) as handle:
                    data = handle.read()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f'Source hash mismatch for {name}')
            (output / filename).write_bytes(data)
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join([str(output), str(previous), env.get('LEAN_PATH', '')])
    def compile_module(name: str, source: Path, target: Path, root: Path) -> None:
        print(f'Checking {name}', flush=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(['lean', '-R', str(root), '-o', str(target), str(source)],
                                cwd=output, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end='')
        if result.returncode or 'sorryAx' in result.stdout:
            raise RuntimeError(name)

    rebuilt = set()

    def rebuild_previous(name: str) -> None:
        if name in rebuilt:
            return
        relative = Path(*name.split('.'))
        source = previous / relative.with_suffix('.lean')
        for child in re.findall(r'^import (research\.[\w.]+)\s*$', source.read_text(), re.M):
            rebuild_previous(child)
        compile_module(name, source, output / relative.with_suffix('.olean'), previous)
        rebuilt.add(name)

    for name in ['research.ArithmeticFolkmanResolution', 'research.ArithmeticFolkmanBudget']:
        rebuild_previous(name)
    for name, _ in manifest['stages']:
        compile_module(name, output / (name+'.lean'), output / (name+'.olean'), output)
    print('The kernel accepted all stages. The axiom reports above include the interval and sharp-price endpoints.')


if __name__ == '__main__':
    main()
