"""Replay the accompanying Lean sources against the reviewed statement."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
sys.dont_write_bytecode = True
from square_certificates import write_stages
from corner_certificates import write_corner_stages

SOURCE = Path(__file__).resolve().parent
MODULES = (
    'GridProfile GridTrace GridCard GridBound GridExact GridRidge GridRect '
    'GridSpectrum GridBox GridEdge GridLayers GridThree GridPyramid GridCounts GridOscillation GridStability GridLiouville GridThreshold GridGraph GridBudget GridQuadratic GridFibonacci GridTwoRows GridStripSeries GridBoxes GridCensus GridGluing GridQuadrants GridCornerGrowth GridCornerBound GridBurning GridCornerChecks'
).split()

def main():
    project = Path(sys.argv[1]).resolve()
    path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                   text=True, cwd=project).strip().split(os.pathsep)
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix='a395110-replay-') as tmp:
        out = Path(tmp)
        env['LEAN_PATH'] = os.pathsep.join([str(out), *(str((project / p).resolve()) for p in path if p)])
        lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=project, text=True).strip()
        env.setdefault('LEAN_NUM_THREADS', '1')
        modules = list(MODULES)
        for name in MODULES:
            shutil.copyfile(SOURCE / (name + '.lean'), out / (name + '.lean'))
        if '--analytic-only' not in sys.argv[2:]:
            for h in (6, 7):
                modules.extend(write_stages(out, h))
            shutil.copyfile(SOURCE / 'GridSmallSquares.lean', out / 'GridSmallSquares.lean')
            modules.append('GridSmallSquares')
            modules.extend(write_corner_stages(out))
        for name in modules:
            run = subprocess.run([lean, '-R', str(out), '-o', name + '.olean', name + '.lean'],
                                 cwd=out, env=env, capture_output=True, text=True)
            log = run.stdout + run.stderr
            if run.returncode or 'sorryAx' in log or "uses 'sorry'" in log:
                raise RuntimeError(name + '\n' + log)
            print(name, flush=True)
            for line in log.splitlines():
                if 'depends on axioms' in line or 'does not depend on any axioms' in line:
                    print(line, flush=True)

if __name__ == '__main__':
    main()
