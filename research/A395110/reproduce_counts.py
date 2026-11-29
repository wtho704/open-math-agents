"""Reproduce the finite computer counts. Requires Python 3 and a C++17 compiler."""
from pathlib import Path
import argparse
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent


def width_cutoff(h):
    m = h//2
    c = m*(m+1)*(3*h+2-2*m)//6
    return 2*min(c,m*(h+1))+3


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("calculation", choices=["squares", "components", "fixed-points", "strips"])
    cli.add_argument("sides", nargs="+", type=int)
    args = cli.parse_args()
    if min(args.sides) < 1:
        cli.error("side lengths must be positive")
    if max(args.sides) > (16 if args.calculation=="strips" else 11):
        cli.error("this driver covers strip heights through 16 and square sides through 11")
    cpp = {"fixed-points": "fixed-point-count.cpp", "components": "component-count.cpp"}.get(args.calculation,"rect-count.cpp")
    sizes = [h*width_cutoff(h) if args.calculation=="strips" else h*h for h in args.sides]
    with tempfile.TemporaryDirectory(prefix="rectangular-census-") as temp:
        exe = Path(temp)/"count"
        subprocess.run(["c++","-O3","-std=c++17",f"-DGRID_MAX_CELLS={max(sizes)}",str(SOURCE/cpp),"-o",str(exe)],check=True)
        for h in args.sides:
            widths = range(h,width_cutoff(h)+1) if args.calculation=="strips" else [h]
            for w in widths:
                if args.calculation=="fixed-points":
                    cmd = [exe,h]
                elif args.calculation=="components":
                    cmd = [exe,h,3]
                else:
                    cmd = [exe,h,w,2 if args.calculation=="strips" else 3]
                out = subprocess.check_output(list(map(str,cmd)),text=True)
                if args.calculation=="strips":
                    tokens = out.split()
                    if int(tokens[tokens.index("count")+1]) != 2**(h//2):
                        raise RuntimeError(out)
                print(out.strip(),flush=True)


if __name__=="__main__":
    main()
