"""Check the two integer coordinate tables independently of the Lean proof."""
import json
import math
from fractions import Fraction
from pathlib import Path

def check_figure(side, tiles):
    """Slice between adjacent vertex abscissas and check both ends of each slice."""
    assert math.gcd(*(d for x, y, d in tiles)) == 1
    assert sum(d*d for x, y, d in tiles) == side*side
    cuts = {0, side}
    for x, y, d in tiles:
        assert d != 0
        for u, v in ((x, y), (x+d, y), (x, y+d)):
            assert min(u, v) >= 0 and u+v <= side
            cuts.add(u)
    cuts = sorted(cuts)
    for left, right in zip(cuts, cuts[1:]):
        mid = Fraction(left+right, 2)
        intervals = []
        for x, y, d in tiles:
            diag = (-1, x+y+d)
            horiz = (0, y)
            if d > 0 and x < mid < x+d:
                intervals.append((horiz, diag))
            if d < 0 and x+d < mid < x:
                intervals.append((diag, horiz))
        def value(line, z):
            return line[0]*z+line[1]
        intervals.sort(key=lambda interval: value(interval[0], mid))
        assert intervals and intervals[0][0] == (0, 0)
        assert intervals[-1][1] == (-1, side)
        assert all(a[1] == b[0] for a, b in zip(intervals, intervals[1:]))
        for lower, upper in intervals:
            assert value(lower, mid) < value(upper, mid)
            assert all(value(lower, z) <= value(upper, z) for z in (left, right))
    return len(cuts)-1

def main():
    figures = json.loads(Path(__file__).with_name("tiles.json").read_text())
    for fig in figures.values():
        side, tiles = fig["side"], fig["tiles"]
        strips = check_figure(side, tiles)
        print(f"side {side}, {len(tiles)} triangles, {strips} verified strips")
    small = figures["side39"]["tiles"]
    assert [0,0,11] in small and [20,0,19] in small
    a,b,h = 11,19,9
    sides = []
    for _ in range(9):
        sides.append(a+b+h)
        a,b,h = h,a+h,b
    assert sides == [39,48,67,87,115,154,202,269,356]
    big = figures["side24254"]["tiles"]
    assert len(big) == 36 and [0,0,7401] in big
    assert math.gcd(*(d for x,y,d in big if (x,y,d) != (0,0,7401))) == 1
    shell_sizes = [abs(d) for x,y,d in big if (x,y,d) != (0,0,7401)]
    assert min(shell_sizes) == 32 and max(shell_sizes) == 12298
    assert math.gcd(7401,24254) == 1
    assert 4**35 < 24254 * 3**35
    print("Padovan seed, shell gcd, and growth comparison verified")

if __name__ == "__main__":
    main()
