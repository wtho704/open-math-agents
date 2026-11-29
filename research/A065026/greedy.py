"""Reproduce A065026 directly from the set of missing sums and exact subset products."""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path


def product_witness(target, terms):
    divisors = [v for v in reversed(terms) if v > 1 and target % v == 0]

    @lru_cache(None)
    def visit(remaining, start):
        if remaining == 1:
            return ()
        for j in range(start, len(divisors)):
            v = divisors[j]
            if remaining % v == 0:
                path = visit(remaining // v, j + 1)
                if path is not None:
                    return (v,) + path
        return None

    if target == 1:
        return (1,) if 1 in terms else None
    return visit(target, 0)


def advance(holes, total, term):
    lower = {x for x in holes if x < term}
    lower.update(x + term for x in holes if x + term > total or x + term in holes)
    lower.update(range(total + 1, term))
    return lower


def direct_count(length):
    published = [int(line.split()[1]) for line in
                 Path(__file__).with_name("published42.txt").read_text().splitlines()]
    terms = []
    covered_by_product = set()
    total = 0
    holes = set()
    for n in range(1, length + 1):
        for candidate in sorted(holes):
            if candidate in covered_by_product:
                continue
            if product_witness(candidate, terms) is None:
                break
            covered_by_product.add(candidate)
        else:
            candidate = total + 1
            while product_witness(candidate, terms) is not None:
                covered_by_product.add(candidate)
                candidate += 1
        if n <= len(published) and candidate != published[n-1]:
            raise AssertionError(f"OEIS table disagrees at {n}")
        if n > 17 and candidate != 2*terms[-2]+4*terms[-4]-2*terms[-6]:
            raise AssertionError(f"Barker recurrence fails at {n}")
        terms.append(candidate)
        holes = advance(holes, total, candidate)
        total += candidate
        if n <= 42 or n % 1000 == 0 or n == length:
            print(n, candidate.bit_length(), len(holes), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, nargs="?", default=1100)
    direct_count(parser.parse_args().length)
