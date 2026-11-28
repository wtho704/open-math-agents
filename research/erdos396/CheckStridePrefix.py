"""Check one old-stride period of the new width-eighteen progression.

Run with Python 3 and SymPy. SymPy supplies factorization hints. The checks
of primality and of both valuations below use exact integer arithmetic.
The optimality proof for the stride is in UniformPolynomialIntervals.lean.
"""

from functools import cache
from hashlib import sha256
from math import factorial, gcd, prod

from sympy import factorint


STRIDE = 7_599_692_616_516_000
WIDTH = 18
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17)


@cache
def certify_prime(p):
    """Lucas primality criterion, descending through the factors of p-1."""
    if p == 2:
        return
    if p < 3 or p % 2 == 0:
        raise ValueError(f"Invalid prime candidate {p}")
    factors = {int(q): int(e) for q, e in factorint(p - 1).items()}
    if any(q < 2 or e < 1 for q, e in factors.items()):
        raise ValueError(f"Invalid factorization of {p - 1}")
    if prod(q**e for q, e in factors.items()) != p - 1:
        raise ValueError(f"Incomplete factorization of {p - 1}")
    for q in factors:
        certify_prime(q)
    for a in range(2, p):
        if pow(a, p - 1, p) == 1 and all(
            gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q in factors
        ):
            return
    raise ValueError(f"Lucas primality test failed for {p}")


def factorial_order(n, p):
    value = 0
    while n:
        n //= p
        value += n
    return value


def doubling_carries(n, p):
    count = carry = 0
    while n:
        n, digit = divmod(n, p)
        carry = int(2 * digit + carry >= p)
        count += carry
    return count


def window_order(n, p):
    value = 0
    for offset in range(WIDTH):
        term = n - offset
        while term % p == 0:
            term //= p
            value += 1
    return value


def obstruction(t):
    """Return (offset, prime, window valuation, binomial valuation)."""
    n = STRIDE * t - 1
    if n < WIDTH:
        raise ValueError("The endpoint is below the window width")
    for p in SMALL_PRIMES:
        if doubling_carries(n, p) < window_order(n, p):
            raise ArithmeticError(f"Small-prime certificate failed at {t}, {p}")
    for offset in range(WIDTH):
        for candidate in sorted(factorint(n - offset), reverse=True):
            p = int(candidate)
            if p <= WIDTH:
                continue
            demand = window_order(n, p)
            supply = doubling_carries(n, p)
            if supply >= demand:
                continue
            certify_prime(p)
            if (n - offset) % p:
                raise ArithmeticError("The proposed divisor misses the offset")
            if demand != factorial_order(n, p) - factorial_order(n - WIDTH, p):
                raise ArithmeticError("The window valuations disagree")
            if supply != factorial_order(2 * n, p) - 2 * factorial_order(n, p):
                raise ArithmeticError("The binomial valuations disagree")
            return offset, p, demand, supply
    raise ArithmeticError(f"No certified deficient prime found for multiplier {t}")


def main():
    if STRIDE * 2048 != 2431 * factorial(WIDTH):
        raise ArithmeticError("The stride ratio is incorrect")
    digest = sha256()
    for t in range(1, 2049):
        row = (t, *obstruction(t))
        digest.update(("\t".join(map(str, row)) + "\n").encode("ascii"))
    print("Certified a deficient prime above eighteen at all 2048 endpoints.")
    print(f"SHA-256 of the tab-separated witness rows: {digest.hexdigest()}")


if __name__ == "__main__":
    main()

