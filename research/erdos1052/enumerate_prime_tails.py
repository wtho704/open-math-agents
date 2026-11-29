"""Enumerate the odd prime supports for a fixed odd core and prime cutoff.

Usage: python enumerate_prime_tails.py ODD_CORE CUTOFF

The generative characterization and termination proof are in
EnumeratePrimeTails.lean. Primality is certified recursively using Lucas's
criterion. SymPy supplies candidate factors and a fast preliminary primality
decision. Products, primality certificates, and nontrivial factors are
verified by integer arithmetic before a decision is used.

Reproducible runs (core, cutoff, support count, balanced numbers):
    (1,   31,    2091, 6, 60, 87360)
    (25,  31,  902196, none)
    (49,  31,   71829, none)
    (121, 31,   96457, none)
    (121,127,  583753, none)

The roots 25 and 121 are the repeated odd prime powers 5^2 and 11^2.
In particular an even unitary-perfect number with the latter fixed core
must contain a simple prime congruent to 31 modulo 32 larger than 127.
The core 49 already fails because 5^2 divides 1+49 but does not divide
49 times any squarefree odd support. It is included as a check.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import count
from math import gcd, prod
import sys

from sympy import factorint, isprime


@cache
def certified_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13):
        if n % p == 0:
            return n == p
    # Fermat witnesses establish compositeness on their own.
    for base in (2, 3, 5):
        if pow(base, n - 1, n) != 1:
            return False
    if not isprime(n):
        factors = factorint(n)
        if not any(1 < p < n and n % p == 0 for p in factors):
            raise ArithmeticError(f"missing composite witness for {n}")
        return False
    # For each prime power dividing n-1, a witness forces that prime power
    # to divide l-1 for every prime l dividing n. It follows that l = n.
    factors = certified_factors(n - 1)
    for q in factors:
        for base in count(2):
            if base == n:
                raise ArithmeticError(f"missing Lucas witness for {n}, {q}")
            if pow(base, n - 1, n) == 1 and gcd(pow(base, (n - 1) // q, n) - 1, n) == 1:
                break
    return True


@cache
def certified_factors(n):
    factors = {int(p): int(e) for p, e in factorint(n).items()}
    if (any(e <= 0 or not certified_prime(p) for p, e in factors.items())
            or prod(p ** e for p, e in factors.items()) != n):
        raise ArithmeticError(f"invalid factorization of {n}")
    return factors


def split(n):
    power = n & -n
    return n // power, power.bit_length() - 1


def divisors_with_unused(factors):
    # Repeated entries denote multiplicities. Every divisor occurs once.
    divs = [(1, ())]
    for p, e in Counter(factors).items():
        divs = [(d * p ** j, tail + (p,) * (e - j))
                for d, tail in divs for j in range(e + 1)]
    return divs


def enumerate_core(c, cutoff):
    if c <= 0 or c % 2 == 0 or cutoff < 0:
        raise ValueError("provide a positive odd core and a nonnegative cutoff")
    factors = certified_factors(c)
    sigma = prod(1 + p ** e for p, e in factors.items())
    odd_sigma, shift = split(sigma)
    special = defaultdict(list)
    for q in range(31, cutoff + 1, 32):
        if certified_prime(q):
            u, j = split(q + 1)
            special[u].append((q, j))
    visits, largest, solutions = 0, 0, []

    def visit(unspent, support, shift_sum):
        nonlocal visits, largest
        visits += 1
        last = support[-1] if support else 2
        largest = max(largest, support[-1] if support else 0)
        # Dividing the unitary-perfect balance equation into its odd and
        # dyadic parts gives the exponent and the following exact test.
        a = shift_sum - 1
        if a > 0 and prod(unspent) == odd_sigma * (2 ** a + 1) and all(c % p for p in support):
            lhs = (2 ** a + 1) * sigma * prod(p + 1 for p in support)
            rhs = 2 ** (a + 1) * c * prod(support)
            if lhs != rhs:
                raise ArithmeticError("balance identity failed")
            solutions.append((a, support))
        for u, unused in divisors_with_unused(unspent):
            choices = [(2 ** j * u - 1, j) for j in range(1, 5)]
            choices.extend(special.get(u, ()))
            for p, j in choices:
                if p > last and certified_prime(p):
                    visit(unused + (p,), support + (p,), shift_sum + j)

    initial = tuple(p for p, e in factors.items() for _ in range(e))
    visit(initial, (), shift)
    return visits, largest, sorted(solutions)


if __name__ == "__main__":
    core, cutoff = map(int, sys.argv[1:])
    states, maximum, solutions = enumerate_core(core, cutoff)
    print(f"core={core} cutoff={cutoff} supports={states} largest_prime={maximum}")
    print("balanced pairs", solutions)

