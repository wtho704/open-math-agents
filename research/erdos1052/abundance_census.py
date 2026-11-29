"""Exclude odd powerful cores of even unitary-perfect numbers by exhaustive search.

Run `python abundance_census.py --through 10000` for the census, or use
`--core 243 --period 4 --residue 0 --limit 100000` for one exponent class.
A row marked "open" exceeded its state limit and makes no exclusion claim.
The only third-party dependency is SymPy, used by enumerate_prime_tails.py
to propose integer factorizations checked by Lucas certificates.

Write n = 2^a c prod(S), with c the product of odd prime powers of exponent
at least two and S the distinct remaining odd primes. Put h = sigma*(c).
The exact balance is (2^a+1) h prod(p+1) = 2^(a+1) c prod(p). Thus the
exponent is determined by a finished support. After stripping powers of 2,
odd(h) gcd(2^r+1, 2^m-1) is an initial demand if a = r mod m. Pay demands
from c first. Each remaining prime occurrence must consume one fresh simple
prime, which in turn demands odd(p+1). A second unavailable copy is fatal.

After this closure the unseen primes T satisfy prod(odd(p+1)) | d prod(T)
with d the unspent supply. For their smallest prime p, odd(p+1) < p and
therefore divides d. The new supply is d p / odd(p+1). This enumerates
every true support as a single increasing path, without bounding its size.

If p >= N for every member of nonempty T, the largest prime in the whole
support divides h(2^a+1): it cannot divide any smaller odd prime plus one
or its own successor. This and the dyadic shift give a lower bound for a.
TailAbundance.lean bounds prod_T(1+1/p) by ((N+1)/(N-1))^Omega(d)
times prod((p+1)/(p-1)) over the Mersenne primes in T. Distinct Mersennes
rise by at least x -> 2x+1. Beyond H their product is at most (H+1)/(H-3)
by the same source's sparse-product lemma (from @adammcarter). Below H we
explicitly include every still-eligible Mersenne prime. All comparisons
are rational. Strict inequality against 2 cuts off all larger primes.

Every visited node has finite branching: as N doubles the tail bound tends
to one and the dyadic correction tends to one. Termination of the full tree
is certified by a completed traversal separately for each reported class.
"""
import argparse
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

from enumerate_prime_tails import certified_factors, certified_prime, divisors_with_unused, split


# A failing strong Fermat test certifies compositeness. Passing candidates
# are retained, so even a composite passing all bases cannot omit a genuine
# support. Every reported solution is independently checked with Lucas.
@lru_cache(maxsize=131072)
def possible_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n % q == 0:
            return n == q
    odd, exponent = split(n - 1)
    for base in (2, 3, 5, 7):
        x = pow(base, odd, n)
        if x in (1, n - 1):
            continue
        for _ in range(exponent - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def forced_support(factors, sigma, period, residue):
    supply = Counter(factors)
    common = gcd((1 << residue) + 1, (1 << period) - 1)
    demand = Counter(certified_factors(split(sigma)[0] * common))
    forced = set()
    while demand:
        p, required = demand.popitem()
        consumed = min(supply[p], required)
        required -= consumed
        supply[p] -= consumed
        if not required:
            continue
        if required > 1 or p in factors or p in forced:
            return None
        forced.add(p)
        demand.update(certified_factors(split(p + 1)[0]))
    return tuple(sorted(supply.elements())), tuple(sorted(forced))


def suffix_envelope(excluded, height):
    threshold = (1 << height) - 1
    candidates = [(1 << j) - 1 for j in range(2, height)]
    mersennes = [p for p in candidates if p not in excluded and certified_prime(p)]
    bounds = [Fraction(threshold + 1, threshold - 3)]
    for p in reversed(mersennes):
        bounds.append(bounds[-1] * Fraction(p + 1, p - 1))
    bounds.reverse()

    def bound(lower):
        if lower >= threshold:
            return (lower + 1, lower - 3)
        factor = bounds[bisect_left(mersennes, lower)]
        return (factor.numerator, factor.denominator)
    return bound


# Bounded caches only affect runtime. Entries carry the actual multiset of
# unused prime factors after paying a divisor out of the supply.
divisors = lru_cache(maxsize=512)(divisors_with_unused)


def census_class(core, period, residue, limit, height):
    if core <= 0 or core % 2 == 0 or not 0 <= residue < period or height < 3 or limit < 1:
        raise ValueError("require positive odd core, valid residue and positive state budget")
    factors = certified_factors(core)
    if any(e < 2 for e in factors.values()):
        raise ValueError("the odd core must be powerful")
    sigma = prod(1 + p ** e for p, e in factors.items())
    closure = forced_support(factors, sigma, period, residue)
    if closure is None:
        return True, 0, []
    unspent, forced = closure
    # For c = 5^4*11^2 and 4 | a, neither 5 nor 11 divides 2^a+1:
    # modulo 5 its value is 2, and -1 is a nonsquare modulo 11.
    # Since 2^a+1 = 2 mod 3, a prime q = 2 mod 3 divides it. Thus q is
    # simple, and q+1 consumes the single copy of 3 available in c prod(S).
    # Every simple p = 2 mod 3 therefore equals q. Its order ord_p(2)
    # divides 2a but not a, so 2^(v2(a)+1) divides p-1.
    forced_modulus = 1
    if core == 75625 and period % 4 == 0 and residue % 4 == 0:
        common = gcd(period, residue)
        forced_modulus = 2 * (common & -common)
    def seed_compatible(p):
        return p % 3 != 2 or (p - 1) % forced_modulus == 0
    if any(not seed_compatible(p) for p in forced):
        return True, 0, []
    excluded = set(forced) | set(factors)
    mersenne_bound = suffix_envelope(excluded, height)
    solutions = []
    visits = 0

    def ruled_out(N, count, shift, num, den):
        # If M >= N is the largest simple prime, N <= sigma*(2^a+1).
        # floor(log2(floor((N-1)/sigma))) is a conservative lower bound.
        lower = max(shift, ((N - 1) // sigma).bit_length() - 1)
        a = lower + (residue - lower) % period
        two = 1 << a
        mn, md = mersenne_bound(N)
        return (num * (two + 1) * (N + 1) ** count * mn
                < 2 * den * two * (N - 1) ** count * md)

    class StateLimit(Exception):
        pass

    def visit(chosen, free, shift, num, den):
        nonlocal visits
        if visits == limit:
            raise StateLimit
        visits += 1
        if num >= 2 * den:
            return
        a = shift - 1
        if a > 0 and a % period == residue and num * ((1 << a) + 1) == (den << (a + 1)):
            support = tuple(sorted(forced + chosen))
            if all(certified_prime(p) for p in support):
                n = (1 << a) * core * prod(support)
                exact = ((1 << a) + 1) * sigma * prod(p + 1 for p in support)
                if exact != 2 * n:
                    raise ArithmeticError("failed unitary-perfect identity")
                solutions.append(n)

        last = chosen[-1] if chosen else 2
        cutoff = max(5, last + 1)
        while not ruled_out(cutoff, len(free), shift, num, den):
            cutoff *= 2
        for odd, unused in divisors(free):
            p = 2 * odd - 1
            while p < cutoff:
                if p > last and p not in excluded and seed_compatible(p) and possible_prime(p):
                    visit(chosen + (p,), unused + (p,), shift + split(p + 1)[1],
                          num * (p + 1), den * p)
                p = 2 * p + 1

    shift = split(sigma)[1] + sum(split(p + 1)[1] for p in forced)
    try:
        visit((), unspent, shift, sigma * prod(p + 1 for p in forced), core * prod(forced))
    except StateLimit:
        return False, visits, sorted(solutions)
    return True, visits, sorted(solutions)


def odd_powerful_cores(bound):
    # Unique representation s^2 t^3, with t the product of primes having
    # odd exponent. A powerful number has all its odd exponents at least 3.
    cores = []
    t = 1
    while t ** 3 <= bound:
        if all(e == 1 for e in certified_factors(t).values()):
            cores.extend(s ** 2 * t ** 3 for s in range(1, isqrt(bound // (t ** 3)) + 1, 2))
        t += 2
    return sorted(cores)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Exhaustive fixed-core unitary-perfect search")
    targets = parser.add_mutually_exclusive_group(required=True)
    targets.add_argument("--core", type=int)
    targets.add_argument("--through", type=int)
    parser.add_argument("--period", type=int)
    parser.add_argument("--residue", type=int)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--height", type=int)
    parser.add_argument("--mixed-only", action="store_true", help="at least two repeated odd primes")
    args = parser.parse_args()
    cores = [args.core] if args.core is not None else odd_powerful_cores(args.through)
    for core in cores:
        factors = certified_factors(core)
        if args.mixed_only and len(factors) < 2:
            continue
        if any(e == 1 for e in factors.values()):
            if args.core is not None:
                parser.error("the specified core is not powerful")
            continue
        # Extra residue information accelerates a few particularly large trees.
        period = args.period or {25: 60, 243: 4, 625: 4, 2187: 4, 3025: 4,
                                 41503: 4, 54925: 4, 75625: 4, 180625: 4}.get(core, 1)
        residues = range(period) if args.residue is None else [args.residue]
        classes = [(period, r, 31) for r in residues]
        if core == 75625 and args.period is None and args.residue is None:
            # These residue classes partition all integer exponents modulo 256.
            classes = [(4, 1, 31), (4, 3, 31), (4, 2, 61),
                       (16, 4, 61), (16, 8, 61), (16, 12, 61)]
            classes.extend((2 ** (b + 1), 2 ** b, 61) for b in range(4, 8))
            classes.append((256, 0, 61))
        for period, residue, height in classes:
            limit = args.limit if args.limit is not None else (700000 if core == 75625 else 200000)
            complete, visits, answers = census_class(core, period, residue, limit, args.height or height)
            print(core, period, residue, "complete" if complete else "open",
                  visits, ",".join(map(str, answers)) or "-", flush=True)

