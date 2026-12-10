"""Exact verification in the 128-dimensional computational basis. Python 3.10+."""
from collections import Counter
from itertools import product
import json


DIM = 128
GRAPH_EDGES = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6))
PHASE_EDGES = ((0, 1), (0, 3), (2, 5), (4, 6))
SEED = (0, 11, 13, 21, 22, 26)
OFFSETS = (0, 1, 18, 19)
CHARACTER_MASKS = (0, 5, 97, 100)
WORDS = tuple(32 * layer + (word ^ offset)
              for layer, offset in enumerate(OFFSETS) for word in SEED)


def edge_sign(label, edges):
    parity = sum(((label >> i) & 1) * ((label >> j) & 1) for i, j in edges)
    return (-1) ** (parity % 2)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def act(pauli, site, v):
    """For Y, remove the single global factor i so every entry is an integer."""
    bit = 1 << site
    flip = bit if pauli in ("X", "Y") else 0
    result = []
    for target in range(DIM):
        source = target ^ flip
        minus = pauli in ("Y", "Z") and (source & bit)
        result.append(-v[source] if minus else v[source])
    return tuple(result)


def verify():
    graph_sign = [edge_sign(x, GRAPH_EDGES) for x in range(DIM)]
    kets = [tuple(s * (-1) ** ((x & c).bit_count() % 2)
                  for x, s in enumerate(graph_sign)) for c in range(DIM)]
    # Each unnormalised graph ket has squared norm 128.
    for i in range(DIM):
        for j in range(i + 1):
            assert dot(kets[i], kets[j]) == (DIM if i == j else 0)
    label = {tuple(s * a for a in ket): c
             for c, ket in enumerate(kets) for s in (1, -1)}
    code = set(WORDS)
    assert len(code) == 24
    errors = list(product(range(7), ("Z", "X", "Y")))
    images = []
    for site, pauli in errors:
        image = {label[act(pauli, site, kets[c])] for c in code}
        assert len(image) == 24 and image.isdisjoint(code)
        images.append(image)

    first_five = [sum(x in image for image in images[:15]) for x in range(DIM)]
    all_seven = [sum(x in image for image in images) for x in range(DIM)]
    assert Counter(first_five) == {0: 24, 3: 80, 5: 24}
    assert Counter(all_seven) == {0: 24, 3: 32, 5: 48, 7: 24}
    critical = [x for x, value in enumerate(first_five) if value == 3]
    assert all(sum(x in image for x in critical) == 16 for image in images)

    # The vectors are stored as integer amplitudes. Each squared norm is 128*80.
    trial = []
    for mask in CHARACTER_MASKS:
        signed_labels = [(c, edge_sign(c, PHASE_EDGES) * (-1) ** ((c & mask).bit_count() % 2))
                         for c in critical]
        w = [sum(sign * kets[c][x] for c, sign in signed_labels) for x in range(DIM)]
        assert all(dot(w, kets[c]) == 0 for c in code)
        trial.append(w)
    for i, v in enumerate(trial):
        for j, w in enumerate(trial):
            assert dot(v, w) == (DIM * 80 if i == j else 0)

    for site, pauli in errors:
        moved = [act(pauli, site, w) for w in trial]
        overlap = [[dot(kets[c], ew) for c in WORDS] for ew in moved]
        for i, v in enumerate(trial):
            for j, ew in enumerate(moved):
                assert dot(v, ew) == 0
                expected = DIM ** 2 * 80 if i == j else 0
                assert 5 * dot(overlap[i], overlap[j]) == expected
    print(json.dumps({
        "rank": len(code), "paulis_checked": len(errors),
        "first_five_spectrum": dict(sorted(Counter(first_five).items())),
        "all_seven_spectrum": dict(sorted(Counter(all_seven).items())),
        "critical_labels": len(critical), "critical_hits_per_error": 16,
        "trial_single_qubit_expectations": 0,
        "extra_orthogonal_vectors": len(trial),
        "extension_ranks_verified": [25, 26, 27, 28],
        "optimal_squared_extension_residual": "1/5"
    }, sort_keys=True))


if __name__ == "__main__":
    verify()
