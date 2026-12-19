"""Exact perturbation checks in both residue fields of the exceptional E8 matrix."""

from functools import lru_cache
from flint import fmpq_poly as Q
from .certify import G, X


def inv(a, modulus):
    g, b, _ = a.xgcd(modulus)
    if g != 1:
        raise ZeroDivisionError("invalid pivot")
    return b % modulus


def coordinates(real):
    t = Q([0, 1])
    if not real:
        return (
            t * t + 23,
            [
                (5 + t) / 6,
                (1 - t) / 6,
                -(1 + t) / 8,
                (-1 + 5 * t) / 32,
                (19 - 5 * t) / 52,
                Q([1]) / 2,
                Q([-1]),
                (4 + t) / 13,
            ],
        )
    base = [Q([]), Q([1])]
    for _ in range(2, 13):
        base.append(t * base[-1] - base[-2])
    m = base[12] - base[11]
    x = []
    for row in X.tolist():
        p = Q([1])
        for u, k in zip(base[2:], row):
            if k:
                p = p * (u if k > 0 else inv(u, m)) ** abs(int(k)) % m
        x.append(p)
    return m, x


def data(real=True):
    m, x = coordinates(real)
    D = [v * inv(1 - v, m) % m for v in x]
    r = len(D)
    a = [
        [Q([int(G[i, j])]) + (D[i] if i == j else 0) for j in range(r)]
        + [Q([int(i == j)]) for j in range(r)]
        for i in range(r)
    ]
    for i in range(r):
        factor = inv(a[i][i], m)
        a[i] = [t * factor % m for t in a[i]]
        for j in range(r):
            if j != i:
                a[j] = [(s - a[j][i] * t) % m for s, t in zip(a[j], a[i])]
    K = [row[r:] for row in a]
    v = [(-z + z * (1 + z) * K[i][i]) / 2 % m for i, z in enumerate(D)]
    b = [-sum(c * h for c, h in zip(row, v)) % m for row in K]
    return m, D, K, b


def rationality(real=True, field=0):
    m, D, K, b = data(real)
    r = len(D)
    names = ",".join(f"x{i}" for i in range(r))
    terms = [(b[i], f"x{i}") for i in range(r)]
    terms += [
        (K[i][j] / (1 + int(i == j)), f"x{i}*x{j}")
        for i in range(r)
        for j in range(i, r)
    ]
    rows = [
        "+".join(f"({c[d]})*{mon}" for c, mon in terms if c[d])
        for d in range(1, m.degree())
    ]
    return f"ring R={field},({names}),dp;\nideal I=" + ",\n".join(rows) + ";\n"


def wick(real=True, B=(0,) * 8):
    m, D, K, _ = data(real)
    one = Q([1])
    # Coefficients in the exponent of the Gaussian expectation at orders
    # sqrt(t) through t^2. Each index tuple represents a monomial.
    vertices = [[], [], [], [], []]
    for i, d in enumerate(D):
        a = d * (1 + d) % m
        b = a * (1 + 2 * d) % m
        c = a * (1 + 6 * a) % m
        e = b * (1 + 12 * a) % m
        for j, row in enumerate(
            [
                [],
                [-d / 2 - B[i], a / 6],
                [-(1 + 2 * d) / 24, a / 4, -b / 24],
                [a / 12, -b / 12, c / 120],
                [Q([]), -b / 24, c / 48, -e / 720],
            ]
        ):
            for k, coeff in enumerate(row):
                if coeff:
                    vertices[j].append(((i,) * (j % 2 + 2 * k), coeff))

    @lru_cache(None)
    def moment(word):
        if not word:
            return one
        return (
            sum(
                K[word[0]][word[k]] * moment(word[1:k] + word[k + 1 :])
                for k in range(1, len(word))
            )
            % m
        )

    def average(*parts):
        terms = {(): one}
        for part in parts:
            nxt = {}
            for a, c in terms.items():
                for v, p in vertices[part]:
                    key = tuple(sorted(a + v))
                    nxt[key] = nxt.get(key, 0) + c * p
            terms = {k: v % m for k, v in nxt.items()}
        return sum(c * moment(w) for w, c in terms.items()) % m

    first = average(2) + average(1, 1) / 2
    second = (
        average(4)
        + average(1, 3)
        + average(2, 2) / 2
        + average(1, 1, 2) / 2
        + average(1, 1, 1, 1) / 24
        - first * first / 2
    ) % m
    moment.cache_clear()
    return first, second


def candidates():
    for j, numerator in enumerate((-55, 53, 149, 245, 293)):
        t, s, v, w = [int(j >= i) for i in range(1, 5)]
        yield (2 * s, t + v, v, s, t, -v, w, -t), numerator


def hilbert():
    """Characteristic-zero upper bound by homogeneous rank in one good prime."""
    from subprocess import run

    source = rationality(field=32003)
    source += """
ring S=32003,(x0,x1,x2,x3,x4,x5,x6,x7,z),dp;
ideal h=homog(imap(R,I),z);
ideal g=std(h);
size(kbase(g,6));
quit;
"""
    proc = run(
        ["Singular", "-q"],
        input=source,
        text=True,
        capture_output=True,
        check=True,
        timeout=15,
    )
    if proc.stdout.strip() != "5":
        raise ArithmeticError(proc.stdout + proc.stderr)
    return 5


def verify_values():
    from itertools import combinations

    m, D, K, b = data()
    shifts = list(candidates())
    assert len(set(v for v, _ in shifts)) == 5
    for B, n in shifts:
        delta = sum(
            b[i] * x + sum(a * x * y for a, y in zip(K[i], B)) / 2
            for i, x in enumerate(B)
        )
        assert delta * 276 == n + 55
        for real in (True, False):
            first, second = wick(real, B)
            assert first * 276 == n and second == 0
    for size in range(1, 6):
        for subset in combinations(shifts, size):
            assert sum(n for _, n in subset) % 46 != 0
    return 5


def verify():
    assert verify_values() == hilbert()
    return 5


if __name__ == "__main__":
    print("Shift upper bound and exact count", verify())


def direct_rank():
    """Independent dense Macaulay certificate over the prime field using FLINT."""
    from itertools import combinations_with_replacement as multisets
    from flint import nmod_mat

    m, _, K, b = data()
    prime = 32003
    terms = [(b[i], (i, 8)) for i in range(8)]
    terms += [
        (K[i][j] / (1 + int(i == j)), (i, j)) for i in range(8) for j in range(i, 8)
    ]
    columns = {key: i for i, key in enumerate(multisets(range(9), 6))}
    rows = list(multisets(range(9), 4))
    a = nmod_mat(len(rows) * (m.degree() - 1), len(columns), prime)
    for d in range(1, m.degree()):
        for p, pair in terms:
            v = int(p[d].numerator) * pow(int(p[d].denominator), -1, prime) % prime
            if v:
                for row, key in enumerate(rows):
                    a[(d - 1) * len(rows) + row, columns[tuple(sorted(key + pair))]] = v
    return a.rank()
