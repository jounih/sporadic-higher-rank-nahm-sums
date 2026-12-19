"""A self-contained exact elimination and a Rogers interval certificate.

Run with python3 -B -W error -m papers.nahm_e8.certify.
The finite denominator theorem used by the interval step is in README.md.
"""

from fractions import Fraction
from math import prod

import sympy as sp
from flint import arb, arb_mat, ctx


# Probe 1638, upper triangle unpacked row by row.
G = sp.Matrix(
    [
        [4, 1, 0, 2, 0, 0, 0, 0],
        [1, 2, 1, 0, 1, -1, 0, -1],
        [0, 1, 2, 0, 0, -1, 0, -1],
        [2, 0, 0, 2, -1, 0, 0, 0],
        [0, 1, 0, -1, 2, 0, 0, -1],
        [0, -1, -1, 0, 0, 2, -1, 0],
        [0, 0, 0, 0, 0, -1, 2, 0],
        [0, -1, -1, 0, -1, 0, 0, 2],
    ]
)

# Row i gives powers of sin(j*pi/23)/sin(pi/23), j=2,...,11.
X = sp.Matrix(
    [
        [0, -1, 1, 1, 0, 0, -1, 0, 0, 0],
        [0, 0, -1, -1, -1, 0, 1, 1, 0, 0],
        [-1, 0, 1, 0, 1, 0, -1, 0, 0, -1],
        [0, 2, -1, -1, 0, 0, 1, -1, 0, 0],
        [0, 1, 0, 0, 1, 0, -1, 0, 0, -1],
        [-1, -1, 0, 0, 0, 0, 0, 0, 1, -1],
        [0, -1, 0, 0, 0, 0, 0, 0, 1, -1],
        [0, 0, 0, -1, 1, 0, -1, 1, 0, -1],
    ]
)


def degree_eleven(g):
    return (
        g**11
        - 12 * g**10
        - 14 * g**9
        + 96 * g**8
        - 15 * g**7
        - 182 * g**6
        + 140 * g**5
        + 54 * g**4
        - 111 * g**3
        + 55 * g**2
        - 12 * g
        + 1
    )


def eliminate():
    """Cover all solutions in the torus, including all exceptional fibers."""
    g, h = sp.symbols("g h")
    f = g**2 / (1 - g)
    D = sp.cancel(f**2 / ((1 - f) * g))
    c = sp.cancel(f * h / (D + f * h))
    b = sp.cancel(D / c)
    e = sp.cancel(h**2 / (D * (1 - h)))
    a = sp.cancel((1 - b) * f * h / (b * D * e))
    d = sp.cancel(b * e**2 / (h * (1 - e)))
    p, q = 1 - a - a**4 * b * d**2, 1 - d - a**2 * d**2 / e
    P, Q = [sp.Poly(sp.cancel(x).as_numer_denom()[0], h, g) for x in (p, q)]
    J = sp.Poly(degree_eleven(g), g)
    assert J.is_irreducible
    R = P.resultant(Q)
    expected = (
        g**21
        * (g - 1) ** 29
        * (g + 1) ** 4
        * (2 * g - 1)
        * (g**2 + g - 1) ** 20
        * (g**2 + 2 * g - 1) ** 5
        * J.as_expr()
    )
    assert R.monic() == sp.Poly(expected, g).monic()

    def gcd_at(value):
        p0, q0 = [
            sp.Poly(row.as_expr().subs(g, value), h, extension=True) for row in (P, Q)
        ]
        return sp.gcd(p0, q0).monic().as_expr()

    u = sp.sqrt(2) - 1
    assert gcd_at(sp.Rational(1, 2)) == h
    assert gcd_at(u) == h - u
    assert sp.simplify(e.subs({g: u, h: u}) - 1) == 0
    assert gcd_at(-1) == ((h - 1) ** 2 * (13 * h**2 - 8 * h + 3) / 13).expand()
    return J.degree(), 2


def verify_complex():
    """Both signs of sqrt(-23) follow by conjugation."""
    w = sp.sqrt(-23)
    z = [
        (5 + w) / 6,
        (1 - w) / 6,
        -(1 + w) / 8,
        (-1 + 5 * w) / 32,
        (19 - 5 * w) / 52,
        sp.Rational(1, 2),
        sp.Integer(-1),
        (4 + w) / 13,
    ]
    assert all(x not in (0, 1) for x in z)
    for i, powers in enumerate(G.tolist()):
        assert sp.simplify(1 - z[i] - prod(x**k for x, k in zip(z, powers))) == 0
    assert z[0] + z[1] == 1
    for i, j in ((2, 7), (3, 4)):
        assert sp.simplify(z[j] * (z[i] - 1) - z[i]) == 0


def verify_cyclotomic(exponents=X):
    """Clear Laurent monomials and reduce all equations in Z[t]."""
    t = sp.Symbol("t")
    unit = sp.Poly(1, t)
    T = [sp.Poly(0, t), unit]
    for _ in range(2, 13):
        T.append(T[-1] * sp.Poly(t, t) - T[-2])
    M = T[12] - T[11]
    assert M.degree() == 11 and M.is_irreducible
    ratios = T[2:12]
    assert all(r.gcd(M) == unit for r in ratios)

    def monomial(row):
        value = unit
        for r, power in zip(ratios, row):
            if power:
                value = (value * r ** int(power)).rem(M)
        return value

    coordinates = [[1] + [0] * 10]
    for x, y in zip(exponents.tolist(), (G * exponents).tolist()):
        den = [-min(0, i, j) for i, j in zip(x, y)]
        lhs = monomial([i + k for i, k in zip(x, den)])
        rhs = monomial([j + k for j, k in zip(y, den)])
        assert lhs + rhs == monomial(den)
        reduced = (lhs * monomial(den).invert(M)).rem(M)
        coordinates.append([reduced.nth(i) for i in range(11)])
    assert sp.Matrix(coordinates)[:, :9].det() == 12079548

    row = exponents.tolist()[6]
    num = monomial([max(i, 0) for i in row])
    den = monomial([max(-i, 0) for i in row])
    g = sp.Symbol("g")
    coeffs = sp.Poly(degree_eleven(g), g).all_coeffs()
    assert (
        sum(int(c) * num ** (11 - i) * den**i for i, c in enumerate(coeffs))
        .rem(M)
        .is_zero
    )


def rogers(x):
    """CGZ Eq. (42), scaled by 6/pi^2, before reduction modulo 3."""
    if x < 0:
        return 1 - rogers(1 - x)
    if x > 1:
        return -rogers(1 / x)
    assert 0 < x < 1
    return 1 - 6 * (x.polylog(2) + x.log() * (1 - x).log() / 2) / arb.pi() ** 2


def conjugate(n):
    angle = n * arb.pi() / 23
    ratios = [(j * angle).sin() / angle.sin() for j in range(2, 12)]
    return [prod(r ** int(k) for r, k in zip(ratios, row)) for row in X.tolist()]


def log_minor(bits=128):
    with ctx.workprec(bits):
        assert all(0 < x < 1 for x in conjugate(1))
        rows = [[abs(x).log() for x in conjugate(n)] for n in range(1, 17, 2)]
        return arb_mat(rows).det()


def wedge_map(matrix):
    """Rows ordered by i < j in the basis z_i wedge z_j."""
    return sp.Matrix(
        [
            [matrix[i, j] * (int(i == k) - int(j == k)) for k in range(8)]
            for i in range(8)
            for j in range(i + 1, 8)
        ]
    )


def rogers_orbit(bits=128):
    """Isolate exact grid points for all real embeddings with Arb balls."""
    values = []
    with ctx.workprec(bits):
        for n in range(1, 23, 2):
            z = conjugate(n)
            integer = (138 * sum(rogers(x) for x in z)).unique_fmpz()
            assert integer is not None
            values.append(Fraction(int(integer), 138))
    return values


def certify():
    assert G.is_symmetric() and G.det() == 1
    assert all(G[:j, :j].det() > 0 for j in range(1, 9))
    assert all(k % 2 == 0 for k in [*G.diagonal(), *G.inv().diagonal()])
    counts = eliminate()
    verify_complex()
    verify_cyclotomic()
    assert -97 < log_minor() < -96
    for matrix in (G, G.inv()):
        assert wedge_map(matrix).nullspace() == [sp.ones(8, 1)]
    values = rogers_orbit()
    for n, value in zip(range(1, 23, 2), values):
        assert value.denominator == 23
        assert (value.numerator - 110 * n * n) % 23 == 0
        assert value.numerator % 3 == 2
    return counts, values


if __name__ == "__main__":
    counts, values = certify()
    print("Real and complex points", counts)
    print("G and dual effective charges", values[0], 8 - values[0])
    print("Rogers numerators over 23", [v.numerator for v in values])
