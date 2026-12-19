from fractions import Fraction
from math import gcd

import pytest

from .certify import (
    G,
    X,
    certify,
    log_minor,
    rogers_orbit,
    verify_cyclotomic,
    wedge_map,
)


def test_both_galois_orbits_and_both_charges():
    counts, values = certify()
    assert counts == (11, 2)
    assert values[0] == Fraction(110, 23)
    assert 8 - values[0] == Fraction(74, 23)


def test_quadratic_orbit_and_regulator_order():
    entries = rogers_orbit(bits=88)
    expected = [110, 116, 128, 146, 32, 62, 98, 140, 50, 104, 26]
    assert entries == [Fraction(a, 23) for a in expected]
    assert len({a % 23 for a in expected}) == 11
    assert all(gcd(a, 69) == gcd(184 - a, 69) == 1 for a in expected)


def test_reject_modified_sine_ratio():
    broken = X.copy()
    broken[0, 0] += 1
    with pytest.raises(AssertionError):
        verify_cyclotomic(broken)


def test_log_minor_and_wedge_ranks():
    assert -97 < log_minor(bits=96) < -96
    assert wedge_map(G).rank() == wedge_map(G.inv()).rank() == 7
    # Disconnect the seventh variable. Its coefficient becomes independent.
    cut = G.copy()
    cut[5, 6] = cut[6, 5] = 0
    assert wedge_map(cut).rank() == 6
