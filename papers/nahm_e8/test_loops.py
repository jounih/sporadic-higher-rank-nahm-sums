from shutil import which

import pytest

from .loops import direct_rank, verify, verify_values


def test_direct_macaulay_rank():
    assert verify_values() == 5
    assert direct_rank() == 2998


@pytest.mark.skipif(not which("Singular"), reason="independent Singular route")
def test_singular():
    assert verify() == 5
