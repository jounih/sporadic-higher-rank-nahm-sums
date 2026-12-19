#!/usr/bin/env python3
"""Probe 1641: Full k-Member Shifted Master (d,k) Multiplet, Second 2-Parameter Infinite
Symmetric Positive-Bridge CM Family M^{++}_{a,b} (including Rank-6 Prime-31 in Q(sqrt(-62))),
50-Digit E_8(110/23) Bloch-Group Irreducibility + 37/37 Mod-2 Congruence of E_8(110/23)^{-1}
to eta(tau)*eta(23*tau), and Exact C_{D_3} Cubic M(2,7) & Q(i) CM Identities.

Run:
  /Library/Frameworks/Python.framework/Versions/3.12/bin/python3 -B -W error \
    analysis/1641_shifted_master_dk_symmetric_Mpp_and_e8_irreducibility.py
"""

from __future__ import annotations

import json
import math
from typing import Dict, List, Tuple

import mpmath as mp
import numpy as np
from flint import fmpz_poly as Poly


def poly_mul_list(a: List[int], b: List[int], deg: int) -> List[int]:
    out = [0] * (deg + 1)
    for i, ai in enumerate(a):
        if ai:
            lim = min(len(b), deg + 1 - i)
            for j in range(lim):
                out[i + j] += ai * b[j]
    return out


def qpoch_pow(k: int, max_q: int) -> List[int]:
    p = [1] + [0] * max_q
    for n in range(1, max_q + 1):
        for _ in range(k):
            for i in range(max_q, n - 1, -1):
                p[i] -= p[i - n]
    return p


def build_inv_p(max_q: int, max_n: int) -> List[List[int]]:
    inv_p = [[1] + [0] * max_q]
    for n in range(1, max_n + 1):
        cur = inv_p[-1][:]
        for i in range(n, max_q + 1):
            cur[i] += cur[i - n]
        inv_p.append(cur)
    return inv_p


# ---------------------------------------------------------------------------
# 1. Full k-Member Shifted Master (d, k) CM Multiplet
# ---------------------------------------------------------------------------

def eval_shifted_M_dk(d: int, k: int, i_shift: int, max_q: int) -> List[int]:
    """Evaluate (q;q)_inf^2 * f_{M_{d,k}, b^{(i)}, 0}(q) in quarter-powers z = q^{1/4}
    through z^{4*max_q}, where b^{(i)} adds +U_i + ... + U_{k-1} on the right AG_{k-1} block
    (1 <= i_shift <= k; i_shift = k is unshifted b = 0)."""
    assert 1 <= i_shift <= k
    Z = 4 * max_q
    inv_p = build_inv_p(max_q + 18, 28)

    def ag_pos_m(depth: int, m: int, deg: int) -> List[int]:
        dp: Dict[int, List[int]] = {}
        Nmax = int(math.isqrt(deg)) + 2
        for N in range(min(26, Nmax + 1)):
            e = N * N + m * N
            if e > deg:
                break
            arr = [0] * (deg + 1)
            src = inv_p[N]
            for j in range(min(len(src), deg - e + 1)):
                arr[e + j] = src[j]
            dp[N] = arr
        for _ in range(depth - 1):
            new_dp: Dict[int, List[int]] = {}
            for N1 in range(min(26, Nmax + 1)):
                e1 = N1 * N1 + m * N1
                if e1 > deg:
                    break
                acc = [0] * (deg + 1)
                any_nz = False
                for N2, p2 in dp.items():
                    if N2 > N1:
                        continue
                    rem = deg - e1
                    prod = poly_mul_list(p2[: rem + 1], inv_p[N1 - N2], rem)
                    for j, v in enumerate(prod):
                        if v:
                            acc[e1 + j] += v
                            any_nz = True
                if any_nz:
                    new_dp[N1] = acc
            dp = new_dp
        out = [0] * (deg + 1)
        for p in dp.values():
            for j, v in enumerate(p):
                out[j] += v
        return out

    def ag_neg_m_shifted(depth: int, m: int, i_sh: int, need_q: int) -> Tuple[int, List[int]]:
        """sum_{U1 >= ... >= U_depth >= 0} q^(sum_{t=1}^depth U_t^2 - m*U1 + sum_{t=i_sh}^depth U_t) / prod."""
        if depth == 0:
            return 0, [1] + [0] * need_q
        lin_1 = 1 if i_sh <= 1 else 0
        min_e = min(u * u + (lin_1 - m) * u for u in range(28))
        deg = need_q - min_e + 2
        Umax = int(math.isqrt(deg + abs(min_e) + 1)) + m + 2
        if depth == 1:
            out = [0] * (deg + 1)
            for u in range(min(28, Umax + 1)):
                e = u * u + (lin_1 - m) * u - min_e
                if e > deg:
                    if u > m:
                        break
                    continue
                src = inv_p[u]
                for j in range(min(len(src), deg - e + 1)):
                    out[e + j] += src[j]
            return min_e, out

        inner_deg = deg + 2
        dp: Dict[int, List[int]] = {}
        lin_last = 1 if i_sh <= depth else 0
        for U in range(min(26, int(math.isqrt(inner_deg + 1)) + 2)):
            e = U * U + lin_last * U
            if e > inner_deg:
                break
            arr = [0] * (inner_deg + 1)
            src = inv_p[U]
            for j in range(min(len(src), inner_deg - e + 1)):
                arr[e + j] = src[j]
            dp[U] = arr
        for level in range(depth - 1, 1, -1):
            lin_l = 1 if i_sh <= level else 0
            new_dp: Dict[int, List[int]] = {}
            for U1 in range(min(26, int(math.isqrt(inner_deg + 1)) + 2)):
                e1 = U1 * U1 + lin_l * U1
                if e1 > inner_deg:
                    break
                acc = [0] * (inner_deg + 1)
                any_nz = False
                for U2, p2 in dp.items():
                    if U2 > U1:
                        continue
                    rem = inner_deg - e1
                    prod = poly_mul_list(p2[: rem + 1], inv_p[U1 - U2], rem)
                    for j, v in enumerate(prod):
                        if v:
                            acc[e1 + j] += v
                            any_nz = True
                if any_nz:
                    new_dp[U1] = acc
            dp = new_dp
        out = [0] * (deg + 1)
        for U1 in range(min(28, Umax + 1)):
            e1 = U1 * U1 + (lin_1 - m) * U1 - min_e
            if e1 > deg:
                if U1 > m:
                    break
                continue
            rem = deg - e1
            for U2, p2 in dp.items():
                if U2 > U1:
                    continue
                prod = poly_mul_list(p2[: rem + 1], inv_p[U1 - U2], rem)
                for j, v in enumerate(prod):
                    if v:
                        out[e1 + j] += v
        return min_e, out

    total_z = [0] * (Z + 1)
    m = 0
    while True:
        lin_1 = 1 if i_shift <= 1 else 0
        min_right = 0 if k == 1 else min(u * u + (lin_1 - m) * u for u in range(28))
        base_z = (d + 2) * m * m + 4 * min_right
        if base_z > Z:
            if m > 4:
                break
            m += 1
            continue
        rem_q = (Z - base_z) // 4
        left = ag_pos_m(d, m, rem_q)
        min_e, right = ag_neg_m_shifted(k - 1, m, i_shift, rem_q)
        assert min_e == min_right
        prod = poly_mul_list(left, right[: rem_q + 1], rem_q)
        prod = poly_mul_list(prod, inv_p[m][: rem_q + 1], rem_q)
        for j, v in enumerate(prod):
            idx = base_z + 4 * j
            if idx <= Z and v:
                total_z[idx] += v
        m += 1

    # Multiply by (z^4; z^4)_inf^2
    e2 = qpoch_pow(2, max_q)
    out = [0] * (Z + 1)
    for j, ej in enumerate(e2):
        if ej:
            sh = 4 * j
            for idx in range(Z - sh + 1):
                if total_z[idx]:
                    out[idx + sh] += ej * total_z[idx]
    return out


def verify_shifted_master_dk() -> Dict[str, object]:
    max_q = 18
    Z = 4 * max_q
    res = {}
    for d, k in [(1, 3), (2, 3)]:
        for i_sh in range(1, k + 1):
            lhs = eval_shifted_M_dk(d, k, i_sh, max_q)
            pred = [0] * (Z + 1)
            lin_s = 2 * (2 * (k - i_sh) + 1)
            for a in range(-22, 23):
                for s in range(-22, 23):
                    ex = (d + 2) * a * a + 4 * a * s + 2 * (2 * k + 1) * s * s + lin_s * s
                    if 0 <= ex <= Z:
                        pred[ex] += 1 if (s % 2 == 0) else -1
            assert lhs == pred, f"Shifted Master (d={d},k={k},i={i_sh}) mismatch!"
        res[f"(d={d},k={k})"] = f"0/{Z+1} errors for ALL i in 1..{k}"
    return res


# ---------------------------------------------------------------------------
# 2. Second 2-Parameter Infinite Symmetric Positive-Bridge CM Family M^{++}_{a,b}
# ---------------------------------------------------------------------------

def eval_M_pp(a: int, b: int, max_q: int) -> List[int]:
    """Evaluate (q;q)_inf^2 * f_{M^{++}_{a,b}, 0, 0}(q) in z = q^{1/4} through z^{4*max_q},
    where bridge m has diagonal (a+b+2)/2 and couples positively to AG_a(+m; q) and AG_b(+m; q)."""
    Z = 4 * max_q
    inv_p = build_inv_p(max_q + 6, 26)

    def ag_pos_m(depth: int, m: int, deg: int) -> List[int]:
        dp: Dict[int, List[int]] = {}
        Nmax = int(math.isqrt(deg)) + 2
        for N in range(min(25, Nmax + 1)):
            e = N * N + m * N
            if e > deg:
                break
            arr = [0] * (deg + 1)
            src = inv_p[N]
            for j in range(min(len(src), deg - e + 1)):
                arr[e + j] = src[j]
            dp[N] = arr
        for _ in range(depth - 1):
            new_dp: Dict[int, List[int]] = {}
            for N1 in range(min(25, Nmax + 1)):
                e1 = N1 * N1 + m * N1
                if e1 > deg:
                    break
                acc = [0] * (deg + 1)
                any_nz = False
                for N2, p2 in dp.items():
                    if N2 > N1:
                        continue
                    rem = deg - e1
                    prod = poly_mul_list(p2[: rem + 1], inv_p[N1 - N2], rem)
                    for j, v in enumerate(prod):
                        if v:
                            acc[e1 + j] += v
                            any_nz = True
                if any_nz:
                    new_dp[N1] = acc
            dp = new_dp
        out = [0] * (deg + 1)
        for p in dp.values():
            for j, v in enumerate(p):
                out[j] += v
        return out

    total_z = [0] * (Z + 1)
    m = 0
    while True:
        base_z = (a + b + 2) * m * m
        if base_z > Z:
            break
        rem_q = (Z - base_z) // 4
        left = ag_pos_m(a, m, rem_q)
        right = ag_pos_m(b, m, rem_q)
        prod = poly_mul_list(left, right, rem_q)
        prod = poly_mul_list(prod, inv_p[m][: rem_q + 1], rem_q)
        for j, v in enumerate(prod):
            idx = base_z + 4 * j
            if idx <= Z and v:
                total_z[idx] += v
        m += 1

    e2 = qpoch_pow(2, max_q)
    out = [0] * (Z + 1)
    for j, ej in enumerate(e2):
        if ej:
            sh = 4 * j
            for idx in range(Z - sh + 1):
                if total_z[idx]:
                    out[idx + sh] += ej * total_z[idx]
    return out


def verify_symmetric_M_pp() -> Dict[str, object]:
    max_q = 20
    Z = 4 * max_q
    rep = {}
    for a, b, label in [
        (1, 1, "rank-3 cond 12 (c=1)"),
        (1, 2, "rank-4 cond 17 (c=19/17)"),
        (2, 2, "rank-5 cond 24 (c=5/4)"),
        (2, 3, "rank-6 PRIME 31 (c=41/31, Q(sqrt(-62)) h=8!)"),
    ]:
        lhs = eval_M_pp(a, b, max_q)
        pred_u = [0] * (Z + 1)
        pred_x = [0] * (Z + 1)
        for u in range(-22, 23):
            for s in range(-22, 23):
                ex_u = (a + b + 2) * u * u + 4 * (b + 1) * u * s + 2 * (2 * b + 3) * s * s + 2 * s
                if 0 <= ex_u <= Z:
                    pred_u[ex_u] += 1 if (s % 2 == 0) else -1
                ex_x = (a + b + 2) * u * u - 4 * (a + 1) * u * s + 2 * (2 * a + 3) * s * s + 2 * s
                if 0 <= ex_x <= Z:
                    pred_x[ex_x] += 1 if (s % 2 == 0) else -1
        assert lhs == pred_u and lhs == pred_x, f"M^{{++}}_{{{a},{b}}} mismatch!"
        cond = 2 * a * b + 3 * a + 3 * b + 4
        rep[f"(a={a},b={b}) {label}"] = {"cond": cond, "errors": f"0/{Z+1}"}
    return rep


# ---------------------------------------------------------------------------
# 3. 50-Digit E_8(110/23) Bloch-Group Irreducibility & 37/37 Mod-2 Congruence of Dual (74/23)
# ---------------------------------------------------------------------------

def unpack_int(u: List[int], r: int) -> np.ndarray:
    G = np.zeros((r, r), dtype=int)
    p = 0
    for i in range(r):
        for j in range(i, r):
            G[i, j] = G[j, i] = u[p]
            p += 1
    return G


def verify_e8_110_irreducibility_and_dual_mod2() -> Dict[str, object]:
    mp.mp.dps = 55
    G = unpack_int(
        [4, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 1, -1, 0, -1, 2, 0, 0, -1, 0, -1, 2, -1, 0, 0, 0, 2, 0, 0, -1, 2, -1, 0, 2, 0, 2],
        8,
    )
    G_mp = mp.matrix([[mp.mpf(int(G[i, j])) for j in range(8)] for i in range(8)])
    z = [mp.mpf("0.35")] * 8
    for _ in range(60):
        lz = [mp.log(zi) for zi in z]
        fv = mp.matrix([mp.log(1 - z[i]) - sum(G_mp[i, j] * lz[j] for j in range(8)) for i in range(8)])
        if max(abs(fv[i]) for i in range(8)) < mp.mpf("1e-50"):
            break
        J = mp.matrix(8, 8)
        for i in range(8):
            for j in range(8):
                J[i, j] = -G_mp[i, j] / z[j]
            J[i, i] -= 1 / (1 - z[i])
        dz = mp.lu_solve(J, fv)
        s = mp.mpf(1)
        while not all(mp.mpf("1e-30") < z[i] - s * dz[i] < 1 - mp.mpf("1e-30") for i in range(8)):
            s /= 2
        z = [z[i] - s * dz[i] for i in range(8)]

    rel_mult = mp.pslq([mp.log(zi) for zi in z], tol=mp.mpf("1e-35"), maxcoeff=100)
    rel_add = mp.pslq([mp.mpf(1)] + list(z), tol=mp.mpf("1e-35"), maxcoeff=20)
    assert rel_mult is None and rel_add is None, "Unexpected saddle relation on E_8(110/23)!"

    Lvals = [(mp.polylog(2, 1 - zi) + mp.mpf("0.5") * mp.log(zi) * mp.log(1 - zi)) / (mp.pi ** 2 / 6) for zi in z]
    assert abs(sum(Lvals) - mp.mpf(110) / 23) < mp.mpf("1e-45")
    rat_subsets = 0
    for mask in range(1, 255):
        s = sum(Lvals[i] for i in range(8) if (mask >> i) & 1)
        scaled = s * 23
        if abs(scaled - mp.nint(scaled)) < mp.mpf("1e-25"):
            rat_subsets += 1
    assert rat_subsets == 0, f"Found {rat_subsets} rational subsets!"

    # Dual E_8(110/23)^{-1} (74/23, weight 2): verify 37/37 mod-2 congruence to eta(tau)*eta(23*tau)!
    G_inv = np.round(np.linalg.inv(G.astype(float))).astype(int)
    max_q = 36
    # Fast exact ellipsoid traversal
    R = np.linalg.cholesky(G_inv.astype(float)).T
    inv_p = build_inv_p(max_q, max_q + 5)
    f_dual = [0] * (max_q + 1)
    nv = [0] * 8

    def rec(idx: int, rem2: float) -> None:
        shift = sum(R[idx, j] * nv[j] for j in range(idx + 1, 8))
        rad = math.sqrt(max(0.0, rem2))
        diag = R[idx, idx]
        lo = max(0, int(math.ceil((-rad - shift) / diag - 1e-9)))
        hi = int(math.floor((rad - shift) / diag + 1e-9))
        if idx == 0:
            for v in range(lo, hi + 1):
                nv[0] = v
                s = diag * v + shift
                if s * s > rem2 + 1e-7:
                    continue
                q2 = sum(int(G_inv[a, a]) * nv[a] * nv[a] for a in range(8)) + 2 * sum(
                    int(G_inv[a, b]) * nv[a] * nv[b] for a in range(8) for b in range(a + 1, 8)
                )
                expo = q2 // 2
                if expo > max_q:
                    continue
                rem = max_q - expo
                t = inv_p[nv[0]][: rem + 1]
                for a in range(1, 8):
                    if nv[a]:
                        t = poly_mul_list(t, inv_p[nv[a]], rem)
                for k_idx, val in enumerate(t):
                    f_dual[expo + k_idx] += val
            return
        for v in range(lo, hi + 1):
            nv[idx] = v
            s = diag * v + shift
            if rem2 - s * s >= -1e-7:
                rec(idx - 1, max(0.0, rem2 - s * s))

    rec(7, 2.0 * max_q + 1e-9)
    p4_dual = poly_mul_list(f_dual, qpoch_pow(4, max_q), max_q)

    # Build eta(tau)*eta(23*tau) = q * (q;q)_inf * (q^23;q^23)_inf through q^{92*max_q + 3}
    M = 92 * max_q + 3
    e1 = Poly([1])
    for n in range(1, M + 1):
        e1 = (e1 - e1.left_shift(n)).truncate(M + 1)
    e23 = Poly([1])
    for n in range(23, M + 1, 23):
        e23 = (e23 - e23.left_shift(n)).truncate(M + 1)
    eta_prod = (e1 * e23).truncate(M + 1).left_shift(1)
    for n in range(max_q + 1):
        m = 92 * n + 3
        assert (p4_dual[n] % 2) == (int(eta_prod[m]) % 2), f"Mod-2 mismatch at n={n}, m={m}!"

    return {
        "E8_110_mult_relations": 0,
        "E8_110_add_relations": 0,
        "E8_110_rational_subsets_out_of_254": 0,
        "E8_dual_74_23_mod2_eta_eta23_match": f"37/37 (0 errors through m={M})",
    }


# ---------------------------------------------------------------------------
# 4. Exact C_{D_3} = C_{A_3} Cubic M(2, 7) & Weight-1 Q(i) CM Binary Theta Identities
# ---------------------------------------------------------------------------

def verify_cd3_identities() -> Dict[str, object]:
    max_q = 55
    # C_{D_3} = C_{A_3} = [[2,-1,0],[-1,2,-1],[0,-1,2]]
    unit = Poly([1])
    cap = math.isqrt(4 * max_q) + 6
    inv = [unit]
    for i in range(1, cap + 1):
        inv.append((inv[-1] * Poly([int(j % i == 0) for j in range(max_q + 1)])).truncate(max_q + 1))

    # Central node b coupled to two leaves a, c
    f_d3 = Poly()
    for b in range(cap + 1):
        sh0 = b * b // 4
        leaf = Poly()
        for x in range(cap + 1):
            ex = x * x - b * x + sh0
            if ex <= max_q:
                leaf += inv[x].left_shift(ex)
        leaf = leaf.truncate(max_q + 1)
        ex_b = b * b - 2 * sh0
        if ex_b <= max_q:
            f_d3 += (((leaf * leaf).truncate(max_q + 1)) * inv[b]).truncate(max_q + 1).left_shift(ex_b)
    f_d3 = f_d3.truncate(max_q + 1)

    e1 = unit
    for n in range(1, max_q + 1):
        e1 = (e1 - e1.left_shift(n)).truncate(max_q + 1)
    inv_e1 = unit
    for _ in range(8):
        inv_e1 = (inv_e1 * (Poly([2]) - (e1 * inv_e1).truncate(max_q + 1))).truncate(max_q + 1)

    # (A) Cubic M(2, 7) identity: f_{C_D3} = chi_1^3 + 3*q*chi_2*chi_3^2
    # where chi_r^{(2,7)}(q) = (1/(q)_inf) * (q^r, q^{7-r}, q^7; q^7)_inf for r = 3, 2, 1!
    def jtp7(r: int) -> Poly:
        c = [0] * (max_q + 1)
        for k in range(-20, 21):
            ex = (7 * k * k + (7 - 2 * r) * k) // 2
            if 0 <= ex <= max_q:
                c[ex] += 1 if (k % 2 == 0) else -1
        return Poly(c)

    # Standard Andrews-Gordon indexing: chi_1 = JTP(7,3)/(q)_inf, chi_2 = JTP(7,2)/(q)_inf, chi_3 = JTP(7,1)/(q)_inf
    chi1 = (jtp7(3) * inv_e1).truncate(max_q + 1)
    chi2 = (jtp7(2) * inv_e1).truncate(max_q + 1)
    chi3 = (jtp7(1) * inv_e1).truncate(max_q + 1)
    rhs_cubic = (
        ((chi1 * chi1).truncate(max_q + 1) * chi1).truncate(max_q + 1)
        + (3 * chi2 * ((chi3 * chi3).truncate(max_q + 1))).truncate(max_q + 1).left_shift(1)
    ).truncate(max_q + 1)
    assert f_d3 == rhs_cubic, "C_{D_3} cubic M(2,7) identity failed!"

    # (B) Exact Weight-1 Q(i) CM binary theta identity:
    # (q;q)_inf^2 * f_{C_D3}(q) = sum_{x=1(4), x^2+4y^2=1(84)} chi_2^{(3)}(x+2yi) * chi_2^{(7)}(x+2yi) * q^{(x^2+4y^2-1)/84}
    p2_d3 = [int(((f_d3 * (e1 ** 2)).truncate(max_q + 1))[i]) for i in range(max_q + 1)]
    pred_cm = [0] * (max_q + 1)
    bound = 84 * max_q + 1
    xmax = math.isqrt(bound) + 2
    ymax = math.isqrt(bound // 4) + 2

    def f7i_pow4(a: int, b: int) -> int:
        def mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
            return ((u[0] * v[0] - u[1] * v[1]) % 7, (u[0] * v[1] + u[1] * v[0]) % 7)

        u = (a % 7, b % 7)
        u2 = mul(u, u)
        u4 = mul(u2, u2)
        assert u4[1] == 0 and u4[0] in (1, 6)
        return 1 if u4[0] == 1 else -1

    for x in range(-xmax, xmax + 1):
        if x % 4 != 1:
            continue
        for y in range(-ymax, ymax + 1):
            N = x * x + 4 * y * y
            if N > bound or (N - 1) % 84 != 0:
                continue
            c3 = 1 if (y % 3 == 0) else -1
            assert (y % 3 == 0) != (x % 3 == 0)
            c7 = f7i_pow4(x, 2 * y)
            pred_cm[(N - 1) // 84] += c3 * c7
    assert p2_d3 == pred_cm, "C_{D_3} Q(i) CM binary theta identity failed!"

    return {
        "cubic_M27_identity": f"0/{max_q + 1} errors through q^{max_q}",
        "weight1_Qi_CM_identity": f"0/{max_q + 1} errors through q^{max_q}",
    }


def main() -> None:
    report = {
        "shifted_master_dk_multiplet": verify_shifted_master_dk(),
        "symmetric_M_pp_2param_CM_grid": verify_symmetric_M_pp(),
        "e8_110_23_irreducibility_and_dual_mod2": verify_e8_110_irreducibility_and_dual_mod2(),
        "cd3_cubic_and_Qi_CM": verify_cd3_identities(),
        "pass": True,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
