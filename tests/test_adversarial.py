#!/usr/bin/env python3
"""
tests/test_adversarial.py
===============================================================================
Adversarial verification suite (69 checks) for:
  "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook
   Factorization, and All-n Real-Rootedness Classification of Weight-3
   and Weight-4 Signed Immanant Matching Polynomials"

Author: Lluis Eriksson (editor@airr.science), with Google Antigravity assistance.
License: MIT
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_immanant_2quotient_rg as v  # noqa: E402

CERT_DIR = ROOT / "certificates"


def load_cert(prefix: str) -> dict:
    matches = sorted(CERT_DIR.glob(f"{prefix}_*.json"))
    assert len(matches) == 1, f"Expected 1 cert for {prefix}, got {matches}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


# 1. Manifest & all 16 certificates verified (17 checks)
def test_manifest_all_verified_and_sha256_integrity():
    mpath = CERT_DIR / "MANIFEST.json"
    assert mpath.exists()
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    assert manifest["all_verified"] is True
    assert manifest["total_certificates"] == 16
    for entry in manifest["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists()
        raw = p.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        assert len(raw) == entry["bytes"]
        assert entry["verified"] is True


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_verified(cid: str):
    cert = load_cert(cid)
    assert cert["certificate_id"] == cid
    assert cert["verified"] is True


# 2. Exact 2-Abacus Hook Factorization & Weight-2 Collapse (10 checks)
@pytest.mark.parametrize("s", [1, 2, 3, 4, 5, 6, 7])
def test_weight2_collapse_and_difference_exact(s: int):
    c = s * (s + 1) // 2
    P4 = (c + 4) * (c + 3) * (c + 2) * (c + 1)
    dv11 = Fraction(P4, 8 * (2 * s + 1) * (2 * s + 3))
    dv2 = Fraction(P4, 8 * (2 * s - 1) * (2 * s + 1))
    dvh = Fraction(P4, 4 * (2 * s - 1) * (2 * s + 3))
    assert dv11 + dv2 == dvh
    assert dv2 - dv11 == Fraction(P4, 2 * (2 * s - 1) * (2 * s + 1) * (2 * s + 3))


@pytest.mark.parametrize("s,a,b", [
    (3, (2, 1), (1,)),
    (4, (1, 1), (1, 1)),
    (5, (2, 1, 1), ()),
])
def test_2abacus_hook_factorization_cross_runner(s: int, a: tuple[int, ...], b: tuple[int, ...]):
    S = 2 * s + 1
    c = s * (s + 1) // 2
    p, q = sum(a), sum(b)
    r = p + q
    f0 = v.hook_dim(v.partition_from_2core_quotient(s, (), ()))
    lam = v.partition_from_2core_quotient(s, a, b)
    exact_ratio = Fraction(v.hook_dim(lam), f0)
    pred = Fraction(v.i_fact(c + 2 * r), v.i_fact(c) * v.i_pow(2, r))
    pred *= Fraction(v.hook_dim(a), v.i_fact(p)) * Fraction(v.hook_dim(b), v.i_fact(q))
    for cx in v.box_contents(a):
        pred *= Fraction(1, abs(S - 2 * cx))
    for cy in v.box_contents(b):
        pred *= Fraction(1, abs(S + 2 * cy))
    for cx in v.box_contents(a):
        for cy in v.box_contents(b):
            D = S - 2 * cx + 2 * cy
            pred *= Fraction(D * D, abs((D - 2) * (D + 2)))
    assert exact_ratio == pred


# 3. Exact R_2(lambda) and C_2(lambda) Identities (8 checks)
@pytest.mark.parametrize("s,mu,nu", [
    (2, (2, 1), ()),
    (3, (2, 1), (1,)),
    (4, (2, 1, 1), ()),
    (4, (1, 1), (1, 1)),
])
def test_exact_R2_against_direct_MN(s: int, mu: tuple[int, ...], nu: tuple[int, ...]):
    a, b = sum(mu), sum(nu)
    w = a + b
    c = s * (s + 1) // 2
    P4 = (c + 4) * (c + 3) * (c + 2) * (c + 1)
    lam = v.partition_from_2core_quotient(s, mu, nu)
    r2_ex = v.q_div(v.gamma_k(lam, w - 2), v.gamma_k(lam, w))
    c1m = v.content_sums(mu)[0]
    c1n = v.content_sums(nu)[0]
    r2_pred = Fraction(P4, 8 * w * (w - 1) * (2 * s - 1) * (2 * s + 3)) * (
        Fraction((a - b) * (a - b) - w, 1) + Fraction(4 * (c1m - c1n), 2 * s + 1)
    )
    assert r2_ex == r2_pred


@pytest.mark.parametrize("s,mu,nu", [
    (3, (2, 1), (1,)),
    (4, (2, 2), ()),
    (5, (3, 1), ()),
    (5, (2, 1), (2,)),
])
def test_exact_C2_2quotient_formula(s: int, mu: tuple[int, ...], nu: tuple[int, ...]):
    lam = v.partition_from_2core_quotient(s, mu, nu)
    c1_ex, c2_ex = v.content_sums(lam)
    c1m, c2m = v.content_sums(mu)
    c1n, c2n = v.content_sums(nu)
    a, b = sum(mu), sum(nu)
    w = a + b
    c2_core = s * (s - 1) * (s + 1) * (s + 2) // 12
    assert c1_ex == 4 * (c1m + c1n) - (2 * s + 1) * (a - b)
    assert c2_ex == c2_core + w * (2 * s * s + 2 * s + 1) - 4 * (2 * s + 1) * (c1m - c1n) + 8 * (c2m + c2n)


# 4. Universal Parity Obstruction & Microscopic RG Limits (9 checks)
@pytest.mark.parametrize("s,mu,nu", [
    (2, (1, 1), (1,)),
    (3, (2, 1), (1,)),
    (4, (1, 1, 1), (1,)),
    (4, (1,), (1, 1, 1)),
])
def test_odd_b_strictly_negative_gamma_w(s: int, mu: tuple[int, ...], nu: tuple[int, ...]):
    w = sum(mu) + sum(nu)
    lam = v.partition_from_2core_quotient(s, mu, nu)
    assert v.gamma_k(lam, w) < v.ZERO


@pytest.mark.parametrize("mu,expected", [
    ((1, 1, 1, 1), [1, 0, -6, 0, 3]),
    ((2, 1, 1), [1, 0, -2, 0, -1]),
    ((2, 2), [1, 0, 0, 0, 3]),
    ((3, 1), [1, 0, 2, 0, -1]),
    ((4,), [1, 0, 6, 0, 3]),
])
def test_microscopic_rg_limit_w4_exact(mu: tuple[int, ...], expected: list[int]):
    w = 4
    f = v.hook_dim(mu)
    coeffs = [v.ZERO] * 5
    for d in range(3):
        mk = v.i_fact(w) // (v.i_pow(2, d) * v.i_fact(d) * v.i_fact(w - 2 * d))
        coeffs[2 * d] = Fraction(mk * v.chi_2k(mu, d), f)
    assert coeffs == [Fraction(x, 1) for x in expected]


# 5. All-s Weight-3 and Weight-4 Sturm & Symbolic Polynomial Certificates (16 checks)
@pytest.mark.parametrize("s", [1, 4, 7, 15, 40, 100])
def test_w3_non_staircase_strictly_negative_discriminant(s: int):
    for mu in [(2, 1), (3,)]:
        Q = v.closed_form_Q_w3(s, mu)
        assert v.cubic_discriminant(Q) < v.ZERO
        assert v.sturm_distinct_real_roots(Q) == 1


@pytest.mark.parametrize("s", [4, 5, 8, 15, 40, 60])
def test_w4_non_staircase_fails_real_rootedness(s: int):
    for mu in [(2, 2), (3, 1), (4,)]:
        P_inv, _ = v.quartic_invariants(v.closed_form_Q_w4(s, mu))
        assert P_inv > v.ZERO
    Q211 = v.closed_form_Q_w4(s, (2, 1, 1))
    _, Delta4 = v.quartic_invariants(Q211)
    assert Delta4 < v.ZERO
    assert v.sturm_distinct_real_roots(Q211) == 2


def all_roots_real_with_mult(coeffs: list[Fraction]) -> bool:
    """Exact Sturm check that ALL roots (counted with multiplicity) are real."""
    p = v.qpoly_trim(coeffs)
    if len(p) <= 1:
        return True
    dp = v.qpoly_deriv(p)
    g = v.qpoly_gcd(p, dp)
    sqfree, _ = v.qpoly_divmod(p, g)
    if v.sturm_distinct_real_roots(sqfree) != len(sqfree) - 1:
        return False
    if len(g) > 1:
        return all_roots_real_with_mult(g)
    return True


def test_w3_staircase_tail_is_real_rooted():
    for s in [1, 4, 7, 15]:
        Q = v.closed_form_Q_w3(s, (1, 1, 1))
        assert v.cubic_discriminant(Q) >= v.ZERO
        assert all_roots_real_with_mult(Q)


def test_w4_staircase_tail_is_real_rooted():
    for s in [4, 5, 8, 15]:
        Q = v.closed_form_Q_w4(s, (1, 1, 1, 1))
        assert all_roots_real_with_mult(Q)


def test_shifted_lean_polynomials_all_positive():
    k_even = [95040, 200448, 601824, 1524088, 1684805, 855945, 96626, 4526, 3145, 61, -48, 4]
    k_odd = [729376, 790480, 2247008, 2000520, 2719514, 1746653, 944501, 103018, 5816, 2657, 101, -48, 4]
    assert all(x > 0 for x in v.ipoly_shift(k_even, 4))
    assert all(x > 0 for x in v.ipoly_shift(k_odd, 3))
    assert v.ipoly_shift([-120, -5, 17, 2], 3) == [72, 151, 35, 2]
    assert v.ipoly_shift([-138, -1, 17, 2], 3) == [66, 155, 35, 2]


def test_closed_form_Q_matches_direct_MN_for_w3_and_w4():
    for s in [2, 3, 4]:
        for mu in [(1, 1, 1), (2, 1), (3,)]:
            lam = v.partition_from_2core_quotient(s, mu, ())
            n = sum(lam)
            m = n // 2
            Q_mn = [Fraction((1 if k % 2 == 0 else -1) * v.i_comb(m, k), 1) * v.gamma_k(lam, k) for k in range(4)]
            assert Q_mn == v.closed_form_Q_w3(s, mu)
        for mu in [(1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,)]:
            lam = v.partition_from_2core_quotient(s, mu, ())
            n = sum(lam)
            m = n // 2
            Q_mn = [Fraction((1 if k % 2 == 0 else -1) * v.i_comb(m, k), 1) * v.gamma_k(lam, k) for k in range(5)]
            assert Q_mn == v.closed_form_Q_w4(s, mu)


# 6. Exact w=5 Sturm & Puiseux 3-Cycle Verification (8 checks)
@pytest.mark.parametrize("mu", [(2, 1, 1, 1), (2, 2, 1), (3, 1, 1), (3, 2), (4, 1), (5,)])
def test_w5_s4_non_staircase_fails_real_rootedness(mu: tuple[int, ...]):
    lam = v.partition_from_2core_quotient(4, mu, ())
    n = sum(lam)
    m = n // 2
    Q = [Fraction((1 if k % 2 == 0 else -1) * v.i_comb(m, k), 1) * v.gamma_k(lam, k) for k in range(6)]
    assert not v.all_roots_real_with_mult(Q)


def test_w5_s4_staircase_tail_has_5_real_roots():
    lam = v.partition_from_2core_quotient(4, (1, 1, 1, 1, 1), ())
    n = sum(lam)
    m = n // 2
    Q = [Fraction((1 if k % 2 == 0 else -1) * v.i_comb(m, k), 1) * v.gamma_k(lam, k) for k in range(6)]
    assert v.all_roots_real_with_mult(Q)


def test_all_12_symbolic_polynomial_identities_verified():
    assert load_cert("C09")["symbolic_identities_verified"] == 4
    assert load_cert("C10")["symbolic_identities_verified"] == 6
    assert load_cert("C11")["symbolic_identities_verified"] == 2


def test_ast_zero_float_self_audit_clean():
    c16 = load_cert("C16")
    assert c16["verified"] is True
    assert c16["violations"] == []
