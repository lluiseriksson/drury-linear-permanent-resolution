"""Pytest verification suite (with adversarial negative controls) for Drury linear permanent resolution."""
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys
import pytest
from flint import arb

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import check_ast
import verify_zero_float as vzf
import hp_check


def test_ast_zero_float_gate() -> None:
    counts = check_ast.check_file(ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0)


def test_theorem_1_zero_float() -> None:
    res = vzf.verify_theorem_1()
    assert res["n3_exact_constant"] == "1/2"


def test_theorem_2_zero_float() -> None:
    res = vzf.verify_theorem_2()
    assert "61394" in res["certified_upper"]


def test_theorem_3_zero_float() -> None:
    res = vzf.verify_theorem_3()
    assert res["per_A15"] == 113189529600
    assert res["L_A15"] == 114869422080
    assert res["ratio_A15"] == "8479/8355"


def test_theorem_4_zero_float() -> None:
    res = vzf.verify_theorem_4()
    assert len(res["exact_dyadic_beta2_ratios"]) == 5


def test_theorem_5_zero_float() -> None:
    res = vzf.verify_theorem_5()
    assert res["poly_R_all_29_positive"] is True


def test_hp_50_digit_suite() -> None:
    hp_check.main()


# --- Adversarial Negative Controls ---


def test_negative_control_complex_below_threshold_n14() -> None:
    """At n=14 (m=13, k=7, R^2=13/7 or R^2=2), the 7th-root family gives ratio < 1."""
    m = 13
    for R2 in [Fraction(13, 7), Fraction(2, 1)]:
        den = Fraction(factorial(m)) + Fraction(factorial(8) * factorial(m - 7)) * (R2 ** 7)
        num = Fraction(7) * sum(
            Fraction(factorial(q) * factorial(m - 1 - q)) * (R2 ** (q + 1)) for q in range(7)
        )
        assert num < den


def test_negative_control_ldlt_rejects_false_upper_bound() -> None:
    """Our FLINT-Arb LDL^T certifier MUST reject lam = 0.613 < lambda_max(M_inf)."""
    K = 15
    lam_bad = arb(613) / arb(1000)
    mat_bad = [
        [(lam_bad - vzf.arb_M_entry(2 * i, 2 * i)) if i == j else (-vzf.arb_M_entry(2 * i, 2 * j))
         for j in range(K)]
        for i in range(K)
    ]
    with pytest.raises(AssertionError):
        vzf.arb_ldlt_strict_pd(mat_bad)


def test_negative_control_non_psd_violates_n3_bound() -> None:
    """Indefinite Hermitian matrix at n=3 violates per(A) >= 2 L(A), showing PSD is essential."""
    # Take B = I_2, v = (1, 1), a11 = 0 (indefinite since 0 < 2!)
    A_bad = [[0, 1, 1], [1, 1, 0], [1, 0, 1]]
    per_bad = vzf.ryser_exact_int(A_bad)
    L_bad = 1 * 1 + 1 * 1
    assert per_bad == 2 and L_bad == 2 and per_bad < 2 * L_bad


def test_negative_control_real_rank3_perturbed_below_threshold() -> None:
    """Shrinking m=72 down to m=70 (n=71) with the same 7 integer pairs drops ratio below 1."""
    pts_quad = [(35, 7), (33, 21), (30, 34), (25, 45), (19, 54), (12, 61), (4, 64)]
    D = 10

    def mul_quad(C, U, V):
        terms = [
            (0, 0, D ** 4), (2, 0, -2 * D * D * U * U), (0, 2, -2 * D * D * V * V),
            (4, 0, U ** 4), (0, 4, V ** 4), (2, 2, -2 * U * U * V * V),
        ]
        res = {}
        for (p, q), val in C.items():
            for dp, dq, coeff in terms:
                res[(p + dp, q + dq)] = res.get((p + dp, q + dq), 0) + val * coeff
        return {k: v for k, v in res.items() if v != 0}

    def mul_three(C, U, V):
        cur = dict(C)
        for c0, cs, ct in [(D, U, -V), (D, -U, V), (D, U, V)]:
            nxt = {}
            for (p, q), val in cur.items():
                nxt[(p, q)] = nxt.get((p, q), 0) + val * c0
                nxt[(p + 1, q)] = nxt.get((p + 1, q), 0) + val * cs
                nxt[(p, q + 1)] = nxt.get((p, q + 1), 0) + val * ct
            cur = {k: v for k, v in nxt.items() if v != 0}
        return cur

    C_full = {(0, 0): 1}
    for U, V in pts_quad:
        C_full = mul_quad(C_full, U, V)
    m_small = 70
    den = sum(factorial(p + 1) * factorial(q) * factorial(m_small - p - q) * (v * v) for (p, q), v in C_full.items())
    num = 0
    for idx, (U, V) in enumerate(pts_quad):
        G = {(0, 0): 1}
        for j, (Uj, Vj) in enumerate(pts_quad):
            if j != idx:
                G = mul_quad(G, Uj, Vj)
        Q = mul_three(G, U, V)
        num += 4 * U * U * sum(
            factorial(p) * factorial(q) * factorial(m_small - 1 - p - q) * (v * v) for (p, q), v in Q.items()
        )
    assert num < den


def test_negative_control_complex_breaks_christoffel_darboux_identity() -> None:
    """Over C, z = (1, i, -1, -i) has sum |z_j|^2 = 4 while |e_1|^2 - 2 Re(e_0 conj(e_2)) = 0 != 4."""
    zs = [1 + 0j, 1j, -1 + 0j, -1j]
    lhs = sum(abs(z) ** 2 for z in zs)
    e1 = sum(zs)
    e2 = sum(zs[i] * zs[j] for i in range(4) for j in range(i + 1, 4))
    rhs_naive = abs(e1) ** 2 - 2 * (e2.real)
    assert lhs == 4 and rhs_naive == 0 and lhs != rhs_naive
