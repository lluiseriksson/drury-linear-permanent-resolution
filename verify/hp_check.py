#!/usr/bin/env python3
"""Independent 50-digit mpmath high-precision verification for all five theorems."""
import mpmath as mp
from math import factorial

mp.mp.dps = 50


def check_theorem_1_hp() -> None:
    # Exact n=3 test across non-trivial complex Hermitian PSD matrices
    for theta in [mp.mpf("0.3"), mp.mpf("1.7"), mp.mpf("2.9")]:
        b11, b22 = mp.mpf("2.5"), mp.mpf("3.7")
        b12 = mp.mpf("1.9") * mp.exp(1j * theta)
        v1 = mp.mpf("1.1") * mp.exp(1j * mp.mpf("0.5"))
        v2 = mp.mpf("0.8") * mp.exp(-1j * mp.mpf("1.2"))
        detB = b11 * b22 - abs(b12) ** 2
        assert detB > 0
        # minimal a11 = conj(v)^* B^{-1} conj(v) = (b22|v1|^2 + b11|v2|^2 - 2 Re(v1*conj(v2)*b12?))
        # Wait: A = [[a11, v1, v2], [conj(v1), b11, b12], [conj(v2), conj(b12), b22]]
        # Schur complement: a11 >= [v1, v2] B^{-1} [conj(v1), conj(v2)]^T
        # = (b22|v1|^2 + b11|v2|^2 - 2 Re(v1 * conj(v2) * conj(b12))) / detB
        c_term = 2 * mp.re(v1 * mp.conj(v2) * mp.conj(b12))
        s_term = b22 * abs(v1) ** 2 + b11 * abs(v2) ** 2
        a11 = (s_term - c_term) / detB
        perA = a11 * (b11 * b22 + abs(b12) ** 2) + s_term + c_term
        assert perA >= 2 * s_term - mp.mpf("1e-45")


def M_entry_mp(a: int, b: int) -> mp.mpf:
    if a == b:
        return mp.mpf(0) if a == 0 else mp.mpf(1) / (a + 1)
    if (a + b) % 2 != 0:
        return mp.mpf(0)
    if a > b:
        a, b = b, a
    p = (a + b) // 2
    t = (b - a) // 2
    return -t * mp.factorial(p - 1) / mp.sqrt(mp.factorial(a + 1) * mp.factorial(b + 1))


def M_m_entry_mp(m: int, a: int, b: int) -> mp.mpf:
    if a == b:
        return mp.mpf(0) if a == 0 else mp.mpf(1) / (a + 1)
    if (a + b) % 2 != 0:
        return mp.mpf(0)
    if a > b:
        a, b = b, a
    p = (a + b) // 2
    t = (b - a) // 2
    num = -t * mp.factorial(p - 1) * mp.factorial(m - p)
    den = mp.sqrt(
        mp.factorial(a + 1) * mp.factorial(m - a) * mp.factorial(b + 1) * mp.factorial(m - b)
    )
    return num / den


def check_theorem_2_hp() -> None:
    # Exact small-m eigenvalues: lambda_max(M_2) = 1/2, lambda_max(M_3) = (1 + sqrt(5))/6
    # M_2 even block {0, 2}: [[0, -1/sqrt(6)*sqrt(1/2)], ...] = [[0, -1/sqrt(12)], [-1/sqrt(12), 1/3]]
    # Check eigenvalues of M_2 (3x3) and M_3 (4x4) in 50-digit mpmath!
    M2 = mp.matrix([[M_m_entry_mp(2, i, j) for j in range(3)] for i in range(3)])
    e2 = mp.eigsy(M2, eigvals_only=True)
    assert abs(max(e2) - mp.mpf("0.5")) < mp.mpf("1e-45")

    M3 = mp.matrix([[M_m_entry_mp(3, i, j) for j in range(4)] for i in range(4)])
    e3 = mp.eigsy(M3, eigvals_only=True)
    assert abs(max(e3) - (1 + mp.sqrt(5)) / 6) < mp.mpf("1e-45")

    # Truncated M_inf even block (40x40) in 50-digit mpmath
    K = 40
    Me = mp.matrix([[M_entry_mp(2 * i, 2 * j) for j in range(K)] for i in range(K)])
    ee = mp.eigsy(Me, eigvals_only=True)
    lmax_e = max(ee)
    Mo = mp.matrix([[M_entry_mp(2 * i + 1, 2 * j + 1) for j in range(K)] for i in range(K)])
    eo = mp.eigsy(Mo, eigvals_only=True)
    lmax_o = max(eo)
    assert mp.mpf("0.61393729") < lmax_e < mp.mpf("0.61393731")
    assert mp.mpf("0.58406833") < lmax_o < mp.mpf("0.58406834")
    assert lmax_e > (1 + mp.sqrt(7)) / 6
    print(f"HP Theorem 2: lambda_max(M_even_40) = {mp.nstr(lmax_e, 20)}")
    print(f"HP Theorem 2: lambda_max(M_odd_40)  = {mp.nstr(lmax_o, 20)}")


def check_theorem_3_hp() -> None:
    # Check n=15 exact ratio and all-n>=15 rank-2 family at sample sizes
    for m in [14, 15, 20, 50, 100, 1000]:
        R2 = mp.mpf(m) / 7
        fall7 = mp.fprod([m - j for j in range(7)])
        den = 1 + mp.factorial(8) * (R2 ** 7) / fall7
        num = 7 * sum(
            mp.factorial(q) * (R2 ** (q + 1)) / mp.fprod([m - j for j in range(q + 1)])
            for q in range(7)
        )
        ratio = num / den
        assert ratio > 1
        if m == 14:
            assert abs(ratio - mp.mpf(8479) / mp.mpf(8355)) < mp.mpf("1e-45")
    # Limit as m -> infty at k=7, R^2 = m/7
    den_inf = 1 + mp.factorial(8) / (mp.mpf(7) ** 7)
    num_inf = 7 * sum(mp.factorial(q) / (mp.mpf(7) ** (q + 1)) for q in range(7))
    lim_ratio = num_inf / den_inf
    assert lim_ratio > mp.mpf("1.157")
    print(f"HP Theorem 3: R(A_15) = {mp.nstr(mp.mpf(8479)/8355, 20)}, lim_{{n->inf}} R(A_{{n,7}}) = {mp.nstr(lim_ratio, 15)}")


def check_theorem_4_hp() -> None:
    # Verify finite-n dyadic circles at beta = 4 and beta = 2 for M = 1..4 with m = K_M^2
    c_bound = 1 / (50 * mp.exp(mp.mpf(9) / 4))
    for M in range(1, 5):
        ks = [4 * (2 ** l) for l in range(M)]
        K = sum(ks)
        m = K * K
        # Compute exact Bargmann-Fock ratio at beta = 4
        den_bf = mp.mpf(0)
        for mask in range(1 << M):
            P_sum = sum(ks[l] for l in range(M) if (mask >> l) & 1)
            r_den = mp.fprod([(4 * ks[l]) ** ks[l] for l in range(M) if (mask >> l) & 1]) if mask else mp.mpf(1)
            den_bf += mp.factorial(P_sum + 1) / r_den
        assert den_bf < (mp.mpf(25) / 4) * mp.exp(mp.mpf(9) / 4)
        # Compute exact finite-m ratio at beta = 4
        den_fin = mp.mpf(0)
        for mask in range(1 << M):
            P_sum = sum(ks[l] for l in range(M) if (mask >> l) & 1)
            r_den = mp.fprod([(4 * ks[l]) ** ks[l] for l in range(M) if (mask >> l) & 1]) if mask else mp.mpf(1)
            scale = mp.mpf(m) ** P_sum / mp.fprod([m - j for j in range(P_sum)]) if P_sum else mp.mpf(1)
            den_fin += mp.factorial(P_sum + 1) * scale / r_den
        assert den_fin <= 2 * den_bf
        num_fin = mp.mpf(0)
        for idx in range(M):
            k_cur = ks[idx]
            R2_cur = 4 * k_cur
            s_cur = mp.mpf(0)
            for mask in range(1 << M):
                if (mask >> idx) & 1:
                    continue
                P_sum = sum(ks[l] for l in range(M) if (mask >> l) & 1)
                r_den = mp.fprod([(4 * ks[l]) ** ks[l] for l in range(M) if (mask >> l) & 1]) if mask else mp.mpf(1)
                for q in range(k_cur):
                    deg = P_sum + q
                    scale = mp.mpf(m) ** (deg + 1) / mp.fprod([m - j for j in range(deg + 1)])
                    s_cur += mp.factorial(deg) * scale / (r_den * (R2_cur ** q))
            num_fin += (mp.mpf(k_cur) / R2_cur) * s_cur
        ratio_fin = num_fin / den_fin
        assert ratio_fin >= M * c_bound
    print(f"HP Theorem 4: beta=4 finite-n lower bound verified for M=1..4 (1/(50 e^(9/4)) = {mp.nstr(c_bound, 12)})")


def check_theorem_5_hp() -> None:
    pts_quad = [(35, 7), (33, 21), (30, 34), (25, 45), (19, 54), (12, 61), (4, 64)]
    D = 10

    def mul_quad(C, U, V, D_val):
        terms = [
            (0, 0, D_val ** 4), (2, 0, -2 * D_val * D_val * U * U),
            (0, 2, -2 * D_val * D_val * V * V), (4, 0, U ** 4),
            (0, 4, V ** 4), (2, 2, -2 * U * U * V * V),
        ]
        res = {}
        for (p, q), val in C.items():
            for dp, dq, coeff in terms:
                res[(p + dp, q + dq)] = res.get((p + dp, q + dq), 0) + val * coeff
        return {k: v for k, v in res.items() if v != 0}

    def mul_three(C, U, V, D_val):
        cur = dict(C)
        for c0, cs, ct in [(D_val, U, -V), (D_val, -U, V), (D_val, U, V)]:
            nxt = {}
            for (p, q), val in cur.items():
                nxt[(p, q)] = nxt.get((p, q), 0) + val * c0
                nxt[(p + 1, q)] = nxt.get((p + 1, q), 0) + val * cs
                nxt[(p, q + 1)] = nxt.get((p, q + 1), 0) + val * ct
            cur = {k: v for k, v in nxt.items() if v != 0}
        return cur

    C_full = {(0, 0): 1}
    for U, V in pts_quad:
        C_full = mul_quad(C_full, U, V, D)
    W_den = [0] * 29
    for (p, q), val in C_full.items():
        W_den[p + q] += factorial(p + 1) * factorial(q) * (val * val)
    W_num = [0] * 28
    for idx, (U, V) in enumerate(pts_quad):
        G = {(0, 0): 1}
        for j, (Uj, Vj) in enumerate(pts_quad):
            if j != idx:
                G = mul_quad(G, Uj, Vj, D)
        Q = mul_three(G, U, V, D)
        for (p, q), val in Q.items():
            W_num[p + q] += 4 * (U * U) * factorial(p) * factorial(q) * (val * val)

    for m_val in [72, 73, 80, 100, 200, 1000]:
        den_v = sum(
            mp.mpf(W_den[d]) * (mp.mpf(m_val) / 72) ** d * mp.fprod([m_val - j for j in range(d, 28)])
            for d in range(29)
        )
        num_v = sum(
            mp.mpf(W_num[d]) * (mp.mpf(m_val) / 72) ** (d + 1) * mp.fprod([m_val - j for j in range(d + 1, 28)])
            for d in range(28)
        )
        r = num_v / den_v
        assert r > 1
        if m_val == 72:
            print(f"HP Theorem 5: R(A_73^R) = {mp.nstr(r, 20)}")
    den_inf = sum(mp.mpf(W_den[d]) * (mp.mpf(1) / 72) ** d for d in range(29))
    num_inf = sum(mp.mpf(W_num[d]) * (mp.mpf(1) / 72) ** (d + 1) for d in range(28))
    print(f"HP Theorem 5: lim_{{n->inf}} R(A_n^R) = {mp.nstr(num_inf / den_inf, 15)}")


def main() -> None:
    check_theorem_1_hp()
    check_theorem_2_hp()
    check_theorem_3_hp()
    check_theorem_4_hp()
    check_theorem_5_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
